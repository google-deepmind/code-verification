/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight, relocTransducer1BitsTight, relocTransducer2BitsTight appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, immCapC, rChain appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import TopPrologue, SubSkel, SubMatchesSkel, Coin1Spec, Coin2Spec, CoinPhaseQSpec, ambCoinEval1, ambCoinEval2 appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import StageInMode appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt, clsPredOne, linkRegs appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import advQuerySitesAux, advHaltSitesAux appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import HybS0, hybCoinTopEnv, hybS0CapBudget appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim -- proof-setup: allow-public-import HybCompGuardBudget, hybTargetMap_coin, hybToMPrimCoin appear in public signatures
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile -- proof-setup: allow-public-import RefuseParams, refuseCorrB0Transducer appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import GuardKind, GuardClass0Spec, abortOnceCost appear in public signatures
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch

/-!
# Tight Site-Aware Coin-Closer & `refuseCorrB0` Relocation Bounds (`FlatSessionPrologueChain1`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Part 1 of the shared tight-relocation Session chain engine:
* `relocPhaseBitsCoinTight`, `relocTransducer1BitsCoinTight`, `relocTransducer2BitsCoinTight`
  (plus raw-parameter counterparts), sharpening `10000 * p.length` to
  `560 * p.length + 4929 * qSites + 1409 * hSites + 506`.
* `closeCoin1Prog_bits_tight`, `hybGuardCloseCoin1Tight`,
  `closeCoin2Prog_bits_tight`, `hybGuardCloseCoin2Tight`.
* `refuseCorrB0Transducer_relocBitsTight_le` (`≤ 1,240,000` bits).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (sessionWireMin)
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMInstr RAMMacros RAMProgram
  RAMSnapshot TargetRAMWithin TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec
  eqOnAnsAt evalOracleRAM natFieldBits ramInstrBits ramProgramBits restrictAnsAt wordsFor)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InstrSmallC ProgSmallC
  bankSz constBootHeader_progSmallC embStage extractBoolBitCode_progSmallC hrChain hubBuf1Addr
  hubBuf2Addr immCapC primHubTailCode_progSmallC progSmallC_append queryDispatchCode_progSmallC
  rChain ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain sBit sFuel1 sFuel2 sMode stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQSpec
  SubMatchesSkel SubSkel TopPrologue abortHaltCode abortHaltCode_length abortHaltCode_progAllowed
  abortHaltCode_progSmallC ambCoinEval1 ambCoinEval2 bootPreBody bootPreBody_length
  bootPreBody_progAllowed bootPreBody_progSmallC canonBoolHaltCode canonBoolHaltCode_length
  canonBoolHaltCode_progAllowed canonBoolHaltCode_progSmallC closeCoin1Prog closeCoin1ProgBody
  closeCoin1_prog_at15 closeCoin2PostBody closeCoin2Prog closeCoin2ProgBody closeCoin2_prog_at15
  coinPhaseCost coinQCallCode coinQCallCode_length coinQCallCode_progAllowed
  coinQCallCode_progSmallC natFieldBits_linkRegs_rChain_le)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere loadBoolForStageCode
  loadBoolForStageCode_length loadBoolForStageCode_progAllowed loadBoolForStageCode_progSmallC
  loadEmptyAtStageBankCode loadEmptyAtStageBankCode_length loadEmptyAtStageBankCode_progAllowed
  loadEmptyAtStageBankCode_progSmallC loadGQAtStageBankCode loadGQAtStageBankCode_length
  loadGQAtStageBankCode_progAllowed loadGQAtStageBankCode_progSmallC preExitCode
  preExitCode_length preExitCode_progAllowed preExitCode_progSmallC relocCallDispPC_bounds
  relocCallUnit_stage_length stageInCodeLen stageInCode_length stageUnitLen)
open Computational.Proofs.WordRAM.Link.BankedChainStep (StageInMode stageInCode
  stageInCode_progAllowed stageInCode_progSmallC stageInStepBound)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt ValidCapTarget
  clsPredOne constBootHeader constBootHeader_length fR isProtectedCapReg linkRegs modeSpec_one
  not_isProtectedCapReg_fR queryDispatchCode queryDispatchCode_length queryDispatchLen
  ramInstrBits_ge_six regALen regAOut regAPtr regOne regOutLen regRetIdx regTmp1 regZero)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (binTreeAux liftPred
  natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerCompose (callDispLeaves callInstrLen callOff
  callOff_le_sum compileCallBodyAux compileCallBodyAux_length compileCallHStub
  compileCallHStubsAux compileCallHStubsAux_length compileCallInstr compileCallQStub
  compileCallQStubsAux compileCallQStubsAux_length extractBoolBitCode extractBoolBitCode_length
  extractBoolBitCode_progAllowed primHubTailCode primHubTailCode_length
  primHubTailCode_progAllowed relocCallDispPC relocCallUnit relocCallUnit_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispFuel
  advHaltSitesAux advQuerySitesAux mapCond progAllowed_append)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybS0 hybCoinTopEnv
  hybS0CapBudget)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim (HybCompGuardBudget
  hybGuardProg hybGuardProg_upgrade hybGuard_isQueryBoundP_one hybTargetMap_coin hybToMPrimCoin
  restrictImpl_hybToMPrimCoin)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (RefuseParams corrCheckCode
  deliverLookupCode finProg finProg_length forwardAndExtractCode handleProg handleProg_length
  initProg initProg_length injectParseCode onAcceptSubCode onSendCode parseTagCode
  refuseCorrB0Transducer refuseCorrB0Transducer_descBits_lt)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget
  sessPrimAllCapBudget)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (GuardClass0Spec GuardKind
  abortOnceCost)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (advHaltSitesAux_len_shift
  advQuerySitesAux_len_shift binTreeAux_instrSum_le_param compileCallHStubsAux_instrSum_le
  compileCallQStubsAux_instrSum_le instrBits_append_le natFieldBits_of_regSmall
  relocPhaseBitsTight relocTransducer1BitsTight relocTransducer2BitsTight)

/-! ## §1. Tight Site-Aware Relocation Bounds for `relocCallUnit`, Coin Closers, & `refuseCorrB0` -/

section RelocCallUnitCoinTight

/-- Tight site-aware relocated instruction-bit bound for a single `relocCallUnit` phase
under `< immCapC` (`2 ^ 195`): `.load`/`.store` expand to `3` instructions with inline `bankBase`
(`+ 168 + 392 = + 560` per instruction), while `.query`/`.halt` stubs and `binTreeAux` match
`relocCallUnit2` verbatim. -/
@[expose] def relocPhaseBitsCoinTight {r₀ : ℕ} (p : RAMProgram r₀) : ℕ :=
  ramProgramBits p + 560 * p.length +
    4929 * (advQuerySitesAux 0 p).length +
    1409 * (advHaltSitesAux 0 p).length + 506

/-- Tight site-aware relocated bit bound for a 1-stage `OracleRAMTransducer` used as an outer
coin distinguisher (`closeCoin1Prog`). -/
@[expose] def relocTransducer1BitsCoinTight (R : OracleRAMTransducer) : ℕ :=
  relocPhaseBitsCoinTight R.initP +
    relocPhaseBitsCoinTight R.handleP +
    relocPhaseBitsCoinTight R.finishP

/-- Tight site-aware relocated bit bound for a 2-stage `TwoStageRAMTransducer` used as an outer
coin distinguisher (`closeCoin2Prog`). -/
@[expose] def relocTransducer2BitsCoinTight (R : TwoStageRAMTransducer) : ℕ :=
  relocPhaseBitsCoinTight R.initP +
    relocPhaseBitsCoinTight R.handlePreP +
    relocPhaseBitsCoinTight R.resumeP +
    relocPhaseBitsCoinTight R.handlePostP +
    relocPhaseBitsCoinTight R.chDoneP +
    relocPhaseBitsCoinTight R.finishP

/-- Raw-parameter site-aware bound for `relocPhaseBitsTight` (for parametric theorem statements). -/
@[expose] def relocPhaseBitsTightRaw (bits len qSites hSites : ℕ) : ℕ :=
  bits + 443 * len + 4929 * qSites + 1409 * hSites + 506

/-- Raw-parameter site-aware bound for `relocPhaseBitsCoinTight`. -/
@[expose] def relocPhaseBitsCoinTightRaw (bits len qSites hSites : ℕ) : ℕ :=
  bits + 560 * len + 4929 * qSites + 1409 * hSites + 506

/-- Raw-parameter site-aware bound for `relocTransducer1BitsTight`. -/
@[expose] def relocTransducer1BitsTightRaw (bits len qSites hSites : ℕ) : ℕ :=
  bits + 443 * len + 4929 * qSites + 1409 * hSites + 1518

/-- Raw-parameter site-aware bound for `relocTransducer2BitsTight`. -/
@[expose] def relocTransducer2BitsTightRaw (bits len qSites hSites : ℕ) : ℕ :=
  bits + 443 * len + 4929 * qSites + 1409 * hSites + 3036

/-- Raw-parameter site-aware bound for `relocTransducer1BitsCoinTight`. -/
@[expose] def relocTransducer1BitsCoinTightRaw (bits len qSites hSites : ℕ) : ℕ :=
  bits + 560 * len + 4929 * qSites + 1409 * hSites + 1518

/-- Raw-parameter site-aware bound for `relocTransducer2BitsCoinTight`. -/
@[expose] def relocTransducer2BitsCoinTightRaw (bits len qSites hSites : ℕ) : ℕ :=
  bits + 560 * len + 4929 * qSites + 1409 * hSites + 3036

theorem relocTransducer1BitsTight_le_raw (R : OracleRAMTransducer) {bits len qSites hSites : ℕ}
    (hB : ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP ≤ bits)
    (hL : R.initP.length + R.handleP.length + R.finishP.length ≤ len)
    (hQ : (advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handleP).length +
        (advQuerySitesAux 0 R.finishP).length ≤ qSites)
    (hH : (advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handleP).length +
        (advHaltSitesAux 0 R.finishP).length ≤ hSites) :
    relocTransducer1BitsTight R ≤ relocTransducer1BitsTightRaw bits len qSites hSites := by
  unfold relocTransducer1BitsTight relocPhaseBitsTight relocTransducer1BitsTightRaw
  omega

theorem relocTransducer2BitsTight_le_raw (R : TwoStageRAMTransducer) {bits len qSites hSites : ℕ}
    (hB : ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP ≤ bits)
    (hL : R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length ≤ len)
    (hQ : (advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handlePreP).length +
        (advQuerySitesAux 0 R.resumeP).length + (advQuerySitesAux 0 R.handlePostP).length +
        (advQuerySitesAux 0 R.chDoneP).length + (advQuerySitesAux 0 R.finishP).length ≤ qSites)
    (hH : (advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handlePreP).length +
        (advHaltSitesAux 0 R.resumeP).length + (advHaltSitesAux 0 R.handlePostP).length +
        (advHaltSitesAux 0 R.chDoneP).length + (advHaltSitesAux 0 R.finishP).length ≤ hSites) :
    relocTransducer2BitsTight R ≤ relocTransducer2BitsTightRaw bits len qSites hSites := by
  unfold relocTransducer2BitsTight relocPhaseBitsTight relocTransducer2BitsTightRaw
  omega

theorem relocTransducer1BitsCoinTight_le_raw (R : OracleRAMTransducer) {bits len qSites hSites : ℕ}
    (hB : ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP ≤ bits)
    (hL : R.initP.length + R.handleP.length + R.finishP.length ≤ len)
    (hQ : (advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handleP).length +
        (advQuerySitesAux 0 R.finishP).length ≤ qSites)
    (hH : (advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handleP).length +
        (advHaltSitesAux 0 R.finishP).length ≤ hSites) :
    relocTransducer1BitsCoinTight R ≤ relocTransducer1BitsCoinTightRaw bits len qSites hSites := by
  unfold relocTransducer1BitsCoinTight relocPhaseBitsCoinTight relocTransducer1BitsCoinTightRaw
  omega

theorem relocTransducer2BitsCoinTight_le_raw (R : TwoStageRAMTransducer) {bits len qSites hSites : ℕ}
    (hB : ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP ≤ bits)
    (hL : R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length ≤ len)
    (hQ : (advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handlePreP).length +
        (advQuerySitesAux 0 R.resumeP).length + (advQuerySitesAux 0 R.handlePostP).length +
        (advQuerySitesAux 0 R.chDoneP).length + (advQuerySitesAux 0 R.finishP).length ≤ qSites)
    (hH : (advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handlePreP).length +
        (advHaltSitesAux 0 R.resumeP).length + (advHaltSitesAux 0 R.handlePostP).length +
        (advHaltSitesAux 0 R.chDoneP).length + (advHaltSitesAux 0 R.finishP).length ≤ hSites) :
    relocTransducer2BitsCoinTight R ≤ relocTransducer2BitsCoinTightRaw bits len qSites hSites := by
  unfold relocTransducer2BitsCoinTight relocPhaseBitsCoinTight relocTransducer2BitsCoinTightRaw
  omega

/-- **Parametric site-aware description-bit bound for `relocCallUnit`:**
mirrors `RelocTight.relocCallUnit2_instrSum_le_param` with inline `bankBase` `.load`/`.store`
overhead `168 + immB` (`= 560` at `immB = 392`). -/
theorem relocCallUnit_instrSum_le_param {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize basePC qCallPC exitPC faultPC immB pcB endPC : ℕ) (p : RAMProgram r₀)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (hBank : natFieldBits bankBase ≤ immB) (hBankSz : natFieldBits bankSize ≤ immB)
    (hEnd : basePC + (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC
      exitPC faultPC p).length ≤ endPC)
    (hQC : natFieldBits qCallPC ≤ pcB) (hEx : natFieldBits exitPC ≤ pcB)
    (hFl : natFieldBits faultPC ≤ pcB) (hPC : ∀ t < endPC, natFieldBits t ≤ pcB) :
    ((relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤
      (p.map ramInstrBits).sum + max (168 + immB) (52 + pcB) * p.length +
        (617 + 3 * immB + 8 * pcB) * (advQuerySitesAux 0 p).length +
        (233 + immB + 2 * pcB) * (advHaltSitesAux 0 p).length + (114 + pcB) := by
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map callInstrLen).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  let leaves := callDispLeaves (r_A := r_A) emb basePC p qSites
  have hLenUnit : (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p).length =
      (p.map callInstrLen).sum + 1 + 11 * qSites.length + 5 * hSites.length +
        (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase leaves).length := by
    dsimp only [relocCallUnit, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves]
    simp only [List.length_append, compileCallBodyAux_length, compileCallQStubsAux_length,
      compileCallHStubsAux_length]
  have hEndExpanded :
      dispBase + (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase leaves).length ≤
        endPC := by
    rw [hLenUnit] at hEnd; dsimp only [dispBase, hStubsBase, qStubsBase] at hEnd ⊢; omega
  have hT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := r_A)).val ≤ 26 :=
    natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hRegB : ∀ i : Fin r₀, natFieldBits (fR (r_A := r_A) (emb i)).val ≤ 26 :=
    fun i => natFieldBits_of_regSmall (hReg i)
  have hSafeT : ∀ t : ℕ, natFieldBits (if t < p.length then basePC + callOff p t else faultPC) ≤ pcB := by
    intro t; split_ifs with ht
    · have := callOff_le_sum p t
      exact hPC _ (by dsimp only [dispBase, hStubsBase, qStubsBase] at hEndExpanded; omega)
    · exact hFl
  have hBody : ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      qOrd + (advQuerySitesAux 0 xs).length ≤ qSites.length →
      hOrd + (advHaltSitesAux 0 xs).length ≤ hSites.length →
      ((compileCallBodyAux (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p
          qOrd hOrd xs).map ramInstrBits).sum ≤
        (xs.map ramInstrBits).sum + max (168 + immB) (52 + pcB) * xs.length + (4 + pcB) := by
    intro qOrd hOrd xs
    induction xs generalizing qOrd hOrd with
    | nil =>
        intro _ _
        simp only [compileCallBodyAux, List.map, List.sum_cons, List.sum_nil, List.length_nil,
          Nat.mul_zero, Nat.zero_add, ramInstrBits]
        omega
    | cons ins rest ih =>
        intro hqO hhO
        let qOrd' := match ins with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
        let hOrd' := match ins with | .halt _ _ => hOrd + 1 | _ => hOrd
        have hTail := ih qOrd' hOrd'
          (by have := advQuerySitesAux_len_shift (0 + 1) 0 rest
              cases ins <;> simp only [qOrd', advQuerySitesAux, List.length_cons] at hqO ⊢ <;> omega)
          (by have := advHaltSitesAux_len_shift (0 + 1) 0 rest
              cases ins <;> simp only [hOrd', advHaltSitesAux, List.length_cons] at hhO ⊢ <;> omega)
        have hIns : ((compileCallInstr (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase
            faultPC p qOrd hOrd ins).map ramInstrBits).sum ≤
            ramInstrBits ins + max (168 + immB) (52 + pcB) := by
          have hGe6 := ramInstrBits_ge_six ins
          cases ins with
          | const d _ => have := hRegB d; simp only [compileCallInstr, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at hGe6 ⊢; omega
          | copy d s | load d s | store d s | rand d s =>
              have := hRegB d; have := hRegB s
              simp only [compileCallInstr, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at hGe6 ⊢; omega
          | bin _ d j₁ j₂ =>
              have := hRegB d; have := hRegB j₁; have := hRegB j₂
              simp only [compileCallInstr, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at hGe6 ⊢; omega
          | jump t =>
              have := hSafeT t; simp only [compileCallInstr, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at hGe6 ⊢; omega
          | branch cnd t =>
              have := hSafeT t
              cases cnd with
              | eq i j | lt i j =>
                  have := hRegB i; have := hRegB j
                  simp only [compileCallInstr, mapCond, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at hGe6 ⊢; omega
          | «macro» _ _ _ _ _ =>
              simp only [compileCallInstr, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at hGe6 ⊢; omega
          | query _ _ _ _ =>
              have : qOrd < qSites.length := by simp only [advQuerySitesAux, List.length_cons] at hqO; omega
              have := hPC (qStubsBase + 11 * qOrd) (by dsimp only [dispBase, hStubsBase, qStubsBase] at hEndExpanded ⊢; omega)
              simp only [compileCallInstr, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at hGe6 ⊢; omega
          | halt _ _ =>
              have : hOrd < hSites.length := by simp only [advHaltSitesAux, List.length_cons] at hhO; omega
              have := hPC (hStubsBase + 5 * hOrd) (by dsimp only [dispBase, hStubsBase, qStubsBase] at hEndExpanded ⊢; omega)
              simp only [compileCallInstr, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at hGe6 ⊢; omega
        simp only [compileCallBodyAux, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.length_cons, Nat.mul_succ]
        cases ins <;> (dsimp only [qOrd', hOrd'] at hTail ⊢; omega)
  have hB := hBody 0 0 p (by simp [qSites]) (by simp [hSites])
  have hQ := compileCallQStubsAux_instrSum_le (r_A := r_A) emb hReg immB pcB bankBase bankSize
    qCallPC endPC hBank hBankSz hQC hPC qStubsBase 0 qSites
    (by dsimp only [dispBase, hStubsBase] at hEndExpanded; omega)
    (by dsimp only [dispBase, hStubsBase] at hEndExpanded; omega)
  have hH := compileCallHStubsAux_instrSum_le (r_A := r_A) emb hReg immB pcB bankBase exitPC
    endPC hBank hEx hPC hStubsBase hSites (by dsimp only [dispBase] at hEndExpanded; omega)
  have hLeavesOK : ∀ l ∈ leaves, RegSmall l.1 = true ∧ natFieldBits l.2 ≤ pcB := by
    intro l hl; simp only [leaves, callDispLeaves, List.mem_map] at hl
    rcases hl with ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩
    exact ⟨hReg outLen, hPC _ (by have := callOff_le_sum p (pc + 1); dsimp only [dispBase, hStubsBase, qStubsBase] at hEndExpanded ⊢; omega)⟩
  have hD := binTreeAux_instrSum_le_param regRetIdx regTmp1 regOutLen
    (regSmall_sys (by decide)) (regSmall_sys (by decide)) (regSmall_sys (by decide))
    pcB endPC hPC (advDispFuel qSites.length) 0 dispBase leaves
    (by simp only [leaves, callDispLeaves, List.length_map]
        dsimp only [dispBase, hStubsBase, qStubsBase] at hEndExpanded; omega)
    hEndExpanded hLeavesOK
  simp only [leaves, callDispLeaves, List.length_map] at hD
  dsimp only [relocCallUnit]; simp only [List.map_append, List.sum_append]
  have hMulQ : (470 + 3 * immB + 5 * pcB) * qSites.length + (147 + 3 * pcB) * qSites.length =
      (617 + 3 * immB + 8 * pcB) * qSites.length := by ring
  dsimp only [qSites, hSites, leaves, callDispLeaves, dispBase, hStubsBase, qStubsBase] at hB hQ hH hD hMulQ ⊢
  omega

/-- Universal `< immCapC` (`2 ^ 195`) specialization of `relocCallUnit_instrSum_le_param`. -/
theorem relocCallUnit_instrSum_le_sites_immCapC {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (hBank : bankBase < immCapC) (hBankSz : bankSize < immCapC)
    (hEnd : basePC + (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC
      exitPC faultPC p).length < immCapC)
    (hQC : qCallPC < immCapC) (hEx : exitPC < immCapC) (hFl : faultPC < immCapC) :
    ((relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤
      relocPhaseBitsCoinTight p := by
  have h1 := relocCallUnit_instrSum_le_param (r_A := r_A) emb bankBase bankSize basePC qCallPC
    exitPC faultPC 392 392 immCapC p hReg
    (le_trans (natFieldBits_le_of_lt_pow hBank) (by decide))
    (le_trans (natFieldBits_le_of_lt_pow hBankSz) (by decide))
    (Nat.le_of_lt hEnd)
    (le_trans (natFieldBits_le_of_lt_pow hQC) (by decide))
    (le_trans (natFieldBits_le_of_lt_pow hEx) (by decide))
    (le_trans (natFieldBits_le_of_lt_pow hFl) (by decide))
    (fun _ ht => le_trans (natFieldBits_le_of_lt_pow ht) (by decide))
  have hSumLe : (p.map ramInstrBits).sum ≤ ramProgramBits p := by
    unfold ramProgramBits; omega
  have hMax : max (168 + 392) (52 + 392) = 560 := by decide
  rw [hMax] at h1
  unfold relocPhaseBitsCoinTight
  omega

private theorem coin1_abortPC_lt_flat {nSkel nProl cProl cSkel inLen u0 u1 u2 cap : ℕ}
    (h : 540 + 2 * (nSkel + nProl + 3) + cProl + cSkel + inLen + u0 + u1 + u2 < cap) :
    (14 + (448 + 2 * (nSkel + nProl + 3)) + cProl + 1 + inLen + u0 + cSkel + 30 + u1 + 7 + 4 +
      u2 + 2 + 2 + 2 + 8) + 15 < cap := by
  linarith

private theorem coin2_abortPC_lt_flat {cBase pLen sLen sInL u0 u1 u2 u3 u4 u5 cap : ℕ}
    (h : 650 + 2 * (cBase + 6) + pLen + sLen + sInL + u0 + u1 + u2 + u3 + u4 + u5 < cap) :
    (14 + (448 + 2 * (cBase + 6)) + pLen + 3 + sInL + u0 + sLen + 31 + u1 + 34 + 3 + u2 +
      30 + u3 + 10 + 4 + u4 + 4 + u5 + 2 + 2 + 2 + 2 + 2 + 2 + 8) + 15 < cap := by
  linarith

private theorem hybCloseCoin2_progLenSmall₀_flat {a b c d e f g h i j C : ℕ}
    (hlt : 1220 + a + b + c + d + e + f + g + h + i + j < C) :
    650 + a + b + c + d + e + f + g + h + i + j < C := by
  linarith

private theorem hybCloseCoin2_abortPC_lt_flat
    {nc1 nc2 pLen kLen sLen u1 u2 u3 u4 u5 u6 C : ℕ}
    (h : 1220 + 2 * (nc1 + nc2 + 6) + pLen + kLen + sLen + u1 + u2 + u3 + u4 + u5 + u6 < C) :
    (14 + (448 + 2 * (nc1 + nc2 + 6)) + pLen + 3 + sLen + u1 + kLen + 31 + u2 + 34 + 3 +
      u3 + 30 + u4 + 10 + 4 + u5 + 4 + u6 + 2 + 2 + 2 + 2 + 2 + 2 + 8) + 555 < C := by
  linarith

private theorem hybGuardCloseCoin_finish {Pt : Type} [BitCodec Pt]
    (kind : GuardKind) {ℓ kPt qLenMax B₀ r_A w slotWords q_prim abortPC prolPC T₀ D₀ : ℕ}
    {isScanned : (MPrimGA ℓ Pt).Domain → Bool}
    (hSpec : GuardClass0Spec (MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (mprimAnsBudget ℓ)
      kind ℓ Pt (clsPredOne 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (G_geom : BankGeom w slotWords)
    (hNE_cap₀ : ShortAnsNonemptyAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
    (hNE_head₁ : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (postPrefix : RAMProgram (linkRegs rChain r_A))
    (hAbortEq : 8 + queryDispatchLen .one + postPrefix.length = abortPC)
    (hGeAb : 14 ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length])
      (bootPreBody w prolPC))
    (hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length])
      (postPrefix ++ abortHaltCode w slotWords))
    (hrA : r_A + 4096 < immCapC) (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hAbSmall : abortPC + 555 < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (comp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Bool)
    (hBits₀ : ramProgramBits
        (constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
          queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
          (postPrefix ++ abortHaltCode w slotWords)) +
        (BitCodec.encode false).length ≤ D₀)
    (hMain : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      let p₀ := constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
        queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
        (postPrefix ++ abortHaltCode w slotWords)
      MainSecurity.RAMPhaseHaltsStepAt (HybS0 w ℓ Pt) w p₀ T₀ q_prim (15 * bankSz w)
        (hybS0CapBudget w ℓ) (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
      eqOnAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
        (evalOracleRAM (spec := HybS0 w ℓ Pt) w RAMMacros.none p₀ false T₀ rc)
        (comp rc) ∧
      HybCompGuardBudget (hybTargetMap_coin w ℓ G_geom.hw_lo) isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (comp rc)) B₀) :
    ∃ g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bool,
      (∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin (MPrimGA ℓ Pt) w sessionWireMin (mprimAnsBudget ℓ)
        (T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16) q_prim (D₀ + 1090000) g' ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (g' rc)
          (simulateQ (hybToMPrimCoin w ℓ Pt) (comp rc)) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hUpg := hybGuardProg_upgrade (HybS0 w ℓ Pt) (MPrimGA ℓ Pt)
    (In := BitVec 256 × BitVec 256) (n_in := sessionWireMin)
    (cap0 := q_prim) (cap1 := 0) (abortPC := abortPC)
    (T₀ := T₀) (T' := T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16) (Q₀ := q_prim)
    (D₀ := D₀) (D' := D₀ + 1090000) (B₀ := B₀)
    (preBody := bootPreBody w prolPC) (postPrefix := postPrefix)
    kind .one G_geom (hybTargetMap_coin w ℓ G_geom.hw_lo) (fun _ _ => rfl)
    hSpec hPtEq hkPt hNE_cap₀ hNE_head₁ (Or.inl rfl)
    (modeSpec_one (HybS0 w ℓ Pt) hw1) (bootPreBody_length w prolPC) hAbortEq hPreAllow hPostAllow
    hrA hEllFit hAbSmall hAbortFit comp hBits₀ le_rfl le_rfl hMain
  exact ⟨_, fun rc => hybGuard_isQueryBoundP_one (MPrimGA ℓ Pt) (cap0 := q_prim) (abortPC := abortPC)
      (T := T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16) (ℓ := ℓ) (kPt := kPt)
      (preBody := bootPreBody w prolPC) (postBody := postPrefix ++ abortHaltCode w slotWords)
      kind hw1 (bootPreBody_length w prolPC) hGeAb hPreAllow hPostAllow false rc,
    hUpg.1, fun rc hrc => (hUpg.2 rc hrc).trans (restrictImpl_hybToMPrimCoin w ℓ G_geom.hw_lo _).symm⟩

set_option maxHeartbeats 400000 in
/-- Tight site-aware description-bit bound for `BankedChainLinkers.closeCoin1Prog`, replacing
`10000 * len` with `relocTransducer1BitsCoinTight R`. -/
theorem closeCoin1Prog_bits_tight {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : Computational.Proofs.WordRAM.Link.BankedChainLinkers.CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom R
      hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hProgLenSmall : 540 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC) :
    let cBase := skel.numCallers + prol.numCallers
    ramProgramBits (closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim) +
        (BitCodec.encode false).length ≤
      natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
        relocTransducer1BitsCoinTight R +
        500 * stageInCodeLen w inMode + 500 * (527 + 2 * cBase) + 500 := by
  intro cBase
  have hj8 := j.isLt
  have h2_64_imm : 2 ^ 64 ≤ immCapC := by unfold immCapC; decide
  have hDispLen : queryDispatchLen .one = 6 := rfl
  let hubTailLen := 448 + 2 * (cBase + 3)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 1 + stageInCodeLen w inMode
  let subBasePC := initUnitPC + stageUnitLen r_A j hr₀ R.initP
  let handleEntryPC := subBasePC + skel.codeLen
  let handleUnitPC := handleEntryPC + 30
  let childHaltPC := handleUnitPC + stageUnitLen r_A j hr₀ R.handleP
  let fuelZeroPC := childHaltPC + 6
  let loadFinPC := childHaltPC + 7
  let finUnitPC := loadFinPC + 4
  let initCallPC := finUnitPC + stageUnitLen r_A j hr₀ R.finishP
  let handleCallPC := initCallPC + 2
  let finCallPC := handleCallPC + 2
  let topHDonePC := finCallPC + 2
  let abortPC := topHDonePC + 8
  have hAllPC : abortPC + 15 < immCapC := coin1_abortPC_lt_flat hProgLenSmall
  have hMidSm : CE.AE.PE.midPrimHubPC 14 < immCapC :=
    lt_of_lt_of_le (by have := CE.AE.PE.hMidHubOff 14; omega) h2_64_imm
  have hRawSm : CE.rawPrimHubPC 14 < immCapC :=
    lt_of_lt_of_le (by have := CE.hRawHubOff 14; omega) h2_64_imm
  have hB1C : hubBuf1Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hB2C : hubBuf2Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hStgBkC : stageBank w j < immCapC := G_geom.bank_lt_immCap (by omega)
  have hStgBkEndC : stageBank w j + bankSz w < immCapC := by
    unfold stageBank; have h1 := G_geom.bank_lt_immCap (by omega : 4 + j.val + 1 ≤ 15); rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  have hBankSzC : bankSz w < immCapC := lt_of_le_of_lt (by unfold hubBuf1Addr; omega) hB1C
  have hSubEnt := skel.hEntryOff; have hSubQR := skel.hQRetOff
  have hSm : ∀ {q : RAMProgram (linkRegs rChain r_A)} {n : ℕ},
      ProgSmallC q → q.length ≤ n → (q.map ramInstrBits).sum ≤ 500 * n := fun hq hn =>
    le_trans (ramInstrBits_sum_le_of_progSmallC hq) (Nat.mul_le_mul_left 500 hn)
  have mkU : ∀ uPC qPC ePC (p₀ : RAMProgram R.r),
      uPC + stageUnitLen r_A j hr₀ p₀ < immCapC → qPC < immCapC → ePC < immCapC →
      ((relocCallUnit (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w) uPC qPC ePC abortPC p₀).map
        ramInstrBits).sum ≤ relocPhaseBitsCoinTight p₀ := fun uPC qPC ePC p₀ h1 h2 h3 =>
    relocCallUnit_instrSum_le_sites_immCapC (embStage j hr₀) (stageBank w j) (bankSz w) uPC qPC ePC abortPC p₀
      (fun _ => regSmall_fR_chain _) hStgBkC hBankSzC (by rw [relocCallUnit_stage_length]; exact h1) h2 h3 (by omega)
  have hNfbReg := natFieldBits_linkRegs_rChain_le r_A
  have hNfbLen : natFieldBits (closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim).length ≤ 392 := by
    refine le_trans (natFieldBits_le_of_lt_pow (k := 195) ?_) (by decide)
    unfold closeCoin1Prog closeCoin1ProgBody
    simp only [List.length_append, constBootHeader_length, bootPreBody_length, queryDispatchCode_length,
      hDispLen, primHubTailCode_length, prol.hCodeLen, stageInCode_length, relocCallUnit_stage_length,
      skel.hCodeLen, loadGQAtStageBankCode_length, extractBoolBitCode_length, loadBoolForStageCode_length,
      coinQCallCode_length, canonBoolHaltCode_length, abortHaltCode_length, List.length_cons,
      List.length_nil, skel.hRetLen, prol.hRetLen]
    dsimp only [abortPC, topHDonePC, finCallPC, handleCallPC, initCallPC, finUnitPC, loadFinPC,
      childHaltPC, handleUnitPC, handleEntryPC, subBasePC, initUnitPC, entryPC, prolPC, hubTailLen, cBase] at hAllPC ⊢
    unfold immCapC at hAllPC; omega
  have hMapSum : ((closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim).map ramInstrBits).sum ≤
      prol.instrBitsBound + skel.instrBitsBound + relocTransducer1BitsCoinTight R +
        500 * stageInCodeLen w inMode + 500 * (527 + 2 * cBase) := by
    unfold closeCoin1Prog closeCoin1ProgBody; dsimp only
    refine le_trans (?_ : _ ≤
      500 * 6 + 500 * 2 + 500 * 6 + 500 * (448 + 2 * (cBase + 3)) + prol.instrBitsBound +
      (500 * 1 + 500 * stageInCodeLen w inMode) + relocPhaseBitsCoinTight R.initP + skel.instrBitsBound +
      (500 * 2 + 500 * 28) + relocPhaseBitsCoinTight R.handleP + (500 * 5 + 500 * 2) + 500 * 4 +
      relocPhaseBitsCoinTight R.finishP + (500 * 2 + 500 * 2 + 500 * 2) + 500 * 8 + 500 * 3)
      (by unfold relocTransducer1BitsCoinTight; linarith)
    repeat' (with_reducible apply instrBits_append_le)
    · exact hSm (constBootHeader_progSmallC (cap0 := q_prim) (cap1 := 0) (cap2 := 0) (cap3 := 0) G_geom.hw_hi)
        (by rw [constBootHeader_length])
    · exact hSm (bootPreBody_progSmallC G_geom.hw_hi (by omega)) (by rw [bootPreBody_length])
    · exact hSm (queryDispatchCode_progSmallC (n_q := 2 ^ w - 1) .one regALen regOutLen abortPC 8
        G_geom.hw_hi (regSmall_sys _) (regSmall_sys _) (by omega) (by unfold immCapC; decide))
        (by rw [queryDispatchCode_length, hDispLen])
    · exact hSm (primHubTailCode_progSmallC hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 _ abortPC
        hB1C hB2C (by unfold immCapC; decide) (by unfold immCapC; decide) (by omega)
        (by simp [skel.hRetLen, prol.hRetLen]; omega) fun t ht => by
          rcases List.mem_append.1 ht with ht12 | ht3
          · rcases List.mem_append.1 ht12 with ht1 | ht2
            · exact lt_of_le_of_lt (skel.hRetBounds subBasePC t ht1).2 (by omega)
            · exact lt_of_le_of_lt (prol.hRetBounds prolPC t ht2).2 (by omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
            rcases ht3 with rfl | rfl | rfl
            · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP).2 (by omega)
            · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ handleUnitPC R.handleP).2 (by omega)
            · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP).2 (by omega))
        (by rw [primHubTailCode_length]; simp [skel.hRetLen, prol.hRetLen, cBase]; omega)
    · exact prol.hInstrBits prolPC entryPC 14 abortPC (by omega) (by omega) (by unfold immCapC; decide) (by omega)
    · exact hSm (by simp [ProgSmallC, InstrSmallC, sFuel1, regSmall_fR_chain, S.hQFuelSmall]) le_rfl
    · exact hSm (stageInCode_progSmallC G_geom (le_of_lt hj8) inMode hStgBkEndC
        (by rw [stageInCode_length]; omega) (by cases inMode <;> exact S.hInSmall)) (by rw [stageInCode_length])
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · exact skel.hInstrBits subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC
        (by omega) (by omega) (by omega) hMidSm (by omega)
    · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, sFuel1, regSmall_fR_chain]; omega) le_rfl
    · exact hSm (loadGQAtStageBankCode_progSmallC j (handleEntryPC + 2) G_geom (by omega)) (by rw [loadGQAtStageBankCode_length])
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · exact hSm (extractBoolBitCode_progSmallC (sBit j) childHaltPC (regSmall_fR_chain _) (by omega))
        (by rw [extractBoolBitCode_length])
    · exact hSm (by simp [ProgSmallC, InstrSmallC, sBit, regSmall_fR_chain]; unfold immCapC at hAllPC ⊢; omega) le_rfl
    · exact hSm (loadBoolForStageCode_progSmallC j G_geom) (by rw [loadBoolForStageCode_length])
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · exact hSm (coinQCallCode_progSmallC (by omega) hRawSm) (by rw [coinQCallCode_length])
    · exact hSm (coinQCallCode_progSmallC (by omega) hRawSm) (by rw [coinQCallCode_length])
    · exact hSm (coinQCallCode_progSmallC (by omega) hRawSm) (by rw [coinQCallCode_length])
    · exact hSm (canonBoolHaltCode_progSmallC G_geom (by omega)) (by rw [canonBoolHaltCode_length])
    · exact hSm (abortHaltCode_progSmallC G_geom) (by rw [abortHaltCode_length])
  have hEncFalse : (BitCodec.encode false).length = 1 := rfl
  unfold ramProgramBits; rw [hEncFalse]; omega

/-- **Tight Hybrid Guarded `closeCoin1` (`hybGuardCloseCoin1Tight`):**
exact mirror of `PrefixChainEnvGuardShim.hybGuardCloseCoin1`, replacing `10000 * len` with
`relocTransducer1BitsCoinTight R`. -/
theorem hybGuardCloseCoin1Tight {Pt : Type} [BitCodec Pt]
    {ιG ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    (kind : GuardKind) {ℓ kPt qLenMax B₀ : ℕ}
    {isScanned : (MPrimGA ℓ Pt).Domain → Bool}
    (hSpec : GuardClass0Spec (MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (mprimAnsBudget ℓ)
      kind ℓ Pt (clsPredOne 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE_cap₀ : ShortAnsNonemptyAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
    (hNE_head₁ : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (prol : TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne
      (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE ansG_in n_in qPredIn Unit r_A w slotWords
        (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (sessPrimSpec ℓ Pt) T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in j G_geom R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1120 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
              (toIn o rc) qFuel))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim)
    (hGuardB : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      HybCompGuardBudget (hybTargetMap_coin w ℓ G_geom.hw_lo) isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
              (toIn o rc) qFuel)) B₀) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 2) R.tInit Q_init
    let cStep := coinPhaseCost w (cBase + 2) R.tStep Q_step
    let cFin := coinPhaseCost w (cBase + 2) R.tFin Q_fin
    let T_linked := 8 + prol.totalBudget +
      (1 + stageInStepBound w inMode + cInit +
        qFuel * (21 * n_in + cStep + 20) + cFin + 35) + B₀ + abortOnceCost w ℓ qLenMax + 16
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      relocTransducer1BitsCoinTight R +
      500 * stageInCodeLen w inMode + 500 * (527 + 2 * cBase) + 500 + 1090000
    ∃ g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bool,
      (∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin (MPrimGA ℓ Pt) w sessionWireMin (mprimAnsBudget ℓ) T_linked q_prim D_linked g' ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (g' rc)
          (simulateQ (hybToMPrimCoin w ℓ Pt)
            (prol.comp rc >>= fun o =>
              ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
                (toIn o rc) qFuel)) := by
  intro cBase cInit cStep cFin T_linked D_linked
  let CE := hybCoinTopEnv w ℓ Pt
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hProgLenSmall₀ : 540 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC := by
    clear * - hProgLenSmall; omega
  obtain ⟨_, _, hMain₀⟩ :=
    closeCoin1_prog_at15 CE j G_geom hNE_cap₀ prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin S q_prim hFitQPrim hCallersFit
      hProgLenSmall₀ hQBPrim
  have hBits₀ := closeCoin1Prog_bits_tight CE j G_geom prol skel R hr₀ ws toIn inMode
    qFuel Q_init Q_step Q_fin S q_prim hCallersFit hProgLenSmall₀
  let hubTailLen := 448 + 2 * (cBase + 3)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 1 + stageInCodeLen w inMode
  obtain ⟨uInit, huInit⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.initP := ⟨_, rfl⟩
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let handleUnitPC := handleEntryPC + 30
  obtain ⟨uHandle, huHandle⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handleP := ⟨_, rfl⟩
  let childHaltPC := handleUnitPC + uHandle
  let fuelZeroPC := childHaltPC + 6
  let loadFinPC := childHaltPC + 7
  let finUnitPC := loadFinPC + 4
  obtain ⟨uFin, huFin⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.finishP := ⟨_, rfl⟩
  let initCallPC := finUnitPC + uFin
  let handleCallPC := initCallPC + 2
  let finCallPC := handleCallPC + 2
  let topHDonePC := finCallPC + 2
  obtain ⟨abortPC, habortPC⟩ : ∃ ab, ab = topHDonePC + 8 := ⟨_, rfl⟩
  obtain ⟨retTargets, hretTargets⟩ : ∃ rt, rt = skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP,
      relocCallDispPC handleUnitPC R.handleP,
      relocCallDispPC finUnitPC R.finishP ] := ⟨_, rfl⟩
  obtain ⟨postPrefix, hPostPrefix⟩ : ∃ pp, pp =
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
    prol.mkCode prolPC entryPC 14 abortPC ++
    ([ .const (sFuel1 j) qFuel ] ++
      stageInCode w slotWords j.val (stageBank w j) (entryPC + 1) inMode) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
    skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
    ([ .branch (.eq (sFuel1 j) regZero) fuelZeroPC,
       .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
      loadGQAtStageBankCode w j (handleEntryPC + 2)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      handleUnitPC handleCallPC (subBasePC + skel.qRetOff) abortPC R.handleP ++
    (extractBoolBitCode (sBit j) childHaltPC ++
      [ .jump loadFinPC, .const (sBit j) 0 ]) ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      finUnitPC finCallPC topHDonePC abortPC R.finishP ++
    (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)) ++
    canonBoolHaltCode w slotWords topHDonePC := ⟨_, rfl⟩
  have hpEq : closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim =
      constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix, hretTargets, habortPC]
    dsimp only [closeCoin1Prog, closeCoin1ProgBody, cBase, hubTailLen, prolPC, entryPC, initUnitPC,
      subBasePC, handleEntryPC, handleUnitPC, childHaltPC, fuelZeroPC, loadFinPC, finUnitPC,
      initCallPC, handleCallPC, finCallPC, topHDonePC]
    rw [← huInit, ← huHandle, ← huFin]; simp only [List.append_assoc]
  have hAbortEq : 8 + queryDispatchLen .one + postPrefix.length = abortPC := by
    have hRetLen : retTargets.length = cBase + 3 := by
      rw [hretTargets]; dsimp only [cBase]
      simp only [List.length_append, skel.hRetLen, prol.hRetLen, List.length_cons, List.length_nil]
    rw [hPostPrefix, habortPC]; dsimp only [queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen,
      stageInCode_length, relocCallUnit_stage_length, skel.hCodeLen, loadGQAtStageBankCode_length,
      extractBoolBitCode_length, loadBoolForStageCode_length, coinQCallCode_length,
      canonBoolHaltCode_length, List.length_cons, List.length_nil]
    rw [← huInit, ← huHandle, ← huFin]
    clear * -
    dsimp only [topHDonePC, finCallPC, handleCallPC, initCallPC, finUnitPC,
      loadFinPC, childHaltPC, handleUnitPC, handleEntryPC, subBasePC, initUnitPC,
      entryPC, prolPC, hubTailLen]
    omega
  have hGeProl : 14 ≤ prolPC := Nat.le_add_right 14 hubTailLen
  have hGeAb : 14 ≤ abortPC := by rw [habortPC]; omega
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  have hTgtGe14 : ∀ t, 14 ≤ t → tgtOK t := fun t ht =>
    ⟨by omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; dsimp [queryDispatchLen]; omega⟩
  have hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (bootPreBody w prolPC) := bootPreBody_progAllowed w prolPC hGeProl
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix]
    have hGeMid : 14 ≤ CE.AE.PE.midPrimHubPC 14 := (CE.AE.PE.hMidHubOff 14).1
    have hGeRaw : 14 ≤ CE.rawPrimHubPC 14 := (CE.hRawHubOff 14).1
    have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have mkU : ∀ uPC qPC ePC (p₀ : RAMProgram R.r), 14 ≤ uPC → 14 ≤ qPC → 14 ≤ ePC →
        ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
          (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) uPC qPC ePC abortPC p₀) :=
      fun uPC qPC ePC p₀ h1 h2 h3 =>
        relocCallUnit_progAllowed (embStage j hr₀) (stageBank w j) (bankSz w) uPC qPC ePC abortPC p₀
          (hTgtGe14 _ h2) (hTgtGe14 _ h3) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (by omega))
    repeat' (with_reducible apply progAllowed_append)
    · exact primHubTailCode_progAllowed hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC
        ⟨by decide, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; omega⟩
        (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t ht) fun t ht => by
          rw [hretTargets] at ht
          rcases List.mem_append.1 ht with ht12 | ht3
          · rcases List.mem_append.1 ht12 with ht1 | ht2
            · exact hTgtGe14 t (le_trans (by omega) (skel.hRetBounds subBasePC t ht1).1)
            · exact hTgtGe14 t (le_trans (by omega) (prol.hRetBounds prolPC t ht2).1)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
            rcases ht3 with rfl | rfl | rfl
            · exact hTgtGe14 _ (le_trans (by omega) (relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP).1)
            · exact hTgtGe14 _ (le_trans (by omega) (relocCallDispPC_bounds (r_A := r_A) j hr₀ handleUnitPC R.handleP).1)
            · exact hTgtGe14 _ (le_trans (by omega) (relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP).1)
    · exact prol.hProgAllowed prolPC entryPC 14 abortPC (hTgtGe14 _ (by omega))
        (fun _ _ => hTgtGe14 _ (by omega)) (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t (by omega))
    · simp [ProgAllowed, InstrAllowed, pF1]
    · exact stageInCode_progAllowed w slotWords j.val (stageBank w j) (entryPC + 1) inMode
        (fun t ht _ => hTgtGe14 t (by omega))
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · exact skel.hProgAllowed subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC
        (hTgtGe14 _ (by omega)) (hTgtGe14 _ (by omega)) (hTgtGe14 _ hGeMid) (hTgtGe14 _ hGeAb)
        (fun t ht => hTgtGe14 t (by omega)) (fun t ht => hTgtGe14 t (by omega))
    · simp [ProgAllowed, InstrAllowed, pF1]; exact hTgtGe14 _ (by omega)
    · exact loadGQAtStageBankCode_progAllowed w j (handleEntryPC + 2) (fun t ht _ => hTgtGe14 t (by omega))
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · exact extractBoolBitCode_progAllowed (sBit j) childHaltPC (by simp [pBit]) (hTgtGe14 _ (by omega))
    · simp [ProgAllowed, InstrAllowed, pBit]; exact hTgtGe14 _ (by omega)
    · exact loadBoolForStageCode_progAllowed w j
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)
    · exact canonBoolHaltCode_progAllowed w slotWords topHDonePC (hTgtGe14 _ (by omega))
    · exact abortHaltCode_progAllowed w slotWords
  rw [hpEq] at hBits₀ hMain₀
  exact hybGuardCloseCoin_finish kind hSpec hPtEq hkPt G_geom hNE_cap₀ hNE_head₁ postPrefix
    hAbortEq hGeAb hPreAllow hPostAllow hrA hEllFit
    (by rw [← huInit, ← huHandle, ← huFin] at hProgLenSmall; rw [habortPC]
        dsimp only [topHDonePC, finCallPC, handleCallPC, initCallPC, finUnitPC, loadFinPC,
          childHaltPC, handleUnitPC, handleEntryPC, subBasePC, initUnitPC, entryPC, prolPC, hubTailLen, cBase]
        generalize immCapC = C at hProgLenSmall ⊢; clear * - hProgLenSmall; omega)
    hAbortFit
    (fun rc => prol.comp rc >>= fun o =>
      ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel)
    hBits₀ (fun rc hrc => ⟨(hMain₀ rc).1, (hMain₀ rc).2, hGuardB rc hrc⟩)

set_option maxHeartbeats 2400000 in
/-- Tight site-aware description-bit bound for `BankedChainLinkers.closeCoin2Prog`, replacing
`10000 * len` with `relocTransducer2BitsCoinTight R`. -/
theorem closeCoin2Prog_bits_tight {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : Computational.Proofs.WordRAM.Link.BankedChainLinkers.CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (q_prim : ℕ)
    (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hProgLenSmall : 650 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC) :
    let cBase := skel.numCallers + prol.numCallers
    ramProgramBits (closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim) +
        (BitCodec.encode false).length ≤
      natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
        relocTransducer2BitsCoinTight R +
        500 * stageInCodeLen w inMode + 500 * (616 + 2 * cBase) + 500 := by
  intro cBase
  have hj8 := j.isLt
  have h2_64_imm : 2 ^ 64 ≤ immCapC := by unfold immCapC; decide
  have hDispLen : queryDispatchLen .one = 6 := rfl
  let hubTailLen := 448 + 2 * (cBase + 6)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 3 + stageInCodeLen w inMode
  obtain ⟨uInit, huInit⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.initP := ⟨_, rfl⟩
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let preUnitPC := handleEntryPC + 31
  obtain ⟨uPre, huPre⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handlePreP := ⟨_, rfl⟩
  let preExitPC := preUnitPC + uPre
  let resEntryPC := preExitPC + 34
  let resUnitPC := resEntryPC + 3
  obtain ⟨uRes, huRes⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.resumeP := ⟨_, rfl⟩
  let postCheckPC := resUnitPC + uRes
  let postUnitPC := postCheckPC + 30
  obtain ⟨uPost, huPost⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handlePostP := ⟨_, rfl⟩
  let childHaltPC := postUnitPC + uPost
  let postZeroPC := childHaltPC + 7
  let preZeroPC := childHaltPC + 9
  let loadCDPC := childHaltPC + 10
  let cdUnitPC := loadCDPC + 4
  obtain ⟨uCD, huCD⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.chDoneP := ⟨_, rfl⟩
  let loadFinPC := cdUnitPC + uCD
  let finUnitPC := loadFinPC + 4
  obtain ⟨uFin, huFin⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.finishP := ⟨_, rfl⟩
  let initCallPC := finUnitPC + uFin
  let preCallPC := initCallPC + 2
  let resCallPC := preCallPC + 2
  let postCallPC := resCallPC + 2
  let cdCallPC := postCallPC + 2
  let finCallPC := cdCallPC + 2
  let topHDonePC := finCallPC + 2
  let abortPC := topHDonePC + 8
  have hAllPC : abortPC + 15 < immCapC := by
    have h0 := coin2_abortPC_lt_flat hProgLenSmall
    dsimp only [abortPC, topHDonePC, finCallPC, cdCallPC, postCallPC, resCallPC, preCallPC,
      initCallPC, finUnitPC, loadFinPC, cdUnitPC, loadCDPC, childHaltPC, postUnitPC, postCheckPC,
      resUnitPC, resEntryPC, preExitPC, preUnitPC, handleEntryPC, subBasePC, initUnitPC, entryPC,
      prolPC, hubTailLen] at *
    rw [huInit, huPre, huRes, huPost, huCD, huFin]; exact h0
  have h0C : 0 < immCapC := by unfold immCapC; decide
  have hPC :
      prolPC < immCapC ∧ prolPC + prol.codeLen + 10 < immCapC ∧ entryPC < immCapC ∧
      initUnitPC + 10 < immCapC ∧ subBasePC < immCapC ∧ subBasePC + skel.codeLen + 10 < immCapC ∧
      handleEntryPC < immCapC ∧ handleEntryPC + 3 + 30 < immCapC ∧
      preUnitPC + uPre < immCapC ∧ preExitPC + 36 < immCapC ∧ resEntryPC < immCapC ∧
      resUnitPC + uRes < immCapC ∧ postCheckPC < immCapC ∧ postCheckPC + 2 + 30 < immCapC ∧
      postUnitPC + uPost < immCapC ∧ childHaltPC + 6 < immCapC ∧ childHaltPC < immCapC ∧
      postZeroPC < immCapC ∧ preZeroPC < immCapC ∧ loadCDPC < immCapC ∧
      cdUnitPC + uCD < immCapC ∧ loadFinPC < immCapC ∧ finUnitPC + uFin < immCapC ∧
      initCallPC < immCapC ∧ preCallPC < immCapC ∧ resCallPC < immCapC ∧
      postCallPC < immCapC ∧ cdCallPC < immCapC ∧ finCallPC < immCapC ∧
      topHDonePC < immCapC ∧ topHDonePC + 8 < immCapC ∧ abortPC < immCapC := by
    dsimp only [abortPC, topHDonePC, finCallPC, cdCallPC, postCallPC, resCallPC, preCallPC,
      initCallPC, finUnitPC, loadFinPC, cdUnitPC, loadCDPC, preZeroPC, postZeroPC, childHaltPC,
      postUnitPC, postCheckPC, resUnitPC, resEntryPC, preExitPC, preUnitPC, handleEntryPC,
      subBasePC, initUnitPC, entryPC, prolPC, hubTailLen] at hAllPC ⊢
    omega
  rcases hPC with ⟨hProlC, hProlEnd10, hEntryC, hInitU10, hSubC, hSubEnd10, hHdlC, hHdl33,
    hPreEndC, hPreEx36, hResEntC, hResEndC, hPostChkC, hPostChk32, hPostEndC, hChHalt6, hChHaltC,
    hPostZC, hPreZC, hLoadCDC, hCDEndC, hLoadFinC, hFinEndC, hInitCC, hPreCC, hResCC, hPostCC,
    hCDCC, hFinCC, hTopHC, hTopH8, hAbortC⟩
  have hSubEntC : subBasePC + skel.entryOff < immCapC := lt_of_le_of_lt (Nat.add_le_add_left skel.hEntryOff _) hHdlC
  have hSubQRC : subBasePC + skel.qRetOff < immCapC := lt_of_le_of_lt (Nat.add_le_add_left skel.hQRetOff _) hHdlC
  have hMidSm : CE.AE.PE.midPrimHubPC 14 < immCapC :=
    lt_of_lt_of_le (by have := CE.AE.PE.hMidHubOff 14; omega) h2_64_imm
  have hRawSm : CE.rawPrimHubPC 14 < immCapC :=
    lt_of_lt_of_le (by have := CE.hRawHubOff 14; omega) h2_64_imm
  have hB1C : hubBuf1Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hB2C : hubBuf2Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hStgBkC : stageBank w j < immCapC := G_geom.bank_lt_immCap (by omega)
  have hStgBkEndC : stageBank w j + bankSz w < immCapC := by
    unfold stageBank; have h1 := G_geom.bank_lt_immCap (by omega : 4 + j.val + 1 ≤ 15); rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  have hBankSzC : bankSz w < immCapC := lt_of_le_of_lt (by unfold hubBuf1Addr; omega) hB1C
  have hCBaseC : ∀ k ≤ 5, cBase + k < immCapC := fun k hk => lt_of_lt_of_le (by dsimp only [cBase]; omega) h2_64_imm
  have hSm : ∀ {q : RAMProgram (linkRegs rChain r_A)} {n : ℕ},
      ProgSmallC q → q.length ≤ n → (q.map ramInstrBits).sum ≤ 500 * n := fun hq hn =>
    le_trans (ramInstrBits_sum_le_of_progSmallC hq) (Nat.mul_le_mul_left 500 hn)
  have mkU : ∀ uPC qPC ePC (p₀ : RAMProgram R.r) (uLen : ℕ),
      uLen = stageUnitLen r_A j hr₀ p₀ →
      uPC + uLen < immCapC → qPC < immCapC → ePC < immCapC →
      ((relocCallUnit (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w) uPC qPC ePC abortPC p₀).map
        ramInstrBits).sum ≤ relocPhaseBitsCoinTight p₀ := fun uPC qPC ePC p₀ uLen hu h1 h2 h3 =>
    relocCallUnit_instrSum_le_sites_immCapC (embStage j hr₀) (stageBank w j) (bankSz w) uPC qPC ePC abortPC p₀
      (fun _ => regSmall_fR_chain _) hStgBkC hBankSzC (by rw [relocCallUnit_stage_length, ← hu]; exact h1) h2 h3 hAbortC
  have hNfbReg := natFieldBits_linkRegs_rChain_le r_A
  have hNfbLen : natFieldBits (closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim).length ≤ 392 := by
    refine le_trans (natFieldBits_le_of_lt_pow (k := 195) ?_) (by decide)
    unfold closeCoin2Prog closeCoin2ProgBody closeCoin2PostBody
    simp only [List.length_append, constBootHeader_length, bootPreBody_length, queryDispatchCode_length,
      hDispLen, primHubTailCode_length, prol.hCodeLen, stageInCode_length, relocCallUnit_stage_length,
      skel.hCodeLen, loadGQAtStageBankCode_length, preExitCode_length, loadEmptyAtStageBankCode_length,
      extractBoolBitCode_length, loadBoolForStageCode_length, coinQCallCode_length,
      canonBoolHaltCode_length, abortHaltCode_length, List.length_cons, List.length_nil,
      skel.hRetLen, prol.hRetLen, ← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin]
    dsimp only [abortPC, topHDonePC, finCallPC, cdCallPC, postCallPC, resCallPC, preCallPC,
      initCallPC, finUnitPC, loadFinPC, cdUnitPC, loadCDPC, childHaltPC, postUnitPC, postCheckPC,
      resUnitPC, resEntryPC, preExitPC, preUnitPC, handleEntryPC, subBasePC, initUnitPC, entryPC,
      prolPC, hubTailLen, cBase] at hAllPC ⊢
    unfold immCapC at hAllPC; omega
  have hMapSum : ((closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim).map ramInstrBits).sum ≤
      prol.instrBitsBound + skel.instrBitsBound + relocTransducer2BitsCoinTight R +
        500 * stageInCodeLen w inMode + 500 * (616 + 2 * cBase) := by
    unfold closeCoin2Prog closeCoin2ProgBody closeCoin2PostBody; dsimp only
    rw [← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin]
    refine le_trans (?_ : _ ≤
      (500 * 6 + 500 * 2 + 500 * 6) +
      ((500 * (448 + 2 * (cBase + 6)) + prol.instrBitsBound +
        (500 * 3 + 500 * stageInCodeLen w inMode) + relocPhaseBitsCoinTight R.initP + skel.instrBitsBound +
        (500 * 3 + 500 * 28) + relocPhaseBitsCoinTight R.handlePreP + 500 * 34 + (500 * 1 + 500 * 2) +
        relocPhaseBitsCoinTight R.resumeP + (500 * 2 + 500 * 28) + relocPhaseBitsCoinTight R.handlePostP +
        (500 * 5 + 500 * 5) + 500 * 4 + relocPhaseBitsCoinTight R.chDoneP + 500 * 4 +
        relocPhaseBitsCoinTight R.finishP +
        (500 * 2 + 500 * 2 + 500 * 2 + 500 * 2 + 500 * 2 + 500 * 2) + 500 * 8) + 500 * 3))
      (by unfold relocTransducer2BitsCoinTight; linarith)
    repeat' (with_reducible apply instrBits_append_le)
    · exact hSm (constBootHeader_progSmallC (cap0 := q_prim) (cap1 := 0) (cap2 := 0) (cap3 := 0) G_geom.hw_hi)
        (by rw [constBootHeader_length])
    · exact hSm (bootPreBody_progSmallC G_geom.hw_hi hProlC) (by rw [bootPreBody_length])
    · exact hSm (queryDispatchCode_progSmallC (n_q := 2 ^ w - 1) .one regALen regOutLen abortPC 8
        G_geom.hw_hi (regSmall_sys _) (regSmall_sys _) hAbortC (by unfold immCapC; decide))
        (by rw [queryDispatchCode_length, hDispLen])
    · exact hSm (primHubTailCode_progSmallC hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 _ abortPC
        hB1C hB2C (by unfold immCapC; decide) (by unfold immCapC; decide) hAbortC
        (by simp only [List.length_append, List.length_cons, List.length_nil, skel.hRetLen, prol.hRetLen]; exact hCallersFit) fun t ht => by
          rcases List.mem_append.1 ht with ht12 | ht3
          · rcases List.mem_append.1 ht12 with ht1 | ht2
            · exact lt_of_le_of_lt (skel.hRetBounds subBasePC t ht1).2 hHdlC
            · exact lt_of_le_of_lt (prol.hRetBounds prolPC t ht2).2 hEntryC
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
            rcases ht3 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP).2 (by rw [← huInit]; exact hSubC)
            · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ preUnitPC R.handlePreP).2 (by rw [← huPre]; exact hPreEndC)
            · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ resUnitPC R.resumeP).2 (by rw [← huRes]; exact hResEndC)
            · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ postUnitPC R.handlePostP).2 (by rw [← huPost]; exact hPostEndC)
            · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ cdUnitPC R.chDoneP).2 (by rw [← huCD]; exact hCDEndC)
            · exact lt_of_le_of_lt (relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP).2 (by rw [← huFin]; exact hFinEndC))
        (by rw [primHubTailCode_length]; simp only [List.length_append, List.length_cons, List.length_nil, skel.hRetLen, prol.hRetLen]; dsimp only [cBase]; omega)
    · exact prol.hInstrBits prolPC entryPC 14 abortPC hProlEnd10 hEntryC (by unfold immCapC; decide) hAbortC
    · exact hSm (by simp [ProgSmallC, InstrSmallC, sFuel1, sFuel2, sMode, regSmall_fR_chain, S.hQFuel1Small, S.hQFuel2Small]; unfold immCapC; decide) le_rfl
    · exact hSm (stageInCode_progSmallC G_geom (le_of_lt hj8) inMode hStgBkEndC
        (by rw [stageInCode_length]; exact hInitU10) (by cases inMode <;> exact S.hInSmall)) (by rw [stageInCode_length])
    · exact mkU initUnitPC initCallPC (subBasePC + skel.entryOff) R.initP uInit huInit hSubC hInitCC hSubEntC
    · exact skel.hInstrBits subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC
        hSubEnd10 hHdlC hChHaltC hMidSm hAbortC
    · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, sFuel1, sMode, regSmall_fR_chain]; exact ⟨hPostChkC, hPreZC⟩) le_rfl
    · exact hSm (loadGQAtStageBankCode_progSmallC j (handleEntryPC + 3) G_geom hHdl33) (by rw [loadGQAtStageBankCode_length])
    · exact mkU preUnitPC preCallPC preExitPC R.handlePreP uPre huPre hPreEndC hPreCC (lt_of_le_of_lt (Nat.le_add_right _ 36) hPreEx36)
    · exact hSm (preExitCode_progSmallC j preExitPC (subBasePC + skel.qRetOff) resEntryPC G_geom
        hPreEx36 hSubQRC hResEntC) (by rw [preExitCode_length])
    · exact hSm (by simp [ProgSmallC, InstrSmallC, sMode, regSmall_fR_chain]; unfold immCapC; decide) le_rfl
    · exact hSm (loadEmptyAtStageBankCode_progSmallC j G_geom) (by rw [loadEmptyAtStageBankCode_length])
    · exact mkU resUnitPC resCallPC (subBasePC + skel.qRetOff) R.resumeP uRes huRes hResEndC hResCC hSubQRC
    · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, sFuel2, regSmall_fR_chain]; exact hPostZC) le_rfl
    · exact hSm (loadGQAtStageBankCode_progSmallC j (postCheckPC + 2) G_geom hPostChk32) (by rw [loadGQAtStageBankCode_length])
    · exact mkU postUnitPC postCallPC (subBasePC + skel.qRetOff) R.handlePostP uPost huPost hPostEndC hPostCC hSubQRC
    · exact hSm (extractBoolBitCode_progSmallC (sBit j) childHaltPC (regSmall_fR_chain _) hChHalt6)
        (by rw [extractBoolBitCode_length])
    · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, sMode, sBit, regSmall_fR_chain]; exact ⟨hLoadFinC, hLoadCDC, h0C, hLoadFinC, h0C⟩) le_rfl
    · exact hSm (loadBoolForStageCode_progSmallC j G_geom) (by rw [loadBoolForStageCode_length])
    · exact mkU cdUnitPC cdCallPC loadFinPC R.chDoneP uCD huCD hCDEndC hCDCC hLoadFinC
    · exact hSm (loadBoolForStageCode_progSmallC j G_geom) (by rw [loadBoolForStageCode_length])
    · exact mkU finUnitPC finCallPC topHDonePC R.finishP uFin huFin hFinEndC hFinCC hTopHC
    · exact hSm (coinQCallCode_progSmallC (by simpa using hCBaseC 0 (by decide)) hRawSm) (by rw [coinQCallCode_length])
    · exact hSm (coinQCallCode_progSmallC (hCBaseC 1 (by decide)) hRawSm) (by rw [coinQCallCode_length])
    · exact hSm (coinQCallCode_progSmallC (hCBaseC 2 (by decide)) hRawSm) (by rw [coinQCallCode_length])
    · exact hSm (coinQCallCode_progSmallC (hCBaseC 3 (by decide)) hRawSm) (by rw [coinQCallCode_length])
    · exact hSm (coinQCallCode_progSmallC (hCBaseC 4 (by decide)) hRawSm) (by rw [coinQCallCode_length])
    · exact hSm (coinQCallCode_progSmallC (hCBaseC 5 (by decide)) hRawSm) (by rw [coinQCallCode_length])
    · exact hSm (canonBoolHaltCode_progSmallC G_geom hTopH8) (by rw [canonBoolHaltCode_length])
    · exact hSm (abortHaltCode_progSmallC G_geom) (by rw [abortHaltCode_length])
  have hEncFalse : (BitCodec.encode false).length = 1 := rfl
  unfold ramProgramBits; rw [hEncFalse]; omega

private theorem hybCloseCoin2Prog_structure_flat {Pt : Type} [BitCodec Pt]
    {Ctx : Type} {r_A w ℓ slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8)
    (prol : TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne
      (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ q_prim : ℕ)
    (hProgLenSmall : 1220 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC) :
    let CE := hybCoinTopEnv w ℓ Pt
    let prolPC := 14 + (448 + 2 * (skel.numCallers + prol.numCallers + 6))
    let tgtOK := ValidCapTarget 6 (queryDispatchLen .one)
      [6 + (bootPreBody (r_A := r_A) w prolPC).length]
    ∃ (abortPC : ℕ) (postPrefix : RAMProgram (linkRegs rChain r_A)),
      closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim =
        constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
        queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
        (postPrefix ++ abortHaltCode w slotWords) ∧
      8 + queryDispatchLen .one + postPrefix.length = abortPC ∧
      14 ≤ abortPC ∧
      abortPC + 555 < immCapC ∧
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
        tgtOK (bootPreBody w prolPC) ∧
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
        tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
  intro CE _ _
  let cBase := skel.numCallers + prol.numCallers
  let hubTailLen := 448 + 2 * (cBase + 6)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 3 + stageInCodeLen w inMode
  obtain ⟨uInit, huInit⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.initP := ⟨_, rfl⟩
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let preUnitPC := handleEntryPC + 31
  obtain ⟨uPre, huPre⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handlePreP := ⟨_, rfl⟩
  let preExitPC := preUnitPC + uPre
  let resEntryPC := preExitPC + 34
  let resUnitPC := resEntryPC + 3
  obtain ⟨uRes, huRes⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.resumeP := ⟨_, rfl⟩
  let postCheckPC := resUnitPC + uRes
  let postUnitPC := postCheckPC + 30
  obtain ⟨uPost, huPost⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handlePostP := ⟨_, rfl⟩
  let childHaltPC := postUnitPC + uPost
  let postZeroPC := childHaltPC + 7
  let preZeroPC := childHaltPC + 9
  let loadCDPC := childHaltPC + 10
  let cdUnitPC := loadCDPC + 4
  obtain ⟨uCD, huCD⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.chDoneP := ⟨_, rfl⟩
  let loadFinPC := cdUnitPC + uCD
  let finUnitPC := loadFinPC + 4
  obtain ⟨uFin, huFin⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.finishP := ⟨_, rfl⟩
  let initCallPC := finUnitPC + uFin
  let preCallPC := initCallPC + 2
  let resCallPC := preCallPC + 2
  let postCallPC := resCallPC + 2
  let cdCallPC := postCallPC + 2
  let finCallPC := cdCallPC + 2
  let topHDonePC := finCallPC + 2
  obtain ⟨abortPC, habortPC⟩ : ∃ ab, ab = topHDonePC + 8 := ⟨_, rfl⟩
  obtain ⟨retTargets, hretTargets⟩ : ∃ rt, rt = skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP,
      relocCallDispPC preUnitPC R.handlePreP,
      relocCallDispPC resUnitPC R.resumeP,
      relocCallDispPC postUnitPC R.handlePostP,
      relocCallDispPC cdUnitPC R.chDoneP,
      relocCallDispPC finUnitPC R.finishP ] := ⟨_, rfl⟩
  obtain ⟨postPrefix, hPostPrefix⟩ : ∃ pp, pp =
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
    prol.mkCode prolPC entryPC 14 abortPC ++
    ([ .const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂, .const (sMode j) 0 ] ++
      stageInCode w slotWords j.val (stageBank w j) (entryPC + 3) inMode) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
    skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
    ([ .branch (.eq (sMode j) regOne) postCheckPC,
       .branch (.eq (sFuel1 j) regZero) preZeroPC,
       .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
      loadGQAtStageBankCode w j (handleEntryPC + 3)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      preUnitPC preCallPC preExitPC abortPC R.handlePreP ++
    preExitCode w slotWords j preExitPC (subBasePC + skel.qRetOff) resEntryPC ++
    ([ .const (sMode j) 1 ] ++ loadEmptyAtStageBankCode w j) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      resUnitPC resCallPC (subBasePC + skel.qRetOff) abortPC R.resumeP ++
    ([ .branch (.eq (sFuel2 j) regZero) postZeroPC,
       .bin .sub (sFuel2 j) (sFuel2 j) regOne ] ++
      loadGQAtStageBankCode w j (postCheckPC + 2)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      postUnitPC postCallPC (subBasePC + skel.qRetOff) abortPC R.handlePostP ++
    (extractBoolBitCode (sBit j) childHaltPC ++
      [ .branch (.eq (sMode j) regOne) loadFinPC, .jump loadCDPC,
        .const (sBit j) 0, .jump loadFinPC, .const (sBit j) 0 ]) ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      cdUnitPC cdCallPC loadFinPC abortPC R.chDoneP ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      finUnitPC finCallPC topHDonePC abortPC R.finishP ++
    (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 3) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 4) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 5) (CE.rawPrimHubPC 14)) ++
    canonBoolHaltCode w slotWords topHDonePC := ⟨_, rfl⟩
  have hpEq : closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim =
      constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix, hretTargets, habortPC]
    dsimp only [closeCoin2Prog, closeCoin2ProgBody, closeCoin2PostBody, cBase, hubTailLen, prolPC,
      entryPC, initUnitPC, subBasePC, handleEntryPC, preUnitPC, preExitPC, resEntryPC, resUnitPC,
      postCheckPC, postUnitPC, childHaltPC, postZeroPC, preZeroPC, loadCDPC, cdUnitPC, loadFinPC,
      finUnitPC, initCallPC, preCallPC, resCallPC, postCallPC, cdCallPC, finCallPC, topHDonePC]
    rw [← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin]
  have hAbortEq : 8 + queryDispatchLen .one + postPrefix.length = abortPC := by
    have hRetLen : retTargets.length = cBase + 6 := by
      rw [hretTargets]; dsimp only [cBase]
      simp only [List.length_append, skel.hRetLen, prol.hRetLen, List.length_cons, List.length_nil]
    rw [hPostPrefix, habortPC]; dsimp only [queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen,
      stageInCode_length, relocCallUnit_stage_length, skel.hCodeLen, loadGQAtStageBankCode_length,
      preExitCode_length, loadEmptyAtStageBankCode_length, extractBoolBitCode_length,
      loadBoolForStageCode_length, coinQCallCode_length, canonBoolHaltCode_length,
      List.length_cons, List.length_nil]
    rw [← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin]
    clear * -
    dsimp only [topHDonePC, finCallPC, cdCallPC, postCallPC, resCallPC, preCallPC,
      initCallPC, finUnitPC, loadFinPC, cdUnitPC, loadCDPC, childHaltPC,
      postUnitPC, postCheckPC, resUnitPC, resEntryPC, preExitPC, preUnitPC,
      handleEntryPC, subBasePC, initUnitPC, entryPC, prolPC, hubTailLen]
    omega
  have hGeProl : 14 ≤ prolPC := Nat.le_add_right 14 hubTailLen
  have hGeAb : 14 ≤ abortPC := by rw [habortPC]; omega
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  have hTgtGe14 : ∀ t, 14 ≤ t → tgtOK t := fun t ht =>
    ⟨by omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; dsimp [queryDispatchLen]; omega⟩
  have hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (bootPreBody w prolPC) := bootPreBody_progAllowed w prolPC hGeProl
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix]
    have hGeMid : 14 ≤ CE.AE.PE.midPrimHubPC 14 := (CE.AE.PE.hMidHubOff 14).1
    have hGeRaw : 14 ≤ CE.rawPrimHubPC 14 := (CE.hRawHubOff 14).1
    have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pF2 : isProtectedCapReg (sFuel2 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pMd : isProtectedCapReg (sMode (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have mkU : ∀ uPC qPC ePC (p₀ : RAMProgram R.r), 14 ≤ uPC → 14 ≤ qPC → 14 ≤ ePC →
        ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
          (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) uPC qPC ePC abortPC p₀) :=
      fun uPC qPC ePC p₀ h1 h2 h3 =>
        relocCallUnit_progAllowed (embStage j hr₀) (stageBank w j) (bankSz w) uPC qPC ePC abortPC p₀
          (hTgtGe14 _ h2) (hTgtGe14 _ h3) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (by omega))
    repeat' (with_reducible apply progAllowed_append)
    · exact primHubTailCode_progAllowed hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC
        ⟨by decide, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; omega⟩
        (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t ht) fun t ht => by
          rw [hretTargets] at ht
          rcases List.mem_append.1 ht with ht12 | ht3
          · rcases List.mem_append.1 ht12 with ht1 | ht2
            · exact hTgtGe14 t (le_trans (by omega) (skel.hRetBounds subBasePC t ht1).1)
            · exact hTgtGe14 t (le_trans (by omega) (prol.hRetBounds prolPC t ht2).1)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
            rcases ht3 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hTgtGe14 _ (le_trans (by omega) (relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP).1)
            · exact hTgtGe14 _ (le_trans (by omega) (relocCallDispPC_bounds (r_A := r_A) j hr₀ preUnitPC R.handlePreP).1)
            · exact hTgtGe14 _ (le_trans (by omega) (relocCallDispPC_bounds (r_A := r_A) j hr₀ resUnitPC R.resumeP).1)
            · exact hTgtGe14 _ (le_trans (by omega) (relocCallDispPC_bounds (r_A := r_A) j hr₀ postUnitPC R.handlePostP).1)
            · exact hTgtGe14 _ (le_trans (by omega) (relocCallDispPC_bounds (r_A := r_A) j hr₀ cdUnitPC R.chDoneP).1)
            · exact hTgtGe14 _ (le_trans (by omega) (relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP).1)
    · exact prol.hProgAllowed prolPC entryPC 14 abortPC (hTgtGe14 _ (by omega))
        (fun _ _ => hTgtGe14 _ (by omega)) (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t (by omega))
    · simp [ProgAllowed, InstrAllowed, pF1, pF2, pMd]
    · exact stageInCode_progAllowed w slotWords j.val (stageBank w j) (entryPC + 3) inMode
        (fun t ht _ => hTgtGe14 t (by omega))
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · exact skel.hProgAllowed subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC
        (hTgtGe14 _ (by omega)) (hTgtGe14 _ (by omega)) (hTgtGe14 _ hGeMid) (hTgtGe14 _ hGeAb)
        (fun t ht => hTgtGe14 t (by omega)) (fun t ht => hTgtGe14 t (by omega))
    · simp [ProgAllowed, InstrAllowed, pF1]; exact ⟨hTgtGe14 _ (by omega), hTgtGe14 _ (by omega)⟩
    · exact loadGQAtStageBankCode_progAllowed w j (handleEntryPC + 3) (fun t ht _ => hTgtGe14 t (by omega))
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · exact preExitCode_progAllowed w slotWords j preExitPC (subBasePC + skel.qRetOff) resEntryPC
        (hTgtGe14 _ (by omega)) (hTgtGe14 _ (by omega)) (fun t ht _ => hTgtGe14 t (by omega))
    · simp [ProgAllowed, InstrAllowed, pMd]
    · exact loadEmptyAtStageBankCode_progAllowed w j
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · simp [ProgAllowed, InstrAllowed, pF2]; exact hTgtGe14 _ (by omega)
    · exact loadGQAtStageBankCode_progAllowed w j (postCheckPC + 2) (fun t ht _ => hTgtGe14 t (by omega))
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · exact extractBoolBitCode_progAllowed (sBit j) childHaltPC (by simp [pBit]) (hTgtGe14 _ (by omega))
    · simp [ProgAllowed, InstrAllowed, pBit]; exact ⟨hTgtGe14 _ (by omega), hTgtGe14 _ (by omega), hTgtGe14 _ (by omega)⟩
    · exact loadBoolForStageCode_progAllowed w j
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · exact loadBoolForStageCode_progAllowed w j
    · exact mkU _ _ _ _ (by omega) (by omega) (by omega)
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)
    · exact canonBoolHaltCode_progAllowed w slotWords topHDonePC (hTgtGe14 _ (by omega))
    · exact abortHaltCode_progAllowed w slotWords
  have hAbSmall : abortPC + 555 < immCapC := by
    rw [← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin] at hProgLenSmall
    rw [habortPC]
    exact hybCloseCoin2_abortPC_lt_flat hProgLenSmall
  exact ⟨abortPC, postPrefix, hpEq, hAbortEq, hGeAb, hAbSmall, hPreAllow, hPostAllow⟩

/-- **Tight Hybrid Guarded `closeCoin2` (`hybGuardCloseCoin2Tight`):**
exact mirror of `PrefixChainEnvGuardShim.hybGuardCloseCoin2`, replacing `10000 * len` with
`relocTransducer2BitsCoinTight R`. -/
theorem hybGuardCloseCoin2Tight {Pt : Type} [BitCodec Pt]
    {ιG ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    (kind : GuardKind) {ℓ kPt qLenMax B₀ : ℕ}
    {isScanned : (MPrimGA ℓ Pt).Domain → Bool}
    (hSpec : GuardClass0Spec (MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (mprimAnsBudget ℓ)
      kind ℓ Pt (clsPredOne 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE_cap₀ : ShortAnsNonemptyAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
    (hNE_head₁ : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (prol : TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne
      (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) →
      AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE ansG_in n_in qPredIn Unit r_A w slotWords
        (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o, (sub o).aInLen = 0)
    (hSubTime : ∀ o, (sub o).timeBudget ≤ prol.subTime o)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (sessPrimSpec ℓ Pt) (sessPrimSpec ℓ Pt) T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in nAns_in j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂
      Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1220 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
              (toIn o rc) qFuel₁ qFuel₂))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim)
    (hGuardB : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      HybCompGuardBudget (hybTargetMap_coin w ℓ G_geom.hw_lo) isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
              (toIn o rc) qFuel₁ qFuel₂)) B₀) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 5) R.tInit Q_init
    let cPre := coinPhaseCost w (cBase + 5) R.tPre Q_pre
    let cRes := coinPhaseCost w (cBase + 5) R.tRes Q_res
    let cPost := coinPhaseCost w (cBase + 5) R.tPost Q_post
    let cCD := coinPhaseCost w (cBase + 5) R.tCD Q_cd
    let cFin := coinPhaseCost w (cBase + 5) R.tFin Q_fin
    let preStepBudget := 21 * n_in + cPre + 11 * nAns_in + 45
    let postStepBudget := 21 * n_in + cPost + 20
    let T_linked := 8 + prol.totalBudget +
      (3 + stageInStepBound w inMode + cInit +
        qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget +
        25 + cCD + cFin + 20) + B₀ + abortOnceCost w ℓ qLenMax + 16
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      relocTransducer2BitsCoinTight R +
      500 * stageInCodeLen w inMode + 500 * (616 + 2 * cBase) + 500 + 1090000
    ∃ g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bool,
      (∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin (MPrimGA ℓ Pt) w sessionWireMin (mprimAnsBudget ℓ) T_linked q_prim D_linked g' ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (g' rc)
          (simulateQ (hybToMPrimCoin w ℓ Pt)
            (prol.comp rc >>= fun o =>
              ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
                (toIn o rc) qFuel₁ qFuel₂)) := by
  intro cBase cInit cPre cRes cPost cCD cFin preStepBudget postStepBudget T_linked D_linked
  let CE := hybCoinTopEnv w ℓ Pt
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hProgLenSmall₀ := hybCloseCoin2_progLenSmall₀_flat hProgLenSmall
  obtain ⟨_, _, hMain₀⟩ :=
    closeCoin2_prog_at15 CE j G_geom hNE_cap₀ prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S
      q_prim hFitQPrim hCallersFit hProgLenSmall₀ hQBPrim
  have hBits₀ := closeCoin2Prog_bits_tight CE j G_geom prol skel R hr₀ ws toIn inMode
    qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S q_prim hCallersFit hProgLenSmall₀
  obtain ⟨abortPC, postPrefix, hpEq, hAbortEq, hGeAb, hAbSmall, hPreAllow, hPostAllow⟩ :=
    hybCloseCoin2Prog_structure_flat (slotWords := slotWords) j prol skel R hr₀ inMode
      qFuel₁ qFuel₂ q_prim hProgLenSmall
  exact hybGuardCloseCoin_finish kind hSpec hPtEq hkPt G_geom hNE_cap₀ hNE_head₁ postPrefix
    hAbortEq hGeAb hPreAllow hPostAllow hrA hEllFit hAbSmall hAbortFit
    (fun rc => prol.comp rc >>= fun o =>
      ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂)
    (by rw [← hpEq]; exact hBits₀)
    (fun rc hrc => ⟨by rw [← hpEq]; exact (hMain₀ rc).1,
                    by rw [← hpEq]; exact (hMain₀ rc).2,
                    hGuardB rc hrc⟩)

private theorem advQuerySitesAux_append_len {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs ys : List (RAMInstr r₀)),
      (advQuerySitesAux pc (xs ++ ys)).length =
        (advQuerySitesAux pc xs).length + (advQuerySitesAux 0 ys).length
  | pc, [], ys => by simp [advQuerySitesAux, advQuerySitesAux_len_shift pc 0 ys]
  | pc, x :: rest, ys => by
      have ih := advQuerySitesAux_append_len (pc + 1) rest ys
      cases x <;> simp only [List.cons_append, advQuerySitesAux, List.length_cons] <;> omega

private theorem advHaltSitesAux_append_len {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs ys : List (RAMInstr r₀)),
      (advHaltSitesAux pc (xs ++ ys)).length =
        (advHaltSitesAux pc xs).length + (advHaltSitesAux 0 ys).length
  | pc, [], ys => by simp [advHaltSitesAux, advHaltSitesAux_len_shift pc 0 ys]
  | pc, x :: rest, ys => by
      have ih := advHaltSitesAux_append_len (pc + 1) rest ys
      cases x <;> simp only [List.cons_append, advHaltSitesAux, List.length_cons] <;> omega

/-- Tight relocated bit bound for `refuseCorrB0Transducer M`: `≤ 1,240,000` bits
(`405` instructions, `1` query site, `3` halt sites). -/
theorem refuseCorrB0Transducer_relocBitsTight_le {bankSize : ℕ} (M : RefuseParams)
    (hB : M.BoundsOK bankSize) :
    relocTransducer1BitsTight (refuseCorrB0Transducer M) ≤ 1240000 := by
  have hDesc : ramProgramBits (initProg M) + ramProgramBits (handleProg M) +
      ramProgramBits (finProg M) < 2 ^ 20 := by
    have h0 := refuseCorrB0Transducer_descBits_lt M hB
    unfold OracleRAMTransducer.descBits refuseCorrB0Transducer at h0
    dsimp only at h0
    omega
  have hInitQ : (advQuerySitesAux 0 (initProg M)).length = 0 := rfl
  have hInitH : (advHaltSitesAux 0 (initProg M)).length = 1 := rfl
  have hFinQ : (advQuerySitesAux 0 (finProg M)).length = 0 := rfl
  have hFinH : (advHaltSitesAux 0 (finProg M)).length = 1 := rfl
  have hParse : (advQuerySitesAux 0 (parseTagCode 0)).length = 0 ∧
      (advHaltSitesAux 0 (parseTagCode 0)).length = 0 := ⟨rfl, rfl⟩
  have hCorr : (advQuerySitesAux 0 (corrCheckCode M 29 388)).length = 0 ∧
      (advHaltSitesAux 0 (corrCheckCode M 29 388)).length = 0 := ⟨rfl, rfl⟩
  have hSA : ∀ {r : ℕ} (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Fin r) (pc : ℕ),
      (advQuerySitesAux 0 (Computational.Proofs.WordRAM.Link.NativePhaseReloc.streamAppendCode
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 pc)).length = 0 ∧
      (advHaltSitesAux 0 (Computational.Proofs.WordRAM.Link.NativePhaseReloc.streamAppendCode
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 pc)).length = 0 := fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
  have hBS : ∀ {r : ℕ} (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Fin r) (pc : ℕ),
      (advQuerySitesAux 0 (Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile.bitSlicePackCode
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 pc)).length = 0 ∧
      (advHaltSitesAux 0 (Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile.bitSlicePackCode
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 pc)).length = 0 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
  have hRN : ∀ {r : ℕ} (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Fin r) (pc : ℕ),
      (advQuerySitesAux 0 (Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile.rdBoundedNatCode
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 pc)).length = 0 ∧
      (advHaltSitesAux 0 (Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile.rdBoundedNatCode
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 pc)).length = 0 := fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
  have hWE : ∀ {r : ℕ} (a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin r) (pc : ℕ),
      (advQuerySitesAux 0 (Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile.wordsEqCode
        a1 a2 a3 a4 a5 a6 a7 a8 a9 pc)).length = 0 ∧
      (advHaltSitesAux 0 (Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile.wordsEqCode
        a1 a2 a3 a4 a5 a6 a7 a8 a9 pc)).length = 0 := fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
  have hOA : ∀ (pc : ℕ),
      (advQuerySitesAux 0 (onAcceptSubCode M pc)).length = 0 ∧
      (advHaltSitesAux 0 (onAcceptSubCode M pc)).length = 0 := fun _ => ⟨rfl, rfl⟩
  have hFwd : (advQuerySitesAux 0 (forwardAndExtractCode M 41)).length = 1 ∧
      (advHaltSitesAux 0 (forwardAndExtractCode M 41)).length = 0 := by
    unfold forwardAndExtractCode
    simp only [advQuerySitesAux_append_len, advHaltSitesAux_append_len,
      (hSA _ _ _ _ _ _ _ _ _ _ _ _).1, (hSA _ _ _ _ _ _ _ _ _ _ _ _).2,
      (hBS _ _ _ _ _ _ _ _ _ _ _ _ _).1, (hBS _ _ _ _ _ _ _ _ _ _ _ _ _).2]
    exact ⟨rfl, rfl⟩
  have hSend : (advQuerySitesAux 0 (onSendCode M 99 388)).length = 0 ∧
      (advHaltSitesAux 0 (onSendCode M 99 388)).length = 0 := by
    unfold onSendCode
    simp only [advQuerySitesAux_append_len, advHaltSitesAux_append_len,
      (hBS _ _ _ _ _ _ _ _ _ _ _ _ _).1, (hBS _ _ _ _ _ _ _ _ _ _ _ _ _).2]
    exact ⟨rfl, rfl⟩
  have hDel : (advQuerySitesAux 0 (deliverLookupCode M 174 388)).length = 0 ∧
      (advHaltSitesAux 0 (deliverLookupCode M 174 388)).length = 0 := by
    unfold deliverLookupCode
    simp only [advQuerySitesAux_append_len, advHaltSitesAux_append_len,
      (hBS _ _ _ _ _ _ _ _ _ _ _ _ _).1, (hBS _ _ _ _ _ _ _ _ _ _ _ _ _).2,
      (hWE _ _ _ _ _ _ _ _ _ _).1, (hWE _ _ _ _ _ _ _ _ _ _).2,
      (hOA _).1, (hOA _).2]
    exact ⟨rfl, rfl⟩
  have hInj : (advQuerySitesAux 0 (injectParseCode M 293 388)).length = 0 ∧
      (advHaltSitesAux 0 (injectParseCode M 293 388)).length = 0 := by
    unfold injectParseCode
    simp only [advQuerySitesAux_append_len, advHaltSitesAux_append_len,
      (hRN _ _ _ _ _ _ _ _ _ _ _ _).1, (hRN _ _ _ _ _ _ _ _ _ _ _ _).2,
      (hOA _).1, (hOA _).2]
    exact ⟨rfl, rfl⟩
  have hHdlQ : (advQuerySitesAux 0 (handleProg M)).length = 1 := by
    unfold handleProg
    simp only [advQuerySitesAux_append_len, hParse.1, hCorr.1, hFwd.1, hSend.1, hDel.1, hInj.1]
    rfl
  have hHdlH : (advHaltSitesAux 0 (handleProg M)).length = 1 := by
    unfold handleProg
    simp only [advHaltSitesAux_append_len, hParse.2, hCorr.2, hFwd.2, hSend.2, hDel.2, hInj.2]
    rfl
  unfold relocTransducer1BitsTight relocPhaseBitsTight refuseCorrB0Transducer
  dsimp only
  rw [initProg_length, handleProg_length, finProg_length, hInitQ, hInitH, hHdlQ, hHdlH, hFinQ, hFinH]
  omega

end RelocCallUnitCoinTight


end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1
