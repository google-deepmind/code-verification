/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A -- proof-setup: allow-public-import FlatCliSpec, flatCliStage1R1Run, FlatCliPausedR1OK, RemDecN appear in public signatures
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel

/-!
# Flat Bank-`0..3` CLI 2-Stage Prologue `R₁` Stage-1 Engine (`FlatSessionPrologueCli1B`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides the Bank-`1` Stage-1 execution engine for `R₁.{initP,handleP,finishP}` inside the CLI
2-stage prologue (`A → R₁ → R₂ → Session`):
1. `relocCallUnit2A_exec_cliStage1`: direct CPS + query-bounded execution engine for
   `relocCallUnit2A` coupled against `flatCliStage1R1Run`, delivering the pause-site
   `(c_R1, fuelR1, ptr1, len1, outR1, outLen1, k1)` directly to `hQueryGame`.
2. `flatCliR1Phase1_exec`: polymorphic Stage-1 `R₁` phase execution engine (`phIdx ∈ {0, 1, 2}`)
   routing `.inl pq` (`MPrimGA`) through shared `flatHybCallCode` (`fcHybOwner = 0`) and `.inr g1q`
   (`G₁`) through `flatR1GameQCode` → `R₂.handlePreP` (`flatCliR2Phase1_exec`) → Catch-C `[]`
   abort / `true :: chBits` pause / `false :: respBits` continue (`flatPreExitCode` +
   `flatR1GameRetCode`), tracking per-kind remaining budgets `RemDecN` and split-aware time.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1B

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMBinOp RAMCfg RAMCond
  RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep ShortAnsAt
  TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum evalRAMPhase packBits ramCanonQueriesWhere
  ramInstrPreCost ramLoad ramQueryPreOK ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec ramExec_det_next
  ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys exec_bin exec_branch_eq_false
  exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const exec_copy exec_jump
  exec_load exec_store fA fR fR_ne_fA linkRegs packBits_length packBits_nil
  queryDispatchLen ramDataFits_ramLoad regALen regAOut regAPtr regBank regCur regOne regOutLen
  regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr
  unpackWords_length wordsFor_mono wordsFor_succ wordsFor_zero writeWords_cons writeWords_in
  writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure advDispFuel advHaltSitesAux
  advQuerySitesAux mapCond pc_lt_length_of_ramRunHaltsAt unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode idxTableCode_exec
  idxTableCode_length regHubCaller shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callInstrLen2 callOff2 callOff2_succ
  callOff2_zero relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg isHubSavedReg_fA
  isHubSavedReg_fR isHubSavedReg_otherCap isHubSavedReg_regRetIdx writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv bankSz foldSub
  hrChain hubBuf1Addr hubBuf2Addr rChain)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB foldSub_bind foldSub_pure)
open Computational.Proofs.WordRAM.Link.BankedChainStages (shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  RAMPhaseHaltsFlat compileCallBodyAux2A compileCallBodyAux2A_length compileCallHStubA
  compileCallHStubsAuxA compileCallInstr2A compileCallInstr2A_length compileCallQStubA
  compileCallQStubsAuxA compileCallQStubsAuxA_length embFlatR1 embFlatR1_injective
  embFlatR1_ne_embFlatR2 embFlatR1_ne_fAAdv embFlatR1_ne_flatCtrl embFlatR1_ne_sys embFlatR2
  embFlatR2_ne_flatCtrl embFlatR2_ne_sys fAAdv fcBank1 fcBank2 fcFuel1P fcHybOwner fcHybSaveOut
  fcPaused fcR1SaveOut fcR1SavePh fcR1SaveQLen fcR1SaveRet fcR2SavePh flatCtrl
  flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatHybCallCode flatHybCallCode_length flatRShift flatSlot
  flatSlot_end_le_four_bank flatSlot_ge_three_bank isHubSavedReg_flatCtrl ramRunHaltsFlat
  ramRunHaltsFlat_counters_le ramRunHaltsFlat_to_at relocCall2A_step_classify relocCallDisp2A_exec
  relocCallUnit2A)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatPreExitCode
  flatPreExitCode_exec flatR1GameQCode flatR1GameQCode_exec_fuelZero flatR1GameQCode_exec_mprim
  flatR1GameQCode_exec_pos flatR1GameRetCode flatR1GameRetCode_exec)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatR2PrimLayout
  FlatR2Stage1Env advQuerySitesAux_findIdx_eq flatR2QBufOK ramStepWithin_det_spec_change
  ramStepWithin_halt_spec_change ramStepWithin_rand_spec_change)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliPausedR1OK
  RemDecN flatCliDispR1 flatCliDispR2 flatCliPrimStepCost1 flatCliPrimStepCost2 flatCliR1G1StepCost
  flatR1QBufOK mprim_inl_len_eq mprim_sigma_inl_eq r1_sigma_inr_eq remDecN_pos remDecN_step)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec (embFlatR1_val embFlatR2_val
  fAAdv_val flatCtrl_val fsp_mkGInv_frame regHubCaller_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim (flatBank_mkGInv
  flatCtrl_not_mem_rqRegs flatEvalRAMPhase_eq_runWithin flatOutR_lt_of_ico_cons
  flatR1GameQ_mem_props flatR1GameRet_bankStep flatR1MPrim_step flatRamLoad_props)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val reg_not_mem_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (decode_flatR1QBufOK
  flatCliStage1R1Run)

local macro "fspc1b_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regSrcB, regTmp1, regTmp2, regTmp3, regStage, regPaused, regCur,
      fcHybSaveOut, fcHybOwner, fcPaused, fcBank1, fcBank2, fcFuel1P,
      fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR1SavePh, fcR2SavePh,
      embFlatR1_val, embFlatR2_val, flatCtrl_val, fAAdv_val, regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, flatRShift, rChain, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

/-! ## §1. Local `relocCallUnit2A` Helpers & Direct Stage-1 Engine (`relocCallUnit2A_exec_cliStage1`) -/

section RelocCallUnit2ACliStage1

set_option maxHeartbeats 1200000 in
/-- Direct CPS + query-bounded execution engine for `relocCallUnit2A` coupled against
`flatCliStage1R1Run`. Passes `(c₀, f, ptr, len, outR, outLen, k)` directly to `hQueryGame` so
Stage-1 `R₂.handlePreP` pauses record exact `R₁` resumption state without any intermediate
`foldSub` bridge. -/
theorem relocCallUnit2A_exec_cliStage1 {ιG1 ιOut : Type}
    {G₁ : OracleSpec ιG1} {spec_out : OracleSpec ιOut}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₀ r_A w T₀ Q₀ Sp₀ maxTime : ℕ}
    {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
    {σ_ext α β : Type}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (hInj : Function.Injective regOf)
    (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk)
    (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {qBufOK : ℕ → List Bool → Prop}
    {post₀ : List Bool → RAMSnapshot r₀ → ℕ → ℕ → ℕ → ℕ → Prop}
    {p : RAMProgram (linkRegs rChain r_A)}
    (R₂ : TwoStageRAMTransducer) (fPre : G₁.Domain → ℕ)
    (decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg r₀ → ℕ →
      Fin r₀ → Fin r₀ → Fin r₀ → Fin r₀ → ℕ →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (onFuelZero : RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (onAbort : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (onHalt : List Bool → RAMCfg r₀ → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (simMPrim : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    (K_err : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_out : α → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (Inv_ext : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → σ_ext →
      RAMCfg (linkRegs rChain r_A) → Prop)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (hw : 1 ≤ w)
    (hEndBank : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase)
    (hBankSzFit : Fits w bankSize)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hProg : ProgAt p basePC
      (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hInvBank : ∀ {tU qP qG wP cap0 cap1 qFuel₁ : ℕ} {snap₂ : RAMSnapshot R₂.r} {st : σ_ext}
        {c_L : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tU qP qG wP cap0 cap1 qFuel₁ snap₂ st c_L →
      (∃ (f' : ℕ) (c₀ : RAMCfg r₀), c₀.time = tU ∧
        ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₀ T₀ Q₀ Sp₀
          (ansBudgetSum (mprimAnsBudget ℓ) ansG1)
          (fun s => ∀ x ∈ s, x < bankSize) post₀ f' qP qG wP c₀) →
      c_L.data.regs regZero = 0 ∧ c_L.data.regs bankReg = bankBase ∧ c_L.time + 12 ≤ maxTime)
    (hInvStep : ∀ {tU qP qG wP cap0 cap1 qFuel₁ : ℕ} {snap₂ : RAMSnapshot R₂.r} {st : σ_ext}
        {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tU qP qG wP cap0 cap1 qFuel₁ snap₂ st c₁ →
      (∃ (f' : ℕ) (c₀' : RAMCfg r₀), c₀'.time = tU + 1 ∧
        ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₀ T₀ Q₀ Sp₀
          (ansBudgetSum (mprimAnsBudget ℓ) ansG1)
          (fun s => ∀ x ∈ s, x < bankSize) post₀ f' qP qG wP c₀') →
      c₂.time ≤ c₁.time + 2 →
      c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ regOf i) → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c₂.data.mem addr = c₁.data.mem addr) →
      Inv_ext (tU + 1) qP qG wP cap0 cap1 qFuel₁ snap₂ st c₂)
    (hQueryPrim : ∀ (tU qP qG wP cap0 cap1 qFuel₁ : ℕ) (snap₂ : RAMSnapshot R₂.r) (st : σ_ext)
        (c₀ : RAMCfg r₀) (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (pq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
        (K_after : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      let dispPC := relocCallDispPC2 basePC p₀
      RAMDataFits w c₀.data →
      (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time = tU →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      c₀.queries + 1 ≤ Q₀ →
      BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (.inl pq, rem) →
      qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      (∀ ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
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
        ∃ f', ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₀ T₀ Q₀ Sp₀
          (ansBudgetSum (mprimAnsBudget ℓ) ansG1)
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
        Inv_ext tU qP qG wP cap0 cap1 qFuel₁ snap₂ st c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧ c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧ c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
          (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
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
          Inv_ext (tU + 1 + dw) (qP + 1) qG (wP + dw) (cap0 - 1) cap1 qFuel₁ snap₂ st c_after) →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final (cap0 - 1) cap1
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_d))
          (K_after ans)) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        (simMPrim pq >>= K_after))
    (hQueryGame : ∀ (tU qP qG wP cap0 cap1 qFuel₁ : ℕ) (snap₂ : RAMSnapshot R₂.r) (st : σ_ext)
        (c₀ : RAMCfg r₀) (c_q : RAMCfg (linkRegs rChain r_A)) (f : ℕ)
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (g1q : G₁.Domain) (rem : List Bool),
      let dispPC := relocCallDispPC2 basePC p₀
      RAMDataFits w c₀.data →
      (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time = tU →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      c₀.queries + 1 ≤ Q₀ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (.inr g1q, rem) →
      qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      (∀ ans : { a : G₁.Range g1q // ShortAnsAt G₁ ansG1 g1q a },
        let bits := BitCodec.encode (⟨.inr g1q, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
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
        Fits w bits.length ∧
        Fits w (c₀.data.regs outR + ws.length) ∧
        c₀'.time ≤ T₀ ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
        ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₀ T₀ Q₀ Sp₀
          (ansBudgetSum (mprimAnsBudget ℓ) ansG1)
          (fun s => ∀ x ∈ s, x < bankSize) post₀ f qP (qG + 1) wP c₀' ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w qBufOK p₀ T₀
          (ansBudgetSum (mprimAnsBudget ℓ) ansG1) f c₀') →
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
        Inv_ext tU qP qG wP cap0 cap1 qFuel₁ snap₂ st c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧ c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧ c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : G₁.Range g1q // ShortAnsAt G₁ ansG1 g1q a }) (qFuel₁' : ℕ)
          (snap₂' : RAMSnapshot R₂.r) (st' : σ_ext) (cap0' cap1' : ℕ)
          (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode (⟨.inr g1q, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
        let ws := packBits w bits
        let dt := 1 + wordsFor w (c₀.data.regs len) + ws.length
        let c₀' : RAMCfg r₀ :=
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen bits.length,
              writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
            queries := c₀.queries + 1
            touched := c₀.touched ∪
              Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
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
          Inv_ext (tU + dt) qP (qG + 1) wP cap0' cap1' qFuel₁' snap₂' st' c_after) →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_d))
          (foldSub simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
              (flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₀ T₀ R₂ fPre decR1
                onPause onFuelZero onAbort onHalt f c₀' qFuel₁' snap₂'))
            ())) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        (foldSub simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (match qFuel₁ with
            | 0 => onFuelZero snap₂
            | qFuel₁' + 1 => do
                let (outBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w
                  RAMMacros.none R₂.handlePreP (fPre g1q) snap₂ (BitCodec.encode g1q)
                match outBits with
                | [] => onAbort
                | true :: chBits =>
                    onPause g1q chBits snap₂' c₀ f ptr len outR outLen k
                | false :: respBits =>
                    let ans₁ := decR1 g1q respBits
                    let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ :
                      Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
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
                    if Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) then
                      if c₀'.time ≤ T₀ then
                        flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₀ T₀ R₂ fPre decR1
                          onPause onFuelZero onAbort onHalt f c₀' qFuel₁' snap₂'
                      else onAbort
                    else onAbort))
          ()))
    (hHalt : ∀ (tU qP qG wP cap0 cap1 qFuel₁ : ℕ) (snap₂ : RAMSnapshot R₂.r) (st : σ_ext)
        (outBits : List Bool) (c₀' : RAMCfg r₀) (c_ex : RAMCfg (linkRegs rChain r_A)),
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ (tU + 1 + wordsFor w outBits.length) qP qG wP →
      RAMDataFits w c₀'.data →
      c_ex.pc = exitPC →
      c_ex.data.regs regALen = outBits.length →
      bankBase ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ bankBase + bankSize →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin r₀, c_ex.data.regs (regOf i) = c₀'.data.regs i) →
      (∀ u < bankSize, c_ex.data.mem (bankBase + u) = c₀'.data.mem u) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext tU qP qG wP cap0 cap1 qFuel₁ snap₂ st c_pre ∧
        c_ex.time ≤ c_pre.time + 6 ∧ c_ex.queries = c_pre.queries ∧
        c_ex.touched = c_pre.touched ∧ c_ex.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A), rg ≠ regAPtr → rg ≠ regALen →
          c_ex.data.regs rg = c_pre.data.regs rg) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_ex))
        (foldSub simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (onHalt outBits c₀' qFuel₁ snap₂))
          ())) :
    ∀ (fuel : ℕ) (qP qG wP cap0 cap1 qFuel₁ : ℕ) (snap₂ : RAMSnapshot R₂.r) (st : σ_ext)
        (c₀ : RAMCfg r₀) (c_L : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w c₀.data →
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₀ T₀ Q₀ Sp₀
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1)
        (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel qP qG wP c₀ →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w qBufOK p₀ T₀
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuel c₀ →
      c_L.pc = basePC + callOff2 p₀ c₀.pc →
      (∀ i : Fin r₀, c_L.data.regs (regOf i) = c₀.data.regs i) →
      (∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv_ext c₀.time qP qG wP cap0 cap1 qFuel₁ snap₂ st c_L →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_L))
        (foldSub simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₀ T₀ R₂ fPre decR1
              onPause onFuelZero onAbort onHalt fuel c₀ qFuel₁ snap₂))
          ()) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qP qG wP cap0 cap1 qFuel₁ snap₂ st c₀ c_L hFits0 hH hCanon hpcL hRegs hMem hInv
      obtain ⟨hZ_L, hBk_L, hTime12⟩ := hInvBank hInv ⟨f + 1, c₀, rfl, hH⟩
      rcases relocCall2A_step_classify (Prim := MPrimGA ℓ Pt) (G := G₁) (spec_out := spec_out)
          (bPrim := mprimAnsBudget ℓ) (ansG := ansG1) regOf hInj hNotSys bankReg bankBase bankSize
          basePC qCallPC exitPC faultPC p₀ hw hEndBank hBankFit hBankSzFit hSitesLt hProg
          hFits0 hH hCanon hpcL hRegs hMem hZ_L hBk_L hTime12 with
        ⟨c₀', c_L', hNoQ, hSW, hFits', hTime0, hH', hC', hExL, hpcL', hRegs', hMem', htL', hqL', hTcL', hFrR, hMemO⟩ |
        ⟨d, s, c₀_next, c_L_next, hNoQ, hSW, hExL, hBr⟩ |
        ⟨ptr, len, outBits, c₀', c_ex, hp0_some, hSW, hFits', hPostH', hExL, hpcE, hALE, hAP_lo, hAP_hi, hUnpE, hRegsE, hMemE, htE, hqE, htcE, hmemEq, hFrE⟩ |
        ⟨ptr, len, outR, outLen, k, hk, qSum, rem, c_q, hp0_some, hSiteEq, hPreT, hQA, hFitQ, hIco, hDec, hQBuf, hQHead, _, hAnsProps, hExL, hpcQ, hZ_q, hALQ, hAP_lo, hAP_hi, hUnpQ, hAOQ, hRTQ, hRegs_q, hMemQ, htQ, hqQ, htcQ, hmemEq, hFrQ⟩
      · have hSW2 : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') :=
          ramStepWithin_det_spec_change hNoQ hSW
        have hUnf : flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₀ T₀ R₂ fPre decR1
            onPause onFuelZero onAbort onHalt (f + 1) c₀ qFuel₁ snap₂ =
            flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₀ T₀ R₂ fPre decR1
              onPause onFuelZero onAbort onHalt f c₀' qFuel₁ snap₂ := by
          conv_lhs => unfold flatCliStage1R1Run
          cases hp : p₀[c₀.pc]? with
          | none => simp only [hSW2, pure_bind]
          | some ins =>
              cases ins with
              | query a b c d => exact absurd hp (hNoQ a b c d)
              | _ => simp only [hSW2, pure_bind]
        rw [hUnf, hExL]
        exact ih qP qG wP cap0 cap1 qFuel₁ snap₂ st c₀' c_L' hFits' hH' hC' hpcL' hRegs' hMem'
          (hTime0 ▸ hInvStep hInv ⟨f, c₀', hTime0, hH'⟩ htL' hqL' hTcL' hFrR hMemO)
      · have hSW2 : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₀ p₀ c₀ =
            ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl (c₀.data.regs s)) :
                OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (Fin (c₀.data.regs s + 1))) >>=
              fun v => pure (.next (c₀_next v))) :=
          ramStepWithin_rand_spec_change (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
        have hUnf : flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₀ T₀ R₂ fPre decR1
            onPause onFuelZero onAbort onHalt (f + 1) c₀ qFuel₁ snap₂ =
            ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl (c₀.data.regs s)) :
                OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (Fin (c₀.data.regs s + 1))) >>=
              fun v => flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₀ T₀ R₂ fPre decR1
                onPause onFuelZero onAbort onHalt f (c₀_next v) qFuel₁ snap₂) := by
          conv_lhs => unfold flatCliStage1R1Run
          cases hp : p₀[c₀.pc]? with
          | none => dsimp only; rw [hSW2, bind_assoc]; simp only [pure_bind]
          | some ins =>
              cases ins with
              | query a b c d' => exact absurd hp (hNoQ a b c d')
              | _ => dsimp only; rw [hSW2, bind_assoc]; simp only [pure_bind]
        rw [hUnf, hExL, simulateQ_bind, simulateQ_bind]
        simp only [restrictAnsAt, simulateQ_spec_query, foldSub_bind]
        refine CoupPureQB.query_inl (c₀.data.regs s) (by simp [liftPred]) (by simp [liftPred]) _ _ fun v => ?_
        obtain ⟨hFv, hTv, hHv, hCv, hpcLv, hRegsv, hMemv, htLv, hqLv, hTcLv, hFrv, hMemOv⟩ := hBr v
        exact ih qP qG wP cap0 cap1 qFuel₁ snap₂ st (c₀_next v) (c_L_next v) hFv hHv hCv hpcLv hRegsv hMemv
          (hTv ▸ hInvStep hInv ⟨f, c₀_next v, hTv, hHv⟩ htLv hqLv hTcLv hFrv hMemOv)
      · have hSW2 : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₀ p₀ c₀ = pure (.halt outBits c₀') :=
          ramStepWithin_halt_spec_change (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hp0_some hSW
        unfold flatCliStage1R1Run; rw [hp0_some]; dsimp only; rw [hSW2, pure_bind, hExL]
        exact hHalt c₀.time qP qG wP cap0 cap1 qFuel₁ snap₂ st outBits c₀' c_ex hPostH' hFits' hpcE
          hALE hAP_lo hAP_hi hUnpE hRegsE hMemE ⟨c_L, hInv, htE, hqE, htcE, hmemEq, hFrE⟩
      · have hPreEx : ∃ c_pre : RAMCfg (linkRegs rChain r_A),
            Inv_ext c₀.time qP qG wP cap0 cap1 qFuel₁ snap₂ st c_pre ∧
            c_q.time ≤ c_pre.time + 11 ∧ c_q.queries = c_pre.queries ∧
            c_q.touched = c_pre.touched ∧ c_q.data.mem = c_pre.data.mem ∧
            ∀ rg : Fin (linkRegs rChain r_A),
              rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
              c_q.data.regs rg = c_pre.data.regs rg :=
          ⟨c_L, hInv, htQ, hqQ, htcQ, hmemEq, hFrQ⟩
        unfold flatCliStage1R1Run; rw [hp0_some]; dsimp only
        simp only [hPreT, hFitQ, ↓reduceIte, hDec]; rw [hExL]
        cases qSum with
        | inl pq =>
            simp only [Sum.isRight] at hQHead
            dsimp only
            rw [simulateQ_bind]
            simp only [restrictAnsAt, simulateQ_spec_query, map_eq_bind_pure_comp, bind_assoc,
              Function.comp_apply, pure_bind, foldSub_bind]
            let mkC' (ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a }) : RAMCfg r₀ :=
              let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
              let ws := packBits w bits
              { pc := c₀.pc + 1
                data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
                time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
                queries := c₀.queries + 1
                touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                  Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
            let kStep (ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a }) :=
              let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
              foldSub simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                  (if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) then
                     if (mkC' ans).time ≤ T₀ then
                       flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₀ T₀ R₂ fPre decR1
                         onPause onFuelZero onAbort onHalt f (mkC' ans) qFuel₁ snap₂
                     else onAbort
                   else onAbort)) ()
            have hKSimpl : kStep = (fun ans =>
                foldSub simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
                  (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                    (flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₀ T₀ R₂ fPre decR1
                      onPause onFuelZero onAbort onHalt f (mkC' ans) qFuel₁ snap₂)) ()) := by
              funext ans
              have hP := hAnsProps ans.1 ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG1 pq ans.1).2 ans.2)
              dsimp only [kStep, mkC']
              simp only [hP.1, hP.2.1, and_self, hP.2.2.1, ↓reduceIte]
            change CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
              (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_q))
              (simMPrim pq >>= kStep)
            rw [hKSimpl]
            refine hQueryPrim c₀.time qP qG wP cap0 cap1 qFuel₁ snap₂ st c₀ c_q ptr len outR outLen
              k hk pq rem _ hFits0 hSiteEq hp0_some rfl hPreT hQA hDec hQBuf hIco
              (fun ans => by
                have hP := hAnsProps ans.1 ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG1 pq ans.1).2 ans.2)
                have hHN := hP.2.2.2.2.1
                simp only [hQHead, beq_self_eq_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hHN
                exact ⟨hP.2.2.1, hP.1, hP.2.2.2.1, f, hHN⟩)
              hpcQ hZ_q hALQ hAP_lo hAP_hi hUnpQ hAOQ hRTQ hRegs_q hMemQ hPreEx
              (fun ans c_d hpcD hOLD hRTD hRegsD hMemD hTimeD hInvAfter => ?_)
            have hP := hAnsProps ans.1 ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG1 pq ans.1).2 ans.2)
            obtain ⟨c_after, eDisp, hpcA, hmemA, hqA, htcA, htA, hOutLenA, hFrA⟩ :=
              relocCallDisp2A_exec (spec := spec_out) regOf bankReg bankBase bankSize basePC
                qCallPC exitPC faultPC p₀ hProg hk hSiteEq hSitesLt c_d hpcD hRTD hTimeD
            rw [eDisp]
            have hHNext := hP.2.2.2.2.1
            have hCNext := hP.2.2.2.2.2
            simp only [hQHead, beq_self_eq_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hHNext
            let c₀' := mkC' ans
            have hFits' : RAMDataFits w c₀'.data :=
              ⟨fun i => by
                by_cases hi : i = outLen
                · subst hi; simp [c₀', mkC']; exact hP.1
                · simp [c₀', mkC', hi, hFits0.1 i],
               writeWords_packBits_lt hFits0.2 _ _⟩
            have hInvA : Inv_ext c₀'.time (qP + 1) qG (wP + (wordsFor w (c₀.data.regs len) +
                (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length))
                (cap0 - 1) cap1 qFuel₁ snap₂ st c_after := by
              have hTEq : c₀'.time = c₀.time + 1 + (wordsFor w (c₀.data.regs len) +
                  (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length) := by
                dsimp [c₀', mkC']; omega
              rw [hTEq]; exact hInvAfter c_after hpcA hmemA hqA htcA htA (hOutLenA.trans hOLD) hFrA
            exact ih (qP + 1) qG (wP + (wordsFor w (c₀.data.regs len) +
                (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length))
              (cap0 - 1) cap1 qFuel₁ snap₂ st c₀' c_after hFits' hHNext hCNext hpcA
              (fun i => by
                by_cases hi : i = outLen
                · subst hi; simp [c₀', mkC', hOutLenA, hOLD]
                · simp only [c₀', mkC', Function.update_of_ne hi]
                  exact (hFrA (regOf i) (hNotSys i 16 (by decide)) (hInj.ne hi)).trans (hRegsD i))
              (fun u hu => by rw [hmemA]; exact hMemD u hu) hInvA
        | inr g1q =>
            simp only [Sum.isRight] at hQHead
            dsimp only
            have hFindK : (advQuerySitesAux 0 p₀).findIdx (fun s => s.1 == c₀.pc) = k :=
              advQuerySitesAux_findIdx_eq 0 p₀ k hk c₀.pc ptr len outR outLen hSiteEq
            simp only [hFindK]
            refine hQueryGame c₀.time qP qG wP cap0 cap1 qFuel₁ snap₂ st c₀ c_q f ptr len outR outLen
              k hk g1q rem hFits0 hSiteEq hp0_some rfl hPreT hQA hFitQ hDec hQBuf hIco
              (fun ans => by
                have hP := hAnsProps ans.1 ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG1 g1q ans.1).2 ans.2)
                have hHN := hP.2.2.2.2.1
                have hNeF : (some true == some false) = false := rfl
                simp only [hQHead, hNeF, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hHN
                exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hHN, hP.2.2.2.2.2⟩)
              hpcQ hZ_q hALQ hAP_lo hAP_hi hUnpQ hAOQ hRTQ hRegs_q hMemQ hPreEx
              (fun ans qFuel₁' snap₂' st' cap0' cap1' c_d hpcD hOLD hRTD hRegsD hMemD hTimeD hInvAfter => ?_)
            have hP := hAnsProps ans.1 ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG1 g1q ans.1).2 ans.2)
            obtain ⟨c_after, eDisp, hpcA, hmemA, hqA, htcA, htA, hOutLenA, hFrA⟩ :=
              relocCallDisp2A_exec (spec := spec_out) regOf bankReg bankBase bankSize basePC
                qCallPC exitPC faultPC p₀ hProg hk hSiteEq hSitesLt c_d hpcD hRTD hTimeD
            rw [eDisp]
            have hHNext := hP.2.2.2.2.1
            have hCNext := hP.2.2.2.2.2
            have hNeF : (some true == some false) = false := rfl
            simp only [hQHead, hNeF, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hHNext
            let bits := BitCodec.encode (⟨.inr g1q, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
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
            have hInvA : Inv_ext c₀'.time qP (qG + 1) wP cap0' cap1' qFuel₁' snap₂' st' c_after := by
              have hTEq : c₀'.time = c₀.time + (1 + wordsFor w (c₀.data.regs len) + ws.length) := by
                dsimp [c₀']; omega
              rw [hTEq]; exact hInvAfter c_after hpcA hmemA hqA htcA htA (hOutLenA.trans hOLD) hFrA
            exact ih qP (qG + 1) wP cap0' cap1' qFuel₁' snap₂' st' c₀' c_after hFits' hHNext hCNext hpcA
              (fun i => by
                by_cases hi : i = outLen
                · subst hi; simp [c₀', hOutLenA, hOLD]; rfl
                · simp only [c₀', Function.update_of_ne hi]
                  exact (hFrA (regOf i) (hNotSys i 16 (by decide)) (hInj.ne hi)).trans (hRegsD i))
              (fun u hu => by rw [hmemA]; exact hMemD u hu) hInvA

end RelocCallUnit2ACliStage1

/-! ## §2. Polymorphic Stage-1 `R₁` Phase Execution Engine (`flatCliR1Phase1_exec`) -/

section CliR1Phase1Exec

/-- Register preservation predicate outside `{R₁, R₂, work, R₁/R₂ query-save}` for Stage-1 `R₁`
phase execution. Preserves `fAAdv`, high `fR`, `fcBank1`, `fcBank2`, `fcFuel1A`, `fcFuel2P`,
`fcPaused` (on non-pause exits), `fcAdvSave*`, and `fcR1SavePh`. -/
abbrev FlatCliR1RegFrame {r_A r₁ r₂ : ℕ} (hr₁ : r₁ ≤ 256) (hr₂ : r₂ ≤ 256)
    (rg : Fin (linkRegs rChain (flatRShift + r_A))) : Prop :=
  IsHubSavedReg hrChain 0 rg ∧
  rg ≠ regAPtr ∧ rg ≠ regRetIdx ∧ rg ≠ regHubCaller hrChain ∧
  (∀ i : Fin r₁, rg ≠ embFlatR1 hr₁ i) ∧
  (∀ i : Fin r₂, rg ≠ embFlatR2 hr₂ i) ∧
  rg ≠ fcHybSaveOut ∧ rg ≠ fcHybOwner ∧ rg ≠ fcFuel1P ∧
  rg ≠ fcR1SaveOut ∧ rg ≠ fcR1SaveRet ∧ rg ≠ fcR1SaveQLen ∧ rg ≠ fcR2SavePh ∧ rg ≠ regBank

/-- Memory preservation predicate outside Bank `1`, Bank `2`, Bank `3` slots `2..4`, and the Hub
buffers (`hubBuf1Addr..hubBuf2Addr+bankSz`) for Stage-1 `R₁` phase execution. Preserves Bank `0`,
`flatSlot 0` (`p_A` query), Banks `4..11` (zeroed), `ctxSlotAddr`, and `topSlot28`. -/
abbrev FlatCliR1MemFrame (w slotWords a : ℕ) : Prop :=
  a < bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 2) ∨
  (4 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨ hubBuf2Addr w + bankSz w ≤ a

/-- Bundled Stage-1 `R₁`+`R₂` execution environment shared across `R₁.{initP, handleP, finishP}`
and `R₂.{initP, handlePreP, chDoneP}` in the CLI 2-stage prologue (`FlatSessionPrologueCli1C`). -/
structure FlatCliStage1Env {ιG1 ιT2 ιOut : Type}
    (G₁ : OracleSpec ιG1) (T₂ : OracleSpec ιT2) (spec_out : OracleSpec ιOut)
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (Pt : Type) [BitCodec Pt]
    (ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1 nChMax n_sess wP2Cap qP1Cap : ℕ)
    (ansG1 : G₁.Domain → ℕ) (ansSess : (SessGA ℓ).Domain → ℕ) (qPredSess : (SessGA ℓ).Domain → Prop)
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode) (clsP : Fin 4 → spec_out.Domain → Bool)
    (p : RAMProgram (linkRegs rChain (flatRShift + r_A)))
    (abortPC dPC faultPC : ℕ) (preRets postRets : List ℕ)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (kindOf1 : G₁.Domain → Fin K₁)
    (r1QRouterPC uR2PrePC preAbortChkPC preExitPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC
      hybRetPC r2DispIdxPC r1DispIdxPC r1FuelZeroPC extractCtxPC abortStage1PC : ℕ)
    (r2DispPCs r1DispPCs : List ℕ)
    (InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop) where
  G_geom : BankGeom w slotWords
  hMode : ModeSpec mode spec_out w clsP
  hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain
  hLawG1 : LawfulBitCodec G₁.Domain
  hShortNEMPrim : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
  hShortNEG1 : ShortAnsNonemptyAt G₁ ansG1
  hShortNESess : ShortAnsNonemptyAt (SessGA ℓ) ansSess
  hMPrimFit : ∀ (pq : (MPrimGA ℓ Pt).Domain),
    let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
    (wordsFor w qLen ≤ wP2Cap ∨ 0 < qP1Cap) →
    Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
    ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w
  hAnsG1Le : ∀ g1q : G₁.Domain, (BitCodec.encode g1q).length ≤ n_1 → ansG1 g1q ≤ nAns_1
  hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords
  hSlotCh : wordsFor w nChMax ≤ slotWords
  hBankG1 : 1 + wordsFor w n_1 ≤ bankSz w
  hFitG1 : Fits w (n_1 + nAns_1 + 2)
  hFitCh : Fits w (nChMax + 1)
  hPreSitesFit : (advQuerySitesAux 0 R₂.handlePreP).length < 2 ^ w
  hPreDispLe : advDispFuel (advQuerySitesAux 0 R₂.handlePreP).length ≤ flatCliDispR2 R₂
  hPreLen : preRets.length = callerBase
  hCallerFit : Fits w callerBase
  H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
    (preRets ++ [primCallPC + 1 + 34] ++ postRets) faultPC p
  hR2PreEq : uR2PrePC = r1QRouterPC + 87
  hPreExEq : preExitPC = preAbortChkPC + 1
  hPrimEq : primCallPC = r2PrimCallPC + 1
  hHybEq : hybRetPC = primCallPC + 69
  hR2DispEq : r2DispIdxPC = hybRetPC + 1
  hR1DispEq : r1DispIdxPC = r2DispIdxPC + 7
  hR2DispLen : r2DispPCs.length = 3
  hR2Disp1 : r2DispPCs[1]'(by omega) = relocCallDispPC2 uR2PrePC R₂.handlePreP
  hR1DispLen : r1DispPCs.length = 3
  hProgRouter : ProgAt p r1QRouterPC
    (flatR1GameQCode w slotWords 1 r1QRouterPC r1PrimCallPC r1FuelZeroPC fcFuel1P)
  hProgR2Pre : ProgAt p uR2PrePC
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2PrePC r2PrimCallPC preAbortChkPC faultPC R₂.handlePreP)
  hpAbChk : p[preAbortChkPC]? = some (.branch (.eq regALen regZero) abortStage1PC)
  hProgPreEx : ProgAt p preExitPC
    (flatPreExitCode w slotWords preExitPC extractCtxPC r1GameRetPC)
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
  hR2PreSpec : ∀ (qFuel : ℕ) (rem₁ : Fin K₁ → ℕ) (tR2 qP2 wP2 : ℕ) (snap₂ : RAMSnapshot R₂.r)
      (g1q : G₁.Domain),
    InvPre (qFuel + 1) rem₁ tR2 qP2 wP2 snap₂ →
    (BitCodec.encode g1q).length ≤ n_1 →
    0 < rem₁ (kindOf1 g1q) →
    let tStep₂ := stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q
    let rem₁' := Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R₂.handlePreP tStep₂ tStep₂ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun outBits snap₂' tU qP qG wP =>
        qG = 0 ∧ tU ≤ tR2 ∧ qP ≤ qP2 ∧ wP ≤ wP2 ∧
        match outBits with
        | [] => True
        | true :: chBits =>
            chBits.length ≤ nChMax ∧
            (∃ ctx rem, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, rem)) ∧
            InvPaused g1q rem₁' (tR2 - tU) (qP2 - qP) (wP2 - wP) snap₂'
        | false :: respBits =>
            respBits.length ≤ ansG1 g1q ∧
            BitCodec.encode (⟨g1q, ws₂.game.decR g1q respBits⟩ : Σ q', G₁.Range q') =
              BitCodec.encode g1q ++ respBits ∧
            InvPre qFuel rem₁' (tR2 - tU) (qP2 - qP) (wP2 - wP) snap₂')
      snap₂ (BitCodec.encode g1q) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false)
      R₂.handlePreP tStep₂ (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap₂ (BitCodec.encode g1q)

/-- Project `FlatCliStage1Env` to the shared Stage-1 `R₂` execution environment (`hasOwner = true`). -/
@[expose] def FlatCliStage1Env.toR2Env {ιG1 ιT2 ιOut : Type}
    {G₁ : OracleSpec ιG1} {T₂ : OracleSpec ιT2} {spec_out : OracleSpec ιOut}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1 nChMax n_sess wP2Cap qP1Cap : ℕ}
    {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {abortPC dPC faultPC : ℕ} {preRets postRets : List ℕ}
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
    {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
    {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool}
    {kindOf1 : G₁.Domain → Fin K₁}
    {r1QRouterPC uR2PrePC preAbortChkPC preExitPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC
      hybRetPC r2DispIdxPC r1DispIdxPC r1FuelZeroPC extractCtxPC abortStage1PC : ℕ}
    {r2DispPCs r1DispPCs : List ℕ}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    (E : FlatCliStage1Env G₁ T₂ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
      nChMax n_sess wP2Cap qP1Cap ansG1 ansSess qPredSess ansOut mode clsP p abortPC dPC faultPC
      preRets postRets HE R₁ hr₁ R₂ hr₂ ws₂ kindOf1 r1QRouterPC uR2PrePC preAbortChkPC preExitPC
      r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
      r1FuelZeroPC extractCtxPC abortStage1PC r2DispPCs r1DispPCs InvPre InvPaused) :
    FlatR2Stage1Env spec_out ansOut mode clsP Pt ℓ r_A w slotWords callerBase maxTime abortPC dPC
      faultPC ansSess qPredSess n_sess wP2Cap preRets postRets r2DispPCs p HE R₂ hr₂
      (flatCliDispR2 R₂) (flatCliPrimStepCost2 callerBase R₂) :=
  { G_geom := E.G_geom, hMode := E.hMode, hLawMPrim := E.hLawMPrim,
    hShortNEMPrim := E.hShortNEMPrim, hShortNESess := E.hShortNESess,
    hMPrimFit := fun pq hw => E.hMPrimFit pq (Or.inl hw),
    PL := FlatR2PrimLayout.ofCli r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
      E.hPrimEq E.hHybEq E.hR2DispEq (ProgAt.split_append E.hProgPrim).1,
    hPreLen := E.hPreLen, hCallerFit := E.hCallerFit, H := E.H,
    hPrimCostGe := by unfold flatCliPrimStepCost2; dsimp [FlatR2PrimLayout.ofCli]; omega }

set_option maxHeartbeats 1600000 in
/-- Polymorphic Stage-1 `R₁` phase execution engine (`R₁.initP` `phIdx = 0`, `R₁.handleP`
`phIdx = 1`, `R₁.finishP` `phIdx = 2`), nesting `E.toR2Env.exec` on `R₂.handlePreP` for every
`G₁` query with full Catch-C `[]` abort, `true :: chBits` pause, `false :: respBits` resume, and
`qFuel₁ = 0` fuel-zero handling. -/
theorem FlatCliStage1Env.exec {ιG1 ιT2 ιOut : Type}
    {G₁ : OracleSpec ιG1} {T₂ : OracleSpec ιT2} {spec_out : OracleSpec ιOut}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1 nChMax n_sess
      T₁ qG_max tR1Rem qP1Rem qG1Rem wP1Rem tR2Rem qP2Rem wP2Rem wP2Cap qP1Cap : ℕ}
    {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {abortPC dPC faultPC : ℕ} {preRets postRets : List ℕ}
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
    {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
    {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool}
    {kindOf1 : G₁.Domain → Fin K₁}
    {r1QRouterPC uR2PrePC preAbortChkPC preExitPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC
      hybRetPC r2DispIdxPC r1DispIdxPC r1FuelZeroPC extractCtxPC abortStage1PC : ℕ}
    {r2DispPCs r1DispPCs : List ℕ}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    (E : FlatCliStage1Env G₁ T₂ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
      nChMax n_sess wP2Cap qP1Cap ansG1 ansSess qPredSess ansOut mode clsP p abortPC dPC faultPC
      preRets postRets HE R₁ hr₁ R₂ hr₂ ws₂ kindOf1 r1QRouterPC uR2PrePC preAbortChkPC preExitPC
      r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
      r1FuelZeroPC extractCtxPC abortStage1PC r2DispPCs r1DispPCs InvPre InvPaused)
    (g1KindOK : Fin K₁ → Prop)
    (phIdx : Fin 3) (unitR1PC exitR1PC : ℕ) (p₁ : RAMProgram R₁.r)
    (hR1DispAt : r1DispPCs[phIdx.val]'(by have := E.hR1DispLen; omega) = relocCallDispPC2 unitR1PC p₁)
    (hR1SitesFit : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hR1DispLe : advDispFuel (advQuerySitesAux 0 p₁).length ≤ flatCliDispR1 R₁)
    (hProgR1 : ProgAt p unitR1PC
      (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
        unitR1PC r1QRouterPC exitR1PC faultPC p₁))
    -- Continuations & budget
    {α β : Type} (tReserve : ℕ) (hResCh : 11 * (nChMax / w) ≤ tReserve)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (K_err : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_out : α → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg R₁.r → ℕ →
      Fin R₁.r → Fin R₁.r → Fin R₁.r → Fin R₁.r → ℕ →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (onFuelZero : RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (onAbort : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1Rem ∧ qP ≤ qP1Rem ∧ qG ≤ qG1Rem ∧ qG ≤ qG_max ∧ wP ≤ wP1Rem)
    (hqP1RemLe : qP1Rem ≤ qP1Cap) (hwP2RemLe : wP2Rem ≤ wP2Cap)
    -- Initial state
    (snap₁ : RAMSnapshot R₁.r) (inBits₁ : List Bool) (c₀ : RAMCfg R₁.r)
    (hLoad₁ : ramLoad w snap₁ inBits₁ = some c₀)
    (hFitsSnap₁ : RAMDataFits w snap₁.data)
    (hHalts₁ : ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
      post₁ T₁ 0 0 0 c₀)
    (hCanon₁ : ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
      (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) T₁ c₀)
    (qFuel₁ : ℕ) (rem₁_start : Fin K₁ → ℕ) (snap₂ : RAMSnapshot R₂.r)
    (hRemStart : ∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_start k₁)
    (hInvPre0 : InvPre qFuel₁ rem₁_start tR2Rem qP2Rem wP2Rem snap₂)
    (hFitsSnap₂ : RAMDataFits w snap₂.data)
    (hFitFuel₁ : Fits w qFuel₁)
    (cap0 cap1 : ℕ) (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGIn : GlobalStateInv w c_in) (hpcIn : c_in.pc = unitR1PC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk1In : c_in.data.regs fcBank1 = bankSz w)
    (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hF1PIn : c_in.data.regs fcFuel1P = qFuel₁)
    (hPh1In : c_in.data.regs fcR1SavePh = phIdx.val)
    (hR1In : ∀ i : Fin R₁.r, c_in.data.regs (embFlatR1 hr₁ i) = c₀.data.regs i)
    (hMem1In : ∀ u < bankSz w, c_in.data.mem (bankSz w + u) = c₀.data.mem u)
    (hR2In : ∀ i : Fin R₂.r, c_in.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = snap₂.data.mem u)
    (hTimeIn : c_in.time +
      (2 * tR1Rem + flatCliPrimStepCost1 callerBase R₁ * qP1Rem +
        flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1Rem + 12 * wP1Rem) +
      (2 * tR2Rem + flatCliPrimStepCost2 callerBase R₂ * qP2Rem + 12 * wP2Rem) +
      tReserve + 20 ≤ maxTime)
    -- 4 exit callbacks
    (hOnPause : ∀ (g1q : G₁.Domain) (chBits : List Bool) (ctx : PrefixCtx) (remCtx : List Bool)
        (snap₂' : RAMSnapshot R₂.r) (c_R1 : RAMCfg R₁.r) (fuelR1 : ℕ)
        (ptr1 len1 outR1 outLen1 : Fin R₁.r) (k1 : ℕ)
        (rem₁' : Fin K₁ → ℕ) (qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' : ℕ)
        (c_pe : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      chBits.length ≤ nChMax →
      BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remCtx) →
      c_R1.time ≤ tR1Rem → qP1_u ≤ qP1Rem → qG1_u + 1 ≤ qG1Rem → wP1_u ≤ wP1Rem →
      tR2' ≤ tR2Rem → qP2' ≤ qP2Rem → wP2' ≤ wP2Rem →
      InvPaused g1q rem₁' tR2' qP2' wP2' snap₂' →
      RAMDataFits w snap₂'.data →
      RAMDataFits w c_R1.data →
      FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
        g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP1_u qG1_u wP1_u rem₁_start rem₁' post₁ →
      (∃ hk : k1 < (advQuerySitesAux 0 p₁).length,
        (advQuerySitesAux 0 p₁)[k1]'hk = (c_R1.pc, ptr1, len1, outR1, outLen1)) →
      p₁[c_R1.pc]? = some (.query ptr1 len1 outR1 outLen1) →
      c_R1.data.regs len1 = (BitCodec.encode g1q).length + 1 →
      (BitCodec.encode g1q).length ≤ n_1 →
      c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) ≤ T₁ →
      c_R1.queries + 1 ≤ T₁ →
      Fits w (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) →
      (∀ x ∈ Finset.Ico (c_R1.data.regs ptr1)
        (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)), x < bankSz w) →
      GlobalStateInv w c_pe →
      c_pe.pc = extractCtxPC →
      c_pe.data.regs (capReg 0) = cap0' →
      c_pe.data.regs (capReg 1) = cap1 →
      c_pe.data.regs fcPaused = 1 →
      c_pe.data.regs fcR1SaveOut = bankSz w + c_R1.data.regs outR1 →
      c_pe.data.regs fcR1SaveRet = k1 →
      c_pe.data.regs fcR1SaveQLen = c_R1.data.regs len1 →
      c_pe.data.regs regAPtr = flatSlot w slotWords 3 →
      c_pe.data.regs regALen = chBits.length →
      unpackWords w c_pe.data.mem (flatSlot w slotWords 3) chBits.length = chBits →
      unpackWords w c_pe.data.mem (flatSlot w slotWords 2) (c_R1.data.regs len1) =
        true :: BitCodec.encode g1q →
      (∀ i : Fin R₁.r, c_pe.data.regs (embFlatR1 hr₁ i) = c_R1.data.regs i) →
      (∀ u < bankSz w, c_pe.data.mem (bankSz w + u) = c_R1.data.mem u) →
      (∀ i : Fin R₂.r, c_pe.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i) →
      (∀ u < bankSz w, c_pe.data.mem (2 * bankSz w + u) = snap₂'.data.mem u) →
      (∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → rg ≠ fcPaused → c_pe.data.regs rg = c_in.data.regs rg) →
      (∀ a, FlatCliR1MemFrame w slotWords a → c_pe.data.mem a = c_in.data.mem a) →
      c_pe.queries = c_in.queries + qP1_u + (qP2Rem - qP2') →
      c_pe.time +
        (2 * (tR1Rem - c_R1.time) + flatCliPrimStepCost1 callerBase R₁ * (qP1Rem - qP1_u) +
          flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1Rem - (qG1_u + 1)) + 12 * (wP1Rem - wP1_u)) +
        (2 * tR2' + flatCliPrimStepCost2 callerBase R₂ * qP2' + 12 * wP2') +
        tReserve ≤ maxTime + 11 * (nChMax / w) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_pe))
        (foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (onPause g1q chBits snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1))
          ()))
    (hOnFuelZero : ∀ (snap₂' : RAMSnapshot R₂.r) (rem₁' : Fin K₁ → ℕ)
        (qP1_u tR2' qP2' wP2' cap0' : ℕ) (c_fz : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      qP1_u ≤ qP1Rem → tR2' ≤ tR2Rem → qP2' ≤ qP2Rem → wP2' ≤ wP2Rem →
      InvPre 0 rem₁' tR2' qP2' wP2' snap₂' →
      RAMDataFits w snap₂'.data →
      GlobalStateInv w c_fz →
      c_fz.pc = r1FuelZeroPC →
      c_fz.data.regs (capReg 0) = cap0' →
      c_fz.data.regs (capReg 1) = cap1 →
      (∀ i : Fin R₂.r, c_fz.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i) →
      (∀ u < bankSz w, c_fz.data.mem (2 * bankSz w + u) = snap₂'.data.mem u) →
      (∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_fz.data.regs rg = c_in.data.regs rg) →
      (∀ a, FlatCliR1MemFrame w slotWords a → c_fz.data.mem a = c_in.data.mem a) →
      c_fz.queries = c_in.queries + qP1_u + (qP2Rem - qP2') →
      c_fz.time + (2 * tR2' + flatCliPrimStepCost2 callerBase R₂ * qP2' + 12 * wP2') +
        tReserve + 20 ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_fz))
        (foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (onFuelZero snap₂'))
          ()))
    (hOnAbort : ∀ (qP1_u qP2_u cap0' : ℕ) (c_ab : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      qP1_u ≤ qP1Rem → qP2_u ≤ qP2Rem →
      GlobalStateInv w c_ab →
      c_ab.pc = abortStage1PC →
      c_ab.data.regs (capReg 0) = cap0' →
      c_ab.data.regs (capReg 1) = cap1 →
      (∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_ab.data.regs rg = c_in.data.regs rg) →
      (∀ a, FlatCliR1MemFrame w slotWords a → c_ab.data.mem a = c_in.data.mem a) →
      c_ab.queries = c_in.queries + qP1_u + qP2_u →
      c_ab.time + tReserve + 20 ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_ab))
        (foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            onAbort)
          ()))
    (hOnHalt : ∀ (outBits : List Bool) (c₀' : RAMCfg R₁.r) (qFuel₁' : ℕ) (snap₂' : RAMSnapshot R₂.r)
        (rem₁' : Fin K₁ → ℕ) (tU1 qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' : ℕ)
        (c_ex : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      post₁ outBits ⟨c₀'.data, c₀'.touched⟩ tU1 qP1_u qG1_u wP1_u →
      RAMDataFits w c₀'.data →
      RAMDataFits w snap₂'.data →
      tU1 ≤ tR1Rem → qP1_u ≤ qP1Rem → qG1_u ≤ qG1Rem → qG1_u ≤ qG_max → wP1_u ≤ wP1Rem →
      tR2' ≤ tR2Rem → qP2' ≤ qP2Rem → wP2' ≤ wP2Rem →
      qFuel₁' ≤ qFuel₁ →
      RemDecN g1KindOK qG1_u rem₁_start rem₁' →
      InvPre qFuel₁' rem₁' tR2' qP2' wP2' snap₂' →
      GlobalStateInv w c_ex →
      c_ex.pc = exitR1PC →
      c_ex.data.regs (capReg 0) = cap0' →
      c_ex.data.regs (capReg 1) = cap1 →
      c_ex.data.regs fcFuel1P = qFuel₁' →
      c_ex.data.regs regALen = outBits.length →
      bankSz w ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ 2 * bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin R₁.r, c_ex.data.regs (embFlatR1 hr₁ i) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (bankSz w + u) = c₀'.data.mem u) →
      (∀ i : Fin R₂.r, c_ex.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (2 * bankSz w + u) = snap₂'.data.mem u) →
      (∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_ex.data.regs rg = c_in.data.regs rg) →
      (∀ a, FlatCliR1MemFrame w slotWords a → c_ex.data.mem a = c_in.data.mem a) →
      c_ex.queries = c_in.queries + qP1_u + (qP2Rem - qP2') →
      c_ex.time +
        (2 * (tR1Rem - tU1) + flatCliPrimStepCost1 callerBase R₁ * (qP1Rem - qP1_u) +
          flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1Rem - qG1_u) + 12 * (wP1Rem - wP1_u)) +
        (2 * tR2' + flatCliPrimStepCost2 callerBase R₂ * qP2' + 12 * wP2') +
        tReserve + 14 ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_ex))
        (foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (onHalt outBits c₀' qFuel₁' snap₂'))
          ())) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_in))
      (foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂
            (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
            onPause onFuelZero onAbort onHalt T₁ c₀ qFuel₁ snap₂))
        ()) := by
  let E2 := E.toR2Env
  rcases E with ⟨G_geom, hMode, hLawMPrim, hLawG1, hShortNEMPrim, hShortNEG1, hShortNESess,
    hMPrimFit, hAnsG1Le, hSlotG1, hSlotCh, hBankG1, hFitG1, hFitCh, hPreSitesFit, hPreDispLe,
    hPreLen, hCallerFit, H, hR2PreEq, hPreExEq, hPrimEq, hHybEq, hR2DispEq, hR1DispEq,
    hR2DispLen, hR2Disp1, hR1DispLen, hProgRouter, hProgR2Pre, hpAbChk, hProgPreEx, hProgGameRet,
    hProgR1Prim, hProgPrim, hR2PreSpec⟩
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  have hFits0 : RAMDataFits w c₀.data := ramDataFits_ramLoad hFitsSnap₁ hLoad₁
  obtain ⟨hC0pc, hC0t, _, _, _⟩ := flatRamLoad_props hLoad₁
  have hNE1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1) :=
    shortAnsNonemptyAt_sum hShortNEMPrim hShortNEG1
  have hPostB4 : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1Rem ∧ qP ≤ qP1Rem ∧ qG ≤ qG1Rem ∧ wP ≤ wP1Rem := fun o sn tU qP qG wP hp => by
    obtain ⟨h1, h2, h3, _, h5⟩ := hPostB o sn tU qP qG wP hp
    exact ⟨h1, h2, h3, h5⟩
  have hPostB_qG : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1Rem ∧ qP ≤ qP1Rem ∧ qG ≤ qG_max ∧ wP ≤ wP1Rem := fun o sn tU qP qG wP hp => by
    obtain ⟨h1, h2, _, h4, h5⟩ := hPostB o sn tU qP qG wP hp
    exact ⟨h1, h2, h4, h5⟩
  have hCallerLt : callerBase < (preRets ++ [primCallPC + 1 + 34] ++ postRets).length := by
    simp [hPreLen]
  have hRetTarget : (preRets ++ [primCallPC + 1 + 34] ++ postRets)[callerBase]'hCallerLt =
      primCallPC + 1 + 34 := by
    rw [List.getElem_append_left (by simp [hPreLen] : callerBase < (preRets ++ [primCallPC + 1 + 34]).length),
      List.getElem_append_right (by omega : preRets.length ≤ callerBase)]
    simp [hPreLen]
  -- Split `hProgPrim` into its 5 sub-blocks (for both `R₁` MPrim and `R₂` MPrim!)
  obtain ⟨hPPrimR2, hPR1Idx0⟩ := ProgAt.split_append hProgPrim
  obtain ⟨hP02, hPR2Idx0⟩ := ProgAt.split_append hPPrimR2
  obtain ⟨hP01, hPBr0⟩ := ProgAt.split_append hP02
  obtain ⟨hPSet, hPHyb0⟩ := ProgAt.split_append hP01
  have hPHyb : ProgAt p (primCallPC + 1)
      (flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC) := by
    simpa [hPrimEq, Nat.add_assoc] using hPHyb0
  have hPBr : ProgAt p hybRetPC [.branch (.eq fcHybOwner regZero) r1DispIdxPC] := by
    simpa [hPrimEq, hHybEq, flatHybCallCode_length, Nat.add_assoc] using hPBr0
  have hPR1Idx : ProgAt p r1DispIdxPC (idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC) := by
    have hL : (([.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase] :
          RAMProgram (linkRegs rChain (flatRShift + r_A))) ++
        flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC ++
        [RAMInstr.branch (.eq fcHybOwner regZero) r1DispIdxPC] ++
        idxTableCode fcR2SavePh regTmp1 0 r2DispPCs faultPC).length = 78 := by
      simp [flatHybCallCode_length, idxTableCode_length, hR2DispLen]
    simpa [hL, hPrimEq, hHybEq, hR2DispEq, hR1DispEq, hR2DispLen, Nat.add_assoc] using hPR1Idx0
  have hHubNotT1 : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      IsHubSavedReg hrChain 0 rg → rg ≠ regTmp1 := fun rg hH hEq => by subst hEq; exact hH (by simp)
  have hFrNotQ : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      IsHubSavedReg hrChain 0 rg → rg ≠ regAPtr → rg ≠ regRetIdx →
      rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) := fun rg hH hAP hRI => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hAP, fun h => hH (by subst h; simp), fun h => hH (by subst h; simp), hRI, hHubNotT1 rg hH⟩
  have hFrNotPe : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      FlatCliR1RegFrame hr₁ hr₂ rg → rg ≠ fcPaused →
      rg ∉ ([fcPaused, regAPtr, regALen, regOutPtr, regOutLen, regStage, regSrcB, regPaused,
        regCur, regTmp1, regTmp2, regTmp3] : List _) := fun rg hFr hNeP => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hNeP, hFr.2.1, fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp),
      fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp),
      fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp),
      fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp)⟩
  have hFrNotB1 : ∀ a, FlatCliR1MemFrame w slotWords a → a < bankSz w ∨ bankSz w + bankSz w ≤ a := fun a ha => by
    rcases ha with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | h1 <;> [left; right; right; right] <;> unfold hubBuf2Addr at * <;> omega
  have hFrNotS3 : ∀ a, FlatCliR1MemFrame w slotWords a → a < flatSlot w slotWords 3 ∨ 4 * bankSz w ≤ a := fun a ha => by
    rcases ha with h1 | ⟨_, h2⟩ | ⟨h1, _⟩ | h1
    · left; have := flatSlot_ge_three_bank w slotWords 3; omega
    · left; unfold flatSlot at h2 ⊢; omega
    · right; exact h1
    · right; unfold hubBuf2Addr at h1; omega
  let σ := (Fin K₁ → ℕ) × ℕ × ℕ × ℕ
  let Inv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → σ →
      RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop :=
    fun tU qP qG wP c0 c1 qF1 snap2 st c_L =>
      let rem1 := st.1; let tR2 := st.2.1; let qP2 := st.2.2.1; let wP2 := st.2.2.2
      qF1 ≤ qFuel₁ ∧ tR2 ≤ tR2Rem ∧ qP2 ≤ qP2Rem ∧ wP2 ≤ wP2Rem ∧
      RemDecN g1KindOK qG rem₁_start rem1 ∧ InvPre qF1 rem1 tR2 qP2 wP2 snap2 ∧ RAMDataFits w snap2.data ∧
      c_L.data.regs regZero = 0 ∧ c_L.data.regs regOne = 1 ∧ c_L.data.regs regW = w ∧
      (∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) → c_L.data.mem a < 2 ^ w) ∧
      (∀ a ∈ c_L.touched, a < 15 * bankSz w) ∧
      (∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))) ∧
      c_L.data.regs (capReg 0) = c0 ∧ c_L.data.regs (capReg 1) = c1 ∧ c1 = cap1 ∧
      c_L.data.regs fcBank1 = bankSz w ∧ c_L.data.regs fcBank2 = 2 * bankSz w ∧
      c_L.data.regs fcFuel1P = qF1 ∧ c_L.data.regs fcR1SavePh = phIdx.val ∧
      (∀ i : Fin R₂.r, c_L.data.regs (embFlatR2 hr₂ i) = snap2.data.regs i) ∧
      (∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap2.data.mem u) ∧
      (∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_L.data.regs rg = c_in.data.regs rg) ∧
      (∀ a, FlatCliR1MemFrame w slotWords a → c_L.data.mem a = c_in.data.mem a) ∧
      c_L.queries = c_in.queries + qP + (qP2Rem - qP2) ∧
      c_L.time +
        (2 * (tR1Rem - tU) + flatCliPrimStepCost1 callerBase R₁ * (qP1Rem - qP) +
          flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1Rem - qG) + 12 * (wP1Rem - wP)) +
        (2 * tR2 + flatCliPrimStepCost2 callerBase R₂ * qP2 + 12 * wP2) +
        tReserve + 20 ≤ maxTime
  refine relocCallUnit2A_exec_cliStage1 (G₁ := G₁) (spec_out := spec_out) (Pt := Pt) (ℓ := ℓ)
    (T₀ := T₁) (Q₀ := T₁) (Sp₀ := bankSz w) (maxTime := maxTime)
    (ansG1 := ansG1) (ansSess := ansSess) (ansOut := ansOut) (clsP := clsP)
    (embFlatR1 hr₁) (embFlatR1_injective hr₁) (embFlatR1_ne_sys hr₁)
    fcBank1 (bankSz w) (bankSz w) unitR1PC r1QRouterPC exitR1PC faultPC p₁
    (qBufOK := flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) (post₀ := post₁)
    R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
    onPause onFuelZero onAbort onHalt HE.simMPrim K_err K_out Inv Rel_final
    hw1 (by omega) (by unfold Fits; omega) (by unfold Fits; omega) hR1SitesFit hProgR1
    (fun hI _ => by obtain ⟨_, _, _, _, _, _, _, hZ, _, _, _, _, _, _, _, _, hBk1, _, _, _, _, _, _, _, _, hT⟩ := hI; exact ⟨hZ, hBk1, by omega⟩)
    (fun hI ⟨f', c₀', htEq, hH'⟩ ht2 hq htc hFrR hFrM => by
      obtain ⟨hFLe, hTR2, hQP2, hWP2, hDecN, hIP, hFS2, hZ, hO, hW, hMF, hTc, hCF, hC0, hC1, hc1Eq,
        hBk1, hBk2, hF1P, hPh1, hR2, hM2, hFr0, hMem0, hQ0, hT0⟩ := hI
      obtain ⟨htLe, _, _, _⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hH'; rw [htEq] at htLe
      refine ⟨hFLe, hTR2, hQP2, hWP2, hDecN, hIP, hFS2,
        (hFrR _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hZ,
        (hFrR _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hO,
        (hFrR _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hW,
        fun a ha => by rw [hFrM a (by omega)]; exact hMF a ha,
        fun a ha => by have h1 := htc ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1; rcases h1 with h0 | hB; exact hTc a h0; omega,
        fun cls => by rw [hFrR _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))]; exact hCF cls,
        (hFrR _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hC0,
        (hFrR _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hC1, hc1Eq,
        (hFrR _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hBk1,
        (hFrR _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hBk2,
        (hFrR _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hF1P,
        (hFrR _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hPh1,
        fun i => (hFrR _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans (hR2 i),
        fun u hu => (hFrM (2 * bankSz w + u) (by omega)).trans (hM2 u hu),
        fun rg hFr => (hFrR rg (hHubNotT1 rg hFr.1) hFr.2.2.2.2.1).trans (hFr0 rg hFr),
        fun a ha => (hFrM a (hFrNotB1 a ha)).trans (hMem0 a ha),
        by rw [hq]; exact hQ0, by omega⟩)
    -- hQueryPrim
    (fun tU qP qG wP cap0' cap1' qF1 snap2 st c₀ c_q ptr len outR outLen k hk pq rem K_after
      hFitsC0 hSite hpcQ0 hTimeEq hPreT hQA hDec hQBuf hIco hAnsAll hpcQ hZQ hALQ hAPGe hAPEnd
      hUnpQ hAOQ hRTQ hRegsQ hMemQ ⟨c_pre, hInvP, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ hKAfter => by
      obtain ⟨hFLe, hTR2, hQP2, hWP2, hDecN, hIP, hFS2, hZ, hO, hW, hMF, hTc, hCF, hC0, hC1, hc1Eq,
        hBk1, hBk2, hF1P, hPh1, hR2, hM2, hFr0, hMem0, hQ0, hT0⟩ := hInvP
      rcases hc1Eq.symm with rfl
      have hRawEq : unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) =
          BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain) :=
        decode_flatR1QBufOK hLawMPrim hLawG1 hQBuf hDec
      have hQLenEq : c₀.data.regs len = (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)).length := by
        have h1 := unpackWords_length hw0 c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len); rw [hRawEq] at h1; exact h1.symm
      obtain ⟨a₀, ha₀⟩ := hShortNEMPrim pq
      obtain ⟨_, _, hIco0, f₀, hH₀⟩ := hAnsAll ⟨a₀, ha₀⟩
      obtain ⟨htLe₀, hqPLe₀, _, hwPLe₀⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hH₀
      dsimp only at htLe₀ hwPLe₀ hIco0
      obtain ⟨hFitQ, hBankQ, hAnsFit⟩ := hMPrimFit pq (Or.inr (by omega))
      have hPrim1Def : flatCliPrimStepCost1 callerBase R₁ = 110 + 2 * callerBase + 2 * flatCliDispR1 R₁ := rfl
      have hMulP : flatCliPrimStepCost1 callerBase R₁ * (qP1Rem - qP) =
          flatCliPrimStepCost1 callerBase R₁ + flatCliPrimStepCost1 callerBase R₁ * (qP1Rem - (qP + 1)) := by
        have hEq : qP1Rem - qP = 1 + (qP1Rem - (qP + 1)) := by omega
        rw [hEq, Nat.mul_add, Nat.mul_one]
      have hG_q : GlobalStateInv w c_q :=
        flatBank_mkGInv hFitsC0.2 hMemQ hZQ
          ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hO)
          ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hW)
          (fun a ha => by rw [hmemQ]; exact hMF a (by omega))
          (by rw [htcQ]; exact hTc)
          (fun cls => by rw [hFrQ _ (reg_not_mem_of_val (by fspc1b_val))]; exact hCF cls)
      intro hQB0 hQB1
      have ⟨hCapPos, hQBNext⟩ := HE.hSimQB pq K_after cap0' cap1 hQB0 hQB1
      obtain ⟨nextD, hSimD, hSpecD⟩ := flatR1MPrim_step (G₁ := G₁) (spec_out := spec_out)
        (maxTime := maxTime) HE G_geom hMode hCallerLt hRetTarget hCallerFit H hProgRouter
        hProgR1Prim (by change p[primCallPC]? = _; rw [hPrimEq]; exact hPSet 1 (by simp))
        hPHyb (by simpa using hPBr 0 (by simp)) hPR1Idx phIdx hR1DispLen hR1DispAt pq rem c_q
        hG_q hpcQ ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hC0) hCapPos
        ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hPh1)
        hALQ (by omega) (by rw [hUnpQ, hRawEq]; rfl) (by rw [hUnpQ]; exact hDec) hAOQ hRTQ
        hMemQ (flatOutR_lt_of_ico_cons hw0 hIco0) (by rw [hQLenEq, mprim_inl_len_eq]; exact hFitQ)
        (by rw [hQLenEq, mprim_inl_len_eq]; exact hBankQ) (by omega)
        (fun a ha => by
          obtain ⟨_, _, hIcoOut, f1, hH1⟩ := hAnsAll ⟨a, ha⟩
          obtain ⟨ht1, hqP1, _, hwP1⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hH1
          dsimp only at ht1 hwP1 hIcoOut
          obtain ⟨hFA1, hBA1⟩ := hAnsFit a ha
          exact ⟨by simpa [mprim_sigma_inl_eq] using hFA1, by simpa [mprim_sigma_inl_eq] using hBA1, hIcoOut, by omega⟩)
      rw [hSimD]
      refine (CoupPure.refl _).bind fun ans _ hEq => ?_
      subst hEq
      obtain ⟨hG_d, hpc_d, hOL_d, hRT_d, hC0_d, hPh_d, hMem1_d, hMemOut_d, hFrD, hQ_d, ht_d⟩ := hSpecD ans
      obtain ⟨_, _, _, f1, hH1⟩ := hAnsAll ans
      obtain ⟨ht1, hqP1, _, hwP1⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hH1
      dsimp only at ht1 hwP1
      refine hKAfter ans (nextD ans) hpc_d hOL_d hRT_d
        (fun i => (hFrD _ (isHubSavedReg_fA hrChain 0 _) (reg_ne_of_val (by fspc1b_val))
          (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans (hRegsQ i))
        hMem1_d (by omega)
        (fun c_after hpcA hMemA hQA' hTcA htA hOutLenA hFrA => by
          have hFrA_ne : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
              rg ≠ regTmp1 → (∀ i : Fin R₁.r, rg ≠ embFlatR1 hr₁ i) →
              c_after.data.regs rg = (nextD ans).data.regs rg := fun rg h1 h2 => hFrA rg h1 (h2 outLen)
          refine ⟨hFLe, hTR2, hQP2, hWP2, hDecN, hIP, hFS2,
            (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hG_d.hZero,
            (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hG_d.hOne,
            (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hG_d.hW,
            fun a _ => by rw [hMemA]; exact hG_d.hMemFits a,
            by rw [hTcA]; exact hG_d.hTouched,
            fun cls => by rw [hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))]; exact hG_d.hCapsFit cls,
            (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hC0_d,
            (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans
              ((hFrD _ (isHubSavedReg_otherCap hrChain (by decide)) (reg_ne_of_val (by fspc1b_val))
                (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans
                ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hC1)), rfl,
            (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans
              ((hFrD _ (isHubSavedReg_flatCtrl 0 5 (by decide)) (reg_ne_of_val (by fspc1b_val))
                (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans
                ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hBk1)),
            (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans
              ((hFrD _ (isHubSavedReg_flatCtrl 0 6 (by decide)) (reg_ne_of_val (by fspc1b_val))
                (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans
                ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hBk2)),
            (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans
              ((hFrD _ (isHubSavedReg_flatCtrl 0 8 (by decide)) (reg_ne_of_val (by fspc1b_val))
                (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans
                ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hF1P)),
            (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hPh_d,
            fun i => (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans
              ((hFrD _ (isHubSavedReg_fA hrChain 0 _) (reg_ne_of_val (by fspc1b_val))
                (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans
                ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans (hR2 i))),
            fun u hu => by rw [hMemA, hMemOut_d (2 * bankSz w + u) (Or.inr (by omega)) (Or.inl (by unfold hubBuf1Addr; omega)), hmemQ]; exact hM2 u hu,
            fun rg hFr => (hFrA_ne rg (hHubNotT1 rg hFr.1) hFr.2.2.2.2.1).trans
              ((hFrD rg hFr.1 hFr.2.2.2.2.2.2.1 hFr.2.2.2.2.2.2.2.1 hFr.2.2.2.1).trans
                ((hFrQ rg (hFrNotQ rg hFr.1 hFr.2.1 hFr.2.2.1)).trans (hFr0 rg hFr))),
            fun a ha => by
              rw [hMemA, hMemOut_d a (Or.imp_right (by omega) (hFrNotB1 a ha))
                (by rcases ha with h1 | ⟨_, h2⟩ | ⟨_, h2⟩ | h1
                    · left; unfold hubBuf1Addr; omega
                    · left; have := flatSlot_end_le_four_bank G_geom (s := 2) (by decide); unfold hubBuf1Addr; omega
                    · left; exact h2
                    · right; exact h1), hmemQ]
              exact hMem0 a ha,
            by rw [hQA', hQ_d, hqQ, hQ0]; omega, by omega⟩)
        (hQBNext ans).1 (hQBNext ans).2)
    -- hQueryGame
    (fun tU qP qG wP cap0' cap1' qF1 snap2 st c₀ c_q f ptr len outR outLen k hk g1q rem
      hFitsC0 hSite hpcQ0 hTimeEq hPreT hQA hFitQ hDec hQBuf hIco hAnsAll hpcQ hZQ hALQ hAPGe hAPEnd
      hUnpQ hAOQ hRTQ hRegsQ hMemQ ⟨c_pre, hInvP, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ hResume => by
      obtain ⟨hFLe, hTR2, hQP2, hWP2, hDecN, hIP, hFS2, hZ, hO, hW, hMF, hTc, hCF, hC0, hC1, hc1Eq,
        hBk1, hBk2, hF1P, hPh1, hR2, hM2, hFr0, hMem0, hQ0, hT0⟩ := hInvP
      rcases hc1Eq.symm with rfl
      obtain ⟨hKind1, hLenG1, hRawLen, hRawEq⟩ := decode_flatR1QBufOK hLawMPrim hLawG1 hQBuf hDec
      obtain ⟨a₁, ha₁⟩ := hShortNEG1 g1q
      obtain ⟨_, _, _, hIcoA1, hHA1, _⟩ := hAnsAll ⟨a₁, ha₁⟩
      obtain ⟨htA1, hqPA1, hqGA1, hwPA1⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hHA1
      obtain ⟨_, _, hqGMaxA1, _⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB_qG hHA1
      dsimp only at htA1 hIcoA1
      have hG1CostDef : flatCliR1G1StepCost w n_1 nAns_1 R₁ =
          160 + 63 * n_1 + 21 * nAns_1 + 11 * (n_1 / w) + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁ := rfl
      have hMulG1 : flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1Rem - qG) =
          flatCliR1G1StepCost w n_1 nAns_1 R₁ + flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1Rem - (qG + 1)) := by
        have hEq : qG1Rem - qG = 1 + (qG1Rem - (qG + 1)) := by omega
        rw [hEq, Nat.mul_add, Nat.mul_one]
      have hUnpQCons : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
          true :: BitCodec.encode g1q := by rw [hUnpQ, hRawEq]; rfl
      have hG_q : GlobalStateInv w c_q :=
        flatBank_mkGInv hFitsC0.2 hMemQ hZQ
          ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hO)
          ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hW)
          (fun a ha => by rw [hmemQ]; exact hMF a (by omega))
          (by rw [htcQ]; exact hTc)
          (fun cls => by rw [hFrQ _ (reg_not_mem_of_val (by fspc1b_val))]; exact hCF cls)
      have hAPtrLt : c_q.data.regs regAPtr < 15 * bankSz w := by
        have hW1 : 1 ≤ wordsFor w (c_q.data.regs regALen) := by rw [hALQ, hRawLen, wordsFor_succ hw0]; exact Nat.succ_pos _
        omega
      cases qF1 with
      | zero =>
          dsimp only
          obtain ⟨c_fz, eFz, hG_fz, hpc_fz, hmem_fz, hq_fz, ht_fz, hFr_fz⟩ :=
            flatR1GameQCode_exec_fuelZero (spec := spec_out) (maxTime := maxTime) G_geom
              (reg_ne_of_val (by fspc1b_val)) hProgRouter (BitCodec.encode g1q) c_q hG_q hpcQ hUnpQCons hAPtrLt
              ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hF1P) (by omega)
          rw [eFz]
          exact hOnFuelZero snap2 st.1 qP st.2.1 st.2.2.1 st.2.2.2 cap0' c_fz
            hqPA1 hTR2 hQP2 hWP2 hIP hFS2 hG_fz hpc_fz
            ((hFr_fz _ (reg_ne_of_val (by fspc1b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hC0))
            ((hFr_fz _ (reg_ne_of_val (by fspc1b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hC1))
            (fun i => (hFr_fz _ (reg_ne_of_val (by fspc1b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans (hR2 i)))
            (fun u hu => by rw [hmem_fz, hmemQ]; exact hM2 u hu)
            (fun rg hFr => (hFr_fz rg (hHubNotT1 rg hFr.1)).trans ((hFrQ rg (hFrNotQ rg hFr.1 hFr.2.1 hFr.2.2.1)).trans (hFr0 rg hFr)))
            (fun a ha => by rw [hmem_fz, hmemQ]; exact hMem0 a ha)
            (by rw [hq_fz, hqQ, hQ0]) (by omega)
      | succ qF1' =>
          dsimp only
          have hFitF1' : Fits w qF1' := by unfold Fits at hFitFuel₁ ⊢; omega
          have hQLenSlot : wordsFor w (c_q.data.regs regALen) ≤ slotWords := by
            rw [hALQ, hRawLen]; exact (wordsFor_mono w (n₂ := n_1 + nAns_1 + 2) (by omega)).trans hSlotG1
          have hQLenBank : 1 + wordsFor w (BitCodec.encode g1q).length ≤ bankSz w :=
            le_trans (Nat.add_le_add_left (wordsFor_mono w hLenG1) 1) hBankG1
          have hFitQLen : Fits w (c_q.data.regs regALen) := by rw [hALQ, hRawLen]; unfold Fits at hFitG1 ⊢; omega
          have hDivG1 : (BitCodec.encode g1q).length / w ≤ n_1 / w := Nat.div_le_div_right hLenG1
          obtain ⟨c_rq, eRq, hG_rq, hpc_rq, hF1_rq, hSO_rq, hSR_rq, hSL_rq, hPh2_rq, hmem_rq, hq_rq, ht_rq, hFrRqAll⟩ :=
            flatR1GameQCode_exec_pos (spec := spec_out) (maxTime := maxTime) (fuel := qF1')
              G_geom (fun k hk => flatCtrl_ne_sys 8 (by decide) k hk)
              ⟨reg_ne_of_val (by fspc1b_val), reg_ne_of_val (by fspc1b_val), reg_ne_of_val (by fspc1b_val), reg_ne_of_val (by fspc1b_val)⟩
              hProgRouter (BitCodec.encode g1q) c_q hG_q hpcQ
              ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hF1P) hFitF1' hFit1
              hUnpQCons (by omega) hQLenSlot hQLenBank hFitQLen (by omega)
          have hOutLt : c₀.data.regs outR < bankSz w := flatOutR_lt_of_ico_cons hw0 hIcoA1
          have hSO_eq : c_rq.data.regs fcR1SaveOut = bankSz w + c₀.data.regs outR := by rw [hSO_rq, hAOQ]; simp only [hOutLt, ↓reduceIte]
          have hRemPos : 0 < st.1 (kindOf1 g1q) := remDecN_pos hRemStart hDecN (by omega) hKind1
          obtain ⟨⟨c₀_pre, hLoadPre, hHPre⟩, hCPre⟩ := hR2PreSpec qF1' st.1 st.2.1 st.2.2.1 st.2.2.2 snap2 g1q hIP hLenG1 hRemPos
          have hCanonPre := hCPre c₀_pre hLoadPre
          obtain ⟨_, _, _, hRegsC0Pre, hMemC0Pre⟩ := flatRamLoad_props hLoadPre
          obtain ⟨hMem2_rq0, hMem1_rq, hSlot2_rq⟩ :=
            flatR1GameQ_mem_props (mem₂ := snap2.data.mem) hw0 hmem_rq (fun u hu => by rw [hmemQ]; exact hM2 u hu)
          have hMem2_rq : ∀ u < bankSz w, c_rq.data.mem (2 * bankSz w + u) = c₀_pre.data.mem u :=
            fun u hu => (hMem2_rq0 u hu).trans (by rw [hMemC0Pre])
          let tStep₂ := stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q
          rw [eRq, flatEvalRAMPhase_eq_runWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) (p := R₂.handlePreP) (T := tStep₂) hLoadPre,
            bind_assoc, simulateQ_bind, foldSub_bind]
          let contPre : List Bool → RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α :=
            fun outBits snap₂' => match outBits with
            | [] => onAbort
            | true :: chBits => onPause g1q chBits snap₂' c₀ f ptr len outR outLen k
            | false :: respBits =>
                let ans₁ := ws₂.game.decR g1q respBits
                let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ : Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                let ws := packBits w bits
                let c₀' : RAMCfg R₁.r :=
                  { pc := c₀.pc + 1
                    data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
                    time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
                    queries := c₀.queries + 1
                    touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                      Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
                if Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) then
                  if c₀'.time ≤ T₁ then
                    flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂
                      (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR onPause onFuelZero onAbort onHalt f c₀' qF1' snap₂'
                  else onAbort
                else onAbort
          have hFoldCong : ∀ {K₁ K₂ : Option (List Bool × RAMCfg R₂.r) → Unit → OracleComp (unifSpec + specAnsAt spec_out ansOut) β},
              (∀ r s, K₁ r s = K₂ r s) →
              ∀ (oa : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                (Option (List Bool × RAMCfg R₂.r))) (st : Unit),
              foldSub HE.simMPrim (fun _ _ _ => K_err) K₁ oa st = foldSub HE.simMPrim (fun _ _ _ => K_err) K₂ oa st :=
            fun h oa st => congrArg (fun k => foldSub HE.simMPrim (fun _ _ _ => K_err) k oa st) (funext fun r => funext fun s => h r s)
          rw [hFoldCong (K₂ := fun res _ => match res with
            | some (outBits, c₂') =>
                foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
                  (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                    (contPre outBits ⟨c₂'.data, c₂'.touched⟩)) ()
            | none =>
                foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
                  (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) onAbort) ())
            (fun res st' => by cases st'; cases res <;> simp only [pure_bind, contPre])]
          let tResR2 :=
            2 * (tR1Rem - tU) + flatCliPrimStepCost1 callerBase R₁ * (qP1Rem - qP) +
              flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1Rem - (qG + 1)) + 12 * (wP1Rem - wP) +
              tReserve + (85 + 21 * n_1 + 21 * nAns_1 + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁)
          refine E2.exec 1 (by omega) (by decide) uR2PrePC preAbortChkPC R₂.handlePreP hR2Disp1
            hPreSitesFit hPreDispLe hProgR2Pre (tReserve := tResR2) Rel_final K_err
            (fun outBits c₂' =>
              foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                  (contPre outBits ⟨c₂'.data, c₂'.touched⟩)) ())
            (foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_out o)
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) onAbort) ())
            (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (by omega)
            snap2 (BitCodec.encode g1q) c₀_pre hLoadPre hFS2 hHPre hCanonPre cap0' cap1 c_rq
            hG_rq (hpc_rq.trans hR2PreEq.symm)
            ((hFrRqAll _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hC0))
            ((hFrRqAll _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hC1))
            ((hFrRqAll _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hBk2))
            hPh2_rq
            (fun i => (hFrRqAll _ (reg_not_mem_of_val (by fspc1b_val))).trans
              ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hR2 i).trans (by rw [hRegsC0Pre]))))
            hMem2_rq (by dsimp only [tResR2]; omega) ?_
          intro outBits c₂' tU2 qP2_u wP2_u cap0'' c_ex hPostPre hFitsC2' htU2 hqP2_u hwP2_u
            hG_ex hpc_ex hC0_ex hC1_ex hAL_ex hAPGe_ex hAPEnd_ex hUnp_ex hR2_ex hMem2_ex
            hFr_ex hMemOut_ex hQ_ex hTime_ex
          obtain ⟨_, _, _, _, hMatchOut⟩ := hPostPre
          have hFrCtrlPre : ∀ (ci : ℕ) (hci : ci < 32), ci ≠ 0 → ci ≠ 1 →
              c_ex.data.regs (flatCtrl ci hci) = c_rq.data.regs (flatCtrl ci hci) := fun ci hci n0 n1 =>
            hFr_ex (flatCtrl ci hci) (isHubSavedReg_flatCtrl 0 ci hci)
              (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))
              (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))
              (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))
          have hR1Ex : ∀ i : Fin R₁.r, c_ex.data.regs (embFlatR1 hr₁ i) = c₀.data.regs i := fun i =>
            (hFr_ex _ (isHubSavedReg_fA hrChain 0 _) (reg_ne_of_val (by fspc1b_val))
              (fun _ => reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))
              (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))
              (fun _ => reg_ne_of_val (by fspc1b_val))).trans
              ((hFrRqAll _ (reg_not_mem_of_val (by fspc1b_val))).trans (hRegsQ i))
          have hMem1Ex : ∀ u < bankSz w, c_ex.data.mem (bankSz w + u) = c₀.data.mem u := fun u hu => by
            rw [hMemOut_ex (bankSz w + u) (Or.inl (by omega)), hmem_rq,
              writeWords_out _ (2 * bankSz w) _ _ (Or.inl (by omega)),
              writeWords_out _ (flatSlot w slotWords 4) _ _ (Or.inl (by have := flatSlot_ge_three_bank w slotWords 4; omega)),
              writeWords_out _ (flatSlot w slotWords 2) _ _ (Or.inl (by have := flatSlot_ge_three_bank w slotWords 2; omega))]
            exact hMemQ u hu
          have hMemFrEx : ∀ a, FlatCliR1MemFrame w slotWords a → c_ex.data.mem a = c_in.data.mem a := fun a ha => by
            have hOut2 : a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨ hubBuf2Addr w + bankSz w ≤ a := by
              rcases ha with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl ⟨h1, by have := flatSlot_end_le_four_bank G_geom (s := 2) (by decide); unfold hubBuf1Addr; omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, h2⟩)
              · exact Or.inr (Or.inr h1)
            have hWL1 : wordsFor w (BitCodec.encode g1q).length ≤ slotWords := le_trans (wordsFor_mono w (by omega)) hQLenSlot
            have hWL2 : wordsFor w (true :: BitCodec.encode g1q).length ≤ slotWords := by simpa [hALQ, hRawLen] using hQLenSlot
            have hS4E := flatSlot_end_le_four_bank G_geom (s := 4) (by decide)
            have hS2E := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
            rw [hMemOut_ex a hOut2, hmem_rq,
              writeWords_out _ (2 * bankSz w) _ a (by
                simp only [List.length_cons, packBits_length hw0]
                rcases ha with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | h1 <;> [left; right; right; right] <;> unfold hubBuf2Addr at * <;> omega),
              writeWords_out _ (flatSlot w slotWords 4) _ a (by
                rw [packBits_length hw0]
                rcases ha with h1 | ⟨_, h2⟩ | ⟨h1, _⟩ | h1
                · left; have := flatSlot_ge_three_bank w slotWords 4; omega
                · left; unfold flatSlot at h2 ⊢; omega
                · right; omega
                · right; unfold hubBuf2Addr at h1; omega),
              writeWords_out _ (flatSlot w slotWords 2) _ a (by
                rw [packBits_length hw0]
                rcases ha with h1 | ⟨_, h2⟩ | ⟨h1, _⟩ | h1
                · left; have := flatSlot_ge_three_bank w slotWords 2; omega
                · left; exact h2
                · right; omega
                · right; unfold hubBuf2Addr at h1; omega), hmemQ]
            exact hMem0 a ha
          have hRegFrEx : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_ex.data.regs rg = c_in.data.regs rg := fun rg hFr => by
            rw [hFr_ex rg hFr.1 hFr.2.2.2.2.2.2.1 (fun _ => hFr.2.2.2.2.2.2.2.1) hFr.2.1 hFr.2.2.2.1 hFr.2.2.1 hFr.2.2.2.2.2.1,
              hFrRqAll rg (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨hFr.2.2.2.2.2.2.2.2.1, hFr.2.2.2.2.2.2.2.2.2.1, hFr.2.2.2.2.2.2.2.2.2.2.1,
                  hFr.2.2.2.2.2.2.2.2.2.2.2.1, hFr.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp),
                  fun h => hFr.1 (by subst h; simp), hFr.2.2.2.2.2.2.2.2.2.2.2.2.2, fun h => hFr.1 (by subst h; simp),
                  fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp),
                  fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp)⟩)]
            exact (hFrQ rg (hFrNotQ rg hFr.1 hFr.2.1 hFr.2.2.1)).trans (hFr0 rg hFr)
          have hSlot2Ex : unpackWords w c_ex.data.mem (flatSlot w slotWords 2) (c₀.data.regs len) =
              true :: BitCodec.encode g1q := by
            have hEq : unpackWords w c_ex.data.mem (flatSlot w slotWords 2) (c₀.data.regs len) =
                unpackWords w (writeWords c_q.data.mem (flatSlot w slotWords 2) (packBits w (true :: BitCodec.encode g1q)))
                  (flatSlot w slotWords 2) (true :: BitCodec.encode g1q).length := by
              rw [hRawLen]; dsimp only [List.length_cons]
              refine unpackWords_congr w (flatSlot w slotWords 2) ((BitCodec.encode g1q).length + 1) fun j hj => ?_
              have hWL : wordsFor w ((BitCodec.encode g1q).length + 1) ≤ slotWords := by simpa [hALQ, hRawLen] using hQLenSlot
              have hS2Ge := flatSlot_ge_three_bank w slotWords 2
              have hS2End := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
              rw [hMemOut_ex _ (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩)), hmem_rq,
                writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by simp [packBits_length hw0]; omega)),
                writeWords_out _ (flatSlot w slotWords 4) _ _ (Or.inl (by unfold flatSlot; omega))]
            rw [hEq]; exact unpackWords_writeWords_packBits hw0 _ _ _
          have hRemStep : RemDecN g1KindOK (qG + 1) rem₁_start (Function.update st.1 (kindOf1 g1q) (st.1 (kindOf1 g1q) - 1)) :=
            RemDecN.succ (kindOf1 g1q) hKind1 hRemPos hDecN
          cases outBits with
          | nil =>
              let c_ab := RAMCfg.mk abortStage1PC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
              have eAb : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c_ab := by
                simpa [c_ab, hpc_ex] using exec_branch_eq_true (spec := spec_out) (maxTime := maxTime)
                  c_ex (by rw [hpc_ex]; exact hpAbChk) (by rw [hAL_ex, hG_ex.hZero]; rfl) (by dsimp [tResR2] at hTime_ex; omega)
              rw [eAb]
              exact hOnAbort qP (qP2Rem - (st.2.2.1 - qP2_u)) cap0'' c_ab hqPA1 (by omega) { hG_ex with }
                rfl hC0_ex hC1_ex hRegFrEx hMemFrEx
                (by dsimp [c_ab]; rw [hQ_ex, hq_rq, hqQ, hQ0]; omega) (by dsimp [c_ab, tResR2] at hTime_ex ⊢; omega)
          | cons tag tl =>
              let c_ex1 := RAMCfg.mk preExitPC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
              have eSkip : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c_ex1 := by
                simpa [c_ex1, hpc_ex, hPreExEq] using exec_branch_eq_false (spec := spec_out)
                  (maxTime := maxTime) c_ex (by rw [hpc_ex]; exact hpAbChk)
                  (by rw [hAL_ex, hG_ex.hZero]; simp) (by dsimp [tResR2] at hTime_ex; omega)
              have hG_ex1 : GlobalStateInv w c_ex1 := { hG_ex with }
              cases tag with
              | true =>
                  obtain ⟨hChLen, ⟨ctx, remCtx, hDecCtx⟩, hInvPaused⟩ := hMatchOut
                  have hTlSlot : wordsFor w tl.length ≤ slotWords := le_trans (wordsFor_mono w hChLen) hSlotCh
                  have hFitOutLen : Fits w (c_ex1.data.regs regALen) := by
                    change Fits w (c_ex.data.regs regALen); rw [hAL_ex]; simp only [List.length_cons]; unfold Fits at hFitCh ⊢; omega
                  have hDivCh : tl.length / w ≤ nChMax / w := Nat.div_le_div_right hChLen
                  obtain ⟨c_pe, ePE, hG_pe, hpc_pe, hAP_pe, hAL_pe, hFP1, _, hmem_pe, hq_pe, ht_pe, hFr_pe⟩ :=
                    flatPreExitCode_exec (spec := spec_out) (maxTime := maxTime) G_geom hProgPreEx
                      true tl c_ex1 hG_ex1 rfl (by rw [hAL_ex]; exact hUnp_ex)
                      (by change c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ _; rw [hAL_ex]; exact hAPEnd_ex)
                      hTlSlot hFitOutLen (by dsimp [c_ex1, tResR2] at hTime_ex ⊢; omega)
                  rw [eSkip, ePE]
                  have hMemPEOut3 : ∀ a, a < flatSlot w slotWords 3 ∨ 4 * bankSz w ≤ a → c_pe.data.mem a = c_ex.data.mem a := fun a ha => by
                    rw [hmem_pe]; rcases ha with h1 | h2
                    · exact writeWords_out _ _ _ a (Or.inl h1)
                    · exact writeWords_out _ _ _ a (Or.inr (by rw [packBits_length hw0]; have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); omega))
                  refine hOnPause g1q tl ctx remCtx ⟨c₂'.data, c₂'.touched⟩ c₀ f ptr len outR outLen k
                    (Function.update st.1 (kindOf1 g1q) (st.1 (kindOf1 g1q) - 1))
                    qP qG wP (st.2.1 - tU2) (st.2.2.1 - qP2_u) (st.2.2.2 - wP2_u) cap0'' c_pe
                    hChLen hDecCtx (by omega) hqPA1 hqGA1 hwPA1 (by omega) (by omega) (by omega)
                    hInvPaused hFitsC2' hFitsC0 ⟨hRemStart, hRemStep, fun ans₁ hSh₁ => hAnsAll ⟨ans₁, hSh₁⟩⟩
                    ⟨hk, hSite⟩ hpcQ0 hRawLen hLenG1 hPreT hQA hFitQ hIco hG_pe (by simpa using hpc_pe)
                    ((hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans hC0_ex)
                    ((hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans hC1_ex) (hFP1 rfl)
                    ((hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFrCtrlPre 13 (by decide) (by decide) (by decide)).trans hSO_eq))
                    ((hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFrCtrlPre 14 (by decide) (by decide) (by decide)).trans (hSR_rq.trans hRTQ)))
                    ((hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFrCtrlPre 15 (by decide) (by decide) (by decide)).trans (hSL_rq.trans hRawLen.symm)))
                    hAP_pe hAL_pe (by rw [hmem_pe]; exact unpackWords_writeWords_packBits hw0 _ _ _)
                    (by rw [← hSlot2Ex]; refine unpackWords_congr w (flatSlot w slotWords 2) (c₀.data.regs len) fun j hj => ?_
                        have hWL : wordsFor w (c₀.data.regs len) ≤ slotWords := by rw [← hALQ]; exact hQLenSlot
                        exact hMemPEOut3 _ (Or.inl (by unfold flatSlot; omega)))
                    (fun i => (hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans (hR1Ex i))
                    (fun u hu => (hMemPEOut3 (bankSz w + u) (Or.inl (by have := flatSlot_ge_three_bank w slotWords 3; omega))).trans (hMem1Ex u hu))
                    (fun i => (hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans (hR2_ex i))
                    (fun u hu => (hMemPEOut3 (2 * bankSz w + u) (Or.inl (by have := flatSlot_ge_three_bank w slotWords 3; omega))).trans (hMem2_ex u hu))
                    (fun rg hFr hNeP => (hFr_pe rg (hFrNotPe rg hFr hNeP)).trans (hRegFrEx rg hFr))
                    (fun a ha => (hMemPEOut3 a (hFrNotS3 a ha)).trans (hMemFrEx a ha))
                    (by dsimp [c_ex1] at hq_pe; rw [hq_pe, hQ_ex, hq_rq, hqQ, hQ0]; omega)
                    (by dsimp [c_ex1, tResR2] at ht_pe hTime_ex ⊢; omega)
              | false =>
                  obtain ⟨hRespLen, hPairEnc, hInvNext⟩ := hMatchOut
                  have hShort1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q tl) := shortAnsAt_of_pair_encode_append hRespLen hPairEnc
                  obtain ⟨hFitB1, hFitOut1, hT1', hOutIco1, _, _⟩ := hAnsAll ⟨ws₂.game.decR g1q tl, hShort1⟩
                  have hRespLeMax : tl.length ≤ nAns_1 := le_trans hRespLen (hAnsG1Le g1q hLenG1)
                  have hTlSlot : wordsFor w tl.length ≤ slotWords := (wordsFor_mono w (n₂ := n_1 + nAns_1 + 2) (by omega)).trans hSlotG1
                  have hFitOutLen : Fits w (c_ex1.data.regs regALen) := by
                    change Fits w (c_ex.data.regs regALen); rw [hAL_ex]; simp only [List.length_cons]; unfold Fits at hFitG1 ⊢; omega
                  have hDivResp : tl.length / w ≤ nAns_1 / w := Nat.div_le_div_right hRespLeMax
                  obtain ⟨c_pe, ePE, hG_pe, hpc_pe, hAP_pe, hAL_pe, _, hFP0, hmem_pe, hq_pe, ht_pe, hFr_pe⟩ :=
                    flatPreExitCode_exec (spec := spec_out) (maxTime := maxTime) G_geom hProgPreEx
                      false tl c_ex1 hG_ex1 rfl (by rw [hAL_ex]; exact hUnp_ex)
                      (by change c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ _; rw [hAL_ex]; exact hAPEnd_ex)
                      hTlSlot hFitOutLen (by dsimp [c_ex1, tResR2] at hTime_ex ⊢; omega)
                  have hMemPEOut3 : ∀ a, a < flatSlot w slotWords 3 ∨ 4 * bankSz w ≤ a → c_pe.data.mem a = c_ex.data.mem a := fun a ha => by
                    rw [hmem_pe]; rcases ha with h1 | h2
                    · exact writeWords_out _ _ _ a (Or.inl h1)
                    · exact writeWords_out _ _ _ a (Or.inr (by rw [packBits_length hw0]; have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); omega))
                  have hPairFull : BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q tl⟩ :
                      Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q') = (true :: BitCodec.encode g1q) ++ tl := by
                    rw [r1_sigma_inr_eq, hPairEnc]; rfl
                  have hCtrlPe : ∀ (ci : ℕ) (hci : ci < 32), ci ≠ 0 → ci ≠ 1 → ci ≠ 2 →
                      c_pe.data.regs (flatCtrl ci hci) = c_rq.data.regs (flatCtrl ci hci) := fun ci hci n0 n1 n2 =>
                    (hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans (hFrCtrlPre ci hci n0 n1)
                  have hPh1_pe : c_pe.data.regs fcR1SavePh = phIdx.val :=
                    (hCtrlPe 16 (by decide) (by decide) (by decide) (by decide)).trans
                      ((hFrRqAll _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hPh1))
                  have hRawQ_pe : unpackWords w c_pe.data.mem (flatSlot w slotWords 2) (true :: BitCodec.encode g1q).length =
                      true :: BitCodec.encode g1q := by
                    rw [List.length_cons, ← hRawLen, ← hSlot2Ex]
                    refine unpackWords_congr w (flatSlot w slotWords 2) (c₀.data.regs len) fun j hj => ?_
                    have hWL : wordsFor w (c₀.data.regs len) ≤ slotWords := by rw [← hALQ]; exact hQLenSlot
                    exact hMemPEOut3 _ (Or.inl (by unfold flatSlot; omega))
                  obtain ⟨c_gr, eRet, hG_ret, hpc_ret, hOL_ret, hRT_ret, hMem1_ret, hMemOut1_ret, hq_ret, ht_ret, hFr_ret⟩ :=
                    flatR1GameRet_bankStep (spec := spec_out) (maxTime := maxTime) G_geom hR1DispLen
                      hProgGameRet phIdx hR1DispAt c_pe hPairFull (by rw [hPairFull]; simp)
                      hG_pe (by simpa using hpc_pe) hPh1_pe
                      ((hCtrlPe 13 (by decide) (by decide) (by decide) (by decide)).trans hSO_eq)
                      ((hCtrlPe 14 (by decide) (by decide) (by decide) (by decide)).trans (hSR_rq.trans hRTQ))
                      ((hCtrlPe 15 (by decide) (by decide) (by decide) (by decide)).trans hSL_rq)
                      hAL_pe hRawQ_pe (by rw [hAP_pe, hmem_pe]; exact unpackWords_writeWords_packBits hw0 _ _ _)
                      (fun u hu => (hMemPEOut3 (bankSz w + u) (Or.inl (by have := flatSlot_ge_three_bank w slotWords 3; omega))).trans (hMem1Ex u hu))
                      hOutIco1 ((wordsFor_mono w (n₂ := n_1 + nAns_1 + 2) (by simp; omega)).trans hSlotG1)
                      (by rw [hAP_pe]; have := flatSlot_ge_three_bank w slotWords 3; omega)
                      (by rw [hAP_pe]; have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); omega)
                      (by simp; unfold Fits at hFitG1 ⊢; omega)
                      (by simp; dsimp [c_ex1, tResR2] at ht_pe hTime_ex ⊢; omega)
                  rw [eSkip, ePE, eRet]
                  simp only [contPre, hFitB1, hFitOut1, and_self, hT1', ↓reduceIte]
                  refine hResume ⟨ws₂.game.decR g1q tl, hShort1⟩ qF1' ⟨c₂'.data, c₂'.touched⟩
                    (Function.update st.1 (kindOf1 g1q) (st.1 (kindOf1 g1q) - 1), st.2.1 - tU2, st.2.2.1 - qP2_u, st.2.2.2 - wP2_u)
                    cap0'' cap1 c_gr hpc_ret hOL_ret hRT_ret
                    (fun i => (hFr_ret _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans (hR1Ex i)))
                    hMem1_ret (by simp at ht_ret; dsimp [c_ex1, tResR2] at ht_pe ht_ret hTime_ex ⊢; omega)
                    (fun c_after hpcA hMemA hQA' hTcA htA hOutLenA hFrA => by
                      have hFrA_ne : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
                          rg ≠ regTmp1 → (∀ i : Fin R₁.r, rg ≠ embFlatR1 hr₁ i) →
                          c_after.data.regs rg = c_gr.data.regs rg := fun rg h1 h2 => hFrA rg h1 (h2 outLen)
                      have hCtrlAfter : ∀ (ci : ℕ) (hci : ci < 32), ci ≠ 0 → ci ≠ 1 → ci ≠ 2 →
                          c_after.data.regs (flatCtrl ci hci) = c_rq.data.regs (flatCtrl ci hci) := fun ci hci n0 n1 n2 =>
                        (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans
                          ((hFr_ret _ (reg_not_mem_of_val (by fspc1b_val))).trans (hCtrlPe ci hci n0 n1 n2))
                      dsimp only [Inv]
                      refine ⟨by omega, by omega, by omega, by omega, hRemStep, hInvNext, hFitsC2',
                        (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hG_ret.hZero,
                        (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hG_ret.hOne,
                        (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans hG_ret.hW,
                        fun a _ => by rw [hMemA]; exact hG_ret.hMemFits a,
                        by rw [hTcA]; exact hG_ret.hTouched,
                        fun cls => by rw [hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))]; exact hG_ret.hCapsFit cls,
                        (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans
                          ((hFr_ret _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans hC0_ex)),
                        (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans
                          ((hFr_ret _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans hC1_ex)), rfl,
                        (hCtrlAfter 5 (by decide) (by decide) (by decide) (by decide)).trans
                          ((hFrRqAll _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hBk1)),
                        (hCtrlAfter 6 (by decide) (by decide) (by decide) (by decide)).trans
                          ((hFrRqAll _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspc1b_val))).trans hBk2)),
                        (hCtrlAfter 8 (by decide) (by decide) (by decide) (by decide)).trans hF1_rq,
                        (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans
                          ((hFr_ret _ (reg_not_mem_of_val (by fspc1b_val))).trans hPh1_pe),
                        fun i => (hFrA_ne _ (reg_ne_of_val (by fspc1b_val)) (fun _ => reg_ne_of_val (by fspc1b_val))).trans
                          ((hFr_ret _ (reg_not_mem_of_val (by fspc1b_val))).trans ((hFr_pe _ (reg_not_mem_of_val (by fspc1b_val))).trans (hR2_ex i))),
                        fun u hu => by
                          rw [hMemA, hMemOut1_ret (2 * bankSz w + u) (Or.inr (by omega)),
                            hMemPEOut3 (2 * bankSz w + u) (Or.inl (by have := flatSlot_ge_three_bank w slotWords 3; omega))]
                          exact hMem2_ex u hu,
                        fun rg hFr => (hFrA_ne rg (hHubNotT1 rg hFr.1) hFr.2.2.2.2.1).trans
                          ((hFr_ret rg (by
                            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                            exact ⟨fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp),
                              fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp),
                              fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp), fun h => hFr.1 (by subst h; simp),
                              fun h => hFr.1 (by subst h; simp), hFr.2.2.1⟩)).trans
                            (if hP : rg = fcPaused then hP ▸ (hFP0 rfl).trans (hRegFrEx fcPaused (hP ▸ hFr))
                             else (hFr_pe rg (hFrNotPe rg hFr hP)).trans (hRegFrEx rg hFr))),
                        fun a ha => by rw [hMemA, hMemOut1_ret a (Or.imp_right (by omega) (hFrNotB1 a ha)), hMemPEOut3 a (hFrNotS3 a ha)]; exact hMemFrEx a ha,
                        by dsimp only [c_ex1] at hq_pe ⊢; rw [hQA', hq_ret, hq_pe, hQ_ex, hq_rq, hqQ, hQ0]; omega,
                        by simp at ht_ret; dsimp [c_ex1, tResR2] at ht_pe ht_ret hTime_ex ⊢; omega⟩))
    -- hHalt
    (fun tU qP qG wP cap0' cap1' qF1 snap2 st outBits c₀' c_ex hPost hFitsC0' hpcE hALE hAPGe hAPEnd
      hUnpE hRegsE hMemE ⟨c_pre, hInvP, htE, hqE, htcE, hmemE, hFrE⟩ => by
      obtain ⟨hFLe, hTR2, hQP2, hWP2, hDecN, hIP, hFS2, hZ, hO, hW, hMF, hTc, hCF, hC0, hC1, hc1Eq,
        hBk1, hBk2, hF1P, hPh1, hR2, hM2, hFr0, hMem0, hQ0, hT0⟩ := hInvP
      rcases hc1Eq.symm with rfl
      obtain ⟨htLe, hqPLe, hqGLe, hqGMaxLe, hwPLe⟩ := hPostB outBits ⟨c₀'.data, c₀'.touched⟩ (tU + 1 + wordsFor w outBits.length) qP qG wP hPost
      have hG_ex : GlobalStateInv w c_ex :=
        flatBank_mkGInv hFitsC0'.2 hMemE
          ((hFrE _ (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans hZ)
          ((hFrE _ (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans hO)
          ((hFrE _ (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans hW)
          (fun a ha => by rw [hmemE]; exact hMF a (by omega))
          (by rw [htcE]; exact hTc)
          (fun cls => by rw [hFrE _ (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))]; exact hCF cls)
      exact hOnHalt outBits c₀' qF1 snap2 st.1 (tU + 1 + wordsFor w outBits.length) qP qG wP
        st.2.1 st.2.2.1 st.2.2.2 cap0' c_ex hPost hFitsC0' hFS2
        htLe hqPLe hqGLe hqGMaxLe hwPLe hTR2 hQP2 hWP2 hFLe hDecN hIP hG_ex hpcE
        ((hFrE _ (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans hC0)
        ((hFrE _ (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans hC1)
        ((hFrE _ (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans hF1P)
        hALE hAPGe (by omega) hUnpE hRegsE hMemE
        (fun i => (hFrE _ (reg_ne_of_val (by fspc1b_val)) (reg_ne_of_val (by fspc1b_val))).trans (hR2 i))
        (fun u hu => by rw [hmemE]; exact hM2 u hu)
        (fun rg hFr => (hFrE rg hFr.2.1 (fun h => hFr.1 (by subst h; simp))).trans (hFr0 rg hFr))
        (fun a ha => by rw [hmemE]; exact hMem0 a ha)
        (by rw [hqE, hQ0]) (by omega))
    T₁ 0 0 0 cap0 cap1 qFuel₁ snap₂ (rem₁_start, tR2Rem, qP2Rem, wP2Rem) c₀ c_in
    hFits0 hHalts₁ hCanon₁ (by rw [hpcIn, hC0pc, callOff2_zero, Nat.add_zero]) hR1In hMem1In
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, RemDecN.zero rem₁_start, hInvPre0, hFitsSnap₂,
      hGIn.hZero, hGIn.hOne, hGIn.hW, fun a _ => hGIn.hMemFits a, hGIn.hTouched, hGIn.hCapsFit,
      hC0In, hC1In, rfl, hBk1In, hBk2In, hF1PIn, hPh1In, hR2In, hMem2In,
      fun _ _ => rfl, fun _ _ => rfl, by simp, by rw [hC0t]; omega⟩

end CliR1Phase1Exec

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1B
