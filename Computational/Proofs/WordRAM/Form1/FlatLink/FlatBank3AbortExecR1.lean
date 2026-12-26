/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 -- proof-setup: allow-public-import FB3AObsState, fb3aObsHandleImpl, fb3aR2Phase_safe, fb3aR2Phase_deq appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat appears in public fb3aHonestW signature
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import supportHonest appears in public fb3aR1Phase_deq signature
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.PmOmega
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.MapsCongr
import ProofLib.Arm64.Solvers

/-!
# Bank-1 `R₁` Phase Execution & `r1GameQSeg → r2HandleSeg → r1GameRetSeg` Bridge (`FlatBank3AbortExecR1`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides:
1. `fb3aStepGlueBh`, `fb3aObsLiftImpl` + absorbing-state/bind lemmas, and `r1GameRetSeg_abort_zero`.
2. `fb3aStage1QBufOK` (parametric in `Pt`, matching `hop1QBufOK` at `X25519Pt`) and the `≤ 4096`
   per-`MPrimGA`-query word budget lemma `fb3aWordsFor_mprim_le`.
3. `compileCallQStub_detNonQuery` / `compileCallHStub_detNonQuery`, `FB3AR1Rel`, `IsR1PreservedReg`,
   bundled runtime/exit descriptors (`FB3AR1Env`, `FB3AR1CallUnit`, `FB3AR1RunSt`, `FB3AR1Exit`),
   and unified Bank-1 phase recursion (`fb3aR1Phase_rec`) instantiating `fb3aR1Phase_safe` and
   `fb3aR1Phase_deq`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1

open scoped BigOperators ENNReal
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (
  BhAnsWordWFSat KindNoHkdfLoop NoMPrimHkdfFree bhAnsBudgetTight noMPrimHkdfFree_map_iff
  ramMPrimWordsAt
)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (
  DetNonQuery dnq_bin dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false dnq_branch_lt_true
  dnq_const dnq_copy dnq_jump isDetRAMInstr reg_ne_of_val reg_not_mem_of_val relocDetCode
  relocDetCode_length_le relocDetStep_dnq
)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (
  FB3AGeom FB3AParams fb3aAdvQSlot fb3aJ0 fb3aJ1 fb3aR1AnsSlot fb3aR1QSlot fb3aSlot fbBhTot fbCapOn
  fbCapR1Mp fbCapR2Mp fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbMaxKiLen
  mprimGuardQueryCode relocR2Off relocR2Off_zero
)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 (
  FB3AObsState FB3AR2Rel IsR2PreservedReg advQuerySitesAux_length_le decode_sum_inl_transfer
  encode_sum_inl_sigma_transfer fb3aDecode_inr_bhGA fb3aDeqS_bind_of_mem_support fb3aDeqS_coin_const
  fb3aNone_not_mem_support_ramExec_of_halts fb3aObsHandleImpl fb3aR2Phase_deq fb3aR2Phase_safeP
  fb3aRamCanonQueriesWhere_mono_ans fb3aRamMPrimCountAt_mono_ans fb3aRamMPrimWordsAt_mono_ans
  fb3aRamRunHaltsAt_mono_ans_mem fb3aRunPhaseCapMP fb3aSimMPrimShort fb3aSimMPrimShort_inl
  fb3aSimulateQ_evalRAMPhase_eq_ramExec fb3aSimulateQ_restrictAnsAt_runPhaseCapMP
  fb3aSimulateQ_simMPrimShort fb3aSupport_runPhaseCapMP_subset fb3aSupport_runRestrictedSixCaps_fst
  r2_ramDataFits_query_after
)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (
  FB3ASysInv FB3ASysInv.of_val_keep SafeFromP SafeFromP.of_fb3a_abort SixCaps abortSeg_safe_and_exec
  bhDfltWF binTreeDisp_det decodeExecBool decode_sum_cons_false decode_sum_inl_head
  idxTableCode_detNonQuery isQueryBoundP_query_pos isQueryBoundP_query_step isQueryBoundP_unif_step
  mprimGuard_det_gen out_bank_bounds r1GameQSeg_det r1GameRetSeg_det ramExec_query_raw
  ramExec_rand_raw ramQueryNext ramRunHaltsAt_det_step ramRunHaltsAt_halt_pre
  ramRunHaltsAt_macro_absurd ramRunHaltsAt_memOK ramRunHaltsAt_pc_lt ramRunHaltsAt_query_ans
  ramRunHaltsAt_query_pre ramRunHaltsAt_rand_next ramRunHaltsAt_step_time1 reg_upd_ne_of_val
  reloc_buf_bank_bounds runRestrictedSixCaps_map simulateQ_ramExec_query' simulateQ_ramExec_rand'
  stagePhaseRouter_det stepBhCounts stepBhCounts_some_iff touched_lt_of_sub_ico
)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (
  KindLoopWithin KindObsLoop ramMPrimCountAt
)
open Computational.Proofs.WordRAM.Link.BankedChainExec (
  bankSz embStage embStage_injective hrChain rChain regAdvSaveOut regAdvSaveQLen regAdvSaveRet sBit
  sFuel1 sSaveOut sSavePh sSaveQLen sSaveRet
)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (
  RAMDataFits clsPredTwoSum fA fR fR_injective linkRegs packBits_length ramDataFits_ramLoad regALen
  regAOut regAPtr regBank regBankSz regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB
  regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg sysReg_ne unpackWords_bank_eq
  unpackWords_congr unpackWords_length wordsFor_mono writeWords_bank_eq writeWords_out
)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (
  ProgAt ProgAt.split_append binTreeAux liftPred ramExec
)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (
  callDispLeaves2 callInstrLen2 callOff2 callOff2_succ compileCallBodyAux2_length
  compileCallBodyAux2_progAt compileCallInstr2 relocCallDispPC2 relocCallUnit2
)
open Computational.Proofs.WordRAM.Link.TransducerCompose (
  compileCallHStub compileCallHStubsAux compileCallHStubsAux_length compileCallHStubsAux_progAt
  compileCallQStub compileCallQStubsAux compileCallQStubsAux_length compileCallQStubsAux_progAt
  idxTableCode regHubCaller
)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (
  advDispFuel advDispFuel_le_of_lt_pow advHaltSitesAux advQuerySitesAux le_two_pow_advDispFuel
  mapCond
)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open CryptoVerification.E2E.RAM (bhGame)
open OracleComp (IsQueryBoundP support_simulateQ_subset)
open _root_.MainSecurity (
  BitCodec Fits RAMBinOp RAMCfg RAMData RAMMacros RAMProgram RAMSnapshot ShortAnsAt ansBudgetSum
  evalRAMPhase packBits ramCanonQueriesWhere ramLoad ramRunHaltsAt restrictAnsAt specAnsAt stepFuel
  supportAnsAt unpackWords wordsFor writeWords
)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)

local notation:max "WBH " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + BhGA S ℓ
local notation:max "WKI " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + keyIndSpec S
local notation:max "OComp " sp:arg => OracleComp (unifSpec + sp)
local notation:max "SimAns " sp:arg b:arg => simulateQ (restrictAnsAt (spec := sp) b)
local notation:max "AnsBH " ℓ:arg Pt:arg S:arg =>
  ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
local notation:max "AnsKI " ℓ:arg Pt:arg S:arg =>
  ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)
local notation:max "Emb1 " hr₁:arg i:arg => fR (embStage fb3aJ0 hr₁ i)
local notation:max "OCAnsKI " S:arg =>
  OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S))
local notation:max "DEqKI " S:arg =>
  DEqS (advCoin (specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
local notation:max "EncPair " W:arg q:arg a:arg =>
  BitCodec.encode (⟨q, a⟩ : Sigma (OracleSpec.Range W))

attribute [local supp_simp] mem_support_bind_iff support_pure support_map Set.mem_singleton_iff

/-! ## §1. Register Helpers & Public Contracts (`FB3AR1Rel`, `FB3AR1RunSt`, `FB3AR1Env`, `FB3AR1Exit`) -/

local macro "fb3aR1_reg_val" : tactic =>
  `(tactic| (
    simp only [FB3AParams.regs, sysReg, fR, fA, regZero, regOne, regW, regBank, regBankSz,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3,
      regCur, regSrcB, regStage, regPaused, regHubCaller, regAdvSaveOut, regAdvSaveRet,
      regAdvSaveQLen, sBank, sFuel1, sSaveOut, sSaveRet, sSaveQLen, sSavePh, sBit,
      fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, fb3aJ0, fb3aJ1, embStage, rChain, hrChain, linkRegs,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, true_or,
      or_true, Fin.val_mk, Fin.val_zero, Fin.val_one]
    first | decide | try ((repeat' apply And.intro) <;> first | decide | pm_omega)))

local macro "r1_upd" : tactic =>
  `(tactic| (repeat (first
    | rw [Function.update_self]
    | (rw [reg_upd_ne_of_val]
       first
       | focus (fb3aR1_reg_val
                done)
       | (swap
          focus (fb3aR1_reg_val
                 done))))))

local macro "r1_ne" : tactic => `(tactic| exact reg_ne_of_val (by fb3aR1_reg_val))
local macro "r1_nmem" : tactic => `(tactic| exact reg_not_mem_of_val (by fb3aR1_reg_val))

local macro "r2_pres" : tactic =>
  `(tactic| (
    unfold IsR2PreservedReg
    repeat (first | exact Or.inl rfl | exact Or.inl ⟨_, rfl⟩ | exact ⟨_, rfl⟩ | apply Or.inr)))

section PublicContracts

/-- Honest answer predicate on `WBH ℓ Pt S` (definitionally equal to
`CliHop1Linker.hop1HonestW w S ℓ` when `Pt = X25519Pt`). -/
abbrev fb3aHonestW (w : ℕ) (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (q : (WBH ℓ Pt S).Domain) → (WBH ℓ Pt S).Range q → Prop
  | .inl mq, a => ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mq a
  | .inr bq, a => ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) bq a ∧ BhAnsWordWFSat w S ℓ bq a

/-- Per-`BhGA`-query glue budget (excluding `R₁` and `R₂` own step budgets and `140 * Δcaps`). -/
@[expose] def fb3aStepGlueBh (nIO nAns1 : ℕ) : ℕ := 44 * nIO + 22 * nAns1 + 200

/-- Per-`R₁`-`MPrimGA`-query glue budget (stub + router + guard + idxTable + binTree ≤ 111 ≤ 120). -/
@[expose] def fb3aStepGlueR1Mp : ℕ := 120

/-- Bank-1 `R₁` simulation relation between raw `c_R1 : RAMCfg P.R₁.r` and linked
`c_L : RAMCfg P.regs`, tracking Bank-2's live snapshot `snap2`, `R₁` MPrim cap `c_R1_mp`,
`R₂` `SixCaps`, and `(fuel_bh, c0, c1)`. -/
@[expose] def FB3AR1Rel (P : FB3AParams) (c_R1_mp : ℕ) (snap2 : RAMSnapshot P.R₂.r) (caps : SixCaps)
    (fuel_bh c0 c1 : ℕ) (c_R1 : RAMCfg P.R₁.r) (c_L : RAMCfg P.regs) : Prop :=
  FB3ASysInv P c_L.data ∧ RAMDataFits P.w c_L.data ∧
  c_L.data.regs fbCapR1Mp = c_R1_mp ∧
  c_L.data.regs fbCapR2Mp = caps.1 ∧ c_L.data.regs fbCapRo = caps.2.1 ∧
  c_L.data.regs fbCapSend = caps.2.2.1 ∧ c_L.data.regs fbCapRecv = caps.2.2.2.1 ∧
  c_L.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_L.data.regs fbCapTot = caps.2.2.2.2.2 ∧
  c_L.data.regs fbBhTot = fuel_bh ∧ c_L.data.regs fbKindCnt0 = c0 ∧ c_L.data.regs fbKindCnt1 = c1 ∧
  (∀ i : Fin P.R₂.r, c_L.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i) ∧
  (∀ u < bankSz P.w, c_L.data.mem (2 * bankSz P.w + u) = snap2.data.mem u) ∧
  (∀ i : Fin P.R₁.r, c_L.data.regs (Emb1 P.hr₁ i) = c_R1.data.regs i) ∧
  (∀ u < bankSz P.w, c_L.data.mem (bankSz P.w + u) = c_R1.data.mem u)

/-- Registers preserved across every Bank-1 `R₁` phase (`A`'s registers + `A`-query save slots). -/
@[expose] def IsR1PreservedReg (P : FB3AParams) (rg : Fin P.regs) : Prop :=
  rg = regAdvSaveOut ∨ rg = regAdvSaveRet ∨ rg = regAdvSaveQLen ∨
  rg = sFuel1 fb3aJ0 ∨ (∃ j : Fin P.r_A, rg = fA j)

/-- Bundled static environment for Bank-1/Bank-2 phase bridges (`fb3aR1Phase_{safe,deq}`). -/
structure FB3AR1Env (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) (S_R2 : ℕ) : Prop where
  hSR2Le : S_R2 ≤ bankSz P.w
  hLen40_R2 : P.R₂.handleP.length < 2 ^ 40
  hnKiFit : P.n_ki + 1 < 2 ^ P.w
  hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w
  hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1
  hSlot : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords

/-- Bundled Bank-1 `relocCallUnit2` call-unit description (`initP`, `handleP`, or `finishP`). -/
structure FB3AR1CallUnit (P : FB3AParams) where
  p_R1 : RAMProgram P.R₁.r
  phIdx : ℕ
  basePC : ℕ
  exitPC : ℕ
  hPh : phIdx < 3
  hDispTgt : ([P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp][phIdx]'hPh) =
    relocCallDispPC2 basePC p_R1
  hLen40 : p_R1.length < 2 ^ 40
  hProg : ProgAt P.prog basePC
    (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
      (bankSz P.w) (bankSz P.w) basePC (P.r1QPC + 6 * phIdx) exitPC P.abortPC p_R1)

/-- Live Bank-1/Bank-2 budget & snapshot state threaded across `R₁` phases and the `A` loop. -/
structure FB3AR1RunSt (P : FB3AParams) where
  cMp : ℕ
  snap2 : RAMSnapshot P.R₂.r
  caps : SixCaps
  fuelBh : ℕ
  c0 : ℕ
  c1 : ℕ
  tR2 : ℕ
  cR2 : ℕ
  wR2 : ℕ

abbrev FB3AR1RunSt.obs {P : FB3AParams} (st : FB3AR1RunSt P) : FB3AObsState P :=
  some (st.snap2, st.caps, st.fuelBh, st.c0, st.c1)

abbrev FB3AR1RunSt.le {P : FB3AParams} (st' st : FB3AR1RunSt P) : Prop :=
  st'.cMp ≤ st.cMp ∧ st'.fuelBh ≤ st.fuelBh ∧ st'.tR2 ≤ st.tR2 ∧
  st'.cR2 ≤ st.cR2 ∧ st'.wR2 ≤ st.wR2 ∧ st'.caps.2.2.2.2.2 ≤ st.caps.2.2.2.2.2

@[expose] def FB3AR1RunSt.timeRemR2 (P : FB3AParams) (st : FB3AR1RunSt P) : ℕ :=
  fb3aStepGlueBh P.nIO P.nAns1 * st.fuelBh + 2 * st.tR2 + 12 * st.cR2 + 140 * st.caps.2.2.2.2.2

@[expose] def FB3AR1RunSt.timeRem (P : FB3AParams) (st : FB3AR1RunSt P) : ℕ :=
  fb3aStepGlueR1Mp * st.cMp + st.timeRemR2 P

@[expose] def FB3AR1RunSt.timeDelta (P : FB3AParams) (st st' : FB3AR1RunSt P) : ℕ :=
  fb3aStepGlueR1Mp * (st.cMp - st'.cMp) +
  fb3aStepGlueBh P.nIO P.nAns1 * (st.fuelBh - st'.fuelBh) +
  2 * (st.tR2 - st'.tR2) + 12 * (st.cR2 - st'.cR2) +
  140 * (st.caps.2.2.2.2.2 - st'.caps.2.2.2.2.2)

abbrev FB3AR1RunSt.rel {P : FB3AParams} (st : FB3AR1RunSt P)
    (c_R1 : RAMCfg P.R₁.r) (c_L : RAMCfg P.regs) : Prop :=
  FB3AR1Rel P st.cMp st.snap2 st.caps st.fuelBh st.c0 st.c1 c_R1 c_L

abbrev FB3AR1RunSt.loopW {P : FB3AParams} (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (S_R2 : ℕ) (st : FB3AR1RunSt P) : Prop :=
  KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ st.fuelBh st.c0 st.c1 st.tR2 st.cR2 st.wR2 st.snap2

@[expose] def FB3AR1RunSt.decMp {P : FB3AParams} (st : FB3AR1RunSt P) : FB3AR1RunSt P :=
  { st with cMp := st.cMp - 1 }

@[expose] def FB3AR1RunSt.stepBh {P : FB3AParams} (st : FB3AR1RunSt P)
    (snap2' : RAMSnapshot P.R₂.r) (caps' : SixCaps) (fuel' c0' c1' tH cH wH : ℕ) :
    FB3AR1RunSt P :=
  { st with snap2 := snap2', caps := caps', fuelBh := fuel', c0 := c0', c1 := c1',
            tR2 := st.tR2 - tH, cR2 := st.cR2 - cH, wR2 := st.wR2 - wH }

theorem FB3AR1RunSt.le_refl {P : FB3AParams} (st : FB3AR1RunSt P) : st.le st :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem FB3AR1RunSt.le_trans {P : FB3AParams} {st₂ st₁ st₀ : FB3AR1RunSt P}
    (h21 : st₂.le st₁) (h10 : st₁.le st₀) : st₂.le st₀ :=
  ⟨Nat.le_trans h21.1 h10.1, Nat.le_trans h21.2.1 h10.2.1, Nat.le_trans h21.2.2.1 h10.2.2.1,
   Nat.le_trans h21.2.2.2.1 h10.2.2.2.1, Nat.le_trans h21.2.2.2.2.1 h10.2.2.2.2.1,
   Nat.le_trans h21.2.2.2.2.2 h10.2.2.2.2.2⟩

theorem FB3AR1RunSt.timeDelta_self {P : FB3AParams} (st : FB3AR1RunSt P) :
    st.timeDelta P st = 0 := by simp [FB3AR1RunSt.timeDelta]

theorem FB3AR1RunSt.timeDelta_trans {P : FB3AParams} {st₂ st₁ st₀ : FB3AR1RunSt P}
    (h21 : st₂.le st₁) (h10 : st₁.le st₀) :
    st₀.timeDelta P st₂ = st₀.timeDelta P st₁ + st₁.timeDelta P st₂ := by
  have h1 : fb3aStepGlueR1Mp * (st₀.cMp - st₂.cMp) =
      fb3aStepGlueR1Mp * (st₀.cMp - st₁.cMp) + fb3aStepGlueR1Mp * (st₁.cMp - st₂.cMp) := by
    rw [← Nat.mul_add]; congr 1; pm_omega
  have h2 : fb3aStepGlueBh P.nIO P.nAns1 * (st₀.fuelBh - st₂.fuelBh) =
      fb3aStepGlueBh P.nIO P.nAns1 * (st₀.fuelBh - st₁.fuelBh) +
      fb3aStepGlueBh P.nIO P.nAns1 * (st₁.fuelBh - st₂.fuelBh) := by
    rw [← Nat.mul_add]; congr 1; pm_omega
  unfold FB3AR1RunSt.timeDelta; pm_omega

theorem FB3AR1RunSt.timeRem_eq_add_timeDelta {P : FB3AParams} {st' st : FB3AR1RunSt P}
    (h : st'.le st) : st.timeRem P = st'.timeRem P + st.timeDelta P st' := by
  have h1 : fb3aStepGlueR1Mp * st.cMp =
      fb3aStepGlueR1Mp * st'.cMp + fb3aStepGlueR1Mp * (st.cMp - st'.cMp) := by
    rw [← Nat.mul_add]; congr 1; pm_omega
  have h2 : fb3aStepGlueBh P.nIO P.nAns1 * st.fuelBh =
      fb3aStepGlueBh P.nIO P.nAns1 * st'.fuelBh +
      fb3aStepGlueBh P.nIO P.nAns1 * (st.fuelBh - st'.fuelBh) := by
    rw [← Nat.mul_add]; congr 1; pm_omega
  unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2 FB3AR1RunSt.timeDelta; pm_omega

private theorem FB3AR1RunSt.decMp_le {P : FB3AParams} (st : FB3AR1RunSt P) : st.decMp.le st :=
  ⟨Nat.sub_le _ _, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

private theorem FB3AR1RunSt.timeDelta_decMp {P : FB3AParams} {st : FB3AR1RunSt P}
    (hPos : 1 ≤ st.cMp) : st.timeDelta P st.decMp = fb3aStepGlueR1Mp := by
  simp only [FB3AR1RunSt.timeDelta, FB3AR1RunSt.decMp, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have h1 : st.cMp - (st.cMp - 1) = 1 := by pm_omega
  rw [h1, Nat.mul_one]

private theorem FB3AR1RunSt.stepBh_le {P : FB3AParams} {st : FB3AR1RunSt P}
    {snap2' : RAMSnapshot P.R₂.r} {caps' : SixCaps} {fuel' c0' c1' tH cH wH : ℕ}
    (hFuel : st.fuelBh = fuel' + 1) (hCap : caps'.2.2.2.2.2 ≤ st.caps.2.2.2.2.2) :
    (st.stepBh snap2' caps' fuel' c0' c1' tH cH wH).le st := by
  dsimp only [FB3AR1RunSt.stepBh, FB3AR1RunSt.le]
  exact ⟨le_rfl, by pm_omega, Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, hCap⟩

private theorem FB3AR1RunSt.timeDelta_stepBh {P : FB3AParams} {st : FB3AR1RunSt P}
    {snap2' : RAMSnapshot P.R₂.r} {caps' : SixCaps} {fuel' c0' c1' tH cH wH : ℕ}
    (hFuel : st.fuelBh = fuel' + 1) (ht : tH ≤ st.tR2) (hc : cH ≤ st.cR2) :
    st.timeDelta P (st.stepBh snap2' caps' fuel' c0' c1' tH cH wH) =
      fb3aStepGlueBh P.nIO P.nAns1 + 2 * tH + 12 * cH +
      140 * (st.caps.2.2.2.2.2 - caps'.2.2.2.2.2) := by
  simp only [FB3AR1RunSt.timeDelta, FB3AR1RunSt.stepBh, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  have hf : st.fuelBh - fuel' = 1 := by pm_omega
  have ht' : st.tR2 - (st.tR2 - tH) = tH := by pm_omega
  have hc' : st.cR2 - (st.cR2 - cH) = cH := by pm_omega
  rw [hf, Nat.mul_one, ht', hc']

/-- Bundled Bank-1 phase exit invariants shared by `fb3aR1Phase_safe` and `fb3aR1Phase_deq`. -/
structure FB3AR1Exit (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (P : FB3AParams) (S_R2 maxTime_R1 exitPC : ℕ)
    (post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop)
    (st : FB3AR1RunSt P) (c_R1 : RAMCfg P.R₁.r) (c_L : RAMCfg P.regs)
    (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs)
    (st_ex : FB3AR1RunSt P) : Prop where
  hpc : c_ex.pc = exitPC
  hPost : post_R1 out_R1 ⟨c_R1_end.data, c_R1_end.touched⟩
  hFitsR1 : RAMDataFits P.w c_R1_end.data
  hFitsS2 : RAMDataFits P.w st_ex.snap2.data
  hLoop : st_ex.loopW S ℓ Pt S_R2
  hRel : st_ex.rel c_R1_end c_ex
  hOutEq : unpackWords P.w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out_R1
  hOutB : bankSz P.w ≤ c_ex.data.regs regAPtr ∧
    c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ 2 * bankSz P.w
  hTimeR1 : c_R1.time ≤ c_R1_end.time ∧ c_R1_end.time ≤ maxTime_R1
  hLe : st_ex.le st
  hTimeEx : c_ex.time ≤ c_L.time + 2 * (c_R1_end.time - c_R1.time) + st.timeDelta P st_ex + 6
  hTc : ∀ a ∈ c_ex.touched, a < 4 * bankSz P.w
  hMemLo : ∀ addr < bankSz P.w, c_ex.data.mem addr = c_L.data.mem addr
  hSlot0 : ∀ u < P.slotWords, c_ex.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
    c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)
  hPres : ∀ rg, IsR1PreservedReg P rg → c_ex.data.regs rg = c_L.data.regs rg

private theorem FB3AR1Exit.lift {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {S_R2 maxTime_R1 exitPC : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {st st' st_ex : FB3AR1RunSt P} {c_R1 c_R1' c_R1_end : RAMCfg P.R₁.r}
    {c_L c_L' c_ex : RAMCfg P.regs} {out_R1 : List Bool}
    (hEx : FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 exitPC post_R1 st' c_R1' c_L' out_R1 c_R1_end c_ex st_ex)
    (hTR : c_R1.time ≤ c_R1'.time) (hLe' : st'.le st)
    (hTL : c_L'.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time) + st.timeDelta P st')
    (hML : ∀ a < bankSz P.w, c_L'.data.mem a = c_L.data.mem a)
    (hMS : ∀ u < P.slotWords, c_L'.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
      c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u))
    (hPr : ∀ rg, IsR1PreservedReg P rg → c_L'.data.regs rg = c_L.data.regs rg) :
    FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 exitPC post_R1 st c_R1 c_L out_R1 c_R1_end c_ex st_ex :=
  ⟨hEx.hpc, hEx.hPost, hEx.hFitsR1, hEx.hFitsS2, hEx.hLoop, hEx.hRel, hEx.hOutEq, hEx.hOutB,
   ⟨Nat.le_trans hTR hEx.hTimeR1.1, hEx.hTimeR1.2⟩, FB3AR1RunSt.le_trans hEx.hLe hLe',
   by have hD := FB3AR1RunSt.timeDelta_trans (P := P) hEx.hLe hLe'
      have := hEx.hTimeR1.1; have := hEx.hTimeEx; pm_omega,
   hEx.hTc, fun a ha => (hEx.hMemLo a ha).trans (hML a ha),
   fun u hu => (hEx.hSlot0 u hu).trans (hMS u hu),
   fun rg hP => (hEx.hPres rg hP).trans (hPr rg hP)⟩

/-- Fast 1-step Catch-C abort at `r1GameRetPC` when `regOutLen = 0` (needs no `hDstBank`!). -/
theorem r1GameRetSeg_abort_zero (P : FB3AParams) {maxTime : ℕ}
    (c : RAMCfg P.regs) (hpc : c.pc = P.r1GameRetPC)
    (hZ : c.data.regs regZero = 0) (hOL0 : c.data.regs regOutLen = 0)
    (hTime : c.time + 1 ≤ maxTime) :
    ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
      c_ab.pc = P.abortPC ∧ c_ab.data = c.data ∧ c_ab.touched = c.touched ∧
      c_ab.time = c.time + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGRetP, _⟩ := P.prog_segments
  unfold FB3AParams.r1GameRetSeg at hGRetP
  have hHdrP :=
    (ProgAt.split_append (ProgAt.split_append (ProgAt.split_append
      (ProgAt.split_append (ProgAt.split_append hGRetP).1).1).1).1).1
  have hp0 : P.prog[P.r1GameRetPC]? = some (.branch (.eq regOutLen regZero) P.abortPC) := by
    simpa using hHdrP 0 (by simp)
  exact ⟨⟨P.abortPC, c.data, c.time + 1, c.queries, c.touched⟩,
    dnq_branch_eq_true c (by rw [hpc]; exact hp0) (by rw [hOL0, hZ]) hTime,
    rfl, rfl, rfl, rfl⟩

/-- Combined `unifSpec + BhGA S ℓ` → `StateT (FB3AObsState P) (OComp (keyIndSpec S))`
query implementation driving Bank-2 `R₂` observations. -/
@[expose] def fb3aObsLiftImpl {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + BhGA S ℓ) (StateT (FB3AObsState P) (OComp (keyIndSpec S))) :=
  (QueryImpl.ofLift unifSpec (OComp (keyIndSpec S))).liftTarget
      (StateT (FB3AObsState P) (OComp (keyIndSpec S))) +
    fb3aObsHandleImpl P S MP

private theorem restrictAnsAt_inl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (b : spec.Domain → ℕ) (u : ℕ) :
    restrictAnsAt (spec := spec) b (.inl u) =
      (OracleSpec.query (spec := unifSpec + specAnsAt spec b) (.inl u) :
        OracleComp (unifSpec + specAnsAt spec b) _) := rfl

private theorem restrictAnsAt_inr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (b : spec.Domain → ℕ) (q : spec.Domain) :
    restrictAnsAt (spec := spec) b (.inr q) =
      Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt spec b) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec b) _) := rfl

private def fb3aObsLiftImplClamped {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + BhGA S ℓ) (StateT (FB3AObsState P) (OCAnsKI S)) :=
  (QueryImpl.ofLift unifSpec (OCAnsKI S)).liftTarget (StateT (FB3AObsState P) (OCAnsKI S)) +
    QueryImpl.mk (fun gq => StateT.mk fun st =>
      SimAns (keyIndSpec S) (keyIndAnsBudget S) ((fb3aObsHandleImpl P S MP gq).run st))

private theorem fb3aObsLift_restrict_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (Y : OComp (BhGA S ℓ) α) (st : FB3AObsState P) :
    SimAns (keyIndSpec S) (keyIndAnsBudget S) ((simulateQ (fb3aObsLiftImpl P MP) Y).run st) =
    (simulateQ (fb3aObsLiftImplClamped P MP) Y).run st := by
  induction Y using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind q mx ih =>
      rcases q with u | gq
      · change SimAns (keyIndSpec S) (keyIndAnsBudget S) (((fun v => (v, st)) <$>
              (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u) :
                OComp (keyIndSpec S) _)) >>= fun p =>
              (simulateQ (fb3aObsLiftImpl P MP) (mx p.1)).run p.2) =
          ((fun v => (v, st)) <$> (OracleSpec.query
              (spec := unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) (.inl u) :
              OCAnsKI S _)) >>=
            fun p => (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2
        simp only [bind_map_left, simulateQ_bind, simulateQ_spec_query, restrictAnsAt_inl]
        exact congrArg _ (funext fun v => ih v st)
      · change SimAns (keyIndSpec S) (keyIndAnsBudget S)
            ((fb3aObsHandleImpl P S MP gq).run st >>= fun p =>
              (simulateQ (fb3aObsLiftImpl P MP) (mx p.1)).run p.2) =
          SimAns (keyIndSpec S) (keyIndAnsBudget S)
            ((fb3aObsHandleImpl P S MP gq).run st) >>= fun p =>
            (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2
        rw [simulateQ_bind]
        exact congrArg _ (funext fun p => ih p.1 p.2)

/-- Absorbing `none` state collapses any `fb3aObsLiftImpl` continuation to `pure false` (`DEqS`). -/
theorem fb3aObsLift_none_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (Y : OComp (BhGA S ℓ) α)
    {K_abs : α × FB3AObsState P → OCAnsKI S Bool}
    (hAbsK : ∀ a, DEqKI S (pure false) (K_abs (a, none))) :
    DEqKI S (pure false) (SimAns (keyIndSpec S) (keyIndAnsBudget S)
        ((simulateQ (fb3aObsLiftImpl P MP) Y).run none) >>= K_abs) := by
  rw [fb3aObsLift_restrict_eq]
  induction Y using OracleComp.inductionOn with
  | pure a => simpa using hAbsK a
  | query_bind q mx ih =>
      rcases q with u | gq
      · change DEqS _ (pure false) (((fun v => (v, (none : FB3AObsState P))) <$>
              (liftM (OracleSpec.query
                (spec := unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S))
                (.inl u)) : OracleComp _ _)) >>= fun p =>
              (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2 >>= K_abs)
        rw [bind_map_left]
        exact (fb3aDeqS_coin_const _ u false).symm.trans (DEqS.bind (DEqS.refl _) fun v => ih v)
      · change DEqS _ (pure false) (SimAns (keyIndSpec S) (keyIndAnsBudget S)
              ((fb3aObsHandleImpl P S MP gq).run none) >>= fun p =>
              (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2 >>= K_abs)
        simp only [fb3aObsHandleImpl, StateT.run_mk, simulateQ_pure, pure_bind]
        exact ih (bhDfltWF S ℓ gq)

private theorem fb3aObsLift_liftM_probComp {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (X : ProbComp α) (st : FB3AObsState P) :
    (simulateQ (fb3aObsLiftImpl P MP) (liftM X : OComp (BhGA S ℓ) α)).run st =
    (fun a => (a, st)) <$> (liftM X : OComp (keyIndSpec S) α) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n mx ih =>
      change (simulateQ (fb3aObsLiftImpl P MP)
        ((liftM ((unifSpec + BhGA S ℓ).query (.inl n)) : OComp (BhGA S ℓ) _) >>=
          fun v => (liftM (mx v) : OComp (BhGA S ℓ) α))).run st =
        (fun a => (a, st)) <$> ((liftM ((unifSpec + keyIndSpec S).query (.inl n)) :
              OComp (keyIndSpec S) _) >>=
            fun v => (liftM (mx v) : OComp (keyIndSpec S) α))
      simp only [fb3aObsLiftImpl, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
        QueryImpl.add_apply, StateT.run_monadLift, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply, map_bind, bind_assoc, pure_bind]
      exact congrArg _ (funext fun v => ih v)

private theorem fb3aObsLift_simMPrim_query_inl {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (mp : (MPrimGA ℓ Pt).Domain) {α : Type}
    (k : (MPrimGA ℓ Pt).Range mp → OracleComp (unifSpec + (WBH ℓ Pt S)) α)
    (st : FB3AObsState P) :
    let ansK := keyIndAnsBudget S
    let ansB : (WKI ℓ Pt S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    SimAns (keyIndSpec S) ansK ((simulateQ (fb3aObsLiftImpl P MP)
        (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
          ((OracleSpec.query (spec := unifSpec + (WBH ℓ Pt S)) (.inr (.inl mp)) :
            OracleComp (unifSpec + (WBH ℓ Pt S)) ((MPrimGA ℓ Pt).Range mp)) >>= k))).run st) =
    (simS (.inr (.inl mp)) :
      OracleComp (unifSpec + specAnsAt (keyIndSpec S) ansK)
        { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (WKI ℓ Pt S) ansB (.inl mp) a }) >>=
      fun ans =>
        SimAns (keyIndSpec S) ansK ((simulateQ (fb3aObsLiftImpl P MP)
            (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (k ans.1))).run st) := by
  intro ansK ansB simS
  have hQEq : SimAns (keyIndSpec S) ansK (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp))) =
      Subtype.val <$> (simS (.inr (.inl mp)) :
        OracleComp (unifSpec + specAnsAt (keyIndSpec S) ansK)
          { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (WKI ℓ Pt S) ansB (.inl mp) a }) := by
    have h0 := fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK
      (OracleSpec.query (spec := unifSpec + (WKI ℓ Pt S)) (.inr (.inl mp)) :
        OracleComp (unifSpec + (WKI ℓ Pt S)) ((MPrimGA ℓ Pt).Range mp))
    rw [simulateQ_spec_query, simulateQ_spec_query] at h0
    change SimAns (keyIndSpec S) ansK (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp))) =
      simulateQ simS (Subtype.val <$>
        (OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) ansB)
          (.inr (.inl mp)) :
          OracleComp (unifSpec + specAnsAt (WKI ℓ Pt S) ansB)
            { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (WKI ℓ Pt S) ansB (.inl mp) a })) at h0
    rw [simulateQ_map, simulateQ_spec_query] at h0; exact h0
  rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind, simulateQ_bind]
  have hLiftMp : (simulateQ (fb3aObsLiftImpl P MP)
      (simMPrimAdv ℓ Pt MP (BhGA S ℓ) (.inr (.inl mp)))).run st =
      (fun a => (a, st)) <$> simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp)) := by
    rcases mp with p | sp <;> exact fb3aObsLift_liftM_probComp P MP _ st
  rw [hLiftMp, simulateQ_map, hQEq, Functor.map_map, bind_map_left]; rfl

/-- Raw `ramExec` expansion at a `.query` instruction (without `restrictAnsAt`). -/
theorem fb3aRamExec_query_raw {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} (c : RAMCfg r)
    {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hpre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime)
    (hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    ramExec (spec := spec) w p maxTime c =
      (OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= fun a =>
        let bits := BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')
        let ws := packBits w bits
        let nw := wordsFor w (c.data.regs len)
        if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
           c.time + 1 + nw + ws.length ≤ maxTime then
          ramExec (spec := spec) w p maxTime {
              pc := c.pc + 1
              data := ⟨Function.update c.data.regs outLen bits.length,
                writeWords c.data.mem (c.data.regs outR) ws⟩
              time := c.time + 1 + nw + ws.length
              queries := c.queries + 1
              touched := c.touched ∪
                Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
                Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
        else pure none :=
  ramExec_query_raw w maxTime c hp hpre hFitsIn hDec

/-- Raw `ramExec` expansion at a `.rand` instruction (without `restrictAnsAt`). -/
theorem fb3aRamExec_rand_raw {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} (c : RAMCfg r)
    {d s : Fin r}
    (hp : p[c.pc]? = some (.rand d s))
    (hpre : c.time + 1 ≤ maxTime) (hFitS : Fits w (c.data.regs s)) :
    ramExec (spec := spec) w p maxTime c =
      (OracleSpec.query (spec := unifSpec + spec) (.inl (c.data.regs s)) :
        OracleComp (unifSpec + spec) (Fin (c.data.regs s + 1))) >>= fun v =>
        ramExec (spec := spec) w p maxTime
          ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ :=
  ramExec_rand_raw w maxTime c hp hpre hFitS

end PublicContracts

/-! ## §2. Stage-1 Canonical Query Predicate & Per-`MPrimGA`-Query Word Budget -/

section Stage1BufSpec

/-- Parametric Stage-1 canonical query-buffer invariant (definitionally equal to
`CliHop1Linker.hop1QBufOK` when `Pt = X25519Pt`). -/
@[expose] def fb3aStage1QBufOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ nIO rawLen : ℕ) (bs : List Bool) : Prop :=
  match bs with
  | false :: _ =>
      rawLen ≤ 1024 ∧
      ∀ (mq : (MPrimGA ℓ Pt).Domain) (rem : List Bool),
        BitCodec.decode (α := (WBH ℓ Pt S).Domain) bs = some (.inl mq, rem) →
        (BitCodec.encode mq).length ≤ 1024 ∧ mprimAnsBudget ℓ mq ≤ 2 ^ 17
  | _ =>
      rawLen ≤ nIO + 1 ∧
      ∃ bq : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode bq

/-- Every `MPrimGA` query of Stage 1 satisfying `fb3aStage1QBufOK` uses `≤ 4096` total I/O words
(`nw + ws.length ≤ 4096`) for any `w ≥ 64`. -/
theorem fb3aWordsFor_mprim_le {S : Setup} {ℓ w rawLen : ℕ} {Pt : Type} [BitCodec Pt]
    {ansB : (WKI ℓ Pt S).Domain → ℕ}
    (hw64 : 64 ≤ w) (hRaw : rawLen ≤ 1024)
    {mq : (MPrimGA ℓ Pt).Domain}
    (hMqLen : (BitCodec.encode mq).length ≤ 1024)
    (hMqAns : mprimAnsBudget ℓ mq ≤ 2 ^ 17)
    (hAnsMLe : ansB (.inl mq) ≤ mprimAnsBudget ℓ mq)
    {ans : (MPrimGA ℓ Pt).Range mq}
    (hShort : ShortAnsAt (WKI ℓ Pt S) ansB (.inl mq) ans) :
    wordsFor w rawLen + (packBits w (BitCodec.encode (⟨.inl mq, ans⟩ :
        Σ q' : (WKI ℓ Pt S).Domain, (WKI ℓ Pt S).Range q'))).length ≤ 4096 := by
  have hEncLen : (BitCodec.encode (⟨.inl mq, ans⟩ :
      Σ q' : (WKI ℓ Pt S).Domain, (WKI ℓ Pt S).Range q')).length ≤ 1 + 1024 + 2 ^ 17 := by
    have h0 : (BitCodec.encode (.inl mq : (WKI ℓ Pt S).Domain)).length =
        1 + (BitCodec.encode mq).length := by
      change (false :: BitCodec.encode mq).length = _; simp; pm_omega
    have hS : _ ≤ (BitCodec.encode (.inl mq : (WKI ℓ Pt S).Domain)).length +
        ansB (.inl mq) := hShort
    pm_omega
  rw [packBits_length (by pm_omega)]
  have h1 : wordsFor w rawLen ≤ 17 := by
    have := wordsFor_mono w hRaw
    have : wordsFor w 1024 ≤ 17 := by
      simp only [wordsFor, show ¬ w = 0 by pm_omega, ↓reduceIte]
      exact Nat.div_le_of_le_mul (by pm_omega)
    pm_omega
  have h2 : wordsFor w (EncPair (WKI ℓ Pt S) (.inl mq) ans).length ≤ 2066 := by
    have := wordsFor_mono w hEncLen
    have : wordsFor w (1 + 1024 + 2 ^ 17) ≤ 2066 := by
      simp only [wordsFor, show ¬ w = 0 by pm_omega, ↓reduceIte]
      exact Nat.div_le_of_le_mul (by pm_omega)
    pm_omega
  pm_omega

end Stage1BufSpec

/-! ## §3. Bank-1 Stubs, `FB3AR1Rel` Builders, & Unified Phase Engine (`fb3aR1Phase_rec`) -/

section R1PhaseSim

private theorem compileCallPtrLen_dnq (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime off : ℕ}
    {ptr len : Fin P.R₁.r}
    (hp0 : P.prog[off]? = some (.const regAPtr (bankSz P.w)))
    (hp1 : P.prog[off + 1]? = some (.copy regALen (Emb1 P.hr₁ len)))
    (hp2 : P.prog[off + 2]? = some (.branch (.eq regALen regZero) (off + 4)))
    (hp3 : P.prog[off + 3]? = some (.bin .add regAPtr regAPtr (Emb1 P.hr₁ ptr)))
    (c : RAMCfg P.regs) (hpc : c.pc = off) (hZ : c.data.regs regZero = 0)
    (hPtrFit : c.data.regs (Emb1 P.hr₁ len) ≠ 0 → c.data.regs (Emb1 P.hr₁ ptr) < bankSz P.w)
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ s4 : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c s4 ∧
      s4.pc = off + 4 ∧ s4.data.mem = c.data.mem ∧ s4.queries = c.queries ∧
      s4.touched = c.touched ∧ s4.time ≤ c.time + 4 ∧
      s4.data.regs regAPtr = (if c.data.regs (Emb1 P.hr₁ len) = 0 then bankSz P.w
         else bankSz P.w + c.data.regs (Emb1 P.hr₁ ptr)) ∧
      s4.data.regs regALen = c.data.regs (Emb1 P.hr₁ len) ∧
      (∀ rg : Fin P.regs, rg ≠ regAPtr → rg ≠ regALen → s4.data.regs rg = c.data.regs rg) := by
  have hPow := G.pow_eq; have hBkGe := G.bank_ge_32
  have hFitB : Fits P.w (bankSz P.w) := by unfold Fits; pm_omega
  let s1 : RAMCfg P.regs :=
    ⟨off + 1, c.data.set regAPtr (bankSz P.w), c.time + 1, c.queries, c.touched⟩
  let s2 : RAMCfg P.regs :=
    ⟨off + 2, s1.data.set regALen (c.data.regs (Emb1 P.hr₁ len)),
     s1.time + 1, s1.queries, s1.touched⟩
  have d0 : DetNonQuery P.w P.prog maxTime c s1 := by
    simpa [s1, hpc] using dnq_const c (by rw [hpc]; exact hp0) hFitB (by pm_omega)
  have d1 : DetNonQuery P.w P.prog maxTime s1 s2 :=
    dnq_copy s1 hp1 (by dsimp only [s1, RAMData.set]; r1_upd) (by dsimp [s1]; pm_omega)
  have hZ2 : s2.data.regs regZero = 0 := by
    dsimp only [s2, s1, RAMData.set]; r1_upd; exact hZ
  have hAL2 : s2.data.regs regALen = c.data.regs (Emb1 P.hr₁ len) := by
    simp [s2, RAMData.set]
  by_cases hl0 : c.data.regs (Emb1 P.hr₁ len) = 0
  · refine ⟨⟨off + 4, s2.data, s2.time + 1, s2.queries, s2.touched⟩,
      d0.trans (d1.trans (dnq_branch_eq_true s2 hp2 (by rw [hAL2, hZ2, hl0])
        (by dsimp [s2, s1]; pm_omega))),
      rfl, rfl, rfl, rfl, by dsimp [s2, s1]; pm_omega,
      by simp only [s2, s1, RAMData.set, hl0, ↓reduceIte]; r1_upd,
      hAL2, fun rg h1 h2 => by
        simp [s2, s1, RAMData.set, Function.update_of_ne h2, Function.update_of_ne h1]⟩
  · have hPtrLt := hPtrFit hl0
    let s3 : RAMCfg P.regs := ⟨off + 3, s2.data, s2.time + 1, s2.queries, s2.touched⟩
    let s4 : RAMCfg P.regs :=
      ⟨off + 4, s3.data.set regAPtr (bankSz P.w + c.data.regs (Emb1 P.hr₁ ptr)),
       s3.time + 1, s3.queries, s3.touched⟩
    have d2 := dnq_branch_eq_false (w := P.w) (maxTime := maxTime) s2 hp2
      (by rw [hAL2, hZ2]; exact hl0) (by dsimp [s2, s1]; pm_omega)
    have d3 : DetNonQuery P.w P.prog maxTime s3 s4 :=
      dnq_bin s3 hp3 (by dsimp only [s3, s2, s1, RAMData.set, RAMBinOp.eval]; r1_upd)
        (by unfold Fits; pm_omega) (by dsimp [s3, s2, s1]; pm_omega)
    exact ⟨s4, d0.trans (d1.trans (d2.trans d3)), rfl, rfl, rfl, rfl,
      by dsimp [s4, s3, s2, s1]; pm_omega, by simp [s4, RAMData.set, hl0],
      by dsimp only [s4, s3, RAMData.set]; r1_upd; exact hAL2,
      fun rg h1 h2 => by
        simp [s4, s3, s2, s1, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]⟩

/-- 11-instruction `compileCallQStub` executes in `≤ 10` deterministic non-query steps. -/
theorem compileCallQStub_detNonQuery (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    {qCallPC off k pc : ℕ} {ptr len outR outLen : Fin P.R₁.r}
    (hProg : ProgAt P.prog off (compileCallQStub (r_A := P.r_A) (embStage fb3aJ0 P.hr₁)
      (bankSz P.w) (bankSz P.w) qCallPC off k (pc, ptr, len, outR, outLen)))
    (c : RAMCfg P.regs) (hpc : c.pc = off) (hZ : c.data.regs regZero = 0)
    (hPtrFit : c.data.regs (Emb1 P.hr₁ len) ≠ 0 → c.data.regs (Emb1 P.hr₁ ptr) < bankSz P.w)
    (hFitK : Fits P.w k) (hTime : c.time + 10 ≤ maxTime) :
    ∃ c' : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = qCallPC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + 10 ∧
      c'.data.regs regAPtr = (if c.data.regs (Emb1 P.hr₁ len) = 0 then bankSz P.w
         else bankSz P.w + c.data.regs (Emb1 P.hr₁ ptr)) ∧
      c'.data.regs regALen = c.data.regs (Emb1 P.hr₁ len) ∧
      c'.data.regs regAOut = (if c.data.regs (Emb1 P.hr₁ outR) < bankSz P.w
         then bankSz P.w + c.data.regs (Emb1 P.hr₁ outR) else bankSz P.w) ∧
      c'.data.regs regRetIdx = k ∧
      ∀ rg : Fin P.regs, rg ∉ ([regAPtr, regALen, regAOut, regTmp1, regRetIdx] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hPow := G.pow_eq; have hBkGe := G.bank_ge_32
  have hFitB : Fits P.w (bankSz P.w) := by unfold Fits; pm_omega
  have hp : ∀ (i : ℕ) (hi : i < 11), P.prog[off + i]? = some ((compileCallQStub (r_A := P.r_A)
      (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w) qCallPC off k
      (pc, ptr, len, outR, outLen))[i]'(by simp [compileCallQStub]; exact hi)) :=
    fun i hi => hProg i (by simp [compileCallQStub]; exact hi)
  obtain ⟨s4, dP1, hpc4, hmem4, hq4, htc4, ht4, hAP4, hAL4, hFr4⟩ :=
    compileCallPtrLen_dnq P G (maxTime := maxTime)
      (by simpa [compileCallQStub] using hp 0 (by decide))
      (by simpa [compileCallQStub] using hp 1 (by decide))
      (by simpa [compileCallQStub] using hp 2 (by decide))
      (by simpa [compileCallQStub] using hp 3 (by decide)) c hpc hZ hPtrFit (by pm_omega)
  let s5 : RAMCfg P.regs :=
    ⟨off + 5, s4.data.set regAOut (bankSz P.w), s4.time + 1, s4.queries, s4.touched⟩
  let s6 : RAMCfg P.regs :=
    ⟨off + 6, s5.data.set regTmp1 (bankSz P.w), s5.time + 1, s5.queries, s5.touched⟩
  have d4 : DetNonQuery P.w P.prog maxTime s4 s5 := by
    simpa [s5, hpc4] using dnq_const s4 (by rw [hpc4]; exact hp 4 (by decide)) hFitB (by pm_omega)
  have d5 : DetNonQuery P.w P.prog maxTime s5 s6 :=
    dnq_const s5 (hp 5 (by decide)) hFitB (by dsimp [s5]; pm_omega)
  have hOut6 : s6.data.regs (Emb1 P.hr₁ outR) = c.data.regs (Emb1 P.hr₁ outR) := by
    dsimp only [s6, s5, RAMData.set]; r1_upd
    exact hFr4 (Emb1 P.hr₁ outR) (by r1_ne) (by r1_ne)
  have hT1_6 : s6.data.regs regTmp1 = bankSz P.w := by simp [s6, RAMData.set]
  have hP2 : ∃ s9 : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime s6 s9 ∧ s9.pc = off + 9 ∧ s9.data.mem = c.data.mem ∧
      s9.queries = c.queries ∧ s9.touched = c.touched ∧ s9.time ≤ c.time + 8 ∧
      s9.data.regs regAPtr = s4.data.regs regAPtr ∧ s9.data.regs regALen = s4.data.regs regALen ∧
      s9.data.regs regAOut = (if c.data.regs (Emb1 P.hr₁ outR) < bankSz P.w
        then bankSz P.w + c.data.regs (Emb1 P.hr₁ outR) else bankSz P.w) ∧
      (∀ rg : Fin P.regs, rg ∉ ([regAPtr, regALen, regAOut, regTmp1] : List _) →
        s9.data.regs rg = c.data.regs rg) := by
    by_cases hOutLt : c.data.regs (Emb1 P.hr₁ outR) < bankSz P.w
    · let s8 : RAMCfg P.regs := ⟨off + 8, s6.data, s6.time + 1, s6.queries, s6.touched⟩
      let s9 : RAMCfg P.regs :=
        ⟨off + 9, s8.data.set regAOut (bankSz P.w + c.data.regs (Emb1 P.hr₁ outR)),
         s8.time + 1, s8.queries, s8.touched⟩
      have d6 := dnq_branch_lt_true (w := P.w) (maxTime := maxTime) s6 (hp 6 (by decide))
        (by rw [hOut6, hT1_6]; exact hOutLt) (by dsimp [s6, s5]; pm_omega)
      have d8 : DetNonQuery P.w P.prog maxTime s8 s9 :=
        dnq_bin s8 (hp 8 (by decide))
          (by dsimp only [s8, RAMBinOp.eval]; rw [hOut6]; dsimp only [s6, s5, RAMData.set]; r1_upd)
          (by unfold Fits; pm_omega) (by dsimp [s8, s6, s5]; pm_omega)
      exact ⟨s9, d6.trans d8, rfl, hmem4, hq4, htc4, by dsimp [s9, s8, s6, s5]; pm_omega,
        by dsimp only [s9, s8, s6, s5, RAMData.set]; r1_upd,
        by dsimp only [s9, s8, s6, s5, RAMData.set]; r1_upd,
        by simp [s9, RAMData.set, hOutLt], fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [s9, s8, s6, s5, RAMData.set, Function.update_of_ne hrg.2.2.1,
            Function.update_of_ne hrg.2.2.2, hFr4 rg hrg.1 hrg.2.1]⟩
    · let s7 : RAMCfg P.regs := ⟨off + 7, s6.data, s6.time + 1, s6.queries, s6.touched⟩
      exact ⟨⟨off + 9, s7.data, s7.time + 1, s7.queries, s7.touched⟩,
        (dnq_branch_lt_false s6 (hp 6 (by decide)) (by rw [hOut6, hT1_6]; exact hOutLt)
          (by dsimp [s6, s5]; pm_omega)).trans
          (dnq_jump s7 (hp 7 (by decide)) (by dsimp [s7, s6, s5]; pm_omega)),
        rfl, hmem4, hq4, htc4, by dsimp [s7, s6, s5]; pm_omega,
        by dsimp only [s7, s6, s5, RAMData.set]; r1_upd,
        by dsimp only [s7, s6, s5, RAMData.set]; r1_upd,
        by simp only [s7, s6, s5, RAMData.set, hOutLt, ↓reduceIte]; r1_upd,
        fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [s7, s6, s5, RAMData.set, Function.update_of_ne hrg.2.2.2,
            Function.update_of_ne hrg.2.2.1, hFr4 rg hrg.1 hrg.2.1]⟩
  obtain ⟨s9, dP2, hpc9, hmem9, hq9, htc9, ht9, hAP9, hAL9, hAO9, hFr9⟩ := hP2
  let s10 : RAMCfg P.regs :=
    ⟨off + 10, s9.data.set regRetIdx k, s9.time + 1, s9.queries, s9.touched⟩
  have d9 : DetNonQuery P.w P.prog maxTime s9 s10 := by
    simpa [s10, hpc9] using dnq_const s9 (by rw [hpc9]; exact hp 9 (by decide)) hFitK (by pm_omega)
  have d10 := dnq_jump (w := P.w) (maxTime := maxTime) s10 (hp 10 (by decide)) (by dsimp [s10]; pm_omega)
  exact ⟨_, dP1.trans (d4.trans (d5.trans (dP2.trans (d9.trans d10)))),
    rfl, hmem9, hq9, htc9, by dsimp [s10]; pm_omega,
    by dsimp only [s10, RAMData.set]; r1_upd; rw [hAP9, hAP4],
    by dsimp only [s10, RAMData.set]; r1_upd; rw [hAL9, hAL4],
    by dsimp only [s10, RAMData.set]; r1_upd; exact hAO9,
    by simp [s10, RAMData.set], fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp [s10, RAMData.set, Function.update_of_ne hrg.2.2.2.2]
      exact hFr9 rg (by simp [hrg])⟩

/-- 5-instruction `compileCallHStub` executes in `≤ 5` deterministic non-query steps. -/
theorem compileCallHStub_detNonQuery (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    {exitPC off pc : ℕ} {ptr len : Fin P.R₁.r}
    (hProg : ProgAt P.prog off (compileCallHStub (r_A := P.r_A) (embStage fb3aJ0 P.hr₁)
      (bankSz P.w) exitPC off (pc, ptr, len)))
    (c : RAMCfg P.regs) (hpc : c.pc = off) (hZ : c.data.regs regZero = 0)
    (hPtrFit : c.data.regs (Emb1 P.hr₁ len) ≠ 0 → c.data.regs (Emb1 P.hr₁ ptr) < bankSz P.w)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = exitPC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + 5 ∧
      c'.data.regs regAPtr = (if c.data.regs (Emb1 P.hr₁ len) = 0 then bankSz P.w
         else bankSz P.w + c.data.regs (Emb1 P.hr₁ ptr)) ∧
      c'.data.regs regALen = c.data.regs (Emb1 P.hr₁ len) ∧
      ∀ rg : Fin P.regs, rg ≠ regAPtr → rg ≠ regALen → c'.data.regs rg = c.data.regs rg := by
  have hp : ∀ (i : ℕ) (hi : i < 5), P.prog[off + i]? = some ((compileCallHStub (r_A := P.r_A)
      (embStage fb3aJ0 P.hr₁) (bankSz P.w) exitPC off (pc, ptr, len))[i]'(by simp [compileCallHStub]; exact hi)) :=
    fun i hi => hProg i (by simp [compileCallHStub]; exact hi)
  obtain ⟨s4, d4, hpc4, hmem4, hq4, htc4, ht4, hAP4, hAL4, hFr4⟩ :=
    compileCallPtrLen_dnq P G (maxTime := maxTime)
      (by simpa [compileCallHStub] using hp 0 (by decide))
      (by simpa [compileCallHStub] using hp 1 (by decide))
      (by simpa [compileCallHStub] using hp 2 (by decide))
      (by simpa [compileCallHStub] using hp 3 (by decide)) c hpc hZ hPtrFit (by pm_omega)
  exact ⟨⟨exitPC, s4.data, s4.time + 1, s4.queries, s4.touched⟩,
    d4.trans (dnq_jump s4 (by rw [hpc4]; exact hp 4 (by decide)) (by pm_omega)),
    rfl, hmem4, hq4, htc4, by dsimp; pm_omega, hAP4, hAL4, hFr4⟩

private theorem isR1PreservedReg_ne_of_val (P : FB3AParams) {rg x : Fin P.regs}
    (hP : IsR1PreservedReg P rg) (hx : x.val < 23 ∨ (40 ≤ x.val ∧ x.val < 2198)) : rg ≠ x := by
  intro heq; subst heq
  rcases hP with rfl | rfl | rfl | rfl | ⟨j, rfl⟩
  all_goals (try (have := j.isLt))
  all_goals simp only [regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sFuel1, fb3aJ0,
    rChain, fR, fA, Fin.val_mk] at hx
  all_goals pm_omega

private theorem isR1PreservedReg_not_mem (P : FB3AParams) {rg : Fin P.regs}
    (hP : IsR1PreservedReg P rg) {ws : List (Fin P.regs)}
    (hW : ∀ x ∈ ws, x.val < 23 ∨ (40 ≤ x.val ∧ x.val < 2198)) : rg ∉ ws :=
  fun hm => isR1PreservedReg_ne_of_val P hP (hW rg hm) rfl

private theorem isR1PreservedReg_ne_embR1 (P : FB3AParams) {rg : Fin P.regs}
    (hP : IsR1PreservedReg P rg) (d : Fin P.R₁.r) : rg ≠ Emb1 P.hr₁ d :=
  isR1PreservedReg_ne_of_val P hP
    (Or.inr ⟨by fb3aR1_reg_val, by have := d.isLt; have := P.hr₁; fb3aR1_reg_val⟩)

theorem isR1PreservedReg_disj (P : FB3AParams) {rg : Fin P.regs} (h : IsR1PreservedReg P rg) :
    rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧ rg ≠ regTmp3 ∧ rg ≠ regCur ∧ rg ≠ regSrcB ∧
    rg ≠ regAPtr ∧ rg ≠ regALen ∧ rg ≠ regAOut ∧ rg ≠ regRetIdx ∧
    rg ≠ regOutPtr ∧ rg ≠ regOutLen ∧ rg ≠ regHubCaller hrChain ∧
    rg ≠ sSavePh fb3aJ0 ∧ rg ≠ fbCapR1Mp ∧
    (∀ i : Fin P.R₁.r, rg ≠ Emb1 P.hr₁ i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i => isR1PreservedReg_ne_embR1 P h i⟩
  all_goals exact isR1PreservedReg_ne_of_val P h (by fb3aR1_reg_val)

private theorem embR1_ne_of_val (P : FB3AParams) {x : Fin P.regs} (hx : x.val < 150) (d : Fin P.R₁.r) :
    x ≠ Emb1 P.hr₁ d := by r1_ne

private def FB3AR1Frame (P : FB3AParams) (c_L c_n : RAMCfg P.regs) : Prop :=
  (∀ addr < bankSz P.w, c_n.data.mem addr = c_L.data.mem addr) ∧
  (∀ u < P.slotWords, c_n.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
    c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
  (∀ rg, IsR1PreservedReg P rg → c_n.data.regs rg = c_L.data.regs rg)

private theorem FB3AR1Exit.liftFrame {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {S_R2 maxTime_R1 exitPC : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {st st' st_ex : FB3AR1RunSt P} {c_R1 c_R1' c_R1_end : RAMCfg P.R₁.r}
    {c_L c_L' c_ex : RAMCfg P.regs} {out_R1 : List Bool}
    (hEx : FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 exitPC post_R1 st' c_R1' c_L' out_R1 c_R1_end c_ex st_ex)
    (hTR : c_R1.time ≤ c_R1'.time) (hLe' : st'.le st)
    (hTL : c_L'.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time) + st.timeDelta P st')
    (hFr : FB3AR1Frame P c_L c_L') :
    FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 exitPC post_R1 st c_R1 c_L out_R1 c_R1_end c_ex st_ex :=
  hEx.lift hTR hLe' hTL hFr.1 hFr.2.1 hFr.2.2

private theorem FB3AR1Exit.liftSame {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {S_R2 maxTime_R1 exitPC : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {st st_ex : FB3AR1RunSt P} {c_R1 c_R1' c_R1_end : RAMCfg P.R₁.r}
    {c_L c_L' c_ex : RAMCfg P.regs} {out_R1 : List Bool}
    (hEx : FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 exitPC post_R1 st c_R1' c_L' out_R1 c_R1_end c_ex st_ex)
    (hTR : c_R1.time ≤ c_R1'.time) (hTL : c_L'.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time))
    (hFr : FB3AR1Frame P c_L c_L') :
    FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 exitPC post_R1 st c_R1 c_L out_R1 c_R1_end c_ex st_ex :=
  hEx.liftFrame hTR st.le_refl (by
    rw [st.timeDelta_self]
    pm_omega) hFr

section R1RelPriv

variable {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
  {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}

private abbrev FB3AR1Rel.capR1 (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) := h.2.2.1
private abbrev FB3AR1Rel.embR2 (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev FB3AR1Rel.memR2 (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev FB3AR1Rel.embR1 (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private abbrev FB3AR1Rel.memR1 (h : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem FB3AR1Rel.of_val_keep {c_R1_mp' : ℕ} {c_R1' : RAMCfg P.R₁.r} {c_L' : RAMCfg P.regs}
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L)
    (hKeep : ∀ rg : Fin P.regs,
      ((rg.val < 10 ∨ rg.val = 46 ∨ rg.val = 62 ∨ (64 ≤ rg.val ∧ rg.val ≤ 72)) ∨ 406 ≤ rg.val) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hFits' : RAMDataFits P.w c_L'.data) (hCap1' : c_L'.data.regs fbCapR1Mp = c_R1_mp')
    (hMem2' : ∀ u < bankSz P.w, c_L'.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hEmb1' : ∀ i : Fin P.R₁.r, c_L'.data.regs (Emb1 P.hr₁ i) = c_R1'.data.regs i)
    (hMem1' : ∀ u < bankSz P.w, c_L'.data.mem (bankSz P.w + u) = c_R1'.data.mem u) :
    FB3AR1Rel P c_R1_mp' snap2 caps fuel_bh c0 c1 c_R1' c_L' := by
  have hk (rg : Fin P.regs) (h : rg.val < 10 ∨ rg.val = 46 ∨ rg.val = 62 ∨
      (64 ≤ rg.val ∧ rg.val ≤ 72) := by fb3aR1_reg_val) := hKeep rg (Or.inl h)
  exact ⟨FB3ASysInv.of_val_keep hRel.1 fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      exact hKeep rg (Or.inl (by pm_omega)),
    hFits', hCap1',
    (hk _).trans hRel.2.2.2.1, (hk _).trans hRel.2.2.2.2.1, (hk _).trans hRel.2.2.2.2.2.1,
    (hk _).trans hRel.2.2.2.2.2.2.1, (hk _).trans hRel.2.2.2.2.2.2.2.1,
    (hk _).trans hRel.2.2.2.2.2.2.2.2.1, (hk _).trans hRel.2.2.2.2.2.2.2.2.2.1,
    (hk _).trans hRel.2.2.2.2.2.2.2.2.2.2.1, (hk _).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1,
    fun i => (hKeep _ (Or.inr (by fb3aR1_reg_val))).trans (hRel.embR2 i),
    hMem2', hEmb1', hMem1'⟩

end R1RelPriv

theorem FB3AR1Rel.set_embR1 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L)
    (d : Fin P.R₁.r) {v : ℕ} (hv : Fits P.w v)
    (c_R1' : RAMCfg P.R₁.r) (c_L' : RAMCfg P.regs)
    (hdR : c_R1'.data = c_R1.data.set d v)
    (hdL : c_L'.data = c_L.data.set (Emb1 P.hr₁ d) v) :
    FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L' := by
  have hNe : ∀ rg : Fin P.regs, (rg.val < 150 ∨ 406 ≤ rg.val) →
      c_L'.data.regs rg = c_L.data.regs rg := fun rg hrg => by
    have := d.isLt
    have := P.hr₁
    rw [hdL]
    dsimp only [RAMData.set]
    r1_upd
  refine hRel.of_val_keep (fun rg hrg => hNe rg (by pm_omega))
    ⟨fun rg => by
        rw [hdL]
        dsimp only [RAMData.set]
        by_cases h : rg = Emb1 P.hr₁ d
        · subst h
          rw [Function.update_self]
          exact hv
        · rw [Function.update_of_ne h]
          exact hRel.2.1.1 rg,
      hdL ▸ hRel.2.1.2⟩
    ((hNe _ (Or.inl (by fb3aR1_reg_val))).trans hRel.capR1)
    (fun u hu => (congrArg RAMData.mem hdL ▸ hRel.memR2 u hu))
    (fun i => by
      rw [hdR, hdL]
      dsimp only [RAMData.set]
      by_cases hEq : i = d
      · subst hEq
        simp
      · rw [Function.update_of_ne (fun h => hEq (embStage_injective fb3aJ0 P.hr₁ (fR_injective h))),
          Function.update_of_ne hEq]
        exact hRel.embR1 i)
    (fun u hu => hdR ▸ hdL ▸ hRel.memR1 u hu)

private theorem r1_binTree_disp (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (p_R1 : RAMProgram P.R₁.r) (basePC maxTime_L k pc_R1 : ℕ) (ptr len outR outLen : Fin P.R₁.r)
    (hLen40 : p_R1.length < 2 ^ 40)
    (hk : k < (advQuerySitesAux 0 p_R1).length)
    (hSite : (advQuerySitesAux 0 p_R1)[k]'hk = (pc_R1, ptr, len, outR, outLen))
    (hDispP : ProgAt P.prog (relocCallDispPC2 basePC p_R1)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p_R1).length) 0
        (relocCallDispPC2 basePC p_R1)
        (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) basePC p_R1 (advQuerySitesAux 0 p_R1))))
    (c_in : RAMCfg P.regs) (hpc : c_in.pc = relocCallDispPC2 basePC p_R1)
    (hRet : c_in.data.regs regRetIdx = k) (hTime : c_in.time + 82 ≤ maxTime_L) :
    ∃ c_n : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime_L c_in c_n ∧
      c_n.pc = basePC + callOff2 p_R1 (pc_R1 + 1) ∧
      c_n.data.mem = c_in.data.mem ∧ c_n.touched = c_in.touched ∧ c_n.time ≤ c_in.time + 82 ∧
      c_n.data.regs (Emb1 P.hr₁ outLen) = c_in.data.regs regOutLen ∧
      ∀ rg : Fin P.regs, rg ≠ Emb1 P.hr₁ outLen → rg ≠ regTmp1 →
        c_n.data.regs rg = c_in.data.regs rg := by
  have hwLo := G.hw_lo
  have hSitesLen : (advQuerySitesAux 0 p_R1).length ≤ p_R1.length := advQuerySitesAux_length_le 0 p_R1
  have hPow40 : 2 ^ 40 < 2 ^ P.w := by bound_solve
  have hFuel40 : advDispFuel (advQuerySitesAux 0 p_R1).length ≤ 40 :=
    advDispFuel_le_of_lt_pow (by decide) (lt_of_le_of_lt hSitesLen hLen40)
  let leaves := callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) basePC p_R1 (advQuerySitesAux 0 p_R1)
  have hLeavesLen : leaves.length = (advQuerySitesAux 0 p_R1).length :=
    by simp [leaves, callDispLeaves2]
  obtain ⟨c_n, dBin, hpcN, hmemN, _, htcN, htN, hOutN, hFrN⟩ :=
    binTreeDisp_det (w := P.w) (maxTime := maxTime_L) (tgtPC := basePC + callOff2 p_R1 (pc_R1 + 1))
      regRetIdx regTmp1 regOutLen ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩
      (advDispFuel (advQuerySitesAux 0 p_R1).length) (relocCallDispPC2 basePC p_R1)
      leaves k (hLeavesLen ▸ hk) (hLeavesLen.symm ▸ le_two_pow_advDispFuel _)
      (by
        unfold Fits
        rw [hLeavesLen]
        pm_omega)
      hDispP (by simp only [leaves, callDispLeaves2, List.getElem_map, hSite])
      (embR1_ne_of_val P (x := regTmp1) (by fb3aR1_reg_val) outLen).symm
      c_in hpc hRet (by pm_omega)
  exact ⟨c_n, dBin, hpcN, hmemN, htcN, by pm_omega, hOutN, hFrN⟩

section R1Engine

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 : ℕ}

private abbrev r1QCont {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) (c : RAMCfg r)
    (ptr len outR outLen : Fin r) (q : (WBH ℓ Pt S).Domain)
    (a : (WBH ℓ Pt S).Range q) : OComp (WBH ℓ Pt S) (Option (List Bool × RAMCfg r)) :=
  let bits := EncPair (WBH ℓ Pt S) q a
  let ws := packBits w bits
  let nw := wordsFor w (c.data.regs len)
  if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
      c.time + 1 + nw + ws.length ≤ maxTime then
    ramExec (spec := WBH ℓ Pt S) w p maxTime (ramQueryNext w c ptr len outR outLen bits)
  else pure none

private structure R1Ctx (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) (S_R2 : ℕ) where
  env : FB3AR1Env S ℓ Pt P G S_R2
  ansB : (WKI ℓ Pt S).Domain → ℕ
  hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q
  U : FB3AR1CallUnit P
  maxTime_R1 : ℕ
  Q_R1 : ℕ
  S_R1 : ℕ
  maxTime_L : ℕ
  post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop

private structure R1Good (C : R1Ctx (S := S) (ℓ := ℓ) (Pt := Pt) P G S_R2) (fuel : ℕ)
    (st : FB3AR1RunSt P) (c_R1 : RAMCfg P.R₁.r) (c_L : RAMCfg P.regs) : Prop where
  hH : ramRunHaltsAt (WBH ℓ Pt S) P.w C.U.p_R1 C.maxTime_R1 C.Q_R1 C.S_R1 (AnsBH ℓ Pt S)
    (fun s => ∀ a ∈ s, a < bankSz P.w) C.post_R1 fuel c_R1
  hCan : ramCanonQueriesWhere (WBH ℓ Pt S) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
    C.U.p_R1 C.maxTime_R1 (AnsBH ℓ Pt S) fuel c_R1
  hFitsR : RAMDataFits P.w c_R1.data
  hFitsSnap : RAMDataFits P.w st.snap2.data
  hLoop : st.loopW S ℓ Pt S_R2
  hRel : st.rel c_R1 c_L
  hpcL : c_L.pc = C.U.basePC + callOff2 C.U.p_R1 c_R1.pc
  hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w
  hTime : c_L.time + 2 * (C.maxTime_R1 - c_R1.time) + st.timeRem P + 22 * P.nIO + 120 ≤ C.maxTime_L

private abbrev r1ExecR (C : R1Ctx (S := S) (ℓ := ℓ) (Pt := Pt) P G S_R2) (c_R1 : RAMCfg P.R₁.r) :=
  ramExec (spec := WBH ℓ Pt S) P.w C.U.p_R1 C.maxTime_R1 c_R1

private abbrev r1SimL (C : R1Ctx (S := S) (ℓ := ℓ) (Pt := Pt) P G S_R2) (c_L : RAMCfg P.regs) :=
  SimAns (WKI ℓ Pt S) C.ansB (ramExec (spec := WKI ℓ Pt S) P.w P.prog C.maxTime_L c_L)

private abbrev r1Exit (C : R1Ctx (S := S) (ℓ := ℓ) (Pt := Pt) P G S_R2) :=
  FB3AR1Exit S ℓ Pt P S_R2 C.maxTime_R1 C.U.exitPC C.post_R1

private abbrev r1QBind (C : R1Ctx (S := S) (ℓ := ℓ) (Pt := Pt) P G S_R2) (c_R1 : RAMCfg P.R₁.r)
    (ptr len outR outLen : Fin P.R₁.r) (q : (WBH ℓ Pt S).Domain) :=
  (OracleSpec.query (spec := unifSpec + (WBH ℓ Pt S)) (.inr q) :
    OComp (WBH ℓ Pt S) ((WBH ℓ Pt S).Range q)) >>=
    r1QCont (S := S) (ℓ := ℓ) (Pt := Pt) P.w C.maxTime_R1 C.U.p_R1 c_R1 ptr len outR outLen q

private abbrev R2HandlePost (P : FB3AParams) (S_R2 : ℕ) (st : FB3AR1RunSt P)
    (gq : (BhGA S ℓ).Domain) (fuel' tH cH wH : ℕ) (out_R : List Bool)
    (snap' : RAMSnapshot P.R₂.r) : Prop :=
  out_R ≠ [] →
    (∃ ans, BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
      BitCodec.encode gq ++ out_R) ∧
    out_R.length ≤ bhAnsBudgetTight S ℓ gq ∧
    BhAnsWordWFSat P.w S ℓ gq ((bhGame S ℓ).decR gq out_R) ∧
    KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel'
      (if bhQueryKind gq = 1 then st.c0 else st.c0 - 1)
      (if bhQueryKind gq = 1 then st.c1 - 1 else st.c1)
      (st.tR2 - tH) (st.cR2 - cH) (st.wR2 - wH) snap'

private theorem shortAnsAt_bh_of_enc {gq : (BhGA S ℓ).Domain}
    {ans : (BhGA S ℓ).Range gq} {out_R : List Bool}
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = BitCodec.encode gq ++ out_R)
    (hLe : out_R.length ≤ bhAnsBudgetTight S ℓ gq) :
    ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) gq ans := by
  change (BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤ _
  rw [hEnc, List.length_append]
  exact Nat.add_le_add_left hLe _

private theorem shortAnsAt_wbh_of_enc {gq : (BhGA S ℓ).Domain}
    {ans : (BhGA S ℓ).Range gq} {out_R : List Bool}
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = BitCodec.encode gq ++ out_R)
    (hLe : out_R.length ≤ bhAnsBudgetTight S ℓ gq) :
    ShortAnsAt (WBH ℓ Pt S) (AnsBH ℓ Pt S) (.inr gq) ans := by
  change (true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤
    (true :: BitCodec.encode gq).length + bhAnsBudgetTight S ℓ gq
  rw [hEnc]
  simp
  pm_omega

/-- Polymorphic hook table for the unified Bank-1 phase induction engine `fb3aR1Phase_rec`. -/
private structure R1RecHooks (C : R1Ctx (S := S) (ℓ := ℓ) (Pt := Pt) P G S_R2) where
  Goal : FB3AR1RunSt P → RAMCfg P.R₁.r → RAMCfg P.regs → Prop
  onDet : ∀ {st c_R1 c_R1' c_L c_L'},
    r1ExecR C c_R1 = r1ExecR C c_R1' → DetNonQuery P.w P.prog C.maxTime_L c_L c_L' →
    c_R1.time ≤ c_R1'.time → c_L'.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time) →
    FB3AR1Frame P c_L c_L' → Goal st c_R1' c_L' → Goal st c_R1 c_L
  onRand : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs} (d s : Fin P.R₁.r)
    (nextR1 : Fin (c_R1.data.regs s + 1) → RAMCfg P.R₁.r)
    (nextL : Fin (c_R1.data.regs s + 1) → RAMCfg P.regs),
    P.prog[c_L.pc]? = some (.rand (Emb1 P.hr₁ d) (Emb1 P.hr₁ s)) →
    c_L.data.regs (Emb1 P.hr₁ s) = c_R1.data.regs s →
    Fits P.w (c_R1.data.regs s) → c_L.time + 1 ≤ C.maxTime_L →
    (∀ v, nextL v = ⟨c_L.pc + 1, c_L.data.set (Emb1 P.hr₁ d) v.val,
      c_L.time + 1, c_L.queries, c_L.touched⟩) →
    r1ExecR C c_R1 = ((OracleSpec.query (spec := unifSpec + (WBH ℓ Pt S))
      (.inl (c_R1.data.regs s)) : OComp (WBH ℓ Pt S) (Fin (c_R1.data.regs s + 1))) >>=
      fun v => r1ExecR C (nextR1 v)) →
    r1SimL C c_L = ((OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) C.ansB)
      (.inl (c_R1.data.regs s)) :
      OComp (specAnsAt (WKI ℓ Pt S) C.ansB) (Fin (c_R1.data.regs s + 1))) >>=
      fun v => r1SimL C (nextL v)) →
    (∀ v, c_R1.time ≤ (nextR1 v).time ∧ (nextL v).time ≤ c_L.time + 2 * ((nextR1 v).time - c_R1.time) ∧
      FB3AR1Frame P c_L (nextL v) ∧ Goal st (nextR1 v) (nextL v)) →
    Goal st c_R1 c_L
  onHalt : ∀ {st c_R1 c_R1_end c_L c_ex out_R1},
    r1ExecR C c_R1 = pure (some (out_R1, c_R1_end)) →
    DetNonQuery P.w P.prog C.maxTime_L c_L c_ex →
    r1Exit C st c_R1 c_L out_R1 c_R1_end c_ex st → Goal st c_R1 c_L
  onMpAbort : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L c_ab : RAMCfg P.regs}
    (mp : (MPrimGA ℓ Pt).Domain) (ptr len outR outLen : Fin P.R₁.r),
    st.cMp = 0 → r1ExecR C c_R1 = r1QBind C c_R1 ptr len outR outLen (.inl mp) →
    DetNonQuery P.w P.prog C.maxTime_L c_L c_ab → c_ab.pc = P.abortPC → FB3ASysInv P c_ab.data →
    (∀ a ∈ c_ab.touched, a < 4 * bankSz P.w) → c_ab.time + 4 ≤ C.maxTime_L → Goal st c_R1 c_L
  onMpStep : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L c_q : RAMCfg P.regs}
    (mp : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (ptr len outR outLen : Fin P.R₁.r)
    (nextL : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (WKI ℓ Pt S) C.ansB (.inl mp) a } → RAMCfg P.regs),
    1 ≤ st.cMp → r1ExecR C c_R1 = r1QBind C c_R1 ptr len outR outLen (.inl mp) →
    DetNonQuery P.w P.prog C.maxTime_L c_L c_q →
    P.prog[c_q.pc]? = some (.query regAPtr regALen regAOut regOutLen) →
    c_q.time + (1 + wordsFor P.w (c_q.data.regs regALen)) ≤ C.maxTime_L →
    Fits P.w (c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen)) →
    BitCodec.decode (α := (WKI ℓ Pt S).Domain)
      (unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) = some (.inl mp, rem) →
    r1SimL C c_L = ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt (WKI ℓ Pt S) C.ansB)
      (.inr (.inl mp))) : OracleComp _ _) >>= fun ans => r1SimL C (nextL ans)) →
    (∀ ans,
      let bits₁ := EncPair (WBH ℓ Pt S) (.inl mp) ans.1
      let bits := EncPair (WKI ℓ Pt S) (.inl mp) ans.1
      let c_af := ramQueryNext P.w c_q regAPtr regALen regAOut regOutLen bits
      let nR1 := ramQueryNext P.w c_R1 ptr len outR outLen bits₁
      Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + (packBits P.w bits₁).length) ∧
      Fits P.w (c_q.data.regs regAOut + (packBits P.w bits).length) ∧ c_af.time ≤ C.maxTime_L ∧
      DetNonQuery P.w P.prog C.maxTime_L c_af (nextL ans) ∧
      wordsFor P.w (c_q.data.regs regALen) + (packBits P.w bits).length ≤ 4096 ∧
      (c_R1.time < nR1.time ∧ nR1.time ≤ C.maxTime_R1) ∧
      (nextL ans).time ≤ c_L.time + 2 * (nR1.time - c_R1.time) + fb3aStepGlueR1Mp ∧
      FB3AR1Frame P c_L (nextL ans) ∧ Goal st.decMp nR1 (nextL ans)) →
    Goal st c_R1 c_L
  onGameQNone : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L c_ab : RAMCfg P.regs}
    (gq : (BhGA S ℓ).Domain) (ptr len outR outLen : Fin P.R₁.r),
    r1ExecR C c_R1 = r1QBind C c_R1 ptr len outR outLen (.inr gq) →
    (BitCodec.encode gq).length ≤ P.nIO → stepBhCounts st.fuelBh st.c0 st.c1 gq = none →
    DetNonQuery P.w P.prog C.maxTime_L c_L c_ab → c_ab.pc = P.abortPC → FB3ASysInv P c_ab.data →
    (∀ a ∈ c_ab.touched, a < 4 * bankSz P.w) → c_ab.time + 4 ≤ C.maxTime_L → Goal st c_R1 c_L
  onGameQSome : ∀ {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L c_h0 : RAMCfg P.regs}
    {c_R0 : RAMCfg P.R₂.r} (gq : (BhGA S ℓ).Domain) (ptr len outR outLen : Fin P.R₁.r)
    (fuel' c0' c1' tH cH wH : ℕ),
    r1ExecR C c_R1 = r1QBind C c_R1 ptr len outR outLen (.inr gq) →
    (BitCodec.encode gq).length ≤ P.nIO →
    st.fuelBh = fuel' + 1 → (if bhQueryKind gq = 1 then 1 ≤ st.c1 else 1 ≤ st.c0) →
    c0' = (if bhQueryKind gq = 1 then st.c0 else st.c0 - 1) →
    c1' = (if bhQueryKind gq = 1 then st.c1 - 1 else st.c1) →
    stepBhCounts st.fuelBh st.c0 st.c1 gq = some (fuel', c0', c1') →
    tH ≤ stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq → wH ≤ st.wR2 →
    ramLoad P.w st.snap2 (BitCodec.encode gq) = some c_R0 →
    DetNonQuery P.w P.prog C.maxTime_L c_L c_h0 →
    c_h0.pc = P.r2HandlePC + relocR2Off P.R₂.handleP c_R0.pc → c_R0.time = 0 →
    c_h0.time + 2 * (tH - c_R0.time) + 12 * cH + 140 * st.caps.2.2.2.2.2 + 52 ≤ C.maxTime_L →
    (∀ a ∈ c_h0.touched, a < 4 * bankSz P.w) →
    RAMDataFits P.w c_R0.data → FB3AR2Rel P st.caps c_R0 c_h0 →
    ramRunHaltsAt (WKI ℓ Pt S) P.w P.R₂.handleP tH tH S_R2 C.ansB
      (fun s => ∀ a ∈ s, a < bankSz P.w) (R2HandlePost (Pt := Pt) P S_R2 st gq fuel' tH cH wH) tH c_R0 →
    ramCanonQueriesWhere (WKI ℓ Pt S) P.w (fun _ qbs =>
      match qbs with
      | false :: _ => True
      | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
      P.R₂.handleP tH C.ansB tH c_R0 →
    ramMPrimCountAt (WKI ℓ Pt S) P.w P.R₂.handleP tH C.ansB tH cH c_R0 →
    ramMPrimWordsAt (WKI ℓ Pt S) P.w P.R₂.handleP tH C.ansB tH wH c_R0 →
    (∀ (ans : (BhGA S ℓ).Range gq) (out_R : List Bool)
       (c_R_end : RAMCfg P.R₂.r) (c_ex : RAMCfg P.regs) (caps_ex : SixCaps),
      let bits := EncPair (WBH ℓ Pt S) (.inr gq) ans
      let c_R1' := ramQueryNext P.w c_R1 ptr len outR outLen bits
      let st' := st.stepBh ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH
      out_R ≠ [] →
      BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = BitCodec.encode gq ++ out_R →
      out_R.length ≤ bhAnsBudgetTight S ℓ gq →
      st'.loopW S ℓ Pt S_R2 → RAMDataFits P.w c_R_end.data →
      c_ex.pc = P.r1GameRetPC → FB3AR2Rel P caps_ex c_R_end c_ex →
      unpackWords P.w c_ex.data.mem (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen) = out_R →
      (2 * bankSz P.w ≤ c_ex.data.regs regOutPtr ∧
        c_ex.data.regs regOutPtr + wordsFor P.w (c_ex.data.regs regOutLen) ≤ 3 * bankSz P.w) →
      caps_ex.2.2.2.2.2 ≤ st.caps.2.2.2.2.2 →
      c_ex.time + 140 * caps_ex.2.2.2.2.2 ≤ c_h0.time + 2 * tH + 12 * cH + 140 * st.caps.2.2.2.2.2 + 3 →
      (∀ a ∈ c_ex.touched, a < 4 * bankSz P.w) →
      (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) → c_ex.data.mem addr = c_h0.data.mem addr) →
      (∀ rg, IsR2PreservedReg P rg → c_ex.data.regs rg = c_h0.data.regs rg) →
      ∃ c_n : RAMCfg P.regs,
        Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + (packBits P.w bits).length) ∧
        (c_R1.time < c_R1'.time ∧ c_R1'.time ≤ C.maxTime_R1) ∧
        DetNonQuery P.w P.prog C.maxTime_L c_ex c_n ∧
        c_n.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time) + st.timeDelta P st' ∧
        FB3AR1Frame P c_L c_n ∧ Goal st' c_R1' c_n) →
    Goal st c_R1 c_L

private theorem r1_rec_time {cL mR cR tRem tRem' tDel nIO mL cR' cN : ℕ}
    (hT : cL + 2 * (mR - cR) + tRem + 22 * nIO + 120 ≤ mL)
    (hRem : tRem = tRem' + tDel) (hLt : cR < cR') (hLe : cR' ≤ mR)
    (htN : cN ≤ cL + 2 * (cR' - cR) + tDel) :
    cN + 2 * (mR - cR') + tRem' + 22 * nIO + 120 ≤ mL := by omega

private theorem r1_queryNext_emb_mem {c_R1 : RAMCfg P.R₁.r} {c_L c_n : RAMCfg P.regs}
    {ptr len outR outLen : Fin P.R₁.r} {bits : List Bool}
    (hEmbL : ∀ i : Fin P.R₁.r, c_L.data.regs (Emb1 P.hr₁ i) = c_R1.data.regs i)
    (hMemL : ∀ u < bankSz P.w, c_L.data.mem (bankSz P.w + u) = c_R1.data.mem u)
    (hOutN : c_n.data.regs (Emb1 P.hr₁ outLen) = bits.length)
    (hOther : ∀ i : Fin P.R₁.r, i ≠ outLen → c_n.data.regs (Emb1 P.hr₁ i) = c_L.data.regs (Emb1 P.hr₁ i))
    (hOutRLt : c_R1.data.regs outR < bankSz P.w)
    (hMemOutR : ∀ x ∈ Finset.Ico (c_R1.data.regs outR)
      (c_R1.data.regs outR + (packBits P.w bits).length), x < bankSz P.w)
    (hMem1N : ∀ u < bankSz P.w, c_n.data.mem (bankSz P.w + u) =
      writeWords c_L.data.mem (c_R1.data.regs outR + bankSz P.w) (packBits P.w bits) (bankSz P.w + u)) :
    let nR1 := ramQueryNext P.w c_R1 ptr len outR outLen bits
    (∀ i : Fin P.R₁.r, c_n.data.regs (Emb1 P.hr₁ i) = nR1.data.regs i) ∧
    (∀ u < bankSz P.w, c_n.data.mem (bankSz P.w + u) = nR1.data.mem u) := by
  refine ⟨fun i => ?_, fun u hu => ?_⟩
  · dsimp only [ramQueryNext]
    by_cases hEq : i = outLen
    · subst hEq
      rw [Function.update_self]
      exact hOutN
    · rw [Function.update_of_ne hEq]
      exact (hOther i hEq).trans (hEmbL i)
  · rw [hMem1N u hu]
    dsimp only [ramQueryNext]
    simpa [hOutRLt] using (writeWords_bank_eq (outR := c_R1.data.regs outR) hMemL hMemOutR).1 u hu

private theorem fb3aR1Phase_step_query_game {fuel : ℕ}
    (C : R1Ctx (S := S) (ℓ := ℓ) (Pt := Pt) P G S_R2) (H : R1RecHooks C)
    {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L c_r2 : RAMCfg P.regs}
    (hG : R1Good C (fuel + 1) st c_R1 c_L)
    (hDispP : ProgAt P.prog (relocCallDispPC2 C.U.basePC C.U.p_R1)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 C.U.p_R1).length) 0
        (relocCallDispPC2 C.U.basePC C.U.p_R1)
        (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) C.U.basePC C.U.p_R1
          (advQuerySitesAux 0 C.U.p_R1))))
    {ptr len outR outLen : Fin P.R₁.r} {gq : (BhGA S ℓ).Domain}
    {k : ℕ} (hk : k < (advQuerySitesAux 0 C.U.p_R1).length)
    (hSiteQ : (advQuerySitesAux 0 C.U.p_R1)[k]'hk = (0 + c_R1.pc, ptr, len, outR, outLen))
    (hRaw : r1ExecR C c_R1 = r1QBind C c_R1 ptr len outR outLen (.inr gq))
    (hGqLen : (BitCodec.encode gq).length ≤ P.nIO)
    (hAnsR1 : ∀ ans : { a : (BhGA S ℓ).Range gq // ShortAnsAt (WBH ℓ Pt S) (AnsBH ℓ Pt S) (.inr gq) a },
      let bits := EncPair (WBH ℓ Pt S) (.inr gq) ans.1
      let nR1 := ramQueryNext P.w c_R1 ptr len outR outLen bits
      Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + (packBits P.w bits).length) ∧
      nR1.time ≤ C.maxTime_R1 ∧
      ramRunHaltsAt (WBH ℓ Pt S) P.w C.U.p_R1 C.maxTime_R1 C.Q_R1 C.S_R1 (AnsBH ℓ Pt S)
        (fun s => ∀ a ∈ s, a < bankSz P.w) C.post_R1 fuel nR1 ∧
      ramCanonQueriesWhere (WBH ℓ Pt S) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
        C.U.p_R1 C.maxTime_R1 (AnsBH ℓ Pt S) fuel nR1 ∧
      RAMDataFits P.w nR1.data ∧
      ∀ x ∈ Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + (packBits P.w bits).length),
        x < bankSz P.w)
    (dToR2 : DetNonQuery P.w P.prog C.maxTime_L c_L c_r2)
    (hpcR2 : c_r2.pc = P.r1GameQPC) (hmemR2 : c_r2.data.mem = c_L.data.mem)
    (htR2Le : c_r2.time ≤ c_L.time + 19)
    (hR2OfL : ∀ rg : Fin P.regs,
      rg ∉ ([regAPtr, regALen, regAOut, regTmp1, regRetIdx, sSavePh fb3aJ0, regHubCaller hrChain] : List _) →
      c_r2.data.regs rg = c_L.data.regs rg)
    (hFitsR2 : RAMDataFits P.w c_r2.data)
    (hAOR2 : c_r2.data.regs regAOut =
      if c_R1.data.regs outR < bankSz P.w then bankSz P.w + c_R1.data.regs outR else bankSz P.w)
    (hRetR2 : c_r2.data.regs regRetIdx = k) (hPhR2 : c_r2.data.regs (sSavePh fb3aJ0) = C.U.phIdx)
    (hUnpR2 : unpackWords P.w c_r2.data.mem (c_r2.data.regs regAPtr) (c_r2.data.regs regALen) =
      true :: BitCodec.encode gq)
    (hSrcBankR2 : bankSz P.w ≤ c_r2.data.regs regAPtr ∧
      c_r2.data.regs regAPtr + wordsFor P.w (c_r2.data.regs regALen) ≤ 2 * bankSz P.w)
    (hTcR2Sub : c_r2.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w))
    (hRec : ∀ {st' : FB3AR1RunSt P} {c_R1' : RAMCfg P.R₁.r} {c_L' : RAMCfg P.regs},
      R1Good C fuel st' c_R1' c_L' → H.Goal st' c_R1' c_L') :
    H.Goal st c_R1 c_L := by
  let W₁ := WBH ℓ Pt S
  obtain ⟨_, _, _, hFitsSnap, hLoop, hRel, _, hTcL, hTime⟩ := hG
  have hwLo := G.hw_lo
  have hPow := G.pow_eq
  have hBkGe := G.bank_ge_32
  have hRelG : st.rel c_R1 c_r2 := hRel.of_val_keep
    (fun rg hrg => hR2OfL rg (by
      clear * - hrg
      r1_nmem))
    hFitsR2
    ((hR2OfL fbCapR1Mp (by
      clear * -
      r1_nmem)).trans hRel.capR1)
    (fun u hu => hmemR2 ▸ hRel.memR2 u hu)
    (fun i => (hR2OfL (Emb1 P.hr₁ i) (by
      clear * -
      r1_nmem)).trans (hRel.embR1 i))
    (fun u hu => hmemR2 ▸ hRel.memR1 u hu)
  have hFrG : FB3AR1Frame P c_L c_r2 :=
    ⟨fun _ _ => congrFun hmemR2 _, fun _ _ => congrFun hmemR2 _,
     fun rg hP => hR2OfL rg (isR1PreservedReg_not_mem P hP fun x hx => by
       clear * - hx
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
       rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
       all_goals fb3aR1_reg_val)⟩
  have hSlotGq : wordsFor P.w (BitCodec.encode gq).length + 1 ≤ P.slotWords := by
    have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by pm_omega)
    have := C.env.hSlot
    pm_omega
  have hGQ := r1GameQSeg_det P G (maxTime := C.maxTime_L) st.snap2 c_r2 gq hpcR2 hRelG.1 hRelG.2.1
    hUnpR2 hSrcBankR2 hSlotGq hRelG.memR2
    (by
      unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2 at hTime
      pm_omega)
  have hNotLenGt : ¬ (min P.nIO (2 ^ P.w - 1) < (BitCodec.encode gq).length) := by
    have := C.env.hLenFit
    pm_omega
  simp only [hNotLenGt, ↓reduceIte, hRelG.2.2.2.2.2.2.2.2.2.1,
    hRelG.2.2.2.2.2.2.2.2.2.2.1, hRelG.2.2.2.2.2.2.2.2.2.2.2.1] at hGQ
  cases hSt : stepBhCounts st.fuelBh st.c0 st.c1 gq with
  | none =>
      rw [hSt] at hGQ
      obtain ⟨c_ab, dGQ, hpcAb, hSysAb, hTcAb, htAb⟩ := hGQ
      exact H.onGameQNone gq ptr len outR outLen hRaw hGqLen hSt
        (dToR2.trans dGQ) hpcAb hSysAb
        (fun a ha => (hTcAb a ha).elim (touched_lt_of_sub_ico hTcL hTcR2Sub (by pm_omega) a) id)
        (by
          unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2 at hTime
          pm_omega)
  | some tri =>
      rcases tri with ⟨fuel', c0', c1'⟩
      rw [hSt] at hGQ
      obtain ⟨c_R0, c_h0, hLoad0, dGQ, hpcH0, hc0pc, hc0t, _, hc0r, hSysH0, hFitsH0, hBankH0,
        hSO, hSR, hSQL, hF'H0, hC0'H0, hC1'H0, hSlot1H0, hMem2H0, hMemLoH0, hMemAdvH0,
        hFrH0, _, hTcH0, htH0⟩ := hGQ
      obtain ⟨hFuelEq, hKindPos, hC0Eq, hC1Eq⟩ := stepBhCounts_some_iff hSt
      have hLoop' := hLoop
      dsimp only [FB3AR1RunSt.loopW] at hLoop'
      rw [hFuelEq] at hLoop'
      obtain ⟨tH, cH, wH, htHDecl, htHLe, hcHLe, hwHLe, ⟨c_R0', hLoadH, hHH⟩, hCanH, hCntH, hWdsH⟩ :=
        hLoop'.2 gq hGqLen hKindPos
      have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadH.symm.trans hLoad0)
      subst c_R0'
      have hH0Cap (rg : Fin P.regs) (h : (64 ≤ rg.val ∧ rg.val ≤ 69) ∨ 406 ≤ rg.val :=
          by fb3aR1_reg_val) : c_h0.data.regs rg = c_r2.data.regs rg := by
        refine hFrH0 rg (reg_not_mem_of_val ?_)
        clear * - h
        fb3aR1_reg_val
      have hRelH0 : FB3AR2Rel P st.caps c_R0 c_h0 :=
        ⟨hSysH0, hFitsH0, hBankH0,
         (hH0Cap _).trans hRelG.2.2.2.1, (hH0Cap _).trans hRelG.2.2.2.2.1,
         (hH0Cap _).trans hRelG.2.2.2.2.2.1, (hH0Cap _).trans hRelG.2.2.2.2.2.2.1,
         (hH0Cap _).trans hRelG.2.2.2.2.2.2.2.1, (hH0Cap _).trans hRelG.2.2.2.2.2.2.2.2.1,
         fun i => (hH0Cap (fR (embStage fb3aJ1 P.hr₂ i)) (Or.inr (by
           clear * -
           fb3aR1_reg_val))).trans ((hRelG.embR2 i).trans (congrFun hc0r i).symm), hMem2H0⟩
      have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * st.fuelBh =
          fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
        rw [hFuelEq]
        unfold fb3aStepGlueBh
        nat_ring
      refine H.onGameQSome gq ptr len outR outLen fuel' c0' c1' tH cH wH
        hRaw hGqLen hFuelEq hKindPos hC0Eq hC1Eq hSt htHDecl hwHLe hLoadH (dToR2.trans dGQ)
        (by rw [hpcH0, hc0pc, relocR2Off_zero, Nat.add_zero]) hc0t
        (by
          unfold FB3AR1RunSt.timeRem FB3AR1RunSt.timeRemR2 at hTime
          rw [hc0t]
          pm_omega)
        (fun a ha => (hTcH0 a ha).elim (touched_lt_of_sub_ico hTcL hTcR2Sub (by pm_omega) a) id)
        (ramDataFits_ramLoad hFitsSnap hLoad0) hRelH0
        (fb3aRamRunHaltsAt_mono_ans_mem C.hAnsLe
          (fun _ (hs : ∀ a ∈ _, a < S_R2) a ha => lt_of_lt_of_le (hs a ha) C.env.hSR2Le) hHH)
        (fb3aRamCanonQueriesWhere_mono_ans C.hAnsLe (hCanH c_R0 hLoadH))
        (fb3aRamMPrimCountAt_mono_ans C.hAnsLe (hCntH c_R0 hLoadH))
        (fb3aRamMPrimWordsAt_mono_ans C.hAnsLe (hWdsH c_R0 hLoadH))
        fun ans out_R c_R_end c_ex caps_ex hOutNe hEnc hOutLenLe hLoopNext hFitsEnd
            hpcEx hRelEx hOutEq hOutB hCapExLe htEx hTcEx hMemOutEx hPresEx => ?_
      obtain ⟨hF1, hF2R, htNR, hHAns, hCAns, hFR_n, hMemOutR⟩ :=
        hAnsR1 ⟨ans, shortAnsAt_wbh_of_enc hEnc hOutLenLe⟩
      have hBitsEq : EncPair W₁ (.inr gq) ans = true :: (BitCodec.encode gq ++ out_R) := by
        change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = _
        rw [hEnc]
      have hWsLenEq : (packBits P.w (EncPair W₁ (.inr gq) ans)).length =
          wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) := by
        rw [packBits_length (by pm_omega), hBitsEq]
        simp [Nat.add_comm]
      obtain ⟨hOutRLt, hOutEndLt⟩ := out_bank_bounds (by pm_omega)
        (show 1 ≤ (EncPair W₁ (.inr gq) ans).length by
          rw [hBitsEq]
          simp)
        hMemOutR
      have hAOEq : c_r2.data.regs regAOut = bankSz P.w + c_R1.data.regs outR := by
        rw [hAOR2]
        cond_solve!
      let st' := st.stepBh ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH
      have hRemEq := FB3AR1RunSt.timeRem_eq_add_timeDelta (P := P) (st' := st')
        (FB3AR1RunSt.stepBh_le hFuelEq hCapExLe)
      have hDel : st.timeDelta P st' = fb3aStepGlueBh P.nIO P.nAns1 + 2 * tH + 12 * cH +
          140 * (st.caps.2.2.2.2.2 - caps_ex.2.2.2.2.2) :=
        FB3AR1RunSt.timeDelta_stepBh hFuelEq htHLe hcHLe
      have hOutN1 : out_R.length ≤ P.nAns1 := le_trans hOutLenLe (C.env.hTightAns gq)
      have hSlot := C.env.hSlot
      have hLenFit := C.env.hLenFit
      have hOLeq : c_ex.data.regs regOutLen = out_R.length :=
        (hOutEq ▸ unpackWords_length (w := P.w) (by pm_omega) c_ex.data.mem
          (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen)).symm
      have hPhEx : c_ex.data.regs (sSavePh fb3aJ0) = C.U.phIdx :=
        (hPresEx _ (by r2_pres)).trans ((hFrH0 (sSavePh fb3aJ0) (by
          clear * -
          r1_nmem)).trans hPhR2)
      have hSOEx : c_ex.data.regs (sSaveOut fb3aJ0) = c_r2.data.regs regAOut :=
        (hPresEx _ (by r2_pres)).trans hSO
      have hSREx : c_ex.data.regs (sSaveRet fb3aJ0) = c_r2.data.regs regRetIdx :=
        (hPresEx _ (by r2_pres)).trans hSR
      have hSQLEx : c_ex.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length :=
        (hPresEx _ (by r2_pres)).trans hSQL
      have hSlot1Ex : unpackWords P.w c_ex.data.mem (fb3aR1QSlot P.w P.slotWords)
          (c_ex.data.regs (sSaveQLen fb3aJ0)) = BitCodec.encode gq :=
        hSQLEx ▸ (unpackWords_congr P.w (fb3aR1QSlot P.w P.slotWords) _ fun j _ =>
          hMemOutEx _ (Or.inr (by
            unfold fb3aR1QSlot fb3aSlot
            pm_omega))).trans hSlot1H0
      have hWdsSum := wordsFor_mono P.w
        (show (BitCodec.encode gq).length + out_R.length ≤ P.nIO + P.nAns1 by pm_omega)
      have hWdsGq := wordsFor_mono P.w
        (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by pm_omega)
      have hRet := r1GameRetSeg_det P G (maxTime := C.maxTime_L) c_ex (BitCodec.encode gq)
        C.U.phIdx C.U.hPh hpcEx hRelEx.1 hRelEx.2.1 hPhEx hSlot1Ex hOutB
        (by
          rw [hSOEx, hSQLEx, hOLeq, hAOEq, ← hWsLenEq]
          exact ⟨by pm_omega, by pm_omega⟩)
        (by
          rw [hSQLEx]
          pm_omega)
        (by
          rw [hSQLEx, hOLeq]
          pm_omega)
        (by
          rw [hSQLEx, hOLeq]
          unfold Fits
          pm_omega)
        (by
          rw [hSQLEx, hOLeq]
          unfold fb3aStepGlueBh at hDel
          pm_omega)
      have hNotAbort : ¬ (c_ex.data.regs regOutLen = 0 ∨
          min P.nAns1 (2 ^ P.w - 1) < c_ex.data.regs regOutLen) := by
        rw [hOLeq]
        rintro (h0 | hGt)
        · exact hOutNe (List.eq_nil_of_length_eq_zero h0)
        · pm_omega
      simp only [hNotAbort, ↓reduceIte] at hRet
      obtain ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp, hOLDisp, hMemDisp,
        hFrDisp, _, hTcDisp, htDisp⟩ := hRet
      rw [hOutEq] at hOLDisp hMemDisp
      rw [hSQLEx, hOLeq] at htDisp
      obtain ⟨c_n, dBin, hpcN, hmemN, htcN, htN, hOutN, hFrN⟩ :=
        r1_binTree_disp P G C.U.p_R1 C.U.basePC C.maxTime_L k c_R1.pc ptr len outR outLen
          C.U.hLen40 hk (Nat.zero_add c_R1.pc ▸ hSiteQ) hDispP c_disp
          (hpcDisp.trans C.U.hDispTgt) (hRetDisp.trans (hSREx.trans hRetR2))
          (by
            unfold fb3aStepGlueBh at hDel
            pm_omega)
      have hKeepD : ∀ rg : Fin P.regs, (rg.val ≠ 16 ∧ (rg.val < 150 ∨ 406 ≤ rg.val)) →
          c_n.data.regs rg = c_disp.data.regs rg := fun rg h =>
        hFrN rg (reg_ne_of_val (by
          clear * - h
          have := outLen.isLt
          have := P.hr₁
          fb3aR1_reg_val)) (by
          clear * - h
          r1_ne)
      have hDispPresH0 : ∀ rg : Fin P.regs, IsR2PreservedReg P rg → rg.val ≥ 23 →
          c_disp.data.regs rg = c_h0.data.regs rg := fun rg hP2 h =>
        (hFrDisp rg (by
          clear * - h
          r1_nmem)).trans (hPresEx rg hP2)
      have hKEx (rg : Fin P.regs) (h : (64 ≤ rg.val ∧ rg.val ≤ 69) ∨ 406 ≤ rg.val := by
          clear * -
          fb3aR1_reg_val) :=
        (hKeepD rg ⟨by
            clear * - h
            pm_omega,
          by
            clear * - h
            pm_omega⟩).trans (hFrDisp rg (by
          clear * - h
          r1_nmem))
      have hKH0 (rg : Fin P.regs) (hP2 : IsR2PreservedReg P rg := by r2_pres)
          (h1 : 23 ≤ rg.val := by
            clear * -
            fb3aR1_reg_val)
          (h2 : rg.val < 150 := by
            clear * -
            fb3aR1_reg_val) :=
        (hKeepD rg ⟨by
          clear * - h1
          pm_omega, Or.inl h2⟩).trans (hDispPresH0 rg hP2 h1)
      have hWriteOut : ∀ addr, (addr < bankSz P.w ∨ 2 * bankSz P.w ≤ addr) →
          writeWords c_ex.data.mem (c_ex.data.regs (sSaveOut fb3aJ0))
            (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) addr = c_ex.data.mem addr :=
        fun addr hOut => hSOEx ▸ writeWords_out _ _ _ _ (by
          rw [← hBitsEq, hWsLenEq, hAOEq]
          rcases hOut with h | h
          all_goals pm_omega)
      have hMemSlotLt : ∀ a < fb3aR1AnsSlot P.w P.slotWords,
          c_n.data.mem a = writeWords c_ex.data.mem (c_ex.data.regs (sSaveOut fb3aJ0))
            (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) a :=
        fun a ha => hmemN ▸ hMemDisp a (Or.inl ha)
      have hR1AnsGe : 3 * bankSz P.w ≤ fb3aR1AnsSlot P.w P.slotWords := by
        unfold fb3aR1AnsSlot fb3aSlot
        pm_omega
      let c_R1' := ramQueryNext P.w c_R1 ptr len outR outLen (EncPair W₁ (.inr gq) ans)
      obtain ⟨hEmb1N, hMem1N⟩ := r1_queryNext_emb_mem (c_R1 := c_R1) (c_L := c_r2) (c_n := c_n)
        (ptr := ptr) (len := len) hRelG.embR1 hRelG.memR1 (by rw [hOutN, hOLDisp, hBitsEq])
        (fun i hNe => (hFrN _ (fun h => hNe (embStage_injective fb3aJ0 P.hr₁ (fR_injective h)))
          (embR1_ne_of_val P (x := regTmp1) (by
            clear * -
            fb3aR1_reg_val) i).symm).trans
          ((hDispPresH0 _ (by r2_pres) (by
            clear * -
            fb3aR1_reg_val)).trans (hFrH0 (Emb1 P.hr₁ i) (by
            clear * -
            r1_nmem))))
        hOutRLt hMemOutR fun u hu => by
          rw [hMemSlotLt _ (by pm_omega), hSOEx, hBitsEq, hAOEq, Nat.add_comm (bankSz P.w)]
          unfold writeWords
          split_ifs with hIn
          · rfl
          · exact (hMemOutEx _ (Or.inl (by pm_omega))).trans (hMemLoH0 _ (by pm_omega))
      have hRelN : st'.rel c_R1' c_n :=
        ⟨FB3ASysInv.of_val_keep hSysDisp fun rg hrg => by
            clear * - hrg hKeepD
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
            exact hKeepD rg ⟨by pm_omega, Or.inl (by pm_omega)⟩,
          dBin.preserves_ramDataFits hFitsDisp,
          (hKH0 fbCapR1Mp).trans ((hFrH0 fbCapR1Mp (by
            clear * -
            r1_nmem)).trans hRelG.capR1),
          (hKEx fbCapR2Mp).trans hRelEx.2.2.2.1, (hKEx fbCapRo).trans hRelEx.2.2.2.2.1,
          (hKEx fbCapSend).trans hRelEx.2.2.2.2.2.1, (hKEx fbCapRecv).trans hRelEx.2.2.2.2.2.2.1,
          (hKEx fbCapOn).trans hRelEx.2.2.2.2.2.2.2.1, (hKEx fbCapTot).trans hRelEx.2.2.2.2.2.2.2.2.1,
          (hKH0 fbBhTot).trans hF'H0, (hKH0 fbKindCnt0).trans hC0'H0, (hKH0 fbKindCnt1).trans hC1'H0,
          fun i => (hKEx (fR (embStage fb3aJ1 P.hr₂ i))).trans (hRelEx.2.2.2.2.2.2.2.2.2.1 i),
          fun u hu => by
            rw [hMemSlotLt _ (by pm_omega), hWriteOut _ (Or.inr (by pm_omega))]
            exact hRelEx.2.2.2.2.2.2.2.2.2.2 u hu,
          hEmb1N, hMem1N⟩
      have htR_lt : c_R1.time < c_R1'.time ∧ c_R1'.time ≤ C.maxTime_R1 :=
        ⟨by
           dsimp only [c_R1', ramQueryNext]
           pm_omega, htNR⟩
      have htNLe : c_n.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time) + st.timeDelta P st' := by
        unfold fb3aStepGlueBh at hDel
        pm_omega
      exact ⟨c_n, hF1, hF2R, htR_lt, dRet.trans dBin, htNLe,
        ⟨fun addr haddr => by
          rw [hMemSlotLt _ (by pm_omega), hWriteOut _ (Or.inl haddr),
            hMemOutEx _ (Or.inl (by pm_omega)), hMemLoH0 _ (by pm_omega), hFrG.1 addr haddr],
         fun u hu => by
          have hAdvB : 3 * bankSz P.w ≤ fb3aAdvQSlot P.w P.slotWords + u ∧
              fb3aAdvQSlot P.w P.slotWords + u < fb3aR1AnsSlot P.w P.slotWords := by
            unfold fb3aAdvQSlot fb3aR1AnsSlot fb3aSlot
            pm_omega
          rw [hMemSlotLt _ hAdvB.2, hWriteOut _ (Or.inr (by pm_omega)),
            hMemOutEx _ (Or.inr hAdvB.1), hMemAdvH0 u hu, hFrG.2.1 u hu],
         fun rg hP => (hFrN rg (isR1PreservedReg_ne_embR1 P hP outLen)
          (isR1PreservedReg_ne_of_val P hP (Or.inl (by fb3aR1_reg_val)))).trans
          ((show c_disp.data.regs rg = c_r2.data.regs rg by
              have hP2 : IsR2PreservedReg P rg ∧ 23 ≤ rg.val := by
                clear * - hP
                rcases hP with rfl | rfl | rfl | rfl | ⟨j, rfl⟩
                all_goals exact ⟨by r2_pres, by fb3aR1_reg_val⟩
              exact (hDispPresH0 rg hP2.1 hP2.2).trans (hFrH0 rg (isR1PreservedReg_not_mem P hP
                fun x hx => by
                  clear * - hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl
                  all_goals fb3aR1_reg_val))).trans (hFrG.2.2 rg hP))⟩,
        hRec (st' := st') ⟨hHAns, hCAns, hFR_n, hFitsEnd, hLoopNext, hRelN, hpcN,
          fun a ha => (hTcDisp a (htcN ▸ ha)).elim (hTcEx a) id,
          r1_rec_time hTime hRemEq htR_lt.1 htR_lt.2 htNLe⟩⟩

private theorem fb3aR1Phase_step_query {fuel : ℕ}
    (C : R1Ctx (S := S) (ℓ := ℓ) (Pt := Pt) P G S_R2) (H : R1RecHooks C)
    {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hG : R1Good C (fuel + 1) st c_R1 c_L)
    (hQStubsP : ProgAt P.prog (C.U.basePC + (C.U.p_R1.map callInstrLen2).sum + 1)
      (compileCallQStubsAux (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w)
        (P.r1QPC + 6 * C.U.phIdx) (C.U.basePC + (C.U.p_R1.map callInstrLen2).sum + 1) 0
        (advQuerySitesAux 0 C.U.p_R1)))
    (hDispP : ProgAt P.prog (relocCallDispPC2 C.U.basePC C.U.p_R1)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 C.U.p_R1).length) 0
        (relocCallDispPC2 C.U.basePC C.U.p_R1)
        (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) C.U.basePC C.U.p_R1
          (advQuerySitesAux 0 C.U.p_R1))))
    {ptr len outR outLen : Fin P.R₁.r} (hpc_lt : c_R1.pc < C.U.p_R1.length)
    (hI : C.U.p_R1[c_R1.pc]'hpc_lt = .query ptr len outR outLen)
    {k : ℕ} (hk : k < (advQuerySitesAux 0 C.U.p_R1).length)
    (hJmpQ : ProgAt P.prog (C.U.basePC + ((C.U.p_R1.take c_R1.pc).map callInstrLen2).sum)
      [.jump ((C.U.basePC + (C.U.p_R1.map callInstrLen2).sum + 1) + 11 * k)])
    (hSiteQ : (advQuerySitesAux 0 C.U.p_R1)[k]'hk = (0 + c_R1.pc, ptr, len, outR, outLen))
    (hRec : ∀ {st' : FB3AR1RunSt P} {c_R1' : RAMCfg P.R₁.r} {c_L' : RAMCfg P.regs},
      R1Good C fuel st' c_R1' c_L' → H.Goal st' c_R1' c_L') :
    H.Goal st c_R1 c_L := by
  let W₁ := WBH ℓ Pt S
  let W₂ := WKI ℓ Pt S
  let ansW1 : W₁.Domain → ℕ := AnsBH ℓ Pt S
  let qSites := advQuerySitesAux 0 C.U.p_R1
  let qStubsBase := C.U.basePC + (C.U.p_R1.map callInstrLen2).sum + 1
  have ⟨hHalts, hCanon, hFitsR, hFitsSnap, hLoop, hRel, hpcL, hTcL, hTime⟩ := hG
  have hwLo := G.hw_lo
  have hPow := G.pow_eq
  have hBkGe := G.bank_ge_32
  have hp_R : C.U.p_R1[c_R1.pc]? = some (.query ptr len outR outLen) := by
    rw [List.getElem?_eq_getElem hpc_lt, hI]
  obtain ⟨hpre_R, hFitsIn_R, hMemPre, q, rem, hDec_R⟩ := ramRunHaltsAt_query_pre hp_R hHalts
  have hRangeIn : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr)
      (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)), x < bankSz P.w :=
    fun x hx => hMemPre x (Finset.mem_union_right _ hx)
  obtain ⟨hPtrLt, hSrcBank0⟩ := reloc_buf_bank_bounds (base := bankSz P.w) (by pm_omega) hRangeIn
  have hQBuf0 := hCanon.1
  simp only [hp_R] at hQBuf0
  have hQBuf := hQBuf0 (by pm_omega)
  have hRaw := ramExec_query_raw (spec := W₁) P.w C.maxTime_R1 c_R1 hp_R hpre_R hFitsIn_R hDec_R
  have hSitesLen : qSites.length ≤ C.U.p_R1.length := advQuerySitesAux_length_le 0 C.U.p_R1
  have hPow40 : 2 ^ 40 < 2 ^ P.w := by bound_solve
  have hFitK : Fits P.w k := by
    unfold Fits
    dsimp only [qSites] at hSitesLen
    have := C.U.hLen40
    pm_omega
  let c_st : RAMCfg P.regs := ⟨qStubsBase + 11 * k, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
  have dJmp : DetNonQuery P.w P.prog C.maxTime_L c_L c_st :=
    dnq_jump c_L (by
      rw [hpcL]
      simpa [callOff2, qStubsBase] using hJmpQ 0 (by simp)) (by pm_omega)
  have hQStubP := compileCallQStubsAux_progAt (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w)
    (P.r1QPC + 6 * C.U.phIdx) qStubsBase 0 qSites hQStubsP k hk
  rw [hSiteQ, Nat.zero_add] at hQStubP
  obtain ⟨c_rt, dStub, hpcRt, hmemRt, _, htcRt, htRt, hAPRt, hALRt, hAORt, hRetRt, hFrRt⟩ :=
    compileCallQStub_detNonQuery P G (maxTime := C.maxTime_L) hQStubP c_st rfl hRel.1.1
      (fun hne => (hRel.embR1 ptr).symm ▸ hPtrLt (hRel.embR1 len ▸ hne))
      hFitK (by
        dsimp [c_st]
        pm_omega)
  rw [hRel.embR1 len, hRel.embR1 ptr] at hAPRt
  rw [hRel.embR1 len] at hALRt
  rw [hRel.embR1 outR] at hAORt
  have hSysRt : FB3ASysInv P c_rt.data := FB3ASysInv.of_val_keep hRel.1 fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
    exact hFrRt rg (by r1_nmem)
  have hUnpRt : unpackWords P.w c_rt.data.mem (c_rt.data.regs regAPtr) (c_rt.data.regs regALen) =
      unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len) := by
    rw [hmemRt, hAPRt, hALRt, Nat.add_comm (bankSz P.w)]
    exact unpackWords_bank_eq hRel.memR1 hRangeIn
  have hAPInBank : bankSz P.w ≤ c_rt.data.regs regAPtr ∧ c_rt.data.regs regAPtr < 2 * bankSz P.w := by
    rw [hAPRt]
    split_ifs with hl0
    · pm_omega
    · have := hPtrLt hl0
      pm_omega
  have hSrcBankRt : bankSz P.w ≤ c_rt.data.regs regAPtr ∧
      c_rt.data.regs regAPtr + wordsFor P.w (c_rt.data.regs regALen) ≤ 2 * bankSz P.w := by
    rw [hAPRt, hALRt]
    exact ⟨hSrcBank0.1, by pm_omega⟩
  have hAnsR1 (ans : { a : W₁.Range q // ShortAnsAt W₁ ansW1 q a }) :=
    let res := ramRunHaltsAt_query_ans hp_R hpre_R hFitsIn_R hDec_R hHalts hFitsR ans.2
    And.intro res.1 (And.intro res.2.1 (And.intro res.2.2.1 (And.intro res.2.2.2.2.1
      (And.intro (hCanon.2 _ res.2.2.2.1) (And.intro res.2.2.2.2.2
        (fun x hx => ramRunHaltsAt_memOK res.2.2.2.2.1 x (Finset.mem_union_right _ hx)))))))
  cases hBs : unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len) with
  | nil =>
      rw [hBs] at hDec_R
      simp [BitCodec.decode] at hDec_R
  | cons hd tl =>
      obtain ⟨c_r2, dRouter, hpcR2, hmemR2, _, htcR2, htR2, hPhR2, hHCR2, hFrR2⟩ :=
        stagePhaseRouter_det P G (maxTime := C.maxTime_L) C.U.phIdx C.U.hPh c_rt hpcRt hSysRt
          (by rw [hUnpRt, hBs]) (by
            dsimp [c_st] at htRt
            pm_omega)
      have dToR2 := dJmp.trans (dStub.trans dRouter)
      have htR2Le : c_r2.time ≤ c_L.time + 19 := by
        dsimp [c_st] at htRt
        pm_omega
      have hR2OfL : ∀ rg : Fin P.regs,
          rg ∉ ([regAPtr, regALen, regAOut, regTmp1, regRetIdx, sSavePh fb3aJ0, regHubCaller hrChain] : List _) →
          c_r2.data.regs rg = c_L.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hFrR2 rg hrg.2.2.2.2.2.1 hrg.2.2.2.2.2.2 hrg.2.2.2.1).trans (hFrRt rg (by simp [hrg]))
      have hSysR2 : FB3ASysInv P c_r2.data := FB3ASysInv.of_val_keep hRel.1 fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
        exact hR2OfL rg (by r1_nmem)
      have hFitsR2 : RAMDataFits P.w c_r2.data := dToR2.preserves_ramDataFits hRel.2.1
      have hFrR2' : ∀ rg : Fin P.regs, rg.val ≤ 15 → c_r2.data.regs rg = c_rt.data.regs rg :=
        fun rg _ => hFrR2 rg (by r1_ne) (by r1_ne) (by r1_ne)
      have hAPR2 := hFrR2' regAPtr (by fb3aR1_reg_val)
      have hALR2 : c_r2.data.regs regALen = c_R1.data.regs len :=
        (hFrR2' regALen (by fb3aR1_reg_val)).trans hALRt
      have hAOR2 := hFrR2' regAOut (by fb3aR1_reg_val)
      have hRetR2 : c_r2.data.regs regRetIdx = k :=
        (hFrR2' regRetIdx (by fb3aR1_reg_val)).trans hRetRt
      have hUnpR2 : unpackWords P.w c_r2.data.mem (c_r2.data.regs regAPtr) (c_r2.data.regs regALen) =
          hd :: tl := by
        rw [hmemR2, hAPR2, hALR2, ← hALRt, hUnpRt, hBs]
      have hTcR2Sub : c_r2.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) :=
        fun x hx => by
          rw [htcR2, htcRt] at hx
          exact (Finset.mem_insert.1 hx).elim (fun h => h ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 hAPInBank))
            (Finset.mem_union_left _)
      cases hd with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hpcR2
          obtain ⟨mp, rfl⟩ := decode_sum_cons_false (hBs ▸ hDec_R)
          rw [hBs] at hQBuf
          obtain ⟨hRaw1024, hMqSpec⟩ := hQBuf
          obtain ⟨hMqLen, hMqAns⟩ := hMqSpec mp rem (hBs.symm ▸ hDec_R)
          have hTimeStep : c_L.time + 2 * (C.maxTime_R1 - c_R1.time) + 120 * st.cMp + 40 ≤ C.maxTime_L := by
            unfold FB3AR1RunSt.timeRem fb3aStepGlueR1Mp at hTime
            pm_omega
          obtain ⟨_, _, hR1MpSeg, _⟩ := P.prog_segments
          unfold FB3AParams.r1MPrimHubSeg at hR1MpSeg
          obtain ⟨hMpP, hIdxP0⟩ := ProgAt.split_append hR1MpSeg
          have hIdxP : ProgAt P.prog (P.r1MPrimHubPC + 7) (idxTableCode (regHubCaller hrChain) regTmp1 0
              [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] P.abortPC) := by
            simpa [mprimGuardQueryCode] using hIdxP0
          have hMpRes := mprimGuard_det_gen (maxTime := C.maxTime_L)
            ⟨by r1_ne, by r1_ne, by r1_ne⟩ ⟨by r1_ne, by r1_ne, by r1_ne⟩ ⟨by r1_ne, by r1_ne⟩
            hMpP c_r2 (by pm_omega) hpcR2 hSysR2.1 hSysR2.2.1 hFitsR2 (by pm_omega)
          rw [hUnpR2] at hMpRes
          dsimp only at hMpRes
          rw [(hR2OfL _ (by r1_nmem)).trans hRel.capR1] at hMpRes
          by_cases hc0_mp : st.cMp = 0
          · simp only [hc0_mp, ↓reduceIte] at hMpRes
            obtain ⟨c_ab, dMp, hpcAb, _, _, htcAb, htAb, hFrAb⟩ := hMpRes
            exact H.onMpAbort mp ptr len outR outLen hc0_mp hRaw (dToR2.trans dMp) hpcAb
              (FB3ASysInv.of_val_keep hSysR2 fun rg hrg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
                exact hFrAb rg (by r1_ne) (by r1_ne))
              (touched_lt_of_sub_ico hTcL (fun x hx => (Finset.mem_insert.1 (htcAb ▸ hx)).elim
                (fun h => h ▸ hAPR2 ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 hAPInBank))
                (fun hx' => hTcR2Sub hx'))
                (by pm_omega))
              (by pm_omega)
          · simp only [hc0_mp, ↓reduceIte] at hMpRes
            obtain ⟨c_q, dMp, hpcQ, hmemQ, _, htcQ, htQ, hCapQ, hFrQ⟩ := hMpRes
            have hFrQ' : ∀ rg : Fin P.regs, (rg.val ≤ 15 ∨ rg.val = 22) →
                c_q.data.regs rg = c_r2.data.regs rg :=
              fun rg _ => hFrQ rg (by r1_ne) (by r1_ne) (by r1_ne)
            have hQAP : c_q.data.regs regAPtr = c_rt.data.regs regAPtr :=
              (hFrQ' regAPtr (Or.inl (by fb3aR1_reg_val))).trans hAPR2
            have hQAL : c_q.data.regs regALen = c_R1.data.regs len :=
              (hFrQ' regALen (Or.inl (by fb3aR1_reg_val))).trans hALR2
            have hQAO : c_q.data.regs regAOut = c_rt.data.regs regAOut :=
              (hFrQ' regAOut (Or.inl (by fb3aR1_reg_val))).trans hAOR2
            have hQRet : c_q.data.regs regRetIdx = k :=
              (hFrQ' regRetIdx (Or.inl (by fb3aR1_reg_val))).trans hRetR2
            have hQHC : c_q.data.regs (regHubCaller hrChain) = C.U.phIdx :=
              (hFrQ' _ (Or.inr (by fb3aR1_reg_val))).trans hHCR2
            have hDecQ : BitCodec.decode (α := W₂.Domain)
                (unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) =
                some (.inl mp, rem) := by
              rw [hmemQ, hQAP, hQAL, ← hAPR2, ← hALR2, hUnpR2]
              exact decode_sum_inl_transfer (hBs.symm ▸ hDec_R)
            have hpQ : P.prog[c_q.pc]? = some (.query regAPtr regALen regAOut regOutLen) := by
              rw [hpcQ]
              simpa [mprimGuardQueryCode] using hMpP 6 (by simp)
            have hPreQ : c_q.time + (1 + wordsFor P.w (c_q.data.regs regALen)) ≤ C.maxTime_L := by
              rw [hQAL]
              pm_omega
            have hFitsInQ : Fits P.w (c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen)) := by
              rw [hQAP, hQAL, ← hALRt]
              unfold Fits
              pm_omega
            have hFitsQ : RAMDataFits P.w c_q.data := dMp.preserves_ramDataFits hFitsR2
            have hAnsMLe : C.ansB (.inl mp) ≤ mprimAnsBudget ℓ mp := C.hAnsLe (.inl mp)
            have hRemEq := FB3AR1RunSt.timeRem_eq_add_timeDelta (P := P) (FB3AR1RunSt.decMp_le st)
            have hDel := FB3AR1RunSt.timeDelta_decMp (P := P) (st := st) (by pm_omega)
            have hPostEx : ∀ ans : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt W₂ C.ansB (.inl mp) a },
                let bits₁ := EncPair W₁ (.inl mp) ans.1
                let bits := EncPair W₂ (.inl mp) ans.1
                let c_af := ramQueryNext P.w c_q regAPtr regALen regAOut regOutLen bits
                let nR1 := ramQueryNext P.w c_R1 ptr len outR outLen bits₁
                ∃ c_n : RAMCfg P.regs,
                  Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + (packBits P.w bits₁).length) ∧
                  Fits P.w (c_q.data.regs regAOut + (packBits P.w bits).length) ∧ c_af.time ≤ C.maxTime_L ∧
                  DetNonQuery P.w P.prog C.maxTime_L c_af c_n ∧
                  wordsFor P.w (c_q.data.regs regALen) + (packBits P.w bits).length ≤ 4096 ∧
                  (c_R1.time < nR1.time ∧ nR1.time ≤ C.maxTime_R1) ∧
                  c_n.time ≤ c_L.time + 2 * (nR1.time - c_R1.time) + fb3aStepGlueR1Mp ∧
                  FB3AR1Frame P c_L c_n ∧ H.Goal st.decMp nR1 c_n := fun ans => by
              obtain ⟨hF1₁, hF2R, htNR, hHAns, hCAns, hFR_n, hMemOutR⟩ :=
                hAnsR1 ⟨ans.1, le_trans ans.2 (Nat.add_le_add_left hAnsMLe _)⟩
              let bits₁ := EncPair W₁ (.inl mp) ans.1
              let bits := EncPair W₂ (.inl mp) ans.1
              have hEncEq : bits₁ = bits := encode_sum_inl_sigma_transfer mp ans.1
              have hF1 : Fits P.w bits.length := hEncEq ▸ hF1₁
              let ws := packBits P.w bits
              let c_af := ramQueryNext P.w c_q regAPtr regALen regAOut regOutLen bits
              let nR1 := ramQueryNext P.w c_R1 ptr len outR outLen bits₁
              obtain ⟨hOutRLt, hOutEndLt⟩ :=
                out_bank_bounds (by pm_omega) (by simp [BitCodec.encode]) hMemOutR
              change c_R1.data.regs outR + (packBits P.w bits₁).length ≤ bankSz P.w at hOutEndLt
              change nR1.time ≤ C.maxTime_R1 at htNR
              have hAOEq : c_q.data.regs regAOut = bankSz P.w + c_R1.data.regs outR := by
                rw [hQAO, hAORt]
                cond_solve!
              have hF2L : Fits P.w (c_q.data.regs regAOut + ws.length) := by
                rw [hAOEq]
                dsimp only [ws]
                rw [← hEncEq]
                unfold Fits
                pm_omega
              have hAfterT : c_af.time + 6 + 82 ≤ C.maxTime_L := by
                dsimp only [c_af, nR1, ramQueryNext, ws] at htNR ⊢
                rw [hQAL, ← hEncEq]
                pm_omega
              have hPh := C.U.hPh
              obtain ⟨c_idx, dIdx, hpcIdx, hFrIdx, hmemIdx, _, htcIdx, htIdx⟩ :=
                idxTableCode_detNonQuery (w := P.w) (maxTime := C.maxTime_L) (by r1_ne) 0 C.U.phIdx
                  (P.r1MPrimHubPC + 7) P.abortPC [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp]
                  C.U.hPh hIdxP c_af (by
                    dsimp [c_af, ramQueryNext]
                    pm_omega)
                  (by
                    dsimp only [c_af, ramQueryNext]
                    r1_upd
                    rw [hQHC]
                    pm_omega)
                  (by
                    unfold Fits
                    pm_omega)
                  (by pm_omega)
              obtain ⟨c_n, dBin, hpcN, hmemN, htcN, htN, hOutN, hFrN⟩ :=
                r1_binTree_disp P G C.U.p_R1 C.U.basePC C.maxTime_L k c_R1.pc ptr len outR outLen
                  C.U.hLen40 hk (Nat.zero_add c_R1.pc ▸ hSiteQ) hDispP c_idx
                  (hpcIdx.trans C.U.hDispTgt)
                  (by
                    rw [hFrIdx _ (by r1_ne)]
                    dsimp only [c_af, ramQueryNext]
                    r1_upd
                    exact hQRet)
                  (by pm_omega)
              have hOutN' : c_n.data.regs (Emb1 P.hr₁ outLen) = bits₁.length := by
                rw [hOutN, hFrIdx _ (by r1_ne), hEncEq]
                dsimp only [c_af, ramQueryNext]
                rw [Function.update_self]
              have hRegPost : ∀ rg : Fin P.regs, rg ≠ Emb1 P.hr₁ outLen → rg ≠ regTmp1 →
                  rg ≠ regOutLen → c_n.data.regs rg = c_q.data.regs rg := fun rg h1 h2 h3 => by
                rw [hFrN rg h1 h2, hFrIdx rg h2]
                dsimp only [c_af, ramQueryNext]
                rw [Function.update_of_ne h3]
              have hKeepMp : ∀ rg : Fin P.regs,
                  (rg.val < 10 ∨ (23 ≤ rg.val ∧ rg.val < 43) ∨ (44 ≤ rg.val ∧ rg.val < 63) ∨
                    64 ≤ rg.val) →
                  rg ≠ Emb1 P.hr₁ outLen → c_n.data.regs rg = c_L.data.regs rg := fun rg hR hNe =>
                (hRegPost rg hNe (by r1_ne) (by r1_ne)).trans
                  ((hFrQ rg (by r1_ne) (by r1_ne) (by r1_ne)).trans (hR2OfL rg (by r1_nmem)))
              have dPost := dIdx.trans dBin
              have hMemN_eq : c_n.data.mem =
                  writeWords c_L.data.mem (c_R1.data.regs outR + bankSz P.w) (packBits P.w bits₁) := by
                rw [hmemN, hmemIdx, hEncEq]
                dsimp only [c_af, ramQueryNext]
                rw [hmemQ, hmemR2, hmemRt, hAOEq, Nat.add_comm (bankSz P.w)]
              obtain ⟨hEmb1N, hMem1N⟩ := r1_queryNext_emb_mem (c_R1 := c_R1) (c_L := c_L) (c_n := c_n)
                (ptr := ptr) (len := len) hRel.embR1 hRel.memR1 hOutN'
                (fun i hNe => hKeepMp _ (Or.inr (Or.inr (Or.inr (by fb3aR1_reg_val))))
                  (fun h => hNe (embStage_injective fb3aJ0 P.hr₁ (fR_injective h))))
                hOutRLt hMemOutR (fun u _ => congrFun hMemN_eq _)
              have hRelN : st.decMp.rel nR1 c_n := hRel.of_val_keep
                (fun rg hrg => hKeepMp rg (by pm_omega)
                  (reg_ne_of_val (by
                    have := outLen.isLt
                    have := P.hr₁
                    fb3aR1_reg_val)))
                (dPost.preserves_ramDataFits (r2_ramDataFits_query_after hFitsQ regOutLen
                  (c_q.data.regs regAOut) bits hF1))
                ((hRegPost _ (by r1_ne) (by r1_ne) (by r1_ne)).trans hCapQ)
                (fun u hu => by
                  rw [hMemN_eq, writeWords_out _ _ _ _ (by pm_omega)]
                  exact hRel.memR2 u hu)
                hEmb1N hMem1N
              have hTcNSub : c_n.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) := by
                intro x hx
                rw [htcN, htcIdx] at hx
                dsimp only [c_af, ramQueryNext] at hx
                rw [htcQ, hQAP, hAOEq, hQAL, ← hALRt, ← hEncEq] at hx
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx
                rcases hx with ((rfl | hx0) | ⟨hx1, hx2⟩) | ⟨hx1, hx2⟩
                · exact hAPR2 ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 hAPInBank)
                · exact hTcR2Sub hx0
                · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
                · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
              have hFrNAll : FB3AR1Frame P c_L c_n :=
                ⟨fun addr haddr => by rw [hMemN_eq, writeWords_out _ _ _ _ (by pm_omega)],
                 fun u hu => by
                   rw [hMemN_eq, writeWords_out _ _ _ _ (by
                     unfold fb3aAdvQSlot fb3aSlot
                     pm_omega)],
                 fun rg hP => hKeepMp rg (by
                     clear * - hP
                     rcases hP with rfl | rfl | rfl | rfl | ⟨j, rfl⟩
                     all_goals fb3aR1_reg_val)
                   (isR1PreservedReg_ne_embR1 P hP outLen)⟩
              have htNLe : c_n.time ≤ c_L.time + 2 * (nR1.time - c_R1.time) + fb3aStepGlueR1Mp := by
                dsimp only [c_af, nR1, ramQueryNext, fb3aStepGlueR1Mp] at htIdx htN ⊢
                rw [hQAL, ← hEncEq] at htIdx
                pm_omega
              have htNR_lt : c_R1.time < nR1.time ∧ nR1.time ≤ C.maxTime_R1 :=
                ⟨by
                   dsimp only [nR1, ramQueryNext]
                   pm_omega, htNR⟩
              exact ⟨c_n, hF1, hF2R, hF2L,
                by
                  change c_af.time ≤ C.maxTime_L
                  pm_omega,
                dPost,
                by
                  rw [hQAL]
                  exact fb3aWordsFor_mprim_le hwLo hRaw1024 hMqLen hMqAns hAnsMLe ans.2,
                htNR_lt, htNLe, hFrNAll,
                hRec ⟨hHAns, hCAns, hFR_n, hFitsSnap, hLoop, hRelN, hpcN,
                  touched_lt_of_sub_ico hTcL hTcNSub (by pm_omega),
                  r1_rec_time hTime hRemEq htNR_lt.1 htNR_lt.2 (hDel ▸ htNLe)⟩⟩
            choose nextL hNextSpec using hPostEx
            have hSimL : r1SimL C c_L =
                ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt W₂ C.ansB)
                  (.inr (.inl mp))) : OComp (specAnsAt W₂ C.ansB) _) >>= fun ans =>
                  r1SimL C (nextL ans)) := by
              dsimp only [r1SimL]
              rw [(dToR2.trans dMp).ramExec_eq,
                simulateQ_ramExec_query' P.w C.maxTime_L c_q hpQ hPreQ hFitsInQ hDecQ
                  fun ans => ⟨(hNextSpec ans).1, (hNextSpec ans).2.2.1, (hNextSpec ans).2.2.2.1⟩]
              exact OracleComp.bind_congr_of_forall_mem_support _ fun ans _ =>
                congrArg (SimAns W₂ C.ansB) (hNextSpec ans).2.2.2.2.1.ramExec_eq
            exact H.onMpStep mp rem ptr len outR outLen nextL (Nat.pos_of_ne_zero hc0_mp)
              hRaw (dToR2.trans dMp) hpQ hPreQ hFitsInQ hDecQ hSimL hNextSpec
      | true =>
          simp only [↓reduceIte] at hpcR2
          rw [hBs] at hQBuf
          obtain ⟨hRawLe, gq, hGqEq⟩ := hQBuf
          have hqEq : q = .inr gq := by
            rw [hBs, hGqEq, fb3aDecode_inr_bhGA gq] at hDec_R
            exact (Prod.mk.inj (Option.some.inj hDec_R)).1.symm
          subst hqEq
          have hGqLen : (BitCodec.encode gq).length ≤ P.nIO := by
            have hL := unpackWords_length (w := P.w) (by pm_omega) c_R1.data.mem
              (c_R1.data.regs ptr) (c_R1.data.regs len)
            rw [hBs, hGqEq] at hL
            simp at hL
            pm_omega
          exact fb3aR1Phase_step_query_game C H hG hDispP hk hSiteQ hRaw hGqLen hAnsR1 dToR2
            hpcR2 (hmemR2.trans hmemRt) htR2Le hR2OfL hFitsR2 (hAOR2.trans hAORt) hRetR2 hPhR2
            (hUnpR2.trans hGqEq) (by
              rw [hAPR2, hALR2, ← hALRt]
              exact hSrcBankRt)
            hTcR2Sub hRec

private theorem r1QCont_eq_of_ok {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ptr len outR outLen : Fin r} {q : (WBH ℓ Pt S).Domain} {a : (WBH ℓ Pt S).Range q}
    (h1 : Fits w (EncPair (WBH ℓ Pt S) q a).length)
    (h2 : Fits w (c.data.regs outR + (packBits w (EncPair (WBH ℓ Pt S) q a)).length))
    (h3 : (ramQueryNext w c ptr len outR outLen (EncPair (WBH ℓ Pt S) q a)).time ≤ maxTime) :
    r1QCont w maxTime p c ptr len outR outLen q a =
      ramExec (spec := WBH ℓ Pt S) w p maxTime
        (ramQueryNext w c ptr len outR outLen (EncPair (WBH ℓ Pt S) q a)) := by
  have hC : Fits w (EncPair (WBH ℓ Pt S) q a).length ∧
      Fits w (c.data.regs outR + (packBits w (EncPair (WBH ℓ Pt S) q a)).length) ∧
      c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (EncPair (WBH ℓ Pt S) q a)).length ≤ maxTime := ⟨h1, h2, h3⟩
  simp only [r1QCont, hC, and_self, ↓reduceIte]

private theorem fb3aObsLift_query_inl_step [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [Inhabited Pt] (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (u : ℕ) (cont : Fin (u + 1) → OComp (WBH ℓ Pt S) α)
    (st : FB3AObsState P) (K_exit : α × FB3AObsState P → OCAnsKI S Bool) :
    SimAns (keyIndSpec S) (keyIndAnsBudget S)
        ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
          ((liftM (OracleSpec.query (spec := unifSpec + (WBH ℓ Pt S)) (.inl u)) :
            OComp (WBH ℓ Pt S) _) >>= cont))).run st) >>= K_exit =
      liftM (OracleSpec.query (spec := unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S))
        (.inl u)) >>= fun v =>
        SimAns (keyIndSpec S) (keyIndAnsBudget S)
          ((simulateQ (fb3aObsLiftImpl P MP)
            (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (cont v))).run st) >>= K_exit := by
  rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
  change SimAns (keyIndSpec S) (keyIndAnsBudget S)
      ((fun v => (v, st)) <$> (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) :
        OComp (keyIndSpec S) _)) >>= _ = _
  simp only [simulateQ_map, simulateQ_spec_query, restrictAnsAt]
  rfl

private theorem fb3aObsLift_query_inr_step [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [Inhabited Pt] (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (gq : (BhGA S ℓ).Domain) (cont : (BhGA S ℓ).Range gq → OComp (WBH ℓ Pt S) α)
    (st : FB3AObsState P) (K_exit : α × FB3AObsState P → OCAnsKI S Bool) :
    SimAns (keyIndSpec S) (keyIndAnsBudget S)
        ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
          ((OracleSpec.query (spec := unifSpec + (WBH ℓ Pt S)) (.inr (.inr gq)) :
            OComp (WBH ℓ Pt S) _) >>= cont))).run st) >>= K_exit =
      SimAns (keyIndSpec S) (keyIndAnsBudget S) ((fb3aObsHandleImpl P S MP gq).run st) >>= fun p =>
        SimAns (keyIndSpec S) (keyIndAnsBudget S)
          ((simulateQ (fb3aObsLiftImpl P MP)
            (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (cont p.1))).run p.2) >>= K_exit := by
  rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
  have hQ1 : simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
      (OracleSpec.query (spec := unifSpec + (WBH ℓ Pt S)) (.inr (.inr gq)) : OComp (WBH ℓ Pt S) _) =
      (liftM (OracleSpec.query (spec := unifSpec + BhGA S ℓ) (.inr gq)) : OComp (BhGA S ℓ) _) := by
    rw [simulateQ_spec_query]
    rfl
  rw [hQ1, simulateQ_spec_query]
  rfl

/-- Unified Bank-1 `relocCallUnit2` phase recursion driving both `fb3aR1Phase_safe` and
`fb3aR1Phase_deq` from one shared step + `r1GameQSeg`/`r1GameRetSeg` proof. -/
private theorem fb3aR1Phase_rec
    (C : R1Ctx (S := S) (ℓ := ℓ) (Pt := Pt) P G S_R2) (H : R1RecHooks C) :
    ∀ {fuel : ℕ} {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs},
      R1Good C fuel st c_R1 c_L → H.Goal st c_R1 c_L
  | 0, _, _, _, hG => False.elim hG.hH
  | fuel + 1, st, c_R1, c_L, hG => by
      let W₁ := WBH ℓ Pt S
      let W₂ := WKI ℓ Pt S
      have ⟨hHalts, hCanon, hFitsR, hFitsSnap, hLoop, hRel, hpcL, hTcL, hTime⟩ := hG
      have hwLo := G.hw_lo
      have hPow := G.pow_eq
      have hBkGe := G.bank_ge_32
      have hTimeStep : c_L.time + 2 * (C.maxTime_R1 - c_R1.time) +
          fb3aStepGlueR1Mp * st.cMp + 40 ≤ C.maxTime_L := by
        unfold FB3AR1RunSt.timeRem at hTime
        pm_omega
      have hNoFault := hHalts.2.2.2.2.2 .fault
      have hProg := C.U.hProg
      unfold relocCallUnit2 at hProg
      obtain ⟨hP1, hDispP0⟩ := ProgAt.split_append hProg
      obtain ⟨hP2, hHStubsP0⟩ := ProgAt.split_append hP1
      obtain ⟨hBodyP, hQStubsP0⟩ := ProgAt.split_append hP2
      let qSites := advQuerySitesAux 0 C.U.p_R1
      let hSites := advHaltSitesAux 0 C.U.p_R1
      let qStubsBase := C.U.basePC + (C.U.p_R1.map callInstrLen2).sum + 1
      let hStubsBase := qStubsBase + 11 * qSites.length
      have hQStubsP : ProgAt P.prog qStubsBase
          (compileCallQStubsAux (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w)
            (P.r1QPC + 6 * C.U.phIdx) qStubsBase 0 qSites) := by
        simpa [qStubsBase, compileCallBodyAux2_length, Nat.add_assoc] using hQStubsP0
      have hHStubsP : ProgAt P.prog hStubsBase
          (compileCallHStubsAux (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (bankSz P.w) C.U.exitPC
            hStubsBase hSites) := by
        simpa [hStubsBase, qStubsBase, compileCallBodyAux2_length, compileCallQStubsAux_length,
          Nat.add_assoc] using hHStubsP0
      have hDispP : ProgAt P.prog (relocCallDispPC2 C.U.basePC C.U.p_R1)
          (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0
            (relocCallDispPC2 C.U.basePC C.U.p_R1)
            (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) C.U.basePC C.U.p_R1 qSites)) := by
        simpa [relocCallDispPC2, hStubsBase, qStubsBase, compileCallBodyAux2_length,
          compileCallQStubsAux_length, compileCallHStubsAux_length, Nat.add_assoc] using hDispP0
      have hpc_lt : c_R1.pc < C.U.p_R1.length := ramRunHaltsAt_pc_lt hHalts
      have hp_R : C.U.p_R1[c_R1.pc]? = some (C.U.p_R1[c_R1.pc]'hpc_lt) :=
        List.getElem?_eq_getElem hpc_lt
      have hBodyInstr := compileCallBodyAux2_progAt (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
        C.U.basePC qStubsBase hStubsBase P.abortPC C.U.p_R1 C.U.basePC 0 0 0 C.U.p_R1 hBodyP
        c_R1.pc hpc_lt
      dsimp only at hBodyInstr
      change match C.U.p_R1[c_R1.pc]'hpc_lt with
        | _ => _ at hBodyInstr
      have hStepTime1 : c_R1.time + 1 ≤ C.maxTime_R1 := ramRunHaltsAt_step_time1 hp_R hHalts
      by_cases hDet : isDetRAMInstr (C.U.p_R1[c_R1.pc]'hpc_lt) = true
      · let regOf : Fin P.R₁.r → Fin P.regs := fun i => Emb1 P.hr₁ i
        have hCodeOff :
            ProgAt P.prog c_L.pc (relocDetCode regOf (some (regTmp1, sBank fb3aJ0))
              C.U.p_R1.length C.U.basePC P.abortPC (callOff2 C.U.p_R1) (C.U.p_R1[c_R1.pc]'hpc_lt)) ∧
            callOff2 C.U.p_R1 (c_R1.pc + 1) = callOff2 C.U.p_R1 c_R1.pc +
              (relocDetCode regOf (some (regTmp1, sBank fb3aJ0)) C.U.p_R1.length C.U.basePC
                P.abortPC (callOff2 C.U.p_R1) (C.U.p_R1[c_R1.pc]'hpc_lt)).length := by
          rw [hpcL, callOff2_succ C.U.p_R1 hpc_lt]
          cases hI : C.U.p_R1[c_R1.pc]'hpc_lt with
          | branch cnd _ =>
              rw [hI] at hBodyInstr
              cases cnd
              all_goals
                exact ⟨by simpa [relocDetCode, compileCallInstr2, mapCond, callOff2, regOf] using hBodyInstr,
                  rfl⟩
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ =>
              rw [hI] at hBodyInstr
              exact ⟨by simpa [relocDetCode, compileCallInstr2, callOff2, regOf] using hBodyInstr, rfl⟩
          | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ =>
              simp [hI, isDetRAMInstr] at hDet
        have hLenLe := relocDetCode_length_le regOf (some (regTmp1, sBank fb3aJ0)) C.U.p_R1.length
          C.U.basePC P.abortPC (callOff2 C.U.p_R1) _ hDet
        simp only [Option.isSome_some, ↓reduceIte] at hLenLe
        obtain ⟨c_R1', c_L', hSW, _, dL, hpc', htL', htR', htRLe, _, hRegs', hFr', hMem',
          hMemOut', hTc'⟩ :=
          relocDetStep_dnq (G := W₁) (w := P.w) (maxTime_L := C.maxTime_L) (bankBase := bankSz P.w)
            (bankSize := bankSz P.w) regOf (fun _ _ h => embStage_injective fb3aJ0 P.hr₁ (fR_injective h))
            (some (regTmp1, sBank fb3aJ0)) (callOff2 C.U.p_R1) hp_R
            hDet hCodeOff.1 hpcL hCodeOff.2 hRel.embR1 hRel.memR1
            (fun _ h => by
              cases h
              exact hRel.1.2.2.2.2.1)
            (fun _ i h => by
              cases h
              exact (embR1_ne_of_val P (x := regTmp1) (by fb3aR1_reg_val) i).symm)
            (by simp) (by pm_omega) (by pm_omega)
            (fun h => hNoFault (by
              rw [h]
              simp [supportAnsAt]))
            (fun c' hSt => ramRunHaltsAt_memOK
              (ramRunHaltsAt_det_step hHalts hCanon hFitsR (by pm_omega) hSt).2.1)
            (fun c' hSt => ramRunHaltsAt_pc_lt
              (ramRunHaltsAt_det_step hHalts hCanon hFitsR (by pm_omega) hSt).2.1)
        obtain ⟨hEx, hH', hC', hF'⟩ :=
          ramRunHaltsAt_det_step hHalts hCanon hFitsR (by pm_omega) hSW
        have hRel' : st.rel c_R1' c_L' := hRel.of_val_keep
          (fun rg hrg => hFr' rg
            (fun i => reg_ne_of_val (by
              have := i.isLt
              have := P.hr₁
              dsimp only [regOf]
              fb3aR1_reg_val))
            (fun _ h => by
              cases h
              r1_ne))
          (dL.preserves_ramDataFits hRel.2.1)
          ((hFr' _ (fun i => embR1_ne_of_val P (by fb3aR1_reg_val) i)
            (fun _ h => by
              cases h
              r1_ne)).trans hRel.capR1)
          (fun u hu => (hMemOut' _ (Or.inr (by pm_omega))).trans (hRel.memR2 u hu)) hRegs' hMem'
        have hFrAll : FB3AR1Frame P c_L c_L' :=
          ⟨fun a ha => hMemOut' a (Or.inl ha),
           fun u hu => hMemOut' _ (Or.inr (by
             unfold fb3aAdvQSlot fb3aSlot
             pm_omega)),
           fun rg hP => hFr' rg (fun i => isR1PreservedReg_ne_embR1 P hP i)
             (fun _ h => by
               cases h
               exact isR1PreservedReg_ne_of_val P hP (Or.inl (by fb3aR1_reg_val)))⟩
        exact H.onDet hEx dL (by pm_omega) (by pm_omega) hFrAll
          (fb3aR1Phase_rec C H ⟨hH', hC', hF', hFitsSnap, hLoop, hRel', hpc',
            touched_lt_of_sub_ico hTcL (by simpa [show bankSz P.w + bankSz P.w = 2 * bankSz P.w by pm_omega] using hTc')
              (by pm_omega), by pm_omega⟩)
      cases hI : C.U.p_R1[c_R1.pc]'hpc_lt with
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
          simp [hI, isDetRAMInstr] at hDet
      | rand d s =>
          rw [hI] at hp_R hBodyInstr
          dsimp only at hBodyInstr
          obtain ⟨htR, hRandV⟩ := ramRunHaltsAt_rand_next hp_R hHalts hFitsR
          have hp_L : P.prog[c_L.pc]? = some (.rand (Emb1 P.hr₁ d) (Emb1 P.hr₁ s)) := by
            rw [hpcL]
            simpa [compileCallInstr2, callOff2] using hBodyInstr 0 (by simp [compileCallInstr2])
          have hFitS : Fits P.w (c_R1.data.regs s) := hFitsR.1 s
          let nextR1 : Fin (c_R1.data.regs s + 1) → RAMCfg P.R₁.r := fun v =>
            ⟨c_R1.pc + 1, c_R1.data.set d v.val, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
          let nextL : Fin (c_R1.data.regs s + 1) → RAMCfg P.regs := fun v =>
            ⟨c_L.pc + 1, c_L.data.set (Emb1 P.hr₁ d) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩
          refine H.onRand d s nextR1 nextL hp_L (hRel.embR1 s) hFitS (by pm_omega) (fun _ => rfl)
            (ramExec_rand_raw (spec := W₁) P.w C.maxTime_R1 c_R1 hp_R htR hFitS)
            (simulateQ_ramExec_rand' (spec := W₂) (ansB := C.ansB) P.w C.maxTime_L c_L hp_L
              (hRel.embR1 s) (by pm_omega) hFitS) fun v => ?_
          obtain ⟨hvFit, hMemV, hH', hFits'⟩ := hRandV v
          have hFrV : FB3AR1Frame P c_L (nextL v) :=
            ⟨fun _ _ => rfl, fun _ _ => rfl,
             fun rg hP => by
               simp [nextL, RAMData.set, Function.update_of_ne (isR1PreservedReg_ne_embR1 P hP d)]⟩
          exact ⟨Nat.le_succ _, by
              dsimp only [nextL, nextR1]
              pm_omega,
            hFrV,
            fb3aR1Phase_rec C H ⟨hH', hCanon.2 (.next (nextR1 v)) hMemV, hFits', hFitsSnap, hLoop,
              hRel.set_embR1 d hvFit (nextR1 v) (nextL v) rfl rfl,
              by
                dsimp only [nextL, nextR1]
                rw [hpcL, callOff2_succ C.U.p_R1 hpc_lt, hI]
                simp [callInstrLen2]
                pm_omega,
              hTcL,
              by
                dsimp [nextL, nextR1]
                pm_omega⟩⟩
      | «macro» _ _ _ _ _ =>
          rw [hI] at hp_R
          exact False.elim (ramRunHaltsAt_macro_absurd hp_R hHalts)
      | halt ptr len =>
          rw [hI] at hp_R hBodyInstr
          dsimp only at hBodyInstr
          obtain ⟨m, hm, hJmpH, hSiteH⟩ := hBodyInstr
          obtain ⟨hpre_R, _, _, hExR, hMemEnd, hPostEnd⟩ := ramRunHaltsAt_halt_pre hp_R hHalts
          let nw := wordsFor P.w (c_R1.data.regs len)
          let c_R1_end : RAMCfg P.R₁.r :=
            { c_R1 with
              time := c_R1.time + 1 + nw
              touched := c_R1.touched ∪ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw) }
          have hRangeIn : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw),
              x < bankSz P.w := fun x hx => hMemEnd x (Finset.mem_union_right _ hx)
          obtain ⟨hPtrLt, hOutB0⟩ :=
            reloc_buf_bank_bounds (base := bankSz P.w) (by pm_omega) hRangeIn
          let c_st : RAMCfg P.regs :=
            ⟨hStubsBase + 5 * m, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
          have dJmp : DetNonQuery P.w P.prog C.maxTime_L c_L c_st :=
            dnq_jump c_L (by
              rw [hpcL]
              simpa [callOff2] using hJmpH 0 (by simp)) (by pm_omega)
          have hHStubP := compileCallHStubsAux_progAt (embStage fb3aJ0 P.hr₁) (bankSz P.w) C.U.exitPC
            hStubsBase hSites hHStubsP m hm
          rw [hSiteH] at hHStubP
          obtain ⟨c_ex, dStub, hpcEx, hmemEx, _, htcEx, htEx, hAPEx, hALEx, hFrEx⟩ :=
            compileCallHStub_detNonQuery P G (maxTime := C.maxTime_L) hHStubP c_st rfl hRel.1.1
              (fun hne => (hRel.embR1 ptr).symm ▸ hPtrLt (hRel.embR1 len ▸ hne))
              (by
                dsimp [c_st]
                pm_omega)
          rw [hRel.embR1 len, hRel.embR1 ptr] at hAPEx
          rw [hRel.embR1 len] at hALEx
          have hRelEnd : st.rel c_R1_end c_ex := hRel.of_val_keep
            (fun rg hrg => hFrEx rg (by r1_ne) (by r1_ne))
            ((dJmp.trans dStub).preserves_ramDataFits hRel.2.1)
            ((hFrEx _ (by r1_ne) (by r1_ne)).trans hRel.capR1)
            (fun u hu => hmemEx ▸ hRel.memR2 u hu)
            (fun i => (hFrEx _ (embR1_ne_of_val P (by fb3aR1_reg_val) i).symm
              (embR1_ne_of_val P (by fb3aR1_reg_val) i).symm).trans (hRel.embR1 i))
            (fun u hu => hmemEx ▸ hRel.memR1 u hu)
          exact H.onHalt hExR (dJmp.trans dStub)
            ⟨hpcEx, hPostEnd, hFitsR, hFitsSnap, hLoop, hRelEnd,
             by
               rw [hmemEx, hAPEx, hALEx, Nat.add_comm (bankSz P.w)]
               exact unpackWords_bank_eq hRel.memR1 hRangeIn,
             by
               rw [hAPEx, hALEx]
               exact ⟨hOutB0.1, by pm_omega⟩,
             ⟨by
                dsimp [c_R1_end]
                pm_omega,
              by
                dsimp [c_R1_end]
                pm_omega⟩, st.le_refl,
             by
               rw [st.timeDelta_self]
               dsimp [c_st, c_R1_end] at htEx ⊢
               pm_omega,
             fun a ha => hTcL a (htcEx ▸ ha), fun _ _ => congrFun hmemEx _,
             fun _ _ => congrFun hmemEx _,
             fun rg hP => hFrEx rg (isR1PreservedReg_ne_of_val P hP (Or.inl (by fb3aR1_reg_val)))
               (isR1PreservedReg_ne_of_val P hP (Or.inl (by fb3aR1_reg_val)))⟩
      | query ptr len outR outLen =>
          rw [hI] at hBodyInstr
          dsimp only at hBodyInstr
          obtain ⟨k, hk, hJmpQ, hSiteQ⟩ := hBodyInstr
          exact fb3aR1Phase_step_query C H hG hQStubsP hDispP hpc_lt hI hk
            (by simpa only [Nat.zero_add] using hJmpQ) hSiteQ (fun hG' => fb3aR1Phase_rec C H hG')

end R1Engine

/-- Parametric `SafeFromP` (`noHkdf : Bool`) phase lifting for Bank-1 `relocCallUnit2`
(`r1InitSeg`, `r1HandleSeg`, `r1FinSeg`), instantiated from `fb3aR1Phase_rec`. -/
theorem fb3aR1Phase_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 : ℕ}
    (env : FB3AR1Env S ℓ Pt P G S_R2)
    (ansB : (WKI ℓ Pt S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    (U : FB3AR1CallUnit P)
    {noHkdf : Bool} {maxTime_R1 Q_R1 S_R1 maxTime_L W_other : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {fuel : ℕ} {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hHalts : ramRunHaltsAt (WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 Q_R1 S_R1 (AnsBH ℓ Pt S)
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1)
    (hCanon : ramCanonQueriesWhere (WBH ℓ Pt S) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
      U.p_R1 maxTime_R1 (AnsBH ℓ Pt S) fuel c_R1)
    (hZeroMp : noHkdf = true → IsQueryBoundP (simulateQ (restrictAnsAt (spec := WBH ℓ Pt S)
        (AnsBH ℓ Pt S))
        (ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1))
      (fun t => liftPred (clsPredTwoSum 0) t = true) 0)
    (hFitsR : RAMDataFits P.w c_R1.data) (hFitsSnap : RAMDataFits P.w st.snap2.data)
    (hLoop : st.loopW S ℓ Pt S_R2)
    (hNoLoop : noHkdf = true → KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ st.fuelBh st.c0 st.c1 st.snap2)
    (hRel : st.rel c_R1 c_L) (hpcL : c_L.pc = U.basePC + callOff2 U.p_R1 c_R1.pc)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    (hTime : c_L.time + 2 * (maxTime_R1 - c_R1.time) + st.timeRem P + 22 * P.nIO + 120 ≤ maxTime_L)
    (hExit : ∀ (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs) (st_ex : FB3AR1RunSt P),
      FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 U.exitPC post_R1 st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
      (noHkdf = true → KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ st_ex.fuelBh st_ex.c0 st_ex.c1 st_ex.snap2) →
      SafeFromP P.w P.n_ki P.prog ansB maxTime_L (W_other + 4096 * st_ex.cMp + st_ex.wR2) c_ex noHkdf) :
    SafeFromP P.w P.n_ki P.prog ansB maxTime_L (W_other + 4096 * st.cMp + st.wR2) c_L noHkdf := by
  let W₁ := WBH ℓ Pt S
  let ansW1 : W₁.Domain → ℕ := AnsBH ℓ Pt S
  let C : R1Ctx (S := S) (ℓ := ℓ) (Pt := Pt) P G S_R2 :=
    ⟨env, ansB, hAnsLe, U, maxTime_R1, Q_R1, S_R1, maxTime_L, post_R1⟩
  let hooks : R1RecHooks C :=
    { Goal := fun st c_R1 c_L =>
        (noHkdf = true → IsQueryBoundP (SimAns W₁ ansW1 (r1ExecR C c_R1))
          (fun t => liftPred (clsPredTwoSum 0) t = true) 0) →
        (noHkdf = true → KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ st.fuelBh st.c0 st.c1 st.snap2) →
        (∀ out_R1 c_R1_end c_ex st_ex,
          r1Exit C st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
          (noHkdf = true → KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ st_ex.fuelBh st_ex.c0 st_ex.c1 st_ex.snap2) →
          SafeFromP P.w P.n_ki P.prog ansB maxTime_L (W_other + 4096 * st_ex.cMp + st_ex.wR2) c_ex noHkdf) →
        SafeFromP P.w P.n_ki P.prog ansB maxTime_L (W_other + 4096 * st.cMp + st.wR2) c_L noHkdf
      onDet := fun hExecR dNQ hTR hTL hFr hRec hZ hNL hEx =>
        SafeFromP.of_detNonQuery dNQ (hRec (fun h => hExecR ▸ hZ h) hNL fun _ _ _ _ hE =>
          hEx _ _ _ _ (hE.liftSame hTR hTL hFr))
      onRand := fun {st c_R1 _} _ s nextR1 _ hpL hRegS hFitS hTimeL hNLDef hExecR _ hBr hZ hNL hEx =>
        SafeFromP.of_rand hpL hTimeL (hRegS ▸ hFitS) fun v => by
          let v' : Fin (c_R1.data.regs s + 1) := ⟨v.val, hRegS ▸ v.isLt⟩
          obtain ⟨hTR, hTL, hFr, hRec⟩ := hBr v'
          have hZV : noHkdf = true → IsQueryBoundP (SimAns W₁ ansW1 (r1ExecR C (nextR1 v')))
              (fun t => liftPred (clsPredTwoSum 0) t = true) 0 := fun h => by
            have h0 := hZ h
            rw [hExecR, simulateQ_bind, simulateQ_spec_query] at h0
            simp only [restrictAnsAt] at h0
            exact isQueryBoundP_unif_step h0 v'
          rw [← hNLDef v']
          exact hRec hZV hNL fun _ _ _ _ hE => hEx _ _ _ _ (hE.liftSame hTR hTL hFr)
      onHalt := fun _ dNQ hE _ hNL hEx => SafeFromP.of_detNonQuery dNQ (hEx _ _ _ _ hE hNL)
      onMpAbort := fun _ _ _ _ _ _ _ dAb hpcAb hSysAb hTcAb htAb _ _ _ =>
        SafeFromP.of_fb3a_abort P G ansB dAb hpcAb hSysAb.1 hSysAb.2.1 hTcAb htAb
      onMpStep := fun {st _ _ c_q} mp _ _ _ _ _ _ hcPos hRaw dPre hpL hpreL hFitsInL hDecL _ hBr hZ hNL hEx => by
        have hNoNH : noHkdf = true → False := fun h => by
          have h0 := hZ h
          rw [hRaw, simulateQ_bind, simulateQ_spec_query] at h0
          simp only [restrictAnsAt, bind_map_left] at h0
          exact Nat.not_lt_zero 0 (isQueryBoundP_query_pos (p := clsPredTwoSum 0) rfl h0)
        have hZero := decode_sum_inl_head hDecL
        refine SafeFromP.of_detNonQuery dPre
          (SafeFromP.of_query (q := .inl mp) hpL hpreL hFitsInL hDecL ?_ (fun ans => ?_)
            (fun h => False.elim (hNoNH h)))
        · cases hbs : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) with
          | nil =>
              rw [hbs] at hZero
              simp at hZero
          | cons b tl =>
              rw [hbs] at hZero
              simp only [List.head?_cons, Option.some.injEq] at hZero
              subst hZero
              trivial
        · obtain ⟨hF1, _, hF2L, hAT, dPost, hW4096, htR, htL, hFr, hRec⟩ := hBr ans
          refine ⟨hF1, hF2L, hAT, ?_⟩
          simp only [hZero, ↓reduceIte]
          refine ⟨by pm_omega, ?_⟩
          have hDel := FB3AR1RunSt.timeDelta_decMp (P := P) hcPos
          refine SafeFromP.of_detNonQuery dPost
            (SafeFromP.mono_words (W₁ := W_other + 4096 * st.decMp.cMp + st.decMp.wR2) ?_
              (by
                dsimp [FB3AR1RunSt.decMp]
                pm_omega))
          exact hRec (fun h => False.elim (hNoNH h)) hNL fun _ _ _ _ hE =>
            hEx _ _ _ _ (hE.liftFrame (by pm_omega) st.decMp_le (by pm_omega) hFr)
      onGameQNone := fun _ _ _ _ _ _ _ _ dAb hpcAb hSysAb hTcAb htAb _ _ _ =>
        SafeFromP.of_fb3a_abort P G ansB dAb hpcAb hSysAb.1 hSysAb.2.1 hTcAb htAb
      onGameQSome := fun {st c_R1 _ _ c_R0} gq ptr len outR outLen fuel' c0' c1' tH cH wH
          hRaw hGqLen hFuelEq hKindPos hC0Eq hC1Eq _ htHDecl hwHLe
          hLoad dToH0 hpcH0 hc0t hTime1 hTcH0 hFR0 hRelH0 hHH hCan hCnt hWds retCont hZ hNL hEx => by
        obtain ⟨_, _, _, _, _, hHandleP, _⟩ := P.prog_segments
        have hNoHExec : noHkdf = true → NoMPrimHkdfFree (SimAns (WKI ℓ Pt S) ansB
              (ramExec (spec := WKI ℓ Pt S) P.w P.R₂.handleP tH c_R0)) := fun hNH => by
          have h1 := ((hFuelEq ▸ hNL hNH).2 gq hGqLen hKindPos).1
          rwa [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad htHDecl hHH, noMPrimHkdfFree_map_iff] at h1
        refine SafeFromP.of_detNonQuery dToH0
          (SafeFromP.mono_words (W₁ := (W_other + 4096 * st.cMp + (st.wR2 - wH)) + wH) ?_ (by pm_omega))
        exact fb3aR2Phase_safeP P G (phIdx := 1) (by decide) rfl env.hLen40_R2 env.hnKiFit hHandleP
          hHH hCan hCnt hWds hNoHExec hFR0 hRelH0 hpcH0 hTcH0 hTime1
          fun out_R c_R_end c_ex caps_ex _ _ hMemR hpcEx hPost hFitsEnd hRelEx hOutEq hOutB _ _
              hCapExLe htEx hTcEx hMemOutEx hPresEx => by
            by_cases hOutNil : out_R = []
            · have hOL0 : c_ex.data.regs regOutLen = 0 := by
                have h := unpackWords_length (w := P.w) (by have := G.hw_lo; pm_omega) c_ex.data.mem
                  (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen)
                rw [hOutEq, hOutNil] at h
                simpa using h.symm
              obtain ⟨c_ab, dAb0, hpcAb, hDataAb, hTcAb, htAb⟩ :=
                r1GameRetSeg_abort_zero P (maxTime := maxTime_L) c_ex hpcEx hRelEx.1.1 hOL0
                  (by
                    dsimp only [C] at hTime1
                    rw [hc0t] at hTime1 htEx
                    pm_omega)
              exact SafeFromP.of_fb3a_abort P G ansB dAb0 hpcAb (hDataAb ▸ hRelEx.1.1)
                (hDataAb ▸ hRelEx.1.2.1) (hTcAb ▸ hTcEx) (by
                  dsimp only [C] at hTime1
                  rw [hc0t] at hTime1 htEx
                  pm_omega)
            · obtain ⟨⟨ans, hEnc⟩, hOutLenLe, _, hLoop'⟩ := hPost hOutNil
              rw [← hC0Eq, ← hC1Eq] at hLoop'
              have hNoLoop' : noHkdf = true →
                  KindNoHkdfLoop S ℓ P.w P.nIO ansB P.R₂ fuel' c0' c1'
                    ⟨c_R_end.data, c_R_end.touched⟩ := fun hNH => by
                have hMemEval : (out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot P.R₂.r)) ∈
                    support (SimAns (WKI ℓ Pt S) ansB
                      (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none P.R₂.handleP
                        (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq) st.snap2
                        (BitCodec.encode gq))) := by
                  rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad htHDecl hHH, support_map, Set.mem_image]
                  exact ⟨some (out_R, c_R_end), hMemR, rfl⟩
                have h := ((hFuelEq ▸ hNL hNH).2 gq hGqLen hKindPos).2
                  (out_R, ⟨c_R_end.data, c_R_end.touched⟩) hMemEval
                rwa [← hC0Eq, ← hC1Eq] at h
              obtain ⟨c_n, hF1, hF2R, htR, dRetBin, htN, hFr, hRec⟩ :=
                retCont ans out_R c_R_end c_ex caps_ex hOutNil hEnc hOutLenLe hLoop' hFitsEnd hpcEx hRelEx
                  hOutEq hOutB hCapExLe (by
                    rw [hc0t] at htEx
                    pm_omega)
                  hTcEx hMemOutEx hPresEx
              have hZeroNext : noHkdf = true → IsQueryBoundP (SimAns W₁ ansW1
                  (r1ExecR C (ramQueryNext P.w c_R1 ptr len outR outLen (EncPair W₁ (.inr gq) ans))))
                  (fun t => liftPred (clsPredTwoSum 0) t = true) 0 := fun hNH => by
                have h0 := hZ hNH
                rw [hRaw, simulateQ_bind, simulateQ_spec_query, restrictAnsAt_inr, bind_map_left] at h0
                have h1 := isQueryBoundP_query_step h0 ⟨ans, shortAnsAt_wbh_of_enc hEnc hOutLenLe⟩
                rw [r1QCont_eq_of_ok hF1 hF2R htR.2] at h1
                simpa only [clsPredTwoSum, Bool.false_eq_true, ↓reduceIte] using h1
              exact SafeFromP.of_detNonQuery dRetBin
                (SafeFromP.mono_words (W₁ := W_other + 4096 * st.cMp + (st.wR2 - wH))
                  (hRec hZeroNext hNoLoop' fun _ _ _ _ hE =>
                    hEx _ _ _ _ (hE.liftFrame (by pm_omega) (FB3AR1RunSt.stepBh_le hFuelEq hCapExLe)
                      htN hFr))
                  (by pm_omega)) }
  exact fb3aR1Phase_rec C hooks ⟨hHalts, hCanon, hFitsR, hFitsSnap, hLoop, hRel, hpcL, hTcL, hTime⟩
    hZeroMp hNoLoop hExit

/-- `DEqS` phase simulation for Bank-1 `relocCallUnit2` (`r1InitSeg`, `r1HandleSeg`, `r1FinSeg`),
instantiated from `fb3aR1Phase_rec`. -/
theorem fb3aR1Phase_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {P : FB3AParams} {G : FB3AGeom P.w P.slotWords} {S_R2 : ℕ}
    (env : FB3AR1Env S ℓ Pt P G S_R2)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (U : FB3AR1CallUnit P) {maxTime_R1 Q_R1 S_R1 maxTime_L : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {K_rest : Option (List Bool × RAMCfg P.R₁.r) → OracleComp (unifSpec + (WBH ℓ Pt S)) Bool}
    {K_exit : Option (List Bool × RAMCfg P.R₁.r) × FB3AObsState P → OCAnsKI S Bool}
    (hAbsExit : ∀ o, DEqKI S (pure false) (K_exit (o, none)))
    {fuel : ℕ} {st : FB3AR1RunSt P} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hHalts : ramRunHaltsAt (WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 Q_R1 S_R1 (AnsBH ℓ Pt S)
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1)
    (hCanon : ramCanonQueriesWhere (WBH ℓ Pt S) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
      U.p_R1 maxTime_R1 (AnsBH ℓ Pt S) fuel c_R1)
    (hMpBnd : IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
        (ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1 >>= K_rest))
      (fun t => liftPred (clsPredTwoSum 0) t = true) st.cMp)
    (hFitsR : RAMDataFits P.w c_R1.data) (hFitsSnap : RAMDataFits P.w st.snap2.data)
    (hLoop : st.loopW S ℓ Pt S_R2)
    (hObsLoop : KindObsLoop S ℓ MP P.w P.nIO P.R₂ st.fuelBh st.c0 st.c1 st.snap2)
    (hRel : st.rel c_R1 c_L) (hpcL : c_L.pc = U.basePC + callOff2 U.p_R1 c_R1.pc)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w)
    (hTime : c_L.time + 2 * (maxTime_R1 - c_R1.time) + st.timeRem P + 22 * P.nIO + 120 ≤ maxTime_L)
    (hExit : ∀ (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs) (st_ex : FB3AR1RunSt P),
      FB3AR1Exit S ℓ Pt P S_R2 maxTime_R1 U.exitPC post_R1 st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
      some (out_R1, c_R1_end) ∈ supportHonest (fb3aHonestW P.w S ℓ Pt)
        (ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1) →
      IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt)) (K_rest (some (out_R1, c_R1_end))))
        (fun t => liftPred (clsPredTwoSum 0) t = true) st_ex.cMp →
      KindObsLoop S ℓ MP P.w P.nIO P.R₂ st_ex.fuelBh st_ex.c0 st_ex.c1 st_ex.snap2 →
      DEqKI S (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
          (decodeExecBool <$> simulateQ (restrictAnsAt (spec := WKI ℓ Pt S) (AnsKI ℓ Pt S))
            (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L c_ex)))
        (K_exit (some (out_R1, c_R1_end), st_ex.obs))) :
    DEqKI S (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
        (decodeExecBool <$> simulateQ (restrictAnsAt (spec := WKI ℓ Pt S) (AnsKI ℓ Pt S))
          (ramExec (spec := WKI ℓ Pt S) P.w P.prog maxTime_L c_L)))
      (SimAns (keyIndSpec S) (keyIndAnsBudget S) ((simulateQ (fb3aObsLiftImpl P MP)
          (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
            (ramExec (spec := WBH ℓ Pt S) P.w U.p_R1 maxTime_R1 c_R1))).run st.obs) >>= K_exit) := by
  let W₁ := WBH ℓ Pt S
  let W₂ := WKI ℓ Pt S
  let ansK := keyIndAnsBudget S
  let ansB : W₂.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let C : R1Ctx (S := S) (ℓ := ℓ) (Pt := Pt) P G S_R2 :=
    ⟨env, ansB, fun q => by
        rcases q with _ | kq
        · exact le_rfl
        · dsimp [ansB, ansBudgetSum]
          unfold ansK keyIndAnsBudget
          pm_omega,
      U, maxTime_R1, Q_R1, S_R1, maxTime_L, post_R1⟩
  let hooks : R1RecHooks C :=
    { Goal := fun st c_R1 c_L =>
        IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt)) (r1ExecR C c_R1 >>= K_rest))
          (fun t => liftPred (clsPredTwoSum 0) t = true) st.cMp →
        KindObsLoop S ℓ MP P.w P.nIO P.R₂ st.fuelBh st.c0 st.c1 st.snap2 →
        (∀ out_R1 c_R1_end c_ex st_ex,
          r1Exit C st c_R1 c_L out_R1 c_R1_end c_ex st_ex →
          some (out_R1, c_R1_end) ∈ supportHonest (fb3aHonestW P.w S ℓ Pt) (r1ExecR C c_R1) →
          IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt)) (K_rest (some (out_R1, c_R1_end))))
            (fun t => liftPred (clsPredTwoSum 0) t = true) st_ex.cMp →
          KindObsLoop S ℓ MP P.w P.nIO P.R₂ st_ex.fuelBh st_ex.c0 st_ex.c1 st_ex.snap2 →
          DEqKI S (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
              (decodeExecBool <$> r1SimL C c_ex))
            (K_exit (some (out_R1, c_R1_end), st_ex.obs))) →
        DEqKI S (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
            (decodeExecBool <$> r1SimL C c_L))
          (SimAns (keyIndSpec S) ansK ((simulateQ (fb3aObsLiftImpl P MP)
              (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (r1ExecR C c_R1))).run st.obs) >>= K_exit)
      onDet := fun hExecR dNQ hTR hTL hFr hRec hMp hObs hEx => by
        dsimp only [r1SimL]
        rw [dNQ.ramExec_eq, hExecR]
        rw [hExecR] at hMp
        exact hRec hMp hObs fun _ _ _ _ hE hHon =>
          hEx _ _ _ _ (hE.liftSame hTR hTL hFr) (hExecR.symm ▸ hHon)
      onRand := fun {st c_R1 _} _ s nextR1 _ _ _ _ _ _ hExecR hSimL hBr hMp hObs hEx => by
        rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query, hExecR,
          fb3aSimMPrimShort_inl, fb3aObsLift_query_inl_step]
        rw [hExecR, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMp
        refine DEqS.bind (DEqS.refl _) fun v => ?_
        obtain ⟨hTR, hTL, hFr, hRec⟩ := hBr v
        have hMpV : IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
            (r1ExecR C (nextR1 v) >>= K_rest))
            (fun t => liftPred (clsPredTwoSum 0) t = true) st.cMp := by
          simp only [restrictHonest] at hMp
          exact isQueryBoundP_unif_step hMp v
        exact hRec hMpV hObs fun _ _ _ _ hE hHon =>
          hEx _ _ _ _ (hE.liftSame hTR hTL hFr)
            (by
              rw [hExecR]
              simp only [supportHonest, simulateQ_bind, mem_support_bind_iff]
              exact ⟨v, by simp [restrictHonest], hHon⟩)
      onHalt := fun hExecR dNQ hE hMp hObs hEx => by
        dsimp only [r1SimL]
        rw [dNQ.ramExec_eq, hExecR]
        rw [hExecR, pure_bind] at hMp
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact hEx _ _ _ _ hE (by
          rw [hExecR]
          simp [supportHonest]) hMp hObs
      onMpAbort := fun {st _ _ _} _ _ _ _ _ hc0 hRaw _ _ _ _ _ hMp _ _ => by
        rw [hRaw, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMp
        simp only [restrictHonest, bind_map_left] at hMp
        have hPos := isQueryBoundP_query_pos (p := clsPredTwoSum 0) rfl hMp
        pm_omega
      onMpStep := fun {st c_R1 _ _} mp _ ptr len outR outLen _ hcPos hRaw _ _ _ _ _ hSimL hBr hMp hObs hEx => by
        rw [hRaw, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMp
        simp only [restrictHonest, bind_map_left] at hMp
        rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query, hRaw,
          fb3aObsLift_simMPrim_query_inl P hPt MP hP hSpqr mp _ st.obs, bind_assoc]
        refine DEqS.bind (DEqS.refl _) fun ans => ?_
        obtain ⟨hF1, hF2R, _, _, _, _, htR, htL, hFr, hRec⟩ := hBr ans
        have hContEq : r1QCont P.w C.maxTime_R1 C.U.p_R1 c_R1 ptr len outR outLen (.inl mp) ans.1 =
            r1ExecR C (ramQueryNext P.w c_R1 ptr len outR outLen (EncPair W₁ (.inl mp) ans.1)) :=
          r1QCont_eq_of_ok hF1 hF2R htR.2
        have hMpSh : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mp ans.1 :=
          (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ _ _).1 ans.2
        have hMpNext : IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
            (r1ExecR C (ramQueryNext P.w c_R1 ptr len outR outLen (EncPair W₁ (.inl mp) ans.1)) >>= K_rest))
            (fun t => liftPred (clsPredTwoSum 0) t = true) st.decMp.cMp := by
          have hqb := isQueryBoundP_query_step hMp ⟨ans.1, hMpSh⟩
          have hT : clsPredTwoSum (ι₀ := (MPrimGA ℓ Pt).Domain) (ι₁ := (BhGA S ℓ).Domain)
              0 (.inl mp) = true := rfl
          simp only [hT, ↓reduceIte] at hqb
          rw [hContEq] at hqb
          exact hqb
        rw [hContEq]
        have hDel := FB3AR1RunSt.timeDelta_decMp (P := P) hcPos
        exact hRec hMpNext hObs fun _ _ _ _ hE hHon =>
          hEx _ _ _ _ (hE.liftFrame (by pm_omega) st.decMp_le (by pm_omega) hFr)
            (by
              rw [hRaw]
              simp only [supportHonest, simulateQ_bind, mem_support_bind_iff]
              exact ⟨ans.1, by
                  simp only [simulateQ_spec_query, restrictHonest, support_map, Set.mem_image]
                  exact ⟨⟨ans.1, hMpSh⟩, by simp, rfl⟩,
                by rwa [hContEq]⟩)
      onGameQNone := fun {st _ _ c_ab} gq _ _ _ _ hRaw hGqLen hSt dAb hpcAb hSysAb hTcAb htAb _ _ _ => by
        dsimp only [r1SimL]
        rw [dAb.ramExec_eq, hRaw]
        obtain ⟨_, hAb⟩ := (abortSeg_safe_and_exec P G (maxTime := maxTime_L) (W_rem := 0)
          ansB c_ab hpcAb hSysAb.1 hSysAb.2.1 hTcAb htAb).2
        rw [hAb, simulateQ_pure, map_pure, simulateQ_pure, fb3aObsLift_query_inr_step]
        dsimp only [fb3aObsHandleImpl, FB3AR1RunSt.obs]
        simp only [hGqLen, ↓reduceIte, StateT.run_mk, hSt, simulateQ_pure, pure_bind]
        exact fb3aObsLift_none_deq P MP _ hAbsExit
      onGameQSome := fun {st c_R1 _ _ c_R0} gq ptr len outR outLen fuel' c0' c1' tH cH wH
          hRaw hGqLen hFuelEq hKindPos hC0Eq hC1Eq hSt htHDecl _
          hLoad dToH0 hpcH0 hc0t hTime1 hTcH0 hFR0 hRelH0 hHH hCan hCnt hWds retCont hMp hObs hEx => by
        rw [hRaw, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMp
        simp only [restrictHonest, bind_map_left] at hMp
        let contR1 := r1QCont (Pt := Pt) P.w C.maxTime_R1 C.U.p_R1 c_R1 ptr len outR outLen (.inr gq)
        dsimp only [r1SimL]
        rw [dToH0.ramExec_eq, hRaw, fb3aObsLift_query_inr_step]
        obtain ⟨_, _, _, _, _, hHandleP, _⟩ := P.prog_segments
        dsimp only [fb3aObsHandleImpl, FB3AR1RunSt.obs]
        simp only [hGqLen, ↓reduceIte, StateT.run_mk, hSt, simulateQ_bind, bind_assoc]
        let K_state : (BhGA S ℓ).Range gq × FB3AObsState P → OCAnsKI S Bool := fun p =>
          SimAns (keyIndSpec S) ansK
            ((simulateQ (fb3aObsLiftImpl P MP)
              (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (contR1 p.1))).run p.2) >>= K_exit
        let F_hdl : List Bool → RAMSnapshot P.R₂.r → SixCaps → OCAnsKI S Bool :=
          fun out_R snap' caps' =>
            if out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length then K_state (bhDfltWF S ℓ gq, none)
            else K_state ((bhGame S ℓ).decR gq out_R, some (snap', caps', fuel', c0', c1'))
        have hPhaseDeq := fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 1) (by decide) rfl
          env.hLen40_R2 env.hnKiFit hHandleP (maxTime_L := maxTime_L) (F_cont := F_hdl)
          hHH hCan hCnt hWds hFR0 hRelH0 hpcH0 hTcH0 hTime1
          fun out_R c_R_end c_ex caps_ex hMemS hpcEx hPost hFitsEnd hRelEx hOutEq hOutB hCapExLe htEx hTcEx
              hMemOutEx hPresEx => by
            have hMemCap : some ((out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot P.R₂.r)), caps_ex) ∈
                support (SimAns (keyIndSpec S) ansK
                  (fb3aRunPhaseCapMP P.n_ki MP (evalRAMPhase (spec := WKI ℓ Pt S) P.w RAMMacros.none
                    P.R₂.handleP (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq) st.snap2
                    (BitCodec.encode gq)) st.caps)) := by
              rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ st.caps,
                fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad htHDecl hHH, runRestrictedSixCaps_map,
                simulateQ_map, support_map, Set.mem_image]
              exact ⟨some (some (out_R, c_R_end), caps_ex), hMemS, rfl⟩
            obtain ⟨hNeObs, ⟨ans, hEnc, hDec⟩, hOutLenLe, _, hObsLoop'⟩ :=
              (hFuelEq ▸ hObs) gq hGqLen hKindPos _ (fb3aSupport_runPhaseCapMP_subset P.n_ki MP ansK _ _ hMemCap)
            rw [← hC0Eq, ← hC1Eq] at hObsLoop'
            obtain ⟨_, _, hWfObs, hLoop'⟩ := hPost hNeObs
            rw [hDec] at hWfObs
            rw [← hC0Eq, ← hC1Eq] at hLoop'
            obtain ⟨c_n, hF1, hF2R, htR, dRetBin, htN, hFr, hRec⟩ :=
              retCont ans out_R c_R_end c_ex caps_ex hNeObs hEnc hOutLenLe hLoop' hFitsEnd hpcEx hRelEx
                hOutEq hOutB hCapExLe
                (by
                  rw [hc0t, Nat.sub_zero] at htEx
                  exact htEx)
                hTcEx hMemOutEx hPresEx
            have hNotBad : ¬ (out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length) := by
              have := env.hLenFit
              have := env.hTightAns gq
              rintro (h0 | hGt)
              · exact hNeObs h0
              · pm_omega
            have hShortGq := shortAnsAt_bh_of_enc hEnc hOutLenLe
            have hContEq : contR1 ans = r1ExecR C
                (ramQueryNext P.w c_R1 ptr len outR outLen (EncPair W₁ (.inr gq) ans)) :=
              r1QCont_eq_of_ok hF1 hF2R htR.2
            have hMpNext : IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
                (r1ExecR C (ramQueryNext P.w c_R1 ptr len outR outLen (EncPair W₁ (.inr gq) ans)) >>= K_rest))
                (fun t => liftPred (clsPredTwoSum 0) t = true) st.cMp := by
              have hqb := isQueryBoundP_query_step hMp ⟨ans, ⟨hShortGq, hWfObs⟩⟩
              have hF : clsPredTwoSum (ι₀ := (MPrimGA ℓ Pt).Domain) (ι₁ := (BhGA S ℓ).Domain)
                  0 (.inr gq) = false := rfl
              simp only [hF, Bool.false_eq_true, ↓reduceIte] at hqb
              rwa [← hContEq]
            rw [dRetBin.ramExec_eq]
            dsimp only [F_hdl]
            simp only [hNotBad, ↓reduceIte, hDec]
            dsimp only [K_state]
            rw [hContEq]
            exact hRec hMpNext hObsLoop' fun _ _ _ _ hE hHon =>
              hEx _ _ _ _ (hE.liftFrame (by pm_omega) (FB3AR1RunSt.stepBh_le hFuelEq hCapExLe)
                htN hFr)
                (by
                  rw [hRaw]
                  simp only [supportHonest, simulateQ_bind, mem_support_bind_iff]
                  exact ⟨ans, by
                      simp only [simulateQ_spec_query, restrictHonest, support_map, Set.mem_image]
                      exact ⟨⟨ans, ⟨hShortGq, hWfObs⟩⟩, by simp, rfl⟩,
                    by
                      change _ ∈ supportHonest (fb3aHonestW P.w S ℓ Pt) (contR1 ans)
                      rw [hContEq]
                      exact hHon⟩)
        rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ st.caps,
          fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad htHDecl hHH, runRestrictedSixCaps_map]
        conv_rhs => rw [simulateQ_map, bind_map_left]
        exact hPhaseDeq.trans (fb3aDeqS_bind_of_mem_support _ fun o ho => by
          rcases o with _ | ⟨_ | ⟨out_R, c_R_end⟩, caps_ex⟩
          · exact fb3aObsLift_none_deq P MP _ hAbsExit
          · exfalso
            exact fb3aNone_not_mem_support_ramExec_of_halts hHH
              (fb3aSupport_runRestrictedSixCaps_fst P.n_ki _ st.caps
                (support_simulateQ_subset _ _ ho))
          · dsimp only [Option.map, F_hdl]
            split_ifs
            · exact DEqS.refl _
            · exact DEqS.refl _) }
  exact fb3aR1Phase_rec C hooks ⟨hHalts, hCanon, hFitsR, hFitsSnap, hLoop, hRel, hpcL, hTcL, hTime⟩
    hMpBnd hObsLoop hExit

end R1PhaseSim

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1
