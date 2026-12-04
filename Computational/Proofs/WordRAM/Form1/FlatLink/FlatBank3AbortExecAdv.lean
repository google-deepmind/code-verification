/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1 -- proof-setup: allow-public-import FB3AParams, FB3AGeom, SafeFrom, SixCaps, fb3aHonestW, fb3aObsInitComp, fb3aObsLiftImpl, fb3aObsFinComp, KindChainWithin, KindObsChain appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import deqOnAnsAt, KindNoHkdfChain, NoMPrimHkdfFree appear in public signatures
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.MapsCongr

/-!
# Bank-0 Adversary Loop & Whole-Program Flat 2-Stage Simulation (`FlatBank3AbortExecAdv`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides:
1. `fb3aStepGlueA`, `advQRetSeg_abort_gt`, `compileQueryStub_detNonQuery`,
   `compileHaltStub_detNonQuery`, and `FB3AStage1Spec` (matching `CompiledCliHop1ForNative`).
2. `FB3AAdvRel`, `FB3AAdvStepOutcome`, and single-step classification `fb3aAdv_step` for Bank-0
   `compileAdvUnit`.
3. `fb3aAdvLoop_safe` (with per-kind `(rem : Fin K → ℕ)` split-aware time accounting and Catch-C
   early-abort safety) and `fb3aAdvLoop_deq` (with `Inv_honest` threading via `supportHonest`).
4. Whole-program `fb3aProg_safe` and `fb3aProg_obs_deq` composing `bootSeg → r2InitSeg →
   r1InitSeg → advSeg → advHaltSeg → r1FinSeg → r1HaltSeg → r2FinSeg → finalHaltSeg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMBinOp RAMCfg
  RAMCond RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep
  ShortAnsAt TransducerWireSpec ansBudgetSum decodeOrDefault evalOracleRAM evalRAMPhase packBits
  ramCanonQueriesWhere ramInstrPreCost ramLoad ramQueryPreOK ramRunHaltsAt ramRunPhase
  ramRunWithin ramStep ramStepWithin restrictAnsAt runRAMHandleLoop stepFuel supportAnsAt
  unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ProgAt.split_append binTreeAux
  liftPred ramExec ramExec_det_halt ramExec_step ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits ShortAnsNonemptyAt clsPredTwoSum
  fA fA_injective fR fR_injective fR_ne_fA linkRegs packBits_length packBits_mem_lt packBits_nil
  ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStepWithin regALen regAOut regAPtr regBank
  regBankSz regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR
  unpackWords_congr unpackWords_length wordsFor_mono wordsFor_zero writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (np_ramRunHaltsAt_iff
  np_ramRunHaltsAt_of_phaseSupport restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispBasePC advDispFuel
  advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux advQuerySitesAux compileAdvBodyAux
  compileAdvBodyAux_getElem compileAdvBodyAux_length compileAdvUnit compileHaltStub
  compileHaltStubs compileHaltStubs_length compileHaltStubs_progAt compileQueryStub
  compileQueryStubsAux compileQueryStubsAux_length compileQueryStubsAux_progAt
  le_two_pow_advDispFuel mapCond)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero relocCallDispPC2
  relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz embStage rChain regAdvSaveOut
  regAdvSaveQLen regAdvSaveRet sBit sFuel1 sSaveOut sSavePh sSaveQLen sSaveRet)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (KindNoHkdfChain KindNoHkdfLoop
  NoMPrimHkdfFree bhAnsBudgetTight deqOnAnsAt noMPrimHkdfFree_map_iff noMPrimHkdfFree_pure
  noMPrimHkdfFree_query_bind_iff ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink (KindChainWithin KindLoopWithin
  KindObsChain KindObsLoop ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom FB3AParams
  fb3aAdvQSlot fb3aJ0 fb3aJ1 fb3aR1AnsSlot fb3aR1QSlot fb3aSlot fbBhTot fbCapOn fbCapR1Mp fbCapR2Mp
  fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbMaxKiLen relocR2DispPC relocR2Off
  relocR2Off_zero relocR2Unit)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery dnq_bin
  dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false dnq_branch_lt_true dnq_const dnq_copy
  dnq_jump dnq_load dnq_store isDetRAMInstr relocDetCode relocDetCode_length_none relocDetStep_dnq)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (FB3ASysInv
  SafeFrom SixCaps abortSeg_safe_and_exec advHaltSeg_det advQRetSeg_det advQSeg_det
  binTreeAux_detNonQuery bootSeg_det decodeExecBool finalHaltSeg_safe_and_exec r1GameQSeg_det
  r1GameRetSeg_det r1HaltSeg_det runRestrictedSixCaps runRestrictedSixCaps_map
  simulateQ_ramExec_rand' stepBhCounts stepBhCounts_some_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 (FB3AObsState FB3AR2Rel
  IsR2PreservedReg advQuerySitesAux_length_le fb3aDeqS_bind_of_mem_support
  fb3aNone_not_mem_support_ramExec_of_halts fb3aObsFinComp fb3aObsHandleImpl fb3aObsInitComp
  fb3aR2Fin_roundtrip_obs fb3aR2Fin_roundtrip_safe fb3aR2Phase_deq fb3aR2Phase_safe fb3aR2_step
  fb3aRamCanonQueriesWhere_mono_ans fb3aRamMPrimCountAt_mono_ans fb3aRamMPrimWordsAt_mono_ans
  fb3aRamRunHaltsAt_mono_ans_mem fb3aRunPhaseCapMP fb3aSimMPrimShort
  fb3aSimulateQ_evalRAMPhase_eq_ramExec fb3aSimulateQ_restrictAnsAt_runPhaseCapMP
  fb3aSimulateQ_simMPrimShort fb3aSupport_runPhaseCapMP_subset fb3aSupport_runRestrictedSixCaps_fst
  kindLoopWithin_finish_spec)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1 (FB3AR1Rel IsR1PreservedReg
  fb3aHonestW fb3aObsLiftImpl fb3aObsLift_none_deq fb3aR1Phase_deq fb3aR1Phase_safe fb3aR1_step
  fb3aRamExec_query_raw fb3aRamExec_rand_raw fb3aStage1QBufOK fb3aStepGlueBh fb3aStepGlueR1Mp
  r1GameRetSeg_abort_zero)

/-! ## §1. Stub Execution, Catch-C Early-Abort, & Arithmetic Helpers -/

local macro "fb3aAdv_reg_val" : tactic =>
  `(tactic| (
    simp only [FB3AParams.regs, linkRegs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, true_or, or_true,
      regZero, regOne, regW, regBank, regBankSz, regStage,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sFuel1, sSaveOut, sSaveRet, sSavePh, sSaveQLen,
      sBank, sBit, fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, embStage, fb3aJ0, fb3aJ1, rChain, fR, fA, sysReg,
      Fin.val_mk, Fin.val_zero, Fin.val_one] at *
    try omega))

private theorem adv_ne_of_val {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem adv_not_mem_of_val {n : ℕ} {a : Fin n} {xs : List (Fin n)}
    (h : a.val ∉ xs.map Fin.val) : a ∉ xs :=
  fun hm => h (List.mem_map.mpr ⟨a, hm, rfl⟩)

section AdvHelpers

/-- Per-adversary-query glue budget (body jump + 5-step stub + `advQSeg` + `R₁` exit cushion +
`advQRetSeg` + `binTreeAux` return dispatch). -/
@[expose] def fb3aStepGlueA (n0 nAns0 w : ℕ) : ℕ :=
  42 * n0 + 21 * (n0 + nAns0) + 2 * w + 50

/-- Fast 1-step abort at `advQPC` when `sFuel1 fb3aJ0 = 0` (needs only `c.time + 1 ≤ maxTime`). -/
theorem advQSeg_abort_zero (P : FB3AParams) {maxTime : ℕ}
    (c : RAMCfg P.regs) (hpc : c.pc = P.advQPC) (hSys : FB3ASysInv P c.data)
    (hZero : c.data.regs (sFuel1 fb3aJ0) = 0) (hTime : c.time + 1 ≤ maxTime) :
    ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
      c_ab.pc = P.abortPC ∧ c_ab.data = c.data ∧ c_ab.touched = c.touched ∧ c_ab.time = c.time + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hAdvQP, _⟩ := P.prog_segments
  unfold FB3AParams.advQSeg at hAdvQP
  have hp0 : P.prog[P.advQPC]? = some (.branch (.eq (sFuel1 fb3aJ0) regZero) P.abortPC) := by
    simpa using hAdvQP 0 (by simp)
  exact ⟨⟨P.abortPC, c.data, c.time + 1, c.queries, c.touched⟩,
    dnq_branch_eq_true c (by rw [hpc]; exact hp0) (by rw [hZero, hSys.1]) hTime, rfl, rfl, rfl, rfl⟩

/-- Fast 2-step abort at `advQRetPC` when `min P.nAns0 (2 ^ P.w - 1) < regALen`
(needs no `hDstBank`, `hFitTot`, or `21 * (qLen + outLen)` time budget). -/
theorem advQRetSeg_abort_gt (P : FB3AParams) {maxTime : ℕ}
    (c : RAMCfg P.regs) (hpc : c.pc = P.advQRetPC) (hSys : FB3ASysInv P c.data)
    (hGt : min P.nAns0 (2 ^ P.w - 1) < c.data.regs regALen) (hTime : c.time + 2 ≤ maxTime) :
    ∃ c_ab : RAMCfg P.regs, DetNonQuery P.w P.prog maxTime c c_ab ∧
      c_ab.pc = P.abortPC ∧ FB3ASysInv P c_ab.data ∧ c_ab.touched = c.touched ∧ c_ab.time = c.time + 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hRetP, _⟩ := P.prog_segments
  unfold FB3AParams.advQRetSeg at hRetP
  obtain ⟨hP1, _⟩ := ProgAt.split_append hRetP
  obtain ⟨hHdrP, _⟩ := ProgAt.split_append hP1
  have hp0 : P.prog[P.advQRetPC]? = some (.const regTmp1 (min P.nAns0 (2 ^ P.w - 1))) := by simpa using hHdrP 0 (by simp)
  have hp1 : P.prog[P.advQRetPC + 1]? = some (.branch (.lt regTmp1 regALen) P.abortPC) := by simpa using hHdrP 1 (by simp)
  have hFitMin : Fits P.w (min P.nAns0 (2 ^ P.w - 1)) := by unfold Fits; have := Nat.two_pow_pos P.w; omega
  let s1 : RAMCfg P.regs := ⟨P.advQRetPC + 1, c.data.set regTmp1 (min P.nAns0 (2 ^ P.w - 1)), c.time + 1, c.queries, c.touched⟩
  have d0 : DetNonQuery P.w P.prog maxTime c s1 := by simpa [s1, hpc] using dnq_const c (by rw [hpc]; exact hp0) hFitMin (by omega)
  have hSys1 : FB3ASysInv P s1.data := hSys.set_of_not_sys regTmp1 _
    (adv_ne_of_val (by fb3aAdv_reg_val)) (adv_ne_of_val (by fb3aAdv_reg_val))
    (adv_ne_of_val (by fb3aAdv_reg_val)) (adv_ne_of_val (by fb3aAdv_reg_val))
    (adv_ne_of_val (by fb3aAdv_reg_val)) (adv_ne_of_val (by fb3aAdv_reg_val))
  have hAL1 : s1.data.regs regALen = c.data.regs regALen := by
    simp [s1, RAMData.set, Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (regALen : Fin P.regs) ≠ regTmp1)]
  exact ⟨⟨P.abortPC, s1.data, s1.time + 1, s1.queries, s1.touched⟩,
    d0.trans (dnq_branch_lt_true s1 hp1 (by rw [hAL1]; simpa [s1, RAMData.set] using hGt) (by dsimp [s1]; omega)),
    rfl, hSys1, rfl, rfl⟩

/-- 5-step execution of `compileQueryStub` for Bank-0 adversary `A`. -/
theorem compileQueryStub_detNonQuery (P : FB3AParams) {maxTime off k pc : ℕ}
    {ptr len outR outLen : Fin P.r_A}
    (hProg : ProgAt P.prog off (compileQueryStub (fA (r_R := rChain))
      regAPtr regALen regAOut regRetIdx P.advQPC k (pc, ptr, len, outR, outLen)))
    (c : RAMCfg P.regs) (hpc : c.pc = off) (hFitK : Fits P.w k) (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = P.advQPC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧ c'.time = c.time + 5 ∧
      c'.data.regs regAPtr = c.data.regs (fA ptr) ∧ c'.data.regs regALen = c.data.regs (fA len) ∧
      c'.data.regs regAOut = c.data.regs (fA outR) ∧ c'.data.regs regRetIdx = k ∧
      ∀ rg : Fin P.regs, rg ≠ regAPtr → rg ≠ regALen → rg ≠ regAOut → rg ≠ regRetIdx →
        c'.data.regs rg = c.data.regs rg := by
  have hp : ∀ (i : ℕ) (hi : i < 5), P.prog[off + i]? = some ((compileQueryStub (fA (r_R := rChain))
      regAPtr regALen regAOut regRetIdx P.advQPC k (pc, ptr, len, outR, outLen))[i]'(by simp [compileQueryStub]; exact hi)) :=
    fun i hi => hProg i (by simp [compileQueryStub]; exact hi)
  let s1 : RAMCfg P.regs := ⟨off + 1, c.data.set regAPtr (c.data.regs (fA ptr)), c.time + 1, c.queries, c.touched⟩
  let s2 : RAMCfg P.regs := ⟨off + 2, s1.data.set regALen (c.data.regs (fA len)), s1.time + 1, s1.queries, s1.touched⟩
  let s3 : RAMCfg P.regs := ⟨off + 3, s2.data.set regAOut (c.data.regs (fA outR)), s2.time + 1, s2.queries, s2.touched⟩
  let s4 : RAMCfg P.regs := ⟨off + 4, s3.data.set regRetIdx k, s3.time + 1, s3.queries, s3.touched⟩
  have d0 : DetNonQuery P.w P.prog maxTime c s1 := by simpa [s1, hpc] using dnq_copy c (by rw [hpc]; simpa [compileQueryStub] using hp 0 (by decide)) rfl (by omega)
  have d1 : DetNonQuery P.w P.prog maxTime s1 s2 :=
    dnq_copy s1 (by simpa [compileQueryStub] using hp 1 (by decide)) (by simp [s1, RAMData.set, Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (fA (r_R := rChain) len : Fin P.regs) ≠ regAPtr)]) (by dsimp [s1]; omega)
  have d2 : DetNonQuery P.w P.prog maxTime s2 s3 :=
    dnq_copy s2 (by simpa [compileQueryStub] using hp 2 (by decide)) (by simp [s2, s1, RAMData.set, Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (fA (r_R := rChain) outR : Fin P.regs) ≠ regALen), Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (fA (r_R := rChain) outR : Fin P.regs) ≠ regAPtr)]) (by dsimp [s2, s1]; omega)
  have d3 : DetNonQuery P.w P.prog maxTime s3 s4 := dnq_const s3 (by simpa [compileQueryStub] using hp 3 (by decide)) hFitK (by dsimp [s3, s2, s1]; omega)
  refine ⟨⟨P.advQPC, s4.data, s4.time + 1, s4.queries, s4.touched⟩,
    d0.trans (d1.trans (d2.trans (d3.trans (dnq_jump s4 (by simpa [compileQueryStub] using hp 4 (by decide)) (by dsimp [s4, s3, s2, s1]; omega))))),
    rfl, rfl, rfl, rfl, rfl,
    by simp [s4, s3, s2, s1, RAMData.set, Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (regAPtr : Fin P.regs) ≠ regRetIdx), Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (regAPtr : Fin P.regs) ≠ regAOut), Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (regAPtr : Fin P.regs) ≠ regALen)],
    by simp [s4, s3, s2, s1, RAMData.set, Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (regALen : Fin P.regs) ≠ regRetIdx), Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (regALen : Fin P.regs) ≠ regAOut)],
    by simp [s4, s3, s2, s1, RAMData.set, Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (regAOut : Fin P.regs) ≠ regRetIdx)],
    by simp [s4, RAMData.set],
    fun rg h1 h2 h3 h4 => by simp [s4, s3, s2, s1, RAMData.set, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]⟩

/-- 3-step execution of `compileHaltStub` for Bank-0 adversary `A`. -/
theorem compileHaltStub_detNonQuery (P : FB3AParams) {maxTime off pc : ℕ}
    {ptr len : Fin P.r_A}
    (hProg : ProgAt P.prog off (compileHaltStub (fA (r_R := rChain))
      regAPtr regALen P.advHaltPC (pc, ptr, len)))
    (c : RAMCfg P.regs) (hpc : c.pc = off) (hTime : c.time + 3 ≤ maxTime) :
    ∃ c' : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime c c' ∧ c'.pc = P.advHaltPC ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧ c'.time = c.time + 3 ∧
      c'.data.regs regAPtr = c.data.regs (fA ptr) ∧ c'.data.regs regALen = c.data.regs (fA len) ∧
      ∀ rg : Fin P.regs, rg ≠ regAPtr → rg ≠ regALen → c'.data.regs rg = c.data.regs rg := by
  have hp : ∀ (i : ℕ) (hi : i < 3), P.prog[off + i]? = some ((compileHaltStub (fA (r_R := rChain))
      regAPtr regALen P.advHaltPC (pc, ptr, len))[i]'(by simp [compileHaltStub]; exact hi)) :=
    fun i hi => hProg i (by simp [compileHaltStub]; exact hi)
  let s1 : RAMCfg P.regs := ⟨off + 1, c.data.set regAPtr (c.data.regs (fA ptr)), c.time + 1, c.queries, c.touched⟩
  let s2 : RAMCfg P.regs := ⟨off + 2, s1.data.set regALen (c.data.regs (fA len)), s1.time + 1, s1.queries, s1.touched⟩
  have d0 : DetNonQuery P.w P.prog maxTime c s1 := by simpa [s1, hpc] using dnq_copy c (by rw [hpc]; simpa [compileHaltStub] using hp 0 (by decide)) rfl (by omega)
  have d1 : DetNonQuery P.w P.prog maxTime s1 s2 :=
    dnq_copy s1 (by simpa [compileHaltStub] using hp 1 (by decide)) (by simp [s1, RAMData.set, Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (fA (r_R := rChain) len : Fin P.regs) ≠ regAPtr)]) (by dsimp [s1]; omega)
  refine ⟨⟨P.advHaltPC, s2.data, s2.time + 1, s2.queries, s2.touched⟩,
    d0.trans (d1.trans (dnq_jump s2 (by simpa [compileHaltStub] using hp 2 (by decide)) (by dsimp [s2, s1]; omega))),
    rfl, rfl, rfl, rfl, rfl,
    by simp [s2, s1, RAMData.set, Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val) : (regAPtr : Fin P.regs) ≠ regALen)],
    by simp [s2, RAMData.set],
    fun rg h1 h2 => by simp [s2, s1, RAMData.set, Function.update_of_ne h2, Function.update_of_ne h1]⟩

/-- Decrementing one kind counter `rem k₀` by `1` reduces the weighted sum `∑ k, rem k * stepMax k`
by exactly `stepMax k₀`. -/
theorem fb3aSumUpdate_add {K : ℕ} (rem stepMax : Fin K → ℕ) (k₀ : Fin K) (hPos : 0 < rem k₀) :
    (∑ k : Fin K, Function.update rem k₀ (rem k₀ - 1) k * stepMax k) + stepMax k₀ =
      ∑ k : Fin K, rem k * stepMax k := by
  rw [← Finset.add_sum_erase _ (fun k => Function.update rem k₀ (rem k₀ - 1) k * stepMax k)
        (Finset.mem_univ k₀),
      ← Finset.add_sum_erase _ (fun k => rem k * stepMax k) (Finset.mem_univ k₀)]
  have hRest : ∑ k ∈ Finset.univ.erase k₀, Function.update rem k₀ (rem k₀ - 1) k * stepMax k =
      ∑ k ∈ Finset.univ.erase k₀, rem k * stepMax k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hRest, Function.update_self]
  have hMul : (rem k₀ - 1) * stepMax k₀ + stepMax k₀ = rem k₀ * stepMax k₀ := by
    cases h : rem k₀ with
    | zero => omega
    | succ m => simp [Nat.succ_mul]
  omega

/-- Transport `some (out, c') ∈ supportHonest H (ramExec ...)` to
`(out, ⟨c'.data, c'.touched⟩) ∈ supportHonest H (evalRAMPhase ...)` given `ramLoad = some c₀`. -/
theorem fb3aMem_supportHonest_evalRAMPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {H : (q : spec.Domain) → spec.Range q → Prop}
    {r w t : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ c' : RAMCfg r}
    {out : List Bool}
    (hLoad : ramLoad w snap bs = some c₀)
    (hMem : some (out, c') ∈ supportHonest H (ramExec (spec := spec) w p t c₀)) :
    (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot r)) ∈
      supportHonest H (evalRAMPhase (spec := spec) w RAMMacros.none p t snap bs) := by
  have hc0t : c₀.time = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  unfold evalRAMPhase ramRunPhase
  rw [hLoad]
  dsimp only
  rw [ramRunWithin_eq_ramExec w p t t c₀ (by omega)]
  simp only [supportHonest, simulateQ_bind, mem_support_bind_iff]
  exact ⟨some (out, c'), hMem, by simp⟩

/-- `ramLoad` on `BitCodec.encode () = []` always succeeds when `1 < 2 ^ w`, producing all-zero
registers and memory with `pc = 0`, `time = 0`, `queries = 0`, `touched = {0}`. -/
theorem fb3aRamLoad_unit_empty {r w : ℕ} (hw : 2 ≤ w) :
    ∃ c₀ : RAMCfg r,
      ramLoad w (RAMSnapshot.empty r) (BitCodec.encode ()) = some c₀ ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.touched = {0} ∧
      (∀ i : Fin r, c₀.data.regs i = 0) ∧ (∀ a : ℕ, c₀.data.mem a = 0) := by
  have hF0 : Fits w 0 := Nat.two_pow_pos w
  have hF1 : Fits w 1 := by
    unfold Fits
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  have hUnit : (BitCodec.encode ()).length = 0 ∧ packBits w (BitCodec.encode ()) = [] :=
    ⟨rfl, by simp [BitCodec.encode, packBits_nil]⟩
  unfold ramLoad
  rw [hUnit.1, hUnit.2]
  dsimp only [List.length_nil, Nat.zero_add]
  simp only [hF0, hF1, and_self, ↓reduceIte]
  refine ⟨_, rfl, rfl, rfl, rfl, by ext x; simp [RAMSnapshot.empty], fun _ => rfl, fun a => ?_⟩
  unfold writeWords RAMSnapshot.empty MainSecurity.RAMData.zero
  dsimp only
  split_ifs with ha
  · have ha0 : a = 0 := by simp at ha; omega
    subst ha0; rfl
  · rfl

/-- `evalRAMPhase` with `ramLoad = some c₀` unfolds directly to `ramExec >>= ...`. -/
theorem fb3aEvalRAMPhase_eq_bind_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w t : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := spec) w RAMMacros.none p t snap bs =
      ramExec (spec := spec) w p t c₀ >>= fun o =>
        match o with
        | none => pure ([], RAMSnapshot.empty r)
        | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩) := by
  have hc0t : c₀.time = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  unfold evalRAMPhase ramRunPhase
  rw [hLoad]
  dsimp only
  rw [ramRunWithin_eq_ramExec w p t t c₀ (by omega)]
  refine bind_congr fun o => ?_
  cases o <;> rfl

/-- Canonical boolean decoder for `Option (List Bool × RAMCfg r)` avoiding fresh `match` auxiliaries. -/
@[expose] def fb3aDecOptBool {r : ℕ} (dOut : Bool) : Option (List Bool × RAMCfg r) → Bool
  | none => dOut
  | some (out, _) => decodeOrDefault dOut out

/-- `evalOracleRAM` with `ramLoad = some c₀` unfolds directly to `fb3aDecOptBool dOut <$> ramExec`. -/
theorem fb3aEvalOracleRAM_eq_map_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w t : ℕ} {p : RAMProgram r} {dOut : Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode ()) = some c₀) :
    evalOracleRAM (spec := spec) w RAMMacros.none p dOut t () =
      fb3aDecOptBool dOut <$> ramExec (spec := spec) w p t c₀ := by
  have hc0t : c₀.time = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  unfold evalOracleRAM
  have hP : ramRunPhase (spec := spec) w RAMMacros.none p t (RAMSnapshot.empty r) (BitCodec.encode ()) =
      ramExec (spec := spec) w p t c₀ := by
    unfold ramRunPhase
    rw [hLoad]
    dsimp only
    exact ramRunWithin_eq_ramExec w p t t c₀ (by omega)
  rw [hP, map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p => cases h : BitCodec.decode (α := Bool) p.1 <;> simp [fb3aDecOptBool, decodeOrDefault, h]

/-- `runRAMHandleLoop` at `pure` simplifies cleanly. -/
theorem fb3aRunRAMHandleLoop_pure {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r w : ℕ} {M : RAMMacros} {handleP : RAMProgram r} {tStep : G.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G} {cAOut : _root_.MainSecurity.WireCodec aOut}
    (b : aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut (pure b) fuel snap =
      pure (b, snap) := rfl

/-- `runRAMHandleLoop` at `query (.inl u) >>= mx` commutes the uniform coin query outside. -/
theorem fb3aRunRAMHandleLoop_query_inl {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r w : ℕ} {M : RAMMacros} {handleP : RAMProgram r} {tStep : G.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G} {cAOut : _root_.MainSecurity.WireCodec aOut}
    (u : ℕ) (mx : Fin (u + 1) → OracleComp (unifSpec + G) aOut)
    (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
        ((OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) _) >>= mx)
        fuel snap =
      (OracleSpec.query (spec := unifSpec + W_chal) (.inl u) : OracleComp (unifSpec + W_chal) _) >>=
        fun v => runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut (mx v) fuel snap := by
  rfl

/-- `runRAMHandleLoop` at `query (.inr gq) >>= mx` with `fuel + 1` steps through `evalRAMPhase`. -/
theorem fb3aRunRAMHandleLoop_query_inr_succ {ιG ιW : Type} {G : OracleSpec ιG}
    {W_chal : OracleSpec ιW} {aOut : Type} [BitCodec W_chal.Domain]
    [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r w : ℕ} {M : RAMMacros} {handleP : RAMProgram r} {tStep : G.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G} {cAOut : _root_.MainSecurity.WireCodec aOut}
    (gq : G.Domain) (mx : G.Range gq → OracleComp (unifSpec + G) aOut)
    (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
        ((OracleSpec.query (spec := unifSpec + G) (.inr gq) : OracleComp (unifSpec + G) _) >>= mx)
        (fuel + 1) snap =
      evalRAMPhase (spec := W_chal) w M handleP (tStep gq) snap (game.encQ gq) >>= fun p =>
        runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
          (mx (game.decR gq p.1)) fuel p.2 := by
  rfl

end AdvHelpers

/-! ## §2. Stage-1 Spec Bundle, `FB3AAdvRel`, & Bank-0 Single-Step Simulation -/

section AdvStepSim

/-- Stage-1 transducer specification bundle matching `CompiledCliHop1ForNative` directly
(per-kind remaining counts `(rem : Fin K → ℕ)`, split-aware `stepMax`, `Inv_loop` on
`supportAnsAt`, and `Inv_honest` on `supportHonest (fb3aHonestW w S ℓ Pt)`). -/
structure FB3AStage1Spec {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w n0 : ℕ) (ans0 : G_in.Domain → ℕ) (nIO qTot S_R1 : ℕ)
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (R₁ : OracleRAMTransducer) where
  K : ℕ
  kindOf : G_in.Domain → Fin K
  counts : Fin K → ℕ
  stepMax : Fin K → ℕ
  qInit : ℕ
  qKind : Fin K → ℕ
  qFin : ℕ
  Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R₁.r → Prop
  Inv_honest : ℕ → (Fin K → ℕ) → RAMSnapshot R₁.r → Prop
  hEncQ : ∀ gq : G_in.Domain, ws₁.game.encQ gq = BitCodec.encode gq
  hInEnc : ws₁.cIn.encode () = []
  hAOutEnc : ∀ b : Bool, ws₁.cAOut.encode b = BitCodec.encode b
  hOutDec : ∀ bs, ws₁.cOut.decodeOut bs = decodeOrDefault false bs
  hStepLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n0 →
    stepFuel w R₁.tStep R₁.tStepK ws₁.game gq ≤ stepMax (kindOf gq)
  hInitHalts : ∀ o ∈ supportAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
      (ramRunPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.initP R₁.tInit
        (RAMSnapshot.empty R₁.r) (BitCodec.encode ())),
    ∃ out c, o = some (out, c) ∧ c.time ≤ R₁.tInit ∧ c.queries ≤ qInit ∧
      (∀ a ∈ c.touched, a < S_R1) ∧ Inv_loop qTot counts ⟨c.data, c.touched⟩
  hInitCanon : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w
    (fb3aStage1QBufOK (Pt := Pt) S ℓ nIO) R₁.initP R₁.tInit
    (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
    (RAMSnapshot.empty R₁.r) (BitCodec.encode ())
  hHandle : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R₁.r) (gq : G_in.Domain),
    Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n0 →
    (∀ o ∈ supportAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
        (ramRunPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
          (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (BitCodec.encode gq)),
      ∃ out c, o = some (out, c) ∧
        c.time ≤ stepFuel w R₁.tStep R₁.tStepK ws₁.game gq ∧
        c.queries ≤ qKind (kindOf gq) ∧
        (∀ a ∈ c.touched, a < S_R1) ∧
        BitCodec.encode gq ++ out =
          BitCodec.encode (⟨gq, ws₁.game.decR gq out⟩ : Σ q', G_in.Range q') ∧
        out.length ≤ ans0 gq ∧
        Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1))
          ⟨c.data, c.touched⟩) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w (fb3aStage1QBufOK (Pt := Pt) S ℓ nIO)
      R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq)
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) snap (BitCodec.encode gq)
  hFin : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
    Inv_loop qRem rem snap →
    (∀ o ∈ supportAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
        (ramRunPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.finishP R₁.tFin
          snap (BitCodec.encode bOut)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ R₁.tFin ∧ c.queries ≤ qFin ∧
        (∀ a ∈ c.touched, a < S_R1) ∧ ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail)) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w (fb3aStage1QBufOK (Pt := Pt) S ℓ nIO)
      R₁.finishP R₁.tFin (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
      snap (BitCodec.encode bOut)
  hInitHonest : ∀ p₀ ∈ supportHonest (fb3aHonestW w S ℓ Pt)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.initP R₁.tInit
        (RAMSnapshot.empty R₁.r) (BitCodec.encode ())),
    Inv_honest qTot counts p₀.2
  hHandleHonest : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R₁.r) (gq : G_in.Domain),
    Inv_honest (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n0 →
    ∀ p ∈ supportHonest (fb3aHonestW w S ℓ Pt)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
          (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (BitCodec.encode gq)),
      BitCodec.encode gq ++ p.1 =
        BitCodec.encode (⟨gq, ws₁.game.decR gq p.1⟩ : Σ q', G_in.Range q') ∧
      p.1.length ≤ ans0 gq ∧
      Inv_honest qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2

/-- Bank-0 adversary simulation invariant linking `(snap1, snap2, caps, fuel_bh, c0, c1, qFuel1, c_A)`
with the flat 3-bank host state `c_L`. -/
@[expose] def FB3AAdvRel (P : FB3AParams) (c_R1_mp : ℕ) (snap1 : RAMSnapshot P.R₁.r)
    (snap2 : RAMSnapshot P.R₂.r) (caps : SixCaps) (fuel_bh c0 c1 qFuel1 : ℕ)
    (c_A : RAMCfg P.r_A) (c_L : RAMCfg P.regs) : Prop :=
  FB3ASysInv P c_L.data ∧
  RAMDataFits P.w c_L.data ∧
  c_L.data.regs fbCapR1Mp = c_R1_mp ∧
  c_L.data.regs fbCapR2Mp = caps.1 ∧
  c_L.data.regs fbCapRo = caps.2.1 ∧
  c_L.data.regs fbCapSend = caps.2.2.1 ∧
  c_L.data.regs fbCapRecv = caps.2.2.2.1 ∧
  c_L.data.regs fbCapOn = caps.2.2.2.2.1 ∧
  c_L.data.regs fbCapTot = caps.2.2.2.2.2 ∧
  c_L.data.regs fbBhTot = fuel_bh ∧
  c_L.data.regs fbKindCnt0 = c0 ∧
  c_L.data.regs fbKindCnt1 = c1 ∧
  c_L.data.regs (sFuel1 fb3aJ0) = qFuel1 ∧
  (∀ i : Fin P.R₂.r, c_L.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i) ∧
  (∀ u < bankSz P.w, c_L.data.mem (2 * bankSz P.w + u) = snap2.data.mem u) ∧
  (∀ i : Fin P.R₁.r, c_L.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = snap1.data.regs i) ∧
  (∀ u < bankSz P.w, c_L.data.mem (bankSz P.w + u) = snap1.data.mem u) ∧
  (∀ j : Fin P.r_A, c_L.data.regs (fA j) = c_A.data.regs j) ∧
  (∀ addr < bankSz P.w, c_L.data.mem addr = c_A.data.mem addr)

private theorem FB3AAdvRel.of_frame {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A c_A' : RAMCfg P.r_A} {c_L c_L' : RAMCfg P.regs}
    (hRel : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L)
    (S : List (Fin P.regs))
    (hFr : ∀ rg : Fin P.regs, rg ∉ S → c_L'.data.regs rg = c_L.data.regs rg)
    (hS : ∀ r ∈ S, r.val ∈ ([10, 11, 12, 13] : List ℕ))
    (hFits' : RAMDataFits P.w c_L'.data)
    (hRegA : ∀ j : Fin P.r_A, c_A'.data.regs j = c_A.data.regs j)
    (hMem2 : ∀ u < bankSz P.w, c_L'.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hMem1 : ∀ u < bankSz P.w, c_L'.data.mem (bankSz P.w + u) = snap1.data.mem u)
    (hMem0 : ∀ addr < bankSz P.w, c_L'.data.mem addr = c_A'.data.mem addr) :
    FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A' c_L' := by
  have hK : ∀ rg : Fin P.regs, rg.val ∉ ([10, 11, 12, 13] : List ℕ) → c_L'.data.regs rg = c_L.data.regs rg :=
    fun rg hrg => hFr rg (fun hm => hrg (hS rg hm))
  exact ⟨hRel.1.of_eq (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val))
      (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val)),
    hFits', (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.1,
    (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.1,
    (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.1,
    (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.1,
    (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1,
    (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun i => (hK _ (by fb3aAdv_reg_val)).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i), hMem2,
    fun i => (hK _ (by fb3aAdv_reg_val)).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i), hMem1,
    fun j => (hK _ (by fb3aAdv_reg_val)).trans ((hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).trans (hRegA j).symm), hMem0⟩

theorem FB3AAdvRel.set_fA {P : FB3AParams} {c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (hRel : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L)
    (d : Fin P.r_A) {v : ℕ} (hv : Fits P.w v)
    (c_A' : RAMCfg P.r_A) (c_L' : RAMCfg P.regs)
    (hdA : c_A'.data = c_A.data.set d v) (hdL : c_L'.data = c_L.data.set (fA d) v) :
    FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A' c_L' := by
  have hK : ∀ rg : Fin P.regs, rg.val < 2198 → c_L'.data.regs rg = c_L.data.regs rg := fun rg hLo => by
    rw [hdL]; dsimp only [RAMData.set]; rw [Function.update_of_ne (adv_ne_of_val (by fb3aAdv_reg_val))]
  exact ⟨hRel.1.of_eq (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val))
      (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val)),
    ⟨fun rg => by rw [hdL]; dsimp only [RAMData.set]; by_cases hEq : rg = fA d; subst hEq; rw [Function.update_self]; exact hv; rw [Function.update_of_ne hEq]; exact hRel.2.1.1 rg,
     by rw [hdL]; exact hRel.2.1.2⟩,
    (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.1,
    (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.1,
    (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.1,
    (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.1,
    (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1,
    (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun i => (hK _ (by have := i.isLt; have := P.hr₂; fb3aAdv_reg_val)).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
    fun u hu => by rw [hdL]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
    fun i => (hK _ (by have := i.isLt; have := P.hr₁; fb3aAdv_reg_val)).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
    fun u hu => by rw [hdL]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
    fun j => by
      rw [hdA, hdL]; dsimp only [RAMData.set]
      by_cases hEq : j = d; subst hEq; rw [Function.update_self, Function.update_self]
      rw [Function.update_of_ne (fun h => hEq (fA_injective h)), Function.update_of_ne hEq]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j,
    fun addr haddr => by rw [hdA, hdL]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 addr haddr⟩

/-- Single-step classification outcome for Bank-0 adversary `A` (`compileAdvUnit`). -/
inductive FB3AAdvStepOutcome {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (ansK : KeyIndQuery S → ℕ) (ans0 : G_in.Domain → ℕ)
    (T_A Q_A S_A maxTime_L : ℕ)
    (fuel c_R1_mp : ℕ) (snap1 : RAMSnapshot P.R₁.r) (snap2 : RAMSnapshot P.R₂.r)
    (caps : SixCaps) (fuel_bh c0 c1 qFuel1 : ℕ)
    (c_A : RAMCfg P.r_A) (c_L : RAMCfg P.regs) : Prop where
  | detStep (c_A' : RAMCfg P.r_A) (c_L' : RAMCfg P.regs)
      (hExecA : ramExec (spec := G_in) P.w P.p_A T_A c_A =
        ramExec (spec := G_in) P.w P.p_A T_A c_A')
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_L')
      (hHalts' : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A')
      (hCanon' : ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A ans0 fuel c_A')
      (hFitsA' : RAMDataFits P.w c_A'.data)
      (hRel' : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A' c_L')
      (hpc' : c_L'.pc = P.advBasePC + c_A'.pc)
      (hTime' : c_L'.time = c_L.time + 1)
      (hTimeA : c_A'.time = c_A.time + 1 ∧ c_A'.time ≤ T_A)
      (hTouched : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 (bankSz P.w))
  | randStep (d s : Fin P.r_A)
      (nextA : Fin (c_A.data.regs s + 1) → RAMCfg P.r_A)
      (nextL : Fin (c_A.data.regs s + 1) → RAMCfg P.regs)
      (hpL : P.prog[c_L.pc]? = some (.rand (fA d) (fA s)))
      (hRegS : c_L.data.regs (fA s) = c_A.data.regs s)
      (hFitS : Fits P.w (c_A.data.regs s))
      (hTimeL : c_L.time + 1 ≤ maxTime_L)
      (hNextLDef : ∀ v, nextL v = ⟨c_L.pc + 1, c_L.data.set (fA d) v.val,
        c_L.time + 1, c_L.queries, c_L.touched⟩)
      (hExecA : ramExec (spec := G_in) P.w P.p_A T_A c_A =
        (OracleSpec.query (spec := unifSpec + G_in) (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + G_in) (Fin (c_A.data.regs s + 1))) >>= fun v =>
          ramExec (spec := G_in) P.w P.p_A T_A (nextA v))
      (hSimL : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L) =
        (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)) (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)) (Fin (c_A.data.regs s + 1))) >>=
          fun v =>
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L (nextL v)))
      (hBr : ∀ v,
        ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
          (fun s => ∀ a ∈ s, a < bankSz P.w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel (nextA v) ∧
        ramCanonQueriesWhere G_in P.w
          (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
          P.p_A T_A ans0 fuel (nextA v) ∧
        RAMDataFits P.w (nextA v).data ∧
        FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 (nextA v) (nextL v) ∧
        (nextL v).pc = P.advBasePC + (nextA v).pc ∧
        (nextL v).time = c_L.time + 1 ∧
        ((nextA v).time = c_A.time + 1 ∧ (nextA v).time ≤ T_A) ∧
        (nextL v).touched ⊆ c_L.touched)
  | haltExit (out_A : List Bool) (y : Bool) (c_A_end : RAMCfg P.r_A) (c_h : RAMCfg P.regs)
      (hExecA : ramExec (spec := G_in) P.w P.p_A T_A c_A = pure (some (out_A, c_A_end)))
      (hDecY : ∀ dOut : Bool, decodeOrDefault dOut out_A = y)
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_h)
      (hpcH : c_h.pc = P.advHaltPC)
      (hRelH : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A_end c_h)
      (hOutEq : unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen) = out_A)
      (hAPtrLt : c_h.data.regs regAPtr < bankSz P.w)
      (hTimeH : c_h.time = c_L.time + 4)
      (hTouched : c_h.touched = c_L.touched)
  | queryExit (gq : G_in.Domain) (rem : List Bool) (ptr len outR outLen : Fin P.r_A)
      (k : ℕ) (hk : k < (advQuerySitesAux 0 P.p_A).length)
      (c_q : RAMCfg P.regs)
      (hpA : P.p_A[c_A.pc]? = some (.query ptr len outR outLen))
      (hpreA : c_A.time + (1 + wordsFor P.w (c_A.data.regs len)) ≤ T_A)
      (hFitsInA : Fits P.w (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)))
      (hDecA : BitCodec.decode (α := G_in.Domain)
        (unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem))
      (hGqLen : (BitCodec.encode gq).length ≤ P.n0)
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_q)
      (hpcQ : c_q.pc = P.advQPC)
      (hRelQ : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_q)
      (hUnpQ : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        BitCodec.encode gq)
      (hLenQ : c_q.data.regs regALen = (BitCodec.encode gq).length)
      (hSrcBank : c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen) ≤ bankSz P.w)
      (hAOutQ : c_q.data.regs regAOut = c_A.data.regs outR)
      (hRetQ : c_q.data.regs regRetIdx = k)
      (hTimeQ : c_q.time = c_L.time + 6)
      (hTouchedQ : c_q.touched = c_L.touched)
      (hRetAns : ∀ (ans : G_in.Range gq) (out_R1 : List Bool),
        BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q') =
          BitCodec.encode gq ++ out_R1 →
        out_R1.length ≤ ans0 gq →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q')
        let ws := packBits P.w bits
        let nw := wordsFor P.w (c_A.data.regs len)
        let c_A_next : RAMCfg P.r_A :=
          { pc := c_A.pc + 1
            data := ⟨Function.update c_A.data.regs outLen bits.length,
              writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
            time := c_A.time + 1 + nw + ws.length
            queries := c_A.queries + 1
            touched := c_A.touched ∪
              Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
        Fits P.w bits.length ∧
        Fits P.w (c_A.data.regs outR + ws.length) ∧
        (c_A.time < c_A_next.time ∧ c_A_next.time ≤ T_A) ∧
        c_A.data.regs outR + wordsFor P.w ((BitCodec.encode gq).length + out_R1.length) ≤ bankSz P.w ∧
        ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
          (fun s => ∀ a ∈ s, a < bankSz P.w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A_next ∧
        ramCanonQueriesWhere G_in P.w
          (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq' : G_in.Domain, bs = BitCodec.encode gq')
          P.p_A T_A ans0 fuel c_A_next ∧
        RAMDataFits P.w c_A_next.data ∧
        ∀ (c_mp' : ℕ) (snap1' : RAMSnapshot P.R₁.r) (snap2' : RAMSnapshot P.R₂.r)
          (caps' : SixCaps) (fuel_bh' c0' c1' qFuel1' : ℕ) (c_disp : RAMCfg P.regs),
          c_disp.pc = P.advDispPC →
          FB3ASysInv P c_disp.data →
          RAMDataFits P.w c_disp.data →
          c_disp.data.regs regRetIdx = k →
          c_disp.data.regs regSrcB = bits.length →
          c_disp.data.regs fbCapR1Mp = c_mp' →
          (c_disp.data.regs fbCapR2Mp = caps'.1 ∧ c_disp.data.regs fbCapRo = caps'.2.1 ∧
            c_disp.data.regs fbCapSend = caps'.2.2.1 ∧ c_disp.data.regs fbCapRecv = caps'.2.2.2.1 ∧
            c_disp.data.regs fbCapOn = caps'.2.2.2.2.1 ∧ c_disp.data.regs fbCapTot = caps'.2.2.2.2.2) →
          (c_disp.data.regs fbBhTot = fuel_bh' ∧ c_disp.data.regs fbKindCnt0 = c0' ∧
            c_disp.data.regs fbKindCnt1 = c1') →
          c_disp.data.regs (sFuel1 fb3aJ0) = qFuel1' →
          (∀ i : Fin P.R₂.r, c_disp.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2'.data.regs i) →
          (∀ u < bankSz P.w, c_disp.data.mem (2 * bankSz P.w + u) = snap2'.data.mem u) →
          (∀ i : Fin P.R₁.r, c_disp.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = snap1'.data.regs i) →
          (∀ u < bankSz P.w, c_disp.data.mem (bankSz P.w + u) = snap1'.data.mem u) →
          (∀ j : Fin P.r_A, c_disp.data.regs (fA j) = c_A.data.regs j) →
          (∀ addr < bankSz P.w, c_disp.data.mem addr =
            writeWords c_A.data.mem (c_A.data.regs outR) ws addr) →
          c_disp.time + (2 * P.w + 2) ≤ maxTime_L →
          ∃ c_n : RAMCfg P.regs,
            DetNonQuery P.w P.prog maxTime_L c_disp c_n ∧
            c_n.pc = P.advBasePC + c_A_next.pc ∧
            FB3AAdvRel P c_mp' snap1' snap2' caps' fuel_bh' c0' c1' qFuel1' c_A_next c_n ∧
            c_n.touched = c_disp.touched ∧
            c_n.time ≤ c_disp.time + (2 * P.w + 2))

set_option maxHeartbeats 1600000 in
/-- Single-step Bank-0 `compileAdvUnit` simulation lemma! -/
theorem fb3aAdv_step {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansK : KeyIndQuery S → ℕ) (ans0 : G_in.Domain → ℕ)
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    (hLenA : P.p_A.length < 2 ^ P.w)
    {T_A Q_A S_A maxTime_L : ℕ}
    {fuel c_R1_mp : ℕ} {snap1 : RAMSnapshot P.R₁.r} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 qFuel1 : ℕ}
    {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs}
    (hHalts : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuel + 1) c_A)
    (hCanon : ramCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A ans0 (fuel + 1) c_A)
    (hFitsA : RAMDataFits P.w c_A.data)
    (hRel : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L)
    (hpcL : c_L.pc = P.advBasePC + c_A.pc)
    (hTime : c_L.time + 10 ≤ maxTime_L) :
    FB3AAdvStepOutcome (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt)
      P ansK ans0 T_A Q_A S_A maxTime_L fuel c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L := by
  let W₂ := MPrimGA ℓ Pt + keyIndSpec S
  let ansB : W₂.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  have hwLo := G.hw_lo
  have hPow := G.pow_eq
  have hBkGe := G.bank_ge_32
  have hNoFault := hHalts.2.2.2.2.2 .fault
  -- Split `advSeg = ((body ++ qStubs) ++ hStubs) ++ disp`
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAdvP⟩ := P.prog_segments
  unfold FB3AParams.advSeg compileAdvUnit at hAdvP
  obtain ⟨hP1, hDispP0⟩ := ProgAt.split_append hAdvP
  obtain ⟨hP2, hHStubsP0⟩ := ProgAt.split_append hP1
  obtain ⟨hBodyP, hQStubsP0⟩ := ProgAt.split_append hP2
  let qSites := advQuerySitesAux 0 P.p_A
  let hSites := advHaltSitesAux 0 P.p_A
  let qStubsBase := P.advBasePC + P.p_A.length + 1
  let hStubsBase := qStubsBase + 5 * qSites.length
  let dispBase := hStubsBase + 3 * hSites.length
  have hDispEq : dispBase = P.advDispPC := rfl
  have hQStubsP : ProgAt P.prog qStubsBase
      (compileQueryStubsAux (fA (r_R := rChain)) regAPtr regALen regAOut regRetIdx P.advQPC 0 qSites) := by
    simpa [qStubsBase, compileAdvBodyAux_length, Nat.add_assoc] using hQStubsP0
  have hHStubsP : ProgAt P.prog hStubsBase
      (compileHaltStubs (fA (r_R := rChain)) regAPtr regALen P.advHaltPC hSites) := by
    simpa [hStubsBase, qStubsBase, compileAdvBodyAux_length, compileQueryStubsAux_length,
      Nat.add_assoc] using hHStubsP0
  have hDispP : ProgAt P.prog P.advDispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel qSites.length) 0 P.advDispPC
        (advDispLeaves (fA (r_R := rChain)) P.advBasePC qSites)) := by
    simpa [FB3AParams.advDispPC, advDispBasePC, hStubsBase, qStubsBase, compileAdvBodyAux_length,
      compileQueryStubsAux_length, compileHaltStubs_length, Nat.add_assoc] using hDispP0
  have hpc_lt : c_A.pc < P.p_A.length := by
    by_contra hGe
    have hNone : P.p_A[c_A.pc]? = none := List.getElem?_eq_none (by omega)
    exact hNoFault (by simp [ramStepWithin, hNone, supportAnsAt])
  have hBodyInstr := compileAdvBodyAux_getElem (fA (r_R := rChain)) P.advBasePC qStubsBase
    hStubsBase P.abortPC P.p_A.length 0 0 0 P.p_A c_A.pc hpc_lt
  have hBodyAt : P.prog[c_L.pc]? = some
      ((compileAdvBodyAux (fA (r_R := rChain)) P.advBasePC qStubsBase hStubsBase P.abortPC
        P.p_A.length 0 0 P.p_A)[c_A.pc]'(by simp; omega)) := by
    rw [hpcL]; exact hBodyP c_A.pc (by simp; omega)
  have hStepTime1 : c_A.time + 1 ≤ T_A := by
    by_contra hN
    have hp : P.p_A[c_A.pc]? = some P.p_A[c_A.pc] := List.getElem?_eq_getElem hpc_lt
    have hGe1 : 1 ≤ ramInstrPreCost P.w RAMMacros.none P.p_A[c_A.pc] c_A.data.regs := by
      cases P.p_A[c_A.pc] <;> (simp [ramInstrPreCost]; try omega)
    exact hNoFault (by
      simp [ramStepWithin, hp,
        show ¬ c_A.time + ramInstrPreCost P.w RAMMacros.none P.p_A[c_A.pc] c_A.data.regs ≤ T_A by omega,
        supportAnsAt])
  have hDetMem : ∀ c_A' : RAMCfg P.r_A,
      ramStepWithin (spec := G_in) P.w RAMMacros.none T_A P.p_A c_A = pure (.next c_A') →
      ramExec (spec := G_in) P.w P.p_A T_A c_A = ramExec (spec := G_in) P.w P.p_A T_A c_A' ∧
      ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A' ∧
      ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A ans0 fuel c_A' ∧
      RAMDataFits P.w c_A'.data := by
    intro c_A' hSt
    have hMem : RAMStep.next c_A' ∈ supportAnsAt (spec := G_in) ans0
        (ramStepWithin (spec := G_in) P.w RAMMacros.none T_A P.p_A c_A) := by
      rw [hSt]; simp [supportAnsAt]
    exact ⟨by rw [ramExec_step P.w P.p_A T_A c_A (by omega), hSt, pure_bind],
      hHalts.2.2.2.2.2 (.next c_A') hMem,
      hCanon.2 (.next c_A') hMem,
      (ramDataFits_ramStepWithin hFitsA (supportAnsAt_subset_support _ _ hMem)).1 c_A' rfl⟩
  have hPcLtNext : ∀ {c_A' : RAMCfg P.r_A},
      ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A' →
      c_A'.pc < P.p_A.length := by
    intro c_A' hH'
    cases fuel with
    | zero => exact False.elim hH'
    | succ f' =>
        by_contra hGe
        have hNone : P.p_A[c_A'.pc]? = none := List.getElem?_eq_none (by omega)
        exact hH'.2.2.2.2.2 .fault (by simp [ramStepWithin, hNone, supportAnsAt])
  have hMkDet : ∀ (c_A' : RAMCfg P.r_A) (c_L' : RAMCfg P.regs),
      ramStepWithin (spec := G_in) P.w RAMMacros.none T_A P.p_A c_A = pure (.next c_A') →
      DetNonQuery P.w P.prog maxTime_L c_L c_L' →
      FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A' c_L' →
      c_L'.pc = P.advBasePC + c_A'.pc → c_L'.time = c_L.time + 1 →
      (c_A'.time = c_A.time + 1 ∧ c_A'.time ≤ T_A) →
      c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 (bankSz P.w) →
      FB3AAdvStepOutcome (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt) P ansK ans0 T_A Q_A S_A maxTime_L fuel c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L :=
    fun c_A' c_L' hSt dL hR' hpc' ht' htA hTc' => by
      obtain ⟨hEx, hH', hC', hF'⟩ := hDetMem c_A' hSt
      exact .detStep c_A' c_L' hEx dL hH' hC' hF' hR' hpc' ht' htA hTc'
  by_cases hDet : isDetRAMInstr (P.p_A[c_A.pc]'hpc_lt) = true
  · have hCode : ProgAt P.prog c_L.pc (relocDetCode (fA (r_R := rChain)) none P.p_A.length P.advBasePC
        P.abortPC id (P.p_A[c_A.pc]'hpc_lt)) := by
      cases hI : P.p_A[c_A.pc]'hpc_lt with
      | branch cnd _ =>
          rw [hI] at hBodyInstr
          cases cnd <;> (intro i hi; simp [relocDetCode] at hi; subst hi; simpa [relocDetCode, mapCond, hBodyAt] using hBodyInstr)
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ =>
          rw [hI] at hBodyInstr
          intro i hi; simp [relocDetCode] at hi; subst hi; simpa [relocDetCode, hBodyAt] using hBodyInstr
      | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
    have hLen1 := relocDetCode_length_none (fA (r_R := rChain)) P.p_A.length P.advBasePC P.abortPC id _ hDet
    obtain ⟨c_A', c_L', hSW, _, dL, hpc', htL', htA', htALe, _, hRegs', hFr', hMem', hMemOut', hTc'⟩ :=
      relocDetStep_dnq (G := G_in) (w := P.w) (maxTime_L := maxTime_L) (bankBase := 0) (bankSize := bankSz P.w)
        (fA (r_R := rChain)) fA_injective none id (List.getElem?_eq_getElem hpc_lt) hDet hCode hpcL
        (by rw [hLen1]; rfl) hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun u hu => by simpa using hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
        (by simp) (by simp) (fun _ => rfl) (by omega) (by rw [hLen1]; omega)
        (fun h => hNoFault (by rw [h]; simp [supportAnsAt]))
        (fun c' hSt => by
          have hH' := (hDetMem c' hSt).2.1
          cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.2.2.1)
        (fun c' hSt => hPcLtNext (hDetMem c' hSt).2.1)
    have hK : ∀ rg : Fin P.regs, rg.val < 2198 → c_L'.data.regs rg = c_L.data.regs rg :=
      fun rg hLo => hFr' rg (fun j => adv_ne_of_val (by fb3aAdv_reg_val)) (by simp)
    have hRel' : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A' c_L' :=
      ⟨hRel.1.of_eq (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val))
        (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val)) (hK _ (by fb3aAdv_reg_val)),
       dL.preserves_ramDataFits hRel.2.1,
       (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.1,
       (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.1,
       (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.1,
       (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.1,
       (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.2.1, (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1,
       (hK _ (by fb3aAdv_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.2.2.2.1,
       fun i => (hK _ (by have := i.isLt; have := P.hr₂; fb3aAdv_reg_val)).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
       fun u hu => (hMemOut' _ (Or.inr (by omega))).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu),
       fun i => (hK _ (by have := i.isLt; have := P.hr₁; fb3aAdv_reg_val)).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
       fun u hu => (hMemOut' _ (Or.inr (by omega))).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu),
       hRegs', fun a ha => by simpa using hMem' a ha⟩
    exact hMkDet c_A' c_L' hSW dL hRel' hpc' (by rw [htL', hLen1]) ⟨htA', htALe⟩ (by simpa using hTc')
  cases hI : P.p_A[c_A.pc] with
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
      simp [hI, isDetRAMInstr] at hDet
  | rand d s =>
      rw [hI] at hBodyInstr; rw [hBodyInstr] at hBodyAt
      have hp_A : P.p_A[c_A.pc]? = some (.rand d s) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hFitS : Fits P.w (c_A.data.regs s) := hFitsA.1 s
      let nextA : Fin (c_A.data.regs s + 1) → RAMCfg P.r_A := fun v => ⟨c_A.pc + 1, c_A.data.set d v.val, c_A.time + 1, c_A.queries, c_A.touched⟩
      let nextL : Fin (c_A.data.regs s + 1) → RAMCfg P.regs := fun v => ⟨c_L.pc + 1, c_L.data.set (fA d) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩
      refine .randStep d s nextA nextL hBodyAt (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s) hFitS (by omega) (fun _ => rfl)
        (fb3aRamExec_rand_raw (spec := G_in) P.w T_A c_A hp_A hStepTime1 hFitS)
        (simulateQ_ramExec_rand' (spec := W₂) (ansB := ansB) P.w maxTime_L c_L hBodyAt (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s) (by omega) hFitS) fun v => ?_
      have hvFit : Fits P.w v.val := by unfold Fits at hFitS ⊢; omega
      have hMemV : RAMStep.next (nextA v) ∈ supportAnsAt (spec := G_in) ans0 (ramStepWithin (spec := G_in) P.w RAMMacros.none T_A P.p_A c_A) := by
        unfold ramStepWithin ramStep; simp only [hp_A, ramInstrPreCost, hStepTime1, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
        exact ⟨v, by simp [restrictAnsAt], by simp [hvFit, nextA, show c_A.time < T_A by omega]⟩
      exact ⟨hHalts.2.2.2.2.2 (.next (nextA v)) hMemV, hCanon.2 (.next (nextA v)) hMemV,
        (ramDataFits_ramStepWithin hFitsA (supportAnsAt_subset_support _ _ hMemV)).1 (nextA v) rfl,
        hRel.set_fA d hvFit (nextA v) (nextL v) rfl rfl, by dsimp [nextL, nextA]; omega, rfl, ⟨rfl, by dsimp [nextA]; omega⟩, fun _ hx => hx⟩
  | «macro» id ptr len outR outLen =>
      exfalso; have hp_A : P.p_A[c_A.pc]? = some (.«macro» id ptr len outR outLen) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      exact hNoFault (by simp [ramStepWithin, ramStep, hp_A, RAMMacros.none, supportAnsAt])
  | halt ptr len =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      obtain ⟨m, hm, hOutJmp, hSiteH⟩ := hBodyInstr
      rw [hOutJmp, Nat.zero_add] at hBodyAt
      have hp_A : P.p_A[c_A.pc]? = some (.halt ptr len) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hpre_A : c_A.time + (1 + wordsFor P.w (c_A.data.regs len)) ≤ T_A := by by_contra hN; exact hNoFault (by simp [ramStepWithin, hp_A, ramInstrPreCost, hN, supportAnsAt])
      have hFitsIn_A : Fits P.w (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)) := by by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_A, ramInstrPreCost, hpre_A, hN, supportAnsAt])
      let nw := wordsFor P.w (c_A.data.regs len); let out_A := unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
      let c_A_end : RAMCfg P.r_A := { c_A with time := c_A.time + 1 + nw, touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw) }
      have hStepH : ramStepWithin (spec := G_in) P.w RAMMacros.none T_A P.p_A c_A = pure (.halt out_A c_A_end) := by
        simp [ramStepWithin, ramStep, hp_A, ramInstrPreCost, hpre_A, hFitsIn_A, nw, out_A, c_A_end, Nat.add_assoc]
      obtain ⟨_, _, _, hMemEnd, y, tail, hDecOut⟩ := hHalts.2.2.2.2.2 (.halt out_A c_A_end) (by rw [hStepH]; simp [supportAnsAt])
      have hRangeIn : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw), x < bankSz P.w := fun x hx => hMemEnd x (Finset.mem_union_right _ hx)
      have hLenPos : 0 < c_A.data.regs len := by
        by_contra h0; have hNil : out_A = [] := by simp [out_A, show c_A.data.regs len = 0 by omega, unpackWords]
        rw [hNil] at hDecOut; simp [BitCodec.decode] at hDecOut
      have hNwPos : 1 ≤ nw := by dsimp [nw]; simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
      have hPtrLt : c_A.data.regs ptr < bankSz P.w := hRangeIn (c_A.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      let c_st : RAMCfg P.regs := ⟨hStubsBase + 3 * m, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
      have dJmp : DetNonQuery P.w P.prog maxTime_L c_L c_st := dnq_jump c_L hBodyAt (by omega)
      have hHStubP := compileHaltStubs_progAt (fA (r_R := rChain)) regAPtr regALen P.advHaltPC hStubsBase hSites hHStubsP m hm
      rw [hSiteH] at hHStubP
      obtain ⟨c_h, dStub, hpcH, hmemH, _, htcH, htH, hAPH, hALH, hFrH⟩ := compileHaltStub_detNonQuery P (maxTime := maxTime_L) hHStubP c_st rfl (by dsimp [c_st]; omega)
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ptr] at hAPH; rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len] at hALH
      have hRelH : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A_end c_h :=
        hRel.of_frame [regAPtr, regALen] (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFrH rg h.1 h.2)
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> fb3aAdv_reg_val)
          ((dJmp.trans dStub).preserves_ramDataFits hRel.2.1) (fun _ => rfl)
          (fun u hu => by rw [hmemH]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
          (fun u hu => by rw [hmemH]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
          (fun addr haddr => by rw [hmemH]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 addr haddr)
      exact .haltExit out_A y c_A_end c_h (by rw [ramExec_step P.w P.p_A T_A c_A (by omega), hStepH, pure_bind])
        (fun dOut => by unfold decodeOrDefault; rw [hDecOut]) (dJmp.trans dStub) hpcH hRelH
        (by rw [hmemH, hAPH, hALH]; exact Computational.Proofs.WordRAM.Link.NativePhaseReloc.unpackWords_congr P.w (c_A.data.regs ptr) (c_A.data.regs len) fun j hj => hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (c_A.data.regs ptr + j) (hRangeIn _ (Finset.mem_Ico.2 ⟨by omega, by dsimp [nw]; omega⟩)))
        (by rw [hAPH]; exact hPtrLt) (by dsimp [c_st] at htH; omega) htcH
  | query ptr len outR outLen =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      obtain ⟨k, hk, hOutJmp, hSiteQ⟩ := hBodyInstr
      rw [hOutJmp, Nat.zero_add] at hBodyAt
      have hp_A : P.p_A[c_A.pc]? = some (.query ptr len outR outLen) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hpre_A : c_A.time + (1 + wordsFor P.w (c_A.data.regs len)) ≤ T_A := by by_contra hN; exact hNoFault (by simp [ramStepWithin, hp_A, ramInstrPreCost, hN, supportAnsAt])
      have hFitsIn_A : Fits P.w (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)) := by by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_A, ramInstrPreCost, hpre_A, hN, supportAnsAt])
      have hQPre := hHalts.2.2.2.2.1; unfold ramQueryPreOK at hQPre; simp only [hp_A] at hQPre
      have hRangeIn : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)), x < bankSz P.w := fun x hx => hQPre.2.2 x (Finset.mem_union_right _ hx)
      cases hDec_A : BitCodec.decode (α := G_in.Domain) (unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) with
      | none => exfalso; exact hNoFault (by simp [ramStepWithin, ramStep, hp_A, ramInstrPreCost, hpre_A, hFitsIn_A, hDec_A, supportAnsAt])
      | some p =>
      rcases p with ⟨gq, rem⟩
      have hCanonHere := hCanon.1; simp only [hp_A] at hCanonHere; obtain ⟨hRawLe, gq', hBsEq⟩ := hCanonHere (by omega)
      have hGqEq : gq = gq' ∧ rem = [] := by rw [hBsEq, (hDecEncG gq').2] at hDec_A; simp only [Option.some.injEq, Prod.mk.injEq] at hDec_A; exact ⟨hDec_A.1.symm, hDec_A.2.symm⟩
      rcases hGqEq with ⟨rfl, rfl⟩
      have hLenA_eq : c_A.data.regs len = (BitCodec.encode gq).length := by have h := unpackWords_length (w := P.w) (by omega) c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len); rw [hBsEq] at h; exact h.symm
      have hGqLen : (BitCodec.encode gq).length ≤ P.n0 := by rw [← hLenA_eq]; exact hRawLe
      have hNwPos : 1 ≤ wordsFor P.w (c_A.data.regs len) := by have h1 := (hDecEncG gq).1; rw [hLenA_eq]; simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
      have hSrcBankA : c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len) ≤ bankSz P.w := by have := hRangeIn (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len) - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
      have hSitesLen : qSites.length ≤ P.p_A.length := advQuerySitesAux_length_le 0 P.p_A
      have hFitK : Fits P.w k := by unfold Fits; dsimp only [qSites] at hSitesLen; omega
      let c_st : RAMCfg P.regs := ⟨qStubsBase + 5 * k, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
      have dJmp : DetNonQuery P.w P.prog maxTime_L c_L c_st := dnq_jump c_L hBodyAt (by omega)
      have hQStubP := compileQueryStubsAux_progAt (fA (r_R := rChain)) regAPtr regALen regAOut regRetIdx P.advQPC qStubsBase 0 qSites hQStubsP k hk
      rw [hSiteQ, Nat.zero_add] at hQStubP
      obtain ⟨c_q, dStub, hpcQ, hmemQ, _, htcQ, htQ, hAPQ, hALQ, hAOQ, hRetQ, hFrQ⟩ :=
        compileQueryStub_detNonQuery P (maxTime := maxTime_L) hQStubP c_st rfl hFitK (by dsimp [c_st]; omega)
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ptr] at hAPQ; rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len] at hALQ; rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 outR] at hAOQ
      have hRelQ : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_q :=
        hRel.of_frame [regAPtr, regALen, regAOut, regRetIdx]
          (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFrQ rg h.1 h.2.1 h.2.2.1 h.2.2.2)
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> fb3aAdv_reg_val)
          ((dJmp.trans dStub).preserves_ramDataFits hRel.2.1) (fun _ => rfl)
          (fun u hu => by rw [hmemQ]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
          (fun u hu => by rw [hmemQ]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
          (fun addr haddr => by rw [hmemQ]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 addr haddr)
      have hUnpQ : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = BitCodec.encode gq := by
        rw [hmemQ, hAPQ, hALQ]
        exact (Computational.Proofs.WordRAM.Link.NativePhaseReloc.unpackWords_congr P.w (c_A.data.regs ptr) (c_A.data.regs len) fun j hj => hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (c_A.data.regs ptr + j) (hRangeIn _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))).trans hBsEq
      refine .queryExit gq [] ptr len outR outLen k hk c_q hp_A hpre_A hFitsIn_A hDec_A hGqLen
        (dJmp.trans dStub) hpcQ hRelQ hUnpQ (hALQ.trans hLenA_eq) (by rw [hAPQ, hALQ]; exact hSrcBankA)
        hAOQ hRetQ (by dsimp [c_st] at htQ; omega) htcQ fun ans out_R1 hEnc hOutLe => ?_
      have hShortAns : ShortAnsAt G_in ans0 gq ans := by
        change (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ≤ (BitCodec.encode gq).length + ans0 gq; rw [hEnc]; simp; omega
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'); let ws := packBits P.w bits; let nw := wordsFor P.w (c_A.data.regs len)
      let c_A_next : RAMCfg P.r_A :=
        { pc := c_A.pc + 1, data := ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
          time := c_A.time + 1 + nw + ws.length, queries := c_A.queries + 1
          touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw) ∪ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
      have hF12T : Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧ c_A_next.time ≤ T_A := by
        by_contra hNot; apply hNoFault
        unfold ramStepWithin ramStep; simp only [hp_A, ramInstrPreCost, hpre_A, hFitsIn_A, hDec_A, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
        refine ⟨ans, by simp [restrictAnsAt, hShortAns], ?_⟩; dsimp [bits, ws, nw, c_A_next] at hNot ⊢
        by_cases h1 : Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length)
        · have h2 : ¬ (c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + ws.length ≤ T_A) := fun ht => hNot ⟨h1.1, h1.2, ht⟩
          simp [bits, ws, h1.1, h1.2, h2]
        · simp [bits, ws, h1]
      have hMemNext : RAMStep.next c_A_next ∈ supportAnsAt (spec := G_in) ans0 (ramStepWithin (spec := G_in) P.w RAMMacros.none T_A P.p_A c_A) := by
        unfold ramStepWithin ramStep; simp only [hp_A, ramInstrPreCost, hpre_A, hFitsIn_A, hDec_A, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
        exact ⟨ans, by simp [restrictAnsAt, hShortAns], by simp [bits, ws, nw, c_A_next, hF12T.1, hF12T.2.1, hF12T.2.2]⟩
      have hHNext := hHalts.2.2.2.2.2 (.next c_A_next) hMemNext
      have hWsLen : ws.length = wordsFor P.w ((BitCodec.encode gq).length + out_R1.length) := by dsimp [ws, bits]; rw [packBits_length (by omega), hEnc, List.length_append]
      have hWsPos : 1 ≤ ws.length := by have h1 := (hDecEncG gq).1; rw [hWsLen]; simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
      have hMemOutA : ∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < bankSz P.w := fun x hx => by
        cases fuel with | zero => exact False.elim hHNext | succ _ => exact hHNext.2.2.2.1 x (Finset.mem_union_right _ hx)
      have hDstBankA : c_A.data.regs outR + wordsFor P.w ((BitCodec.encode gq).length + out_R1.length) ≤ bankSz P.w := by
        rw [← hWsLen]; have := hMemOutA (c_A.data.regs outR + ws.length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
      refine ⟨hF12T.1, hF12T.2.1, ⟨by dsimp [c_A_next]; omega, hF12T.2.2⟩, hDstBankA, hHNext, hCanon.2 (.next c_A_next) hMemNext,
        (ramDataFits_ramStepWithin hFitsA (supportAnsAt_subset_support _ _ hMemNext)).1 c_A_next rfl, ?_⟩
      intro c_mp' snap1' snap2' caps' fuel_bh' c0' c1' qFuel1' c_disp hpcD hSysD hFitsD hRetD hSrcBD hCap1D hCapsD hBhD hFuelD hEmb2D hMem2D hEmb1D hMem1D hAdvRegD hAdvMemD htD
      have hFuelW : advDispFuel qSites.length ≤ P.w := advDispFuel_le_of_lt_pow (by omega) (lt_of_le_of_lt hSitesLen hLenA)
      let leaves := advDispLeaves (fA (r_R := rChain)) P.advBasePC qSites
      have hLeavesLen : leaves.length = qSites.length := by simp [leaves, advDispLeaves]
      have hkLeaves : k < leaves.length := hLeavesLen ▸ hk
      have hLeafEq : leaves[k]'hkLeaves = (fA outLen, P.advBasePC + (c_A.pc + 1)) := by
        simp only [leaves, advDispLeaves, List.getElem_map, qSites, hSiteQ, Nat.zero_add, Nat.add_assoc]
      obtain ⟨c_n, dBin, hpcN, hmemN, _, htcN, htN, hOutN, hFrN⟩ :=
        binTreeAux_detNonQuery (w := P.w) (maxTime := maxTime_L) regRetIdx regTmp1 regSrcB ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩
          (advDispFuel qSites.length) 0 P.advDispPC leaves k hkLeaves (by rw [hLeavesLen]; exact le_two_pow_advDispFuel _)
          (by unfold Fits; rw [Nat.zero_add, hLeavesLen]; omega) hDispP c_disp hpcD (by rw [hRetD]; omega) (by omega)
      rw [hLeafEq] at hpcN hOutN hFrN
      have hOutN' : c_n.data.regs (fA outLen) = bits.length := by
        have hNeT1 : (fA (r_R := rChain) outLen : Fin P.regs) ≠ regTmp1 := adv_ne_of_val (by fb3aAdv_reg_val)
        simpa only [hNeT1, ↓reduceIte, hSrcBD] using hOutN
      have hKeepN : ∀ rg : Fin P.regs, rg.val < 2198 ∧ rg.val ≠ 16 → c_n.data.regs rg = c_disp.data.regs rg :=
        fun rg ⟨hLo, h16⟩ => hFrN rg (adv_ne_of_val (by fb3aAdv_reg_val)) (adv_ne_of_val (by fb3aAdv_reg_val))
      exact ⟨c_n, dBin, hpcN,
        ⟨hSysD.of_eq (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩) (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩)
           (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩) (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩)
           (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩) (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩),
         dBin.preserves_ramDataFits hFitsD,
         (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans hCap1D,
         (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans hCapsD.1, (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans hCapsD.2.1,
         (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans hCapsD.2.2.1, (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans hCapsD.2.2.2.1,
         (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans hCapsD.2.2.2.2.1, (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans hCapsD.2.2.2.2.2,
         (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans hBhD.1, (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans hBhD.2.1,
         (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans hBhD.2.2, (hKeepN _ ⟨by fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans hFuelD,
         fun i => (hKeepN _ ⟨by have := i.isLt; have := P.hr₂; fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans (hEmb2D i),
         fun u hu => by rw [hmemN]; exact hMem2D u hu,
         fun i => (hKeepN _ ⟨by have := i.isLt; have := P.hr₁; fb3aAdv_reg_val, by fb3aAdv_reg_val⟩).trans (hEmb1D i),
         fun u hu => by rw [hmemN]; exact hMem1D u hu,
         fun j => by
           dsimp only [c_A_next]; by_cases hEq : j = outLen; subst hEq; rw [Function.update_self]; exact hOutN'
           rw [Function.update_of_ne hEq]; exact (hFrN _ (fun h => hEq (fA_injective h)) (adv_ne_of_val (by fb3aAdv_reg_val))).trans (hAdvRegD j),
         fun addr haddr => by rw [hmemN]; exact hAdvMemD addr haddr⟩,
        htcN, by omega⟩

end AdvStepSim

/-! ## §3. Bank-0 Loop (`fb3aAdvLoop_safe`/`_deq`) & Whole-Program Theorems (`fb3aProg_safe`/`_obs_deq`) -/

section AdvLoopAndProg

private theorem fb3aIsQueryBoundP_unif_step {ι : Type} {S : OracleSpec ι} {α : Type}
    {u n : ℕ} {f : Fin (u + 1) → OracleComp (unifSpec + S) α} {p : S.Domain → Bool}
    (h : IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + S) (.inl u)) : OracleComp (unifSpec + S) _) >>= f)
      (fun t => liftPred p t = true) n) (v : Fin (u + 1)) :
    IsQueryBoundP (f v) (fun t => liftPred p t = true) n := by
  have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h).2 v
  have hF0 : liftPred p (Sum.inl u : (unifSpec + S).Domain) = false := rfl
  rw [hF0] at hqb; simpa using hqb

private theorem fb3aIsQueryBoundP_query_pos {ι : Type} {G_in : OracleSpec ι} {α : Type}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {ansB : G_in.Domain → ℕ} {gq : G_in.Domain} {n : ℕ}
    {f : { a : G_in.Range gq // ShortAnsAt G_in ansB gq a } → OracleComp (unifSpec + MainSecurity.specAnsAt G_in ansB) α}
    {p : G_in.Domain → Bool} (hp : p gq = true)
    (h : IsQueryBoundP
      ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in ansB) (.inr gq)) : OracleComp _ _) >>= f)
      (fun t => liftPred p t = true) n) : 0 < n := by
  have hT : liftPred p (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in ansB).Domain) = true := by simp [liftPred, hp]
  rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 h).1 with hF | hPos
  · exact False.elim (hF hT)
  · exact hPos

private theorem fb3aIsQueryBoundP_query_step {ι : Type} {G_in : OracleSpec ι} {α : Type}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {ansB : G_in.Domain → ℕ} {gq : G_in.Domain} {n : ℕ}
    {f : { a : G_in.Range gq // ShortAnsAt G_in ansB gq a } → OracleComp (unifSpec + MainSecurity.specAnsAt G_in ansB) α}
    {p : G_in.Domain → Bool}
    (h : IsQueryBoundP
      ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in ansB) (.inr gq)) : OracleComp _ _) >>= f)
      (fun t => liftPred p t = true) n)
    (ans : { a : G_in.Range gq // ShortAnsAt G_in ansB gq a }) :
    IsQueryBoundP (f ans) (fun t => liftPred p t = true) (if p gq then n - 1 else n) := by
  have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h).2 ans
  by_cases hp : p gq = true
  · have hT : liftPred p (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in ansB).Domain) = true := by simp [liftPred, hp]
    rw [hT] at hqb; simpa [hp] using hqb
  · have hF : liftPred p (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in ansB).Domain) = false := by simp [liftPred, hp]
    rw [hF] at hqb; simpa [hp] using hqb

private theorem fb3aAdvLoop_halt_prep {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ans0 : G_in.Domain → ℕ)
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w)
    (S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (hNE_W1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)))
    {maxTime_L c_R1_mp fuel_bh c0 c1 qFuel1 : ℕ} {rem : Fin S1.K → ℕ}
    {snap1 : RAMSnapshot P.R₁.r} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {c_A_end : RAMCfg P.r_A} {c_L c_h : RAMCfg P.regs} {out_A : List Bool} {y : Bool}
    (hInv1 : S1.Inv_loop qFuel1 rem snap1) (hDecY : ∀ dOut : Bool, decodeOrDefault dOut out_A = y)
    (hpcH : c_h.pc = P.advHaltPC) (hRelH : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A_end c_h)
    (hOutEq : unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen) = out_A)
    (hAPtrLt : c_h.data.regs regAPtr < bankSz P.w)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w) (htcH : c_h.touched = c_L.touched)
    (hTimeH : c_h.time + 10 ≤ maxTime_L) :
    let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
    let ansW1 : W₁.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
    ∃ (c1_fin0 : RAMCfg P.R₁.r) (c_f0 : RAMCfg P.regs),
      ramLoad P.w snap1 (BitCodec.encode y) = some c1_fin0 ∧
      DetNonQuery P.w P.prog maxTime_L c_h c_f0 ∧
      c_f0.pc = P.r1FinPC + callOff2 P.R₁.finishP c1_fin0.pc ∧ c1_fin0.time = 0 ∧ c_f0.time ≤ c_h.time + 10 ∧
      ramRunHaltsAt W₁ P.w P.R₁.finishP P.R₁.tFin S1.qFin (bankSz P.w) ansW1
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out σ => (∀ a ∈ σ.touched, a < S_R1) ∧ ∃ b tail, BitCodec.decode (α := Bool) out = some (b, tail))
        P.R₁.tFin c1_fin0 ∧
      ramCanonQueriesWhere W₁ P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO) P.R₁.finishP P.R₁.tFin ansW1 P.R₁.tFin c1_fin0 ∧
      FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c1_fin0 c_f0 ∧
      (∀ a ∈ c_f0.touched, a < 4 * bankSz P.w) := by
  have hBkGe := G.bank_ge_32
  obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1pc, hc1t, _, hc1r, hMem1F0, hMemOutF0, _, hFrF0, _, hTcF0, htF0⟩ :=
    advHaltSeg_det P G (maxTime := maxTime_L) snap1 c_h hpcH hRelH.1 hRelH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hTimeH
  rw [hOutEq, hDecY false] at hLoadF0
  obtain ⟨hFinSup, hFinCan⟩ := S1.hFin qFuel1 rem snap1 y hInv1
  have hKeep : ∀ rg : Fin P.regs, rg.val ∉ ([3, 16, 45] : List ℕ) → c_f0.data.regs rg = c_h.data.regs rg :=
    fun rg hrg => hFrF0 rg (adv_ne_of_val (by fb3aAdv_reg_val)) (adv_ne_of_val (by fb3aAdv_reg_val)) (adv_ne_of_val (by fb3aAdv_reg_val))
  exact ⟨c1_fin0, c_f0, hLoadF0, dAdvH, by rw [hpcF0, hc1pc, callOff2_zero, Nat.add_zero], hc1t, htF0,
    np_ramRunHaltsAt_iff.mpr (np_ramRunHaltsAt_of_phaseSupport hNE_W1 hLoadF0
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSR1Le) fun o ho => by
        obtain ⟨out, c, rfl, ht, hq, htc, hdec⟩ := hFinSup o ho; exact ⟨out, c, rfl, ht, hq, htc, hdec⟩),
    hFinCan c1_fin0 hLoadF0,
    ⟨hRelH.1.of_eq (hKeep _ (by fb3aAdv_reg_val)) (hKeep _ (by fb3aAdv_reg_val)) (hKeep _ (by fb3aAdv_reg_val))
       (hKeep _ (by fb3aAdv_reg_val)) (hKeep _ (by fb3aAdv_reg_val)) (hKeep _ (by fb3aAdv_reg_val)),
     dAdvH.preserves_ramDataFits hRelH.2.1,
     (hKeep _ (by fb3aAdv_reg_val)).trans hRelH.2.2.1, (hKeep _ (by fb3aAdv_reg_val)).trans hRelH.2.2.2.1,
     (hKeep _ (by fb3aAdv_reg_val)).trans hRelH.2.2.2.2.1, (hKeep _ (by fb3aAdv_reg_val)).trans hRelH.2.2.2.2.2.1,
     (hKeep _ (by fb3aAdv_reg_val)).trans hRelH.2.2.2.2.2.2.1, (hKeep _ (by fb3aAdv_reg_val)).trans hRelH.2.2.2.2.2.2.2.1,
     (hKeep _ (by fb3aAdv_reg_val)).trans hRelH.2.2.2.2.2.2.2.2.1, (hKeep _ (by fb3aAdv_reg_val)).trans hRelH.2.2.2.2.2.2.2.2.2.1,
     (hKeep _ (by fb3aAdv_reg_val)).trans hRelH.2.2.2.2.2.2.2.2.2.2.1, (hKeep _ (by fb3aAdv_reg_val)).trans hRelH.2.2.2.2.2.2.2.2.2.2.2.1,
     fun i => (hKeep _ (by fb3aAdv_reg_val)).trans (hRelH.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
     fun u hu => by rw [hMemOutF0 _ (Or.inr (by omega))]; exact hRelH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
     fun i => (hKeep _ (by fb3aAdv_reg_val)).trans ((hRelH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).trans (congrFun hc1r i).symm), hMem1F0⟩,
    fun a ha => by
      have ha1 := hTcF0 ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha1
      rcases ha1 with (rfl | haH) | (rfl | rfl); omega; exact hTcL a (htcH ▸ haH); omega; omega⟩

private theorem fb3aAdvLoop_query_entry_prep {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ans0 : G_in.Domain → ℕ)
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w)
    (S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (hNE_W1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)))
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    {T_A maxTime_L c_R1_mp fuel_bh c0 c1 qFuel' : ℕ} {rem : Fin S1.K → ℕ}
    {snap1 : RAMSnapshot P.R₁.r} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {c_A : RAMCfg P.r_A} {c_L c_q : RAMCfg P.regs}
    {gq : G_in.Domain} {rem0 : List Bool} {ptr len outR outLen : Fin P.r_A} {k : ℕ}
    (hpA : P.p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hpreA : c_A.time + (1 + wordsFor P.w (c_A.data.regs len)) ≤ T_A)
    (hFitsInA : Fits P.w (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)))
    (hDecA : BitCodec.decode (α := G_in.Domain) (unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem0))
    (hKindBnd : ∀ k : Fin S1.K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ans0) (ramExec (spec := G_in) P.w P.p_A T_A c_A))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k))
    (hInv1 : S1.Inv_loop (qFuel' + 1) rem snap1) (hGqLen : (BitCodec.encode gq).length ≤ P.n0)
    (hpcQ : c_q.pc = P.advQPC) (hRelQ : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 (qFuel' + 1) c_A c_q)
    (hUnpQ : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = BitCodec.encode gq)
    (hLenQ : c_q.data.regs regALen = (BitCodec.encode gq).length)
    (hSrcBank : c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen) ≤ bankSz P.w)
    (hAOutQ : c_q.data.regs regAOut = c_A.data.regs outR) (hRetQ : c_q.data.regs regRetIdx = k)
    (hTcL : ∀ a ∈ c_L.touched, a < 4 * bankSz P.w) (htcQ : c_q.touched = c_L.touched)
    (hTimeQ : c_q.time + 42 * P.n0 + 27 ≤ maxTime_L) :
    let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
    let ansW1 : W₁.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
    let rem' := Function.update rem (S1.kindOf gq) (rem (S1.kindOf gq) - 1)
    let tH_R1 := stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq
    ∃ (c1_load : RAMCfg P.R₁.r) (c_h0 : RAMCfg P.regs),
      ramLoad P.w snap1 (BitCodec.encode gq) = some c1_load ∧
      DetNonQuery P.w P.prog maxTime_L c_q c_h0 ∧
      c_h0.pc = P.r1HandlePC + callOff2 P.R₁.handleP c1_load.pc ∧ c1_load.time = 0 ∧ c_h0.time ≤ c_q.time + 42 * (BitCodec.encode gq).length + 16 ∧
      c_h0.data.regs (sFuel1 fb3aJ0) = qFuel' ∧
      c_h0.data.regs regAdvSaveOut = c_A.data.regs outR ∧ c_h0.data.regs regAdvSaveRet = k ∧
      c_h0.data.regs regAdvSaveQLen = (BitCodec.encode gq).length ∧
      unpackWords P.w c_h0.data.mem (fb3aAdvQSlot P.w P.slotWords) (BitCodec.encode gq).length = BitCodec.encode gq ∧
      (∀ addr < bankSz P.w, c_h0.data.mem addr = c_q.data.mem addr) ∧
      (∀ rg : Fin P.regs,
        rg ∉ ([sFuel1 fb3aJ0, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regOutLen, regSrcB, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_h0.data.regs rg = c_q.data.regs rg) ∧
      0 < rem (S1.kindOf gq) ∧
      (∑ k : Fin S1.K, rem' k * S1.stepMax k) + S1.stepMax (S1.kindOf gq) = ∑ k : Fin S1.K, rem k * S1.stepMax k ∧
      tH_R1 ≤ S1.stepMax (S1.kindOf gq) ∧
      ramRunHaltsAt W₁ P.w P.R₁.handleP tH_R1 (S1.qKind (S1.kindOf gq)) (bankSz P.w) ansW1
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out σ => (∀ a ∈ σ.touched, a < S_R1) ∧ BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws₁.game.decR gq out⟩ : Σ q', G_in.Range q') ∧ out.length ≤ ans0 gq ∧ S1.Inv_loop qFuel' rem' σ)
        tH_R1 c1_load ∧
      ramCanonQueriesWhere W₁ P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO) P.R₁.handleP tH_R1 ansW1 tH_R1 c1_load ∧
      FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c1_load c_h0 ∧
      (∀ a ∈ c_h0.touched, a < 4 * bankSz P.w) := by
  have hSlotGq : wordsFor P.w (c_q.data.regs regALen) + 1 ≤ P.slotWords := by
    rw [hLenQ]; exact le_trans (Nat.add_le_add_right (wordsFor_mono P.w hGqLen) 1) hSlot0
  have hAdvQ := advQSeg_det P G (maxTime := maxTime_L) snap1 c_q hpcQ hRelQ.1 hRelQ.2.1 hSrcBank hSlotGq
    hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hLenQ]; omega)
  rw [hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.1] at hAdvQ; simp only [Nat.succ_ne_zero, ↓reduceIte] at hAdvQ
  obtain ⟨c1_load, c_h0, hLoad1, dAdvQ, hpcH0, hc1pc, hc1t, _, hc1r, hSysH0, hFitsH0, hFuelH0, hSOH0, hSRH0, hSQLH0, hSlot0H0, hMem1H0, hMemLoH0, hMem2H0, hFrH0, _, hTcH0, htH0⟩ := hAdvQ
  rw [hUnpQ] at hLoad1 hSlot0H0; rw [hLenQ] at hSQLH0 htH0 hSlot0H0; rw [hAOutQ] at hSOH0; rw [hRetQ] at hSRH0
  have hRawA := fb3aRamExec_query_raw (spec := G_in) P.w T_A c_A hpA hpreA hFitsInA hDecA
  have hKindPos : 0 < rem (S1.kindOf gq) := by
    have hk0 := hKindBnd (S1.kindOf gq); rw [hRawA, simulateQ_bind, simulateQ_spec_query] at hk0
    simp only [restrictAnsAt, bind_map_left] at hk0; exact fb3aIsQueryBoundP_query_pos (by simp) hk0
  obtain ⟨hHdlSup, hHdlCan⟩ := S1.hHandle qFuel' rem snap1 gq hInv1 hKindPos hGqLen
  have hKeep : ∀ rg : Fin P.regs, rg.val ≥ 62 → c_h0.data.regs rg = c_q.data.regs rg :=
    fun rg hGe => hFrH0 rg (adv_not_mem_of_val (by fb3aAdv_reg_val))
  exact ⟨c1_load, c_h0, hLoad1, dAdvQ, by rw [hpcH0, hc1pc, callOff2_zero, Nat.add_zero], hc1t, by omega,
    by simpa using hFuelH0, hSOH0, hSRH0, hSQLH0, hSlot0H0, hMemLoH0, hFrH0, hKindPos,
    fb3aSumUpdate_add rem S1.stepMax (S1.kindOf gq) hKindPos, S1.hStepLe gq hGqLen,
    np_ramRunHaltsAt_iff.mpr (np_ramRunHaltsAt_of_phaseSupport hNE_W1 hLoad1
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSR1Le) fun o ho => by
        obtain ⟨out, c, rfl, ht, hq, htc, henc, houtle, hinv⟩ := hHdlSup o ho; exact ⟨out, c, rfl, ht, hq, htc, henc, houtle, hinv⟩),
    hHdlCan c1_load hLoad1,
    ⟨hSysH0, hFitsH0,
     (hKeep _ (by fb3aAdv_reg_val)).trans hRelQ.2.2.1, (hKeep _ (by fb3aAdv_reg_val)).trans hRelQ.2.2.2.1,
     (hKeep _ (by fb3aAdv_reg_val)).trans hRelQ.2.2.2.2.1, (hKeep _ (by fb3aAdv_reg_val)).trans hRelQ.2.2.2.2.2.1,
     (hKeep _ (by fb3aAdv_reg_val)).trans hRelQ.2.2.2.2.2.2.1, (hKeep _ (by fb3aAdv_reg_val)).trans hRelQ.2.2.2.2.2.2.2.1,
     (hKeep _ (by fb3aAdv_reg_val)).trans hRelQ.2.2.2.2.2.2.2.2.1, (hKeep _ (by fb3aAdv_reg_val)).trans hRelQ.2.2.2.2.2.2.2.2.2.1,
     (hKeep _ (by fb3aAdv_reg_val)).trans hRelQ.2.2.2.2.2.2.2.2.2.2.1, (hKeep _ (by fb3aAdv_reg_val)).trans hRelQ.2.2.2.2.2.2.2.2.2.2.2.1,
     fun i => (hKeep _ (by fb3aAdv_reg_val)).trans (hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
     fun u hu => (hMem2H0 u hu).trans (hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu),
     fun i => (hKeep _ (by fb3aAdv_reg_val)).trans ((hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).trans (congrFun hc1r i).symm), hMem1H0⟩,
    fun a ha => (hTcH0 a ha).elim (fun h => hTcL a (htcQ ▸ h)) id⟩

private theorem fb3aAdvLoop_qret_prep {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hLen0Fit : P.n0 + P.nAns0 < 2 ^ P.w) (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    {maxTime_L c_R1_mp c_mp_ex fuel_bh f_ex c0 c0_ex c1 c1_ex qFuel' k : ℕ}
    {snap1 : RAMSnapshot P.R₁.r} {snap2 s2_ex : RAMSnapshot P.R₂.r} {caps cap_ex : SixCaps}
    {c_A : RAMCfg P.r_A} {c_R1_end : RAMCfg P.R₁.r} {c_q c_h0 c_ex : RAMCfg P.regs}
    {gq : G_in.Domain} {ans : G_in.Range gq} {out_R1 : List Bool} {ptr len outR outLen : Fin P.r_A}
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q') = BitCodec.encode gq ++ out_R1)
    (hGqLen : (BitCodec.encode gq).length ≤ P.n0) (hOutLe : out_R1.length ≤ P.nAns0)
    (hNotGt : ¬ min P.nAns0 (2 ^ P.w - 1) < c_ex.data.regs regALen)
    (hRelQ : FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 (qFuel' + 1) c_A c_q)
    (hFuelH0 : c_h0.data.regs (sFuel1 fb3aJ0) = qFuel')
    (hSOH0 : c_h0.data.regs regAdvSaveOut = c_A.data.regs outR)
    (hSRH0 : c_h0.data.regs regAdvSaveRet = k)
    (hSQLH0 : c_h0.data.regs regAdvSaveQLen = (BitCodec.encode gq).length)
    (hSlot0H0 : unpackWords P.w c_h0.data.mem (fb3aAdvQSlot P.w P.slotWords) (BitCodec.encode gq).length = BitCodec.encode gq)
    (hMemLoH0 : ∀ addr < bankSz P.w, c_h0.data.mem addr = c_q.data.mem addr)
    (hFrH0 : ∀ rg : Fin P.regs,
      rg ∉ ([sFuel1 fb3aJ0, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regOutLen, regSrcB, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_h0.data.regs rg = c_q.data.regs rg)
    (hpcEx : c_ex.pc = P.advQRetPC)
    (hRelEx : FB3AR1Rel P c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex c_R1_end c_ex)
    (hOutEq : unpackWords P.w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out_R1)
    (hOutB : bankSz P.w ≤ c_ex.data.regs regAPtr ∧ c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ 2 * bankSz P.w)
    (hTcEx : ∀ a ∈ c_ex.touched, a < 4 * bankSz P.w)
    (hMemLoEx : ∀ addr < bankSz P.w, c_ex.data.mem addr = c_h0.data.mem addr)
    (hSlot0Ex : ∀ u < P.slotWords, c_ex.data.mem (fb3aAdvQSlot P.w P.slotWords + u) = c_h0.data.mem (fb3aAdvQSlot P.w P.slotWords + u))
    (hPresEx : ∀ rg, IsR1PreservedReg P rg → c_ex.data.regs rg = c_h0.data.regs rg)
    (hDstBankA : c_A.data.regs outR + wordsFor P.w ((BitCodec.encode gq).length + out_R1.length) ≤ bankSz P.w)
    (hTimeEx : c_ex.time + (21 * ((BitCodec.encode gq).length + out_R1.length) + 18) + (2 * P.w + 2) ≤ maxTime_L)
    (hDispFn : ∀ (c_mp' : ℕ) (snap1' : RAMSnapshot P.R₁.r) (snap2' : RAMSnapshot P.R₂.r)
        (caps' : SixCaps) (fuel_bh' c0' c1' qFuel1' : ℕ) (c_disp : RAMCfg P.regs),
      c_disp.pc = P.advDispPC → FB3ASysInv P c_disp.data → RAMDataFits P.w c_disp.data →
      c_disp.data.regs regRetIdx = k → c_disp.data.regs regSrcB = (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q')).length →
      c_disp.data.regs fbCapR1Mp = c_mp' →
      (c_disp.data.regs fbCapR2Mp = caps'.1 ∧ c_disp.data.regs fbCapRo = caps'.2.1 ∧
        c_disp.data.regs fbCapSend = caps'.2.2.1 ∧ c_disp.data.regs fbCapRecv = caps'.2.2.2.1 ∧
        c_disp.data.regs fbCapOn = caps'.2.2.2.2.1 ∧ c_disp.data.regs fbCapTot = caps'.2.2.2.2.2) →
      (c_disp.data.regs fbBhTot = fuel_bh' ∧ c_disp.data.regs fbKindCnt0 = c0' ∧ c_disp.data.regs fbKindCnt1 = c1') →
      c_disp.data.regs (sFuel1 fb3aJ0) = qFuel1' →
      (∀ i : Fin P.R₂.r, c_disp.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2'.data.regs i) →
      (∀ u < bankSz P.w, c_disp.data.mem (2 * bankSz P.w + u) = snap2'.data.mem u) →
      (∀ i : Fin P.R₁.r, c_disp.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = snap1'.data.regs i) →
      (∀ u < bankSz P.w, c_disp.data.mem (bankSz P.w + u) = snap1'.data.mem u) →
      (∀ j : Fin P.r_A, c_disp.data.regs (fA j) = c_A.data.regs j) →
      (∀ addr < bankSz P.w, c_disp.data.mem addr = writeWords c_A.data.mem (c_A.data.regs outR) (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'))) addr) →
      c_disp.time + (2 * P.w + 2) ≤ maxTime_L →
      ∃ c_n : RAMCfg P.regs,
        DetNonQuery P.w P.prog maxTime_L c_disp c_n ∧ c_n.pc = P.advBasePC + (c_A.pc + 1) ∧
        FB3AAdvRel P c_mp' snap1' snap2' caps' fuel_bh' c0' c1' qFuel1'
          { pc := c_A.pc + 1
            data := ⟨Function.update c_A.data.regs outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q')).length,
              writeWords c_A.data.mem (c_A.data.regs outR) (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q')))⟩
            time := c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'))).length
            queries := c_A.queries + 1
            touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'))).length) } c_n ∧
        c_n.touched = c_disp.touched ∧ c_n.time ≤ c_disp.time + (2 * P.w + 2)) :
    ∃ c_n : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime_L c_ex c_n ∧ c_n.pc = P.advBasePC + (c_A.pc + 1) ∧
      FB3AAdvRel P c_mp_ex ⟨c_R1_end.data, c_R1_end.touched⟩ s2_ex cap_ex f_ex c0_ex c1_ex qFuel'
        { pc := c_A.pc + 1
          data := ⟨Function.update c_A.data.regs outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q')).length,
            writeWords c_A.data.mem (c_A.data.regs outR) (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q')))⟩
          time := c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'))).length
          queries := c_A.queries + 1
          touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)) ∪
            Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q' : G_in.Domain, G_in.Range q'))).length) } c_n ∧
      (∀ a ∈ c_n.touched, a < 4 * bankSz P.w) ∧
      c_n.time ≤ c_ex.time + (21 * ((BitCodec.encode gq).length + out_R1.length) + 18) + (2 * P.w + 2) := by
  have hwLo := G.hw_lo
  have hOLeq : c_ex.data.regs regALen = out_R1.length := by
    have h := unpackWords_length (w := P.w) (by omega) c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen)
    rw [hOutEq] at h; exact h.symm
  have hSOEx : c_ex.data.regs regAdvSaveOut = c_A.data.regs outR := (hPresEx regAdvSaveOut (Or.inl rfl)).trans hSOH0
  have hSREx : c_ex.data.regs regAdvSaveRet = k := (hPresEx regAdvSaveRet (Or.inr (Or.inl rfl))).trans hSRH0
  have hSQLEx : c_ex.data.regs regAdvSaveQLen = (BitCodec.encode gq).length := (hPresEx regAdvSaveQLen (Or.inr (Or.inr (Or.inl rfl)))).trans hSQLH0
  have hFuelEx : c_ex.data.regs (sFuel1 fb3aJ0) = qFuel' := (hPresEx (sFuel1 fb3aJ0) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hFuelH0
  have hSlot0Ex' : unpackWords P.w c_ex.data.mem (fb3aAdvQSlot P.w P.slotWords) (c_ex.data.regs regAdvSaveQLen) = BitCodec.encode gq := by
    rw [hSQLEx]
    exact (Computational.Proofs.WordRAM.Link.NativePhaseReloc.unpackWords_congr P.w (fb3aAdvQSlot P.w P.slotWords) (BitCodec.encode gq).length
      fun j hj => hSlot0Ex j (by have := wordsFor_mono P.w hGqLen; omega)).trans hSlot0H0
  have hRet := advQRetSeg_det P G (maxTime := maxTime_L) c_ex (BitCodec.encode gq) hpcEx hRelEx.1 hRelEx.2.1 hSlot0Ex' hOutB
    (by rw [hSOEx, hSQLEx, hOLeq]; exact hDstBankA)
    (by rw [hSQLEx]; have := wordsFor_mono P.w hGqLen; omega)
    (by rw [hSQLEx, hOLeq]; unfold Fits; omega) (by rw [hSQLEx, hOLeq]; omega)
  simp only [hNotGt, ↓reduceIte] at hRet
  obtain ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp, hSrcBDisp, hMemDisp, hFrDisp, _, hTcDisp, htDisp⟩ := hRet
  rw [hOutEq] at hSrcBDisp hMemDisp; rw [hSOEx] at hMemDisp; rw [hSREx] at hRetDisp; rw [hSQLEx, hOLeq] at htDisp
  have hEncLen : (BitCodec.encode gq ++ out_R1).length = (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length := by rw [hEnc]
  have hPackEq : packBits P.w (BitCodec.encode gq ++ out_R1) = packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')) := by rw [hEnc]
  have hKeepD : ∀ rg : Fin P.regs, rg.val ≥ 22 → c_disp.data.regs rg = c_ex.data.regs rg :=
    fun rg hGe => hFrDisp rg (adv_not_mem_of_val (by fb3aAdv_reg_val))
  have hWriteOut : ∀ addr, bankSz P.w ≤ addr → writeWords c_ex.data.mem (c_A.data.regs outR) (packBits P.w (BitCodec.encode gq ++ out_R1)) addr = c_ex.data.mem addr :=
    fun addr hge => writeWords_out _ _ _ _ (Or.inr (by rw [packBits_length (by omega), List.length_append]; omega))
  obtain ⟨c_n, dBin, hpcN, hRelN, htcN, htN⟩ :=
    hDispFn c_mp_ex ⟨c_R1_end.data, c_R1_end.touched⟩ s2_ex cap_ex f_ex c0_ex c1_ex qFuel' c_disp
      hpcDisp hSysDisp hFitsDisp hRetDisp (hSrcBDisp.trans hEncLen)
      ((hKeepD _ (by fb3aAdv_reg_val)).trans hRelEx.2.2.1)
      ⟨(hKeepD _ (by fb3aAdv_reg_val)).trans hRelEx.2.2.2.1, (hKeepD _ (by fb3aAdv_reg_val)).trans hRelEx.2.2.2.2.1,
       (hKeepD _ (by fb3aAdv_reg_val)).trans hRelEx.2.2.2.2.2.1, (hKeepD _ (by fb3aAdv_reg_val)).trans hRelEx.2.2.2.2.2.2.1,
       (hKeepD _ (by fb3aAdv_reg_val)).trans hRelEx.2.2.2.2.2.2.2.1, (hKeepD _ (by fb3aAdv_reg_val)).trans hRelEx.2.2.2.2.2.2.2.2.1⟩
      ⟨(hKeepD _ (by fb3aAdv_reg_val)).trans hRelEx.2.2.2.2.2.2.2.2.2.1, (hKeepD _ (by fb3aAdv_reg_val)).trans hRelEx.2.2.2.2.2.2.2.2.2.2.1,
       (hKeepD _ (by fb3aAdv_reg_val)).trans hRelEx.2.2.2.2.2.2.2.2.2.2.2.1⟩
      ((hKeepD _ (by fb3aAdv_reg_val)).trans hFuelEx)
      (fun i => (hKeepD _ (by fb3aAdv_reg_val)).trans (hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.1 i))
      (fun u hu => by rw [hMemDisp, hWriteOut _ (by omega)]; exact hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
      (fun i => (hKeepD _ (by fb3aAdv_reg_val)).trans (hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i))
      (fun u hu => by rw [hMemDisp, hWriteOut _ (by omega)]; exact hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
      (fun j => (hKeepD _ (by fb3aAdv_reg_val)).trans ((hPresEx _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))))).trans
        ((hFrH0 _ (adv_not_mem_of_val (by fb3aAdv_reg_val))).trans (hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j))))
      (fun addr haddr => by rw [hMemDisp, hPackEq]; unfold writeWords; split_ifs with hIn; rfl; exact (hMemLoEx addr haddr).trans ((hMemLoH0 addr haddr).trans (hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 addr haddr)))
      (by omega)
  exact ⟨c_n, dRet.trans dBin, hpcN, hRelN, fun a ha => (hTcDisp a (htcN ▸ ha)).elim (hTcEx a) id, by omega⟩

private theorem fb3aProg_boot_prep {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ 2 ^ 20)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hCapsFit : P.qFuel1 < 2 ^ P.w ∧ P.c_R1_cap < 2 ^ P.w ∧ P.c_R2_cap < 2 ^ P.w ∧
      P.q_ro_cap < 2 ^ P.w ∧ P.q_send_cap < 2 ^ P.w ∧ P.q_recv_cap < 2 ^ P.w ∧
      P.q_on_cap < 2 ^ P.w ∧ P.q_tot_cap < 2 ^ P.w ∧ P.qTot_bh_cap < 2 ^ P.w ∧
      P.cnt0_cap < 2 ^ P.w ∧ P.cnt1_cap < 2 ^ P.w)
    {T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    {c₀ : RAMCfg P.regs} (hLoad₀ : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀)
    (hTimeB : 19 ≤ maxTime_L) :
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    let caps₀ : SixCaps := (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
    ∃ (c_boot : RAMCfg P.regs) (tI cI wI : ℕ) (c_R2_0 : RAMCfg P.R₂.r),
      DetNonQuery P.w P.prog maxTime_L c₀ c_boot ∧
      c_boot.pc = P.r2InitPC + relocR2Off P.R₂.initP c_R2_0.pc ∧ c_boot.time = 19 ∧
      (∀ a ∈ c_boot.touched, a < 4 * bankSz P.w) ∧ (∀ a, c_boot.data.mem a = 0) ∧
      c_boot.data.regs (sFuel1 fb3aJ0) = P.qFuel1 ∧ c_boot.data.regs fbCapR1Mp = P.c_R1_cap ∧
      c_boot.data.regs fbBhTot = P.qTot_bh_cap ∧ c_boot.data.regs fbKindCnt0 = P.cnt0_cap ∧ c_boot.data.regs fbKindCnt1 = P.cnt1_cap ∧
      (∀ i : Fin P.R₁.r, c_boot.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = 0) ∧
      (∀ j : Fin P.r_A, c_boot.data.regs (fA j) = 0) ∧
      tI ≤ P.R₂.tInit ∧ tI ≤ T_R2_tot ∧ cI ≤ P.c_R2_cap ∧ wI ≤ W_R2_tot ∧
      ramLoad P.w (RAMSnapshot.empty P.R₂.r) (BitCodec.encode ()) = some c_R2_0 ∧ c_R2_0.time = 0 ∧
      RAMDataFits P.w c_R2_0.data ∧ FB3AR2Rel P caps₀ c_R2_0 c_boot ∧
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.initP tI tI S_R2 ansB
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun _ snap' => KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ P.qTot_bh_cap P.cnt0_cap P.cnt1_cap (T_R2_tot - tI) (P.c_R2_cap - cI) (W_R2_tot - wI) snap') tI c_R2_0 ∧
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w (fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq) P.R₂.initP tI ansB tI c_R2_0 ∧
      ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.initP tI ansB tI cI c_R2_0 ∧
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.initP tI ansB tI wI c_R2_0 := by
  intro ansB caps₀
  have hwLo := G.hw_lo; have hBkGe := G.bank_ge_32
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20) q := by rintro (mp | kq); exact le_rfl; exact hAnsKLe kq
  obtain ⟨c_boot, dBoot, hpcB, htB, _, htcB, hmemB, hSysB, hFitsB, hBankB, hFuelB, hCap1B, hCap2B, hCapRoB, hCapSdB, hCapRcB, hCapOnB, hCapTotB, hBhTotB, hCnt0B, hCnt1B, hEmb2B, hEmb1B, hAdvRegB⟩ :=
    bootSeg_det P G (maxTime := maxTime_L) c₀ hLoad₀ hTimeB
  have hMinEq : ∀ x, x < 2 ^ P.w → min x (2 ^ P.w - 1) = x := fun x hx => by omega
  rw [hMinEq _ hCapsFit.1] at hFuelB; rw [hMinEq _ hCapsFit.2.1] at hCap1B; rw [hMinEq _ hCapsFit.2.2.1] at hCap2B
  rw [hMinEq _ hCapsFit.2.2.2.1] at hCapRoB; rw [hMinEq _ hCapsFit.2.2.2.2.1] at hCapSdB; rw [hMinEq _ hCapsFit.2.2.2.2.2.1] at hCapRcB
  rw [hMinEq _ hCapsFit.2.2.2.2.2.2.1] at hCapOnB; rw [hMinEq _ hCapsFit.2.2.2.2.2.2.2.1] at hCapTotB; rw [hMinEq _ hCapsFit.2.2.2.2.2.2.2.2.1] at hBhTotB
  rw [hMinEq _ hCapsFit.2.2.2.2.2.2.2.2.2.1] at hCnt0B; rw [hMinEq _ hCapsFit.2.2.2.2.2.2.2.2.2.2] at hCnt1B
  obtain ⟨tI, cI, wI, htIDecl, htILe, hcILe, hwILe, ⟨c_R2_0, hLoad20, hHI2⟩, hCan2, hCnt2, hWds2⟩ := hKindChain
  obtain ⟨c_R2_0', hLoad20', hc20pc, hc20t, _, _, hc20r, hc20m⟩ := fb3aRamLoad_unit_empty (r := P.R₂.r) (w := P.w) (by omega)
  have hEq20 : c_R2_0' = c_R2_0 := Option.some.inj (hLoad20'.symm.trans hLoad20); subst hEq20
  exact ⟨c_boot, tI, cI, wI, c_R2_0', dBoot, by rw [hpcB, hc20pc, relocR2Off_zero, Nat.add_zero], htB,
    fun a ha => by rw [htcB] at ha; simp at ha; subst ha; omega, fun a => congrFun hmemB a, hFuelB, hCap1B, hBhTotB, hCnt0B, hCnt1B, hEmb1B, hAdvRegB,
    htIDecl, htILe, hcILe, hwILe, hLoad20, hc20t, ramDataFits_ramLoad (ramDataFits_empty P.w P.R₂.r) hLoad20,
    ⟨hSysB, hFitsB, hBankB, hCap2B, hCapRoB, hCapSdB, hCapRcB, hCapOnB, hCapTotB, fun i => (hEmb2B i).trans (hc20r i).symm, fun u _ => by rw [hmemB, hc20m]⟩,
    fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ (hs : ∀ a ∈ _, a < S_R2) a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHI2,
    fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCan2 c_R2_0' hLoad20),
    fb3aRamMPrimCountAt_mono_ans hAnsLe (hCnt2 c_R2_0' hLoad20),
    fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWds2 c_R2_0' hLoad20)⟩

private theorem fb3aProg_r1Init_prep {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ans0 : G_in.Domain → ℕ)
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w)
    (S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (hNE_W1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)))
    {c_R2_end : RAMCfg P.R₂.r} {c_boot c_r1_0 : RAMCfg P.regs} {caps₁ : SixCaps}
    (hmemB : ∀ a, c_boot.data.mem a = 0) (hCap1B : c_boot.data.regs fbCapR1Mp = P.c_R1_cap)
    (hBhTotB : c_boot.data.regs fbBhTot = P.qTot_bh_cap) (hCnt0B : c_boot.data.regs fbKindCnt0 = P.cnt0_cap)
    (hCnt1B : c_boot.data.regs fbKindCnt1 = P.cnt1_cap)
    (hEmb1B : ∀ i : Fin P.R₁.r, c_boot.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = 0)
    (hpcR10 : c_r1_0.pc = P.r1InitPC) (hRel2_0 : FB3AR2Rel P caps₁ c_R2_end c_r1_0)
    (hMemOutR10 : ∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) → c_r1_0.data.mem addr = c_boot.data.mem addr)
    (hPresR10 : ∀ rg, IsR2PreservedReg P rg → c_r1_0.data.regs rg = c_boot.data.regs rg) :
    let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
    let ansW1 : W₁.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
    ∃ c_R1_0 : RAMCfg P.R₁.r,
      ramLoad P.w (RAMSnapshot.empty P.R₁.r) (BitCodec.encode ()) = some c_R1_0 ∧
      c_r1_0.pc = P.r1InitPC + callOff2 P.R₁.initP c_R1_0.pc ∧ c_R1_0.time = 0 ∧
      RAMDataFits P.w c_R1_0.data ∧
      ramRunHaltsAt W₁ P.w P.R₁.initP P.R₁.tInit S1.qInit (bankSz P.w) ansW1
        (fun s => ∀ a ∈ s, a < bankSz P.w) (fun _ σ => (∀ a ∈ σ.touched, a < S_R1) ∧ S1.Inv_loop P.qFuel1 S1.counts σ) P.R₁.tInit c_R1_0 ∧
      FB3AR1Rel P P.c_R1_cap ⟨c_R2_end.data, c_R2_end.touched⟩ caps₁ P.qTot_bh_cap P.cnt0_cap P.cnt1_cap c_R1_0 c_r1_0 := by
  have hwLo := G.hw_lo
  obtain ⟨c_R1_0, hLoad10, hc10pc, hc10t, _, _, hc10r, hc10m⟩ := fb3aRamLoad_unit_empty (r := P.R₁.r) (w := P.w) (by omega)
  exact ⟨c_R1_0, hLoad10, by rw [hpcR10, hc10pc, callOff2_zero, Nat.add_zero], hc10t,
    ramDataFits_ramLoad (ramDataFits_empty P.w P.R₁.r) hLoad10,
    np_ramRunHaltsAt_iff.mpr (np_ramRunHaltsAt_of_phaseSupport hNE_W1 hLoad10
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSR1Le) fun o ho => by
        obtain ⟨out, c, rfl, ht, hq, htc, hinv⟩ := S1.hInitHalts o ho; exact ⟨out, c, rfl, ht, hq, htc, hinv⟩),
    ⟨hRel2_0.1, hRel2_0.2.1, (hPresR10 fbCapR1Mp (by simp [IsR2PreservedReg])).trans hCap1B,
     hRel2_0.2.2.2.1, hRel2_0.2.2.2.2.1, hRel2_0.2.2.2.2.2.1, hRel2_0.2.2.2.2.2.2.1, hRel2_0.2.2.2.2.2.2.2.1, hRel2_0.2.2.2.2.2.2.2.2.1,
     (hPresR10 fbBhTot (by simp [IsR2PreservedReg])).trans hBhTotB, (hPresR10 fbKindCnt0 (by simp [IsR2PreservedReg])).trans hCnt0B,
     (hPresR10 fbKindCnt1 (by simp [IsR2PreservedReg])).trans hCnt1B,
     hRel2_0.2.2.2.2.2.2.2.2.2.1, hRel2_0.2.2.2.2.2.2.2.2.2.2,
     fun i => (hPresR10 _ (by unfold IsR2PreservedReg; repeat (first | (left; exact ⟨i, rfl⟩) | right))).trans ((hEmb1B i).trans (hc10r i).symm),
     fun u hu => by rw [hMemOutR10 _ (Or.inl (by omega)), hmemB, hc10m]⟩⟩

private theorem fb3aProg_adv_prep (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    {c_mp_ex f_ex c0_ex c1_ex : ℕ} {s2_ex : RAMSnapshot P.R₂.r} {cap_ex : SixCaps}
    {c_A0 : RAMCfg P.r_A} {c_R1_end : RAMCfg P.R₁.r} {c_boot c_r1_0 c_adv0 : RAMCfg P.regs}
    (hLoadA0 : ramLoad P.w (RAMSnapshot.empty P.r_A) (BitCodec.encode ()) = some c_A0)
    (hmemB : ∀ a, c_boot.data.mem a = 0) (hFuelB : c_boot.data.regs (sFuel1 fb3aJ0) = P.qFuel1)
    (hAdvRegB : ∀ j : Fin P.r_A, c_boot.data.regs (fA j) = 0)
    (hMemOutR10 : ∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) → c_r1_0.data.mem addr = c_boot.data.mem addr)
    (hPresR10 : ∀ rg, IsR2PreservedReg P rg → c_r1_0.data.regs rg = c_boot.data.regs rg)
    (hpcAdv0 : c_adv0.pc = P.advBasePC)
    (hRel1_1 : FB3AR1Rel P c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex c_R1_end c_adv0)
    (hMemLoAdv0 : ∀ addr < bankSz P.w, c_adv0.data.mem addr = c_r1_0.data.mem addr)
    (hPresAdv0 : ∀ rg, IsR1PreservedReg P rg → c_adv0.data.regs rg = c_r1_0.data.regs rg) :
    c_adv0.pc = P.advBasePC + c_A0.pc ∧ c_A0.time = 0 ∧ RAMDataFits P.w c_A0.data ∧
    FB3AAdvRel P c_mp_ex ⟨c_R1_end.data, c_R1_end.touched⟩ s2_ex cap_ex f_ex c0_ex c1_ex P.qFuel1 c_A0 c_adv0 := by
  have hwLo := G.hw_lo
  obtain ⟨c_A0', hLoadA0', hcA0pc, hcA0t, _, _, hcA0r, hcA0m⟩ := fb3aRamLoad_unit_empty (r := P.r_A) (w := P.w) (by omega)
  have hEqA0 : c_A0' = c_A0 := Option.some.inj (hLoadA0'.symm.trans hLoadA0); subst hEqA0
  exact ⟨by rw [hpcAdv0, hcA0pc, Nat.add_zero], hcA0t, ramDataFits_ramLoad (ramDataFits_empty P.w P.r_A) hLoadA0,
    ⟨hRel1_1.1, hRel1_1.2.1, hRel1_1.2.2.1, hRel1_1.2.2.2.1, hRel1_1.2.2.2.2.1, hRel1_1.2.2.2.2.2.1,
     hRel1_1.2.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.2.2.2.1,
     hRel1_1.2.2.2.2.2.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.2.2.2.2.2.1,
     (hPresAdv0 (sFuel1 fb3aJ0) (by simp [IsR1PreservedReg])).trans ((hPresR10 (sFuel1 fb3aJ0) (by simp [IsR2PreservedReg])).trans hFuelB),
     hRel1_1.2.2.2.2.2.2.2.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hRel1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
     fun j => (hPresAdv0 (fA j) (by simp [IsR1PreservedReg])).trans ((hPresR10 (fA j) (by simp [IsR2PreservedReg])).trans ((hAdvRegB j).trans (hcA0r j).symm)),
     fun addr haddr => by rw [hMemLoAdv0 addr haddr, hMemOutR10 addr (Or.inl (by omega)), hmemB, hcA0m]⟩⟩

set_option maxHeartbeats 1600000 in
/-- Bank-0 adversary loop `SafeFrom` lifting with per-kind split-aware time accounting and Catch-C
early-abort safety (`sFuel1 = 0` or `out_R1.length > nAns0` → `abortPC`). -/
theorem fb3aAdvLoop_safe {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ 2 ^ 20)
    (ans0 : G_in.Domain → ℕ) (hAns0Le : ∀ gq, ans0 gq ≤ P.nAns0)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (hNE_W1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)))
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    (hLenA : P.p_A.length < 2 ^ P.w)
    (hLen40_R1H : P.R₁.handleP.length < 2 ^ 40)
    (hLen40_R1F : P.R₁.finishP.length < 2 ^ 40)
    (hLen40_R2H : P.R₂.handleP.length < 2 ^ 40)
    (hLen40_R2F : P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hLen0Fit : P.n0 + P.nAns0 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    (hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    {T_A Q_A S_A maxTime_L : ℕ} :
    ∀ {fuel_A c_R1_mp : ℕ} {rem : Fin S1.K → ℕ}
      {snap1 : RAMSnapshot P.R₁.r} {snap2 : RAMSnapshot P.R₂.r}
      {caps : SixCaps} {fuel_bh c0 c1 qFuel1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
      {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs},
      ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A →
      ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A ans0 fuel_A c_A →
      (∀ k : Fin S1.K, IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_in) ans0)
          (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      RAMDataFits P.w c_A.data →
      RAMDataFits P.w snap1.data →
      RAMDataFits P.w snap2.data →
      S1.Inv_loop qFuel1 rem snap1 →
      KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R2_rem c_R2_rem W_R2_rem snap2 →
      FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L →
      c_L.pc = P.advBasePC + c_A.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + (T_A - c_A.time) + fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel1 +
        2 * ((∑ k : Fin S1.K, rem k * S1.stepMax k) + P.R₁.tFin) +
        fb3aStepGlueR1Mp * c_R1_mp + fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh +
        22 * P.nIO + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 240 ≤ maxTime_L →
      SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
        maxTime_L (4096 * c_R1_mp + W_R2_rem) c_L
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel_A + 1, c_R1_mp, rem, snap1, snap2, caps, fuel_bh, c0, c1, qFuel1, T_R2_rem, c_R2_rem,
      W_R2_rem, c_A, c_L, hHalts, hCanon, hKindBnd, hFitsA, hFitsS1, hFitsS2, hInv1, hLoop2,
      hRel, hpcL, hTcL, hTime => by
      let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
      have hTcSub : ∀ {t : Finset ℕ}, t ⊆ c_L.touched ∪ Finset.Ico 0 (bankSz P.w) → ∀ a ∈ t, a < 4 * bankSz P.w :=
        fun ht a ha => (Finset.mem_union.1 (ht ha)).elim (hTcL a) (fun h1 => by rw [Finset.mem_Ico] at h1; omega)
      have hStep := fb3aAdv_step (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt) P G ansK ans0 hDecEncG hLenA (maxTime_L := maxTime_L) hHalts hCanon hFitsA hRel hpcL (by omega)
      cases hStep with
      | detStep c_A' c_L' hExecA dNQ hH' hC' hF' hRel' hpc' ht' htA hTc' =>
          exact SafeFrom.of_detNonQuery dNQ (fb3aAdvLoop_safe P G ansK hAnsKLe ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1 hNE_W1 hDecEncG
            hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit hLen0Fit hTightAns hSlot0 hSlot1
            hH' hC' (fun k => by rw [← hExecA]; exact hKindBnd k) hF' hFitsS1 hFitsS2 hInv1 hLoop2 hRel' hpc' (hTcSub hTc') (by omega))
      | randStep d s nextA nextL hpL hRegS hFitS hTimeL hNextLDef hExecA _ hBr =>
          refine SafeFrom.of_rand hpL hTimeL (by rw [hRegS]; exact hFitS) fun v => ?_
          let v' : Fin (c_A.data.regs s + 1) := ⟨v.val, by rw [← hRegS]; exact v.isLt⟩
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htA, hTc'⟩ := hBr v'
          have hKindV : ∀ k : Fin S1.K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ans0) (ramExec (spec := G_in) P.w P.p_A T_A (nextA v')))
              (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := fun k => by
            have hk0 := hKindBnd k; rw [hExecA, simulateQ_bind, simulateQ_spec_query] at hk0
            simp only [restrictAnsAt] at hk0; exact fb3aIsQueryBoundP_unif_step hk0 v'
          rw [← hNextLDef v']
          exact fb3aAdvLoop_safe P G ansK hAnsKLe ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1 hNE_W1 hDecEncG
            hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit hLen0Fit hTightAns hSlot0 hSlot1
            hH' hC' hKindV hF' hFitsS1 hFitsS2 hInv1 hLoop2 hRel' hpc' (fun a ha => hTcL a (hTc' ha)) (by omega)
      | haltExit out_A y c_A_end c_h _ hDecY dToH hpcH hRelH hOutEq hAPtrLt htH htcH =>
          obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1t, htF0, hFinH, hFinCan, hRelF0, hTcF0'⟩ :=
            fb3aAdvLoop_halt_prep P G ans0 ws₁ S_R1 hSR1Le S1 hNE_W1 (maxTime_L := maxTime_L) hInv1 hDecY hpcH hRelH hOutEq hAPtrLt hTcL htcH (by omega)
          obtain ⟨_, _, _, _, _, _, _, _, _, hR1FinP, _⟩ := P.prog_segments
          refine SafeFrom.of_detNonQuery (dToH.trans dAdvH) ?_
          rw [show 4096 * c_R1_mp + W_R2_rem = 0 + 4096 * c_R1_mp + W_R2_rem by omega]
          exact fb3aR1Phase_safe P G ansK hAnsKLe S_R2 hSR2Le hLen40_R2H hnKiFit hLenFit hTightAns hSlot1
            (phIdx := 2) (by decide) rfl hLen40_R1F hR1FinP hFinH hFinCan (ramDataFits_ramLoad hFitsS1 hLoadF0) hFitsS2 hLoop2 hRelF0 hpcF0 hTcF0' (by rw [hc1t]; omega)
            fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex hpcEx _ _ hFS2Ex hLoopEx hRelEx _ hOutB _ htR1End hcMpLe hfLe hT2Le hc2Le hW2Le hCapLe htEx hTcEx _ _ _ =>
              fb3aR2Fin_roundtrip_safe P G ansK hAnsKLe S_R2 hSR2Le hLen40_R2F hnKiFit (W_other := 0 + 4096 * c_mp_ex)
                c_ex hpcEx hRelEx.1 hRelEx.2.1 hFS2Ex
                ⟨hRelEx.2.2.2.1, hRelEx.2.2.2.2.1, hRelEx.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.2.2.1⟩
                hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.1 hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) hTcEx hLoopEx
                (by have h1 : fb3aStepGlueR1Mp * (c_R1_mp - c_mp_ex) + fb3aStepGlueR1Mp * c_mp_ex = fb3aStepGlueR1Mp * c_R1_mp := by rw [← Nat.mul_add, Nat.sub_add_cancel hcMpLe]
                    have h2 : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) + fb3aStepGlueBh P.nIO P.nAns1 * f_ex = fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh := by rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
                    rw [hc1t] at htEx; omega)
      | queryExit gq rem0 ptr len outR outLen k hk c_q hpA hpreA hFitsInA hDecA hGqLen dToQ hpcQ hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ htQ htcQ hRetAns =>
          refine SafeFrom.of_detNonQuery dToQ ?_
          cases qFuel1 with
          | zero =>
              obtain ⟨c_ab, dAb, hpcAb, hDataAb, hTcAb, htAb⟩ := advQSeg_abort_zero P (maxTime := maxTime_L) c_q hpcQ hRelQ.1 hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
              exact SafeFrom.of_detNonQuery dAb (abortSeg_safe_and_exec P G (maxTime := maxTime_L) ansB c_ab hpcAb
                (hDataAb ▸ hRelQ.1.1) (hDataAb ▸ hRelQ.1.2.1) (fun a ha => hTcL a (htcQ ▸ hTcAb ▸ ha)) (by omega)).1
          | succ qFuel' =>
              have hGlueASplit : fb3aStepGlueA P.n0 P.nAns0 P.w * (qFuel' + 1) = fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel' + (42 * P.n0 + 21 * (P.n0 + P.nAns0) + 2 * P.w + 50) := by unfold fb3aStepGlueA; ring
              obtain ⟨c1_load, c_h0, hLoad1, dAdvQ, hpcH0, hc1t, htH0, hFuelH0, hSOH0, hSRH0, hSQLH0, hSlot0H0, hMemLoH0, hFrH0, hKindPos, hSumDec, hStepMaxLe, hHdlH, hHdlCan, hRelH0, hTcH0'⟩ :=
                fb3aAdvLoop_query_entry_prep P G ans0 ws₁ S_R1 hSR1Le S1 hNE_W1 hSlot0 (maxTime_L := maxTime_L) hpA hpreA hFitsInA hDecA hKindBnd hInv1 hGqLen hpcQ hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ hTcL htcQ (by omega)
              obtain ⟨_, _, _, _, _, _, _, _, hR1HdlP, _⟩ := P.prog_segments
              refine SafeFrom.of_detNonQuery dAdvQ ?_
              rw [show 4096 * c_R1_mp + W_R2_rem = 0 + 4096 * c_R1_mp + W_R2_rem by omega]
              exact fb3aR1Phase_safe P G ansK hAnsKLe S_R2 hSR2Le hLen40_R2H hnKiFit hLenFit hTightAns hSlot1
                (phIdx := 1) (by decide) rfl hLen40_R1H hR1HdlP hHdlH hHdlCan (ramDataFits_ramLoad hFitsS1 hLoad1) hFitsS2 hLoop2 hRelH0 hpcH0 hTcH0' (by rw [hc1t]; omega)
                fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex hpcEx hPostEx hFR1End hFS2Ex hLoopEx hRelEx hOutEq hOutB _ htR1End hcMpLe hfLe hT2Le hc2Le hW2Le hCapLe htEx hTcEx hMemLoEx hSlot0Ex hPresEx => by
                  have hSubMp : fb3aStepGlueR1Mp * (c_R1_mp - c_mp_ex) + fb3aStepGlueR1Mp * c_mp_ex = fb3aStepGlueR1Mp * c_R1_mp := by rw [← Nat.mul_add, Nat.sub_add_cancel hcMpLe]
                  have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) + fb3aStepGlueBh P.nIO P.nAns1 * f_ex = fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh := by rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
                  have hOLeq : c_ex.data.regs regALen = out_R1.length := by
                    have h := unpackWords_length (w := P.w) (by have := G.hw_lo; omega) c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen); rw [hOutEq] at h; exact h.symm
                  by_cases hGt : min P.nAns0 (2 ^ P.w - 1) < c_ex.data.regs regALen
                  · obtain ⟨c_ab, dAb, hpcAb, hSysAb, hTcAb, htAb⟩ := advQRetSeg_abort_gt P (maxTime := maxTime_L) c_ex hpcEx hRelEx.1 hGt (by rw [hc1t] at htEx; omega)
                    exact SafeFrom.of_detNonQuery dAb (abortSeg_safe_and_exec P G (maxTime := maxTime_L) ansB c_ab hpcAb hSysAb.1 hSysAb.2.1 (hTcAb ▸ hTcEx) (by rw [hc1t] at htEx; omega)).1
                  · have hOutLeAns : out_R1.length ≤ ans0 gq := hPostEx.2.2.1
                    have hOutLe : out_R1.length ≤ P.nAns0 := hOutLeAns.trans (hAns0Le gq)
                    let ans := ws₁.game.decR gq out_R1; have hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ out_R1 := hPostEx.2.1.symm
                    obtain ⟨hF1A, hF2A, htANext, hDstBankA, hHA', hCA', hFA', hDispFn⟩ := hRetAns ans out_R1 hEnc hOutLeAns
                    obtain ⟨c_n, dPost, hpcN, hRelN, hTcN, htN⟩ :=
                      fb3aAdvLoop_qret_prep P G hLen0Fit hSlot0 (maxTime_L := maxTime_L) (ptr := ptr) (len := len) (outLen := outLen)
                        hEnc hGqLen hOutLe hGt hRelQ hFuelH0 hSOH0 hSRH0 hSQLH0 hSlot0H0 hMemLoH0 hFrH0 hpcEx hRelEx hOutEq hOutB hTcEx hMemLoEx hSlot0Ex hPresEx hDstBankA (by rw [hc1t] at htEx; omega) hDispFn
                    have hShortAns : ShortAnsAt G_in ans0 gq ans := by
                      change (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ≤ (BitCodec.encode gq).length + ans0 gq; rw [hEnc]; simp; omega
                    have hRawA := fb3aRamExec_query_raw (spec := G_in) P.w T_A c_A hpA hpreA hFitsInA hDecA
                    have hKindNext : ∀ k' : Fin S1.K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ans0)
                        (ramExec (spec := G_in) P.w P.p_A T_A
                          ⟨c_A.pc + 1,
                           ⟨Function.update c_A.data.regs outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length,
                            writeWords c_A.data.mem (c_A.data.regs outR) (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')))⟩,
                           c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length,
                           c_A.queries + 1,
                           c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)) ∪ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length)⟩))
                        (fun t => liftPred (fun q' => decide (S1.kindOf q' = k')) t = true) (Function.update rem (S1.kindOf gq) (rem (S1.kindOf gq) - 1) k') := fun k' => by
                      have hk0 := hKindBnd k'; rw [hRawA, simulateQ_bind, simulateQ_spec_query] at hk0; simp only [restrictAnsAt, bind_map_left] at hk0
                      have hqb := fb3aIsQueryBoundP_query_step hk0 ⟨ans, hShortAns⟩
                      have hCondA : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ∧ Fits P.w (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) ∧ c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length ≤ T_A := ⟨hF1A, hF2A, htANext.2⟩
                      simp only [hCondA, and_self, ↓reduceIte] at hqb
                      by_cases hEqK : k' = S1.kindOf gq; subst hEqK; simpa using hqb; rw [Function.update_of_ne hEqK]; simpa [Ne.symm hEqK] using hqb
                    refine SafeFrom.of_detNonQuery dPost ?_
                    rw [show 0 + 4096 * c_mp_ex + W_ex = 4096 * c_mp_ex + W_ex by omega]
                    exact fb3aAdvLoop_safe P G ansK hAnsKLe ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1 hNE_W1 hDecEncG
                      hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit hLen0Fit hTightAns hSlot0 hSlot1
                      hHA' hCA' hKindNext hFA' hFR1End hFS2Ex hPostEx.2.2.2 hLoopEx hRelN hpcN hTcN (by dsimp only at htANext ⊢; rw [hc1t] at htEx; omega)

set_option maxHeartbeats 1600000 in
/-- Bank-0 adversary loop `DEqS` simulation threading `Inv_honest` (via `fb3aR1Phase_deq`'s
`supportHonest` witness) so neither `sFuel1 = 0`, `fbCapR1Mp = 0`, nor `out_R1.length > nAns0`
ever fires! -/
theorem fb3aAdvLoop_deq {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (ans0 : G_in.Domain → ℕ) (hAns0Le : ∀ gq, ans0 gq ≤ P.nAns0)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (hNE_W1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)))
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    (hLenA : P.p_A.length < 2 ^ P.w)
    (hLen40_R1H : P.R₁.handleP.length < 2 ^ 40)
    (hLen40_R1F : P.R₁.finishP.length < 2 ^ 40)
    (hLen40_R2H : P.R₂.handleP.length < 2 ^ 40)
    (hLen40_R2F : P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hLen0Fit : P.n0 + P.nAns0 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    (hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    (dOut_A : Bool)
    {T_A Q_A S_A maxTime_L : ℕ} :
    ∀ {fuel_A c_R1_mp : ℕ} {rem : Fin S1.K → ℕ}
      {snap1 : RAMSnapshot P.R₁.r} {snap2 : RAMSnapshot P.R₂.r}
      {caps : SixCaps} {fuel_bh c0 c1 qFuel1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
      {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs},
      ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A →
      ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A ans0 fuel_A c_A →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_in) ans0)
          (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun _ => true) t = true) qFuel1 →
      (∀ k : Fin S1.K, IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_in) ans0)
          (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      IsQueryBoundP
        (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
          (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + BhGA S ℓ) P.w RAMMacros.none P.R₁.handleP
            (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
            (fb3aDecOptBool dOut_A <$> ramExec (spec := G_in) P.w P.p_A T_A c_A)
            qFuel1 snap1 >>= fun p =>
              evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w RAMMacros.none P.R₁.finishP
                P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q =>
              pure (ws₁.cOut.decodeOut q.1)))
        (fun t => liftPred (clsPredTwoSum 0) t = true) c_R1_mp →
      RAMDataFits P.w c_A.data →
      RAMDataFits P.w snap1.data →
      RAMDataFits P.w snap2.data →
      S1.Inv_loop qFuel1 rem snap1 →
      S1.Inv_honest qFuel1 rem snap1 →
      KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R2_rem c_R2_rem W_R2_rem snap2 →
      KindObsLoop S ℓ MP P.w P.nIO P.R₂ fuel_bh c0 c1 snap2 →
      FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L →
      c_L.pc = P.advBasePC + c_A.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + (T_A - c_A.time) + fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel1 +
        2 * ((∑ k : Fin S1.K, rem k * S1.stepMax k) + P.R₁.tFin) +
        fb3aStepGlueR1Mp * c_R1_mp + fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh +
        22 * P.nIO + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 240 ≤ maxTime_L →
      DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
        (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
          (decodeExecBool <$> simulateQ
            (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L)))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
          (((simulateQ (fb3aObsLiftImpl P MP)
            (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
              (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + BhGA S ℓ) P.w RAMMacros.none P.R₁.handleP
                (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
                (fb3aDecOptBool dOut_A <$> ramExec (spec := G_in) P.w P.p_A T_A c_A)
                qFuel1 snap1 >>= fun p =>
                  evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w RAMMacros.none P.R₁.finishP
                    P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q =>
                  pure (ws₁.cOut.decodeOut q.1)))).run
            (some (snap2, caps, fuel_bh, c0, c1))) >>= fb3aObsFinComp P S MP))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel_A + 1, c_R1_mp, rem, snap1, snap2, caps, fuel_bh, c0, c1, qFuel1, T_R2_rem, c_R2_rem,
      W_R2_rem, c_A, c_L, hHalts, hCanon, hTotBnd, hKindBnd, hMpBnd, hFitsA, hFitsS1, hFitsS2,
      hInv1, hHon1, hLoop2, hObs2, hRel, hpcL, hTcL, hTime => by
      let W₁ := MPrimGA ℓ Pt + BhGA S ℓ; let ansK := keyIndAnsBudget S
      let decA : Option (List Bool × RAMCfg P.r_A) → Bool := fb3aDecOptBool dOut_A
      have hTcSub : ∀ {t : Finset ℕ}, t ⊆ c_L.touched ∪ Finset.Ico 0 (bankSz P.w) → ∀ a ∈ t, a < 4 * bankSz P.w :=
        fun ht a ha => (Finset.mem_union.1 (ht ha)).elim (hTcL a) (fun h1 => by rw [Finset.mem_Ico] at h1; omega)
      have hStep := fb3aAdv_step (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt) P G ansK ans0 hDecEncG hLenA (maxTime_L := maxTime_L) hHalts hCanon hFitsA hRel hpcL (by omega)
      cases hStep with
      | detStep c_A' c_L' hExecA dNQ hH' hC' hF' hRel' hpc' ht' htA hTc' =>
          rw [dNQ.ramExec_eq, hExecA]; rw [hExecA] at hTotBnd hMpBnd
          exact fb3aAdvLoop_deq P G hPt MP hP hSpqr ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1 hNE_W1 hDecEncG
            hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit hLen0Fit hTightAns hSlot0 hSlot1 dOut_A
            hH' hC' hTotBnd (fun k => by rw [← hExecA]; exact hKindBnd k) hMpBnd hF' hFitsS1 hFitsS2 hInv1 hHon1 hLoop2 hObs2 hRel' hpc' (hTcSub hTc') (by omega)
      | randStep d s nextA nextL _ _ _ _ _ hExecA hSimL hBr =>
          rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query, hExecA, map_bind, fb3aRunRAMHandleLoop_query_inl, bind_assoc]
          have hTotV : ∀ v, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ans0) (ramExec (spec := G_in) P.w P.p_A T_A (nextA v)))
              (fun t => liftPred (fun _ => true) t = true) qFuel1 := fun v => by
            have ht0 := hTotBnd; rw [hExecA, simulateQ_bind, simulateQ_spec_query] at ht0
            simp only [restrictAnsAt] at ht0; exact fb3aIsQueryBoundP_unif_step ht0 v
          have hKindV : ∀ v (k : Fin S1.K), IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ans0) (ramExec (spec := G_in) P.w P.p_A T_A (nextA v)))
              (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := fun v k => by
            have hk0 := hKindBnd k; rw [hExecA, simulateQ_bind, simulateQ_spec_query] at hk0
            simp only [restrictAnsAt] at hk0; exact fb3aIsQueryBoundP_unif_step hk0 v
          have hMpV : ∀ v, IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
              (runRAMHandleLoop (W_chal := W₁) P.w RAMMacros.none P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
                (decA <$> ramExec (spec := G_in) P.w P.p_A T_A (nextA v)) qFuel1 snap1 >>= fun p =>
                  evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q => pure (ws₁.cOut.decodeOut q.1)))
              (fun t => liftPred (clsPredTwoSum 0) t = true) c_R1_mp := fun v => by
            have hm0 := hMpBnd; rw [hExecA, map_bind, fb3aRunRAMHandleLoop_query_inl, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hm0
            simp only [restrictHonest] at hm0; exact fb3aIsQueryBoundP_unif_step hm0 v
          have hSimUnif : fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S) (.inl (c_A.data.regs s)) =
              (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (.inl (c_A.data.regs s))) :
                OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (unifSpec.Range (c_A.data.regs s))) := by
            have h := fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr (W := keyIndSpec S) ansK
              (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl (c_A.data.regs s))))
            simpa [ansK, restrictAnsAt, simMPrimAdv] using h.symm
          rw [hSimUnif]
          have hRHS_unif :
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                (((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                  ((liftM (OracleSpec.query (spec := unifSpec + W₁) (.inl (c_A.data.regs s))) : OracleComp (unifSpec + W₁) _) >>= fun v =>
                    runRAMHandleLoop (W_chal := W₁) P.w RAMMacros.none P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
                      (decA <$> ramExec (spec := G_in) P.w P.p_A T_A (nextA v)) qFuel1 snap1 >>= fun p =>
                        evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q =>
                        pure (ws₁.cOut.decodeOut q.1)))).run (some (snap2, caps, fuel_bh, c0, c1))) >>= fb3aObsFinComp P S MP) =
              (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (.inl (c_A.data.regs s))) :
                OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (unifSpec.Range (c_A.data.regs s))) >>= fun v =>
                simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                  (((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                    (runRAMHandleLoop (W_chal := W₁) P.w RAMMacros.none P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
                      (decA <$> ramExec (spec := G_in) P.w P.p_A T_A (nextA v)) qFuel1 snap1 >>= fun p =>
                        evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q =>
                        pure (ws₁.cOut.decodeOut q.1)))).run (some (snap2, caps, fuel_bh, c0, c1))) >>= fb3aObsFinComp P S MP) := by
            simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
            change simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                ((fun v => (v, some (snap2, caps, fuel_bh, c0, c1))) <$>
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl (c_A.data.regs s))) : OracleComp (unifSpec + keyIndSpec S) _)) >>= _ = _
            simp only [simulateQ_map, simulateQ_spec_query, restrictAnsAt]; rfl
          rw [hRHS_unif]; refine DEqS.bind (DEqS.refl _) fun v => ?_
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htA, hTc'⟩ := hBr v
          exact fb3aAdvLoop_deq P G hPt MP hP hSpqr ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1 hNE_W1 hDecEncG
            hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit hLen0Fit hTightAns hSlot0 hSlot1 dOut_A
            hH' hC' (hTotV v) (hKindV v) (hMpV v) hF' hFitsS1 hFitsS2 hInv1 hHon1 hLoop2 hObs2 hRel' hpc' (fun a ha => hTcL a (hTc' ha)) (by omega)
      | haltExit out_A y c_A_end c_h hExecA hDecY dToH hpcH hRelH hOutEq hAPtrLt htH htcH =>
          obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1t, htF0, hFinH, hFinCan, hRelF0, hTcF0'⟩ :=
            fb3aAdvLoop_halt_prep P G ans0 ws₁ S_R1 hSR1Le S1 hNE_W1 (maxTime_L := maxTime_L) hInv1 hDecY hpcH hRelH hOutEq hAPtrLt hTcL htcH (by omega)
          obtain ⟨_, _, _, _, _, _, _, _, _, hR1FinP, _⟩ := P.prog_segments
          rw [(dToH.trans dAdvH).ramExec_eq]; rw [hExecA, map_pure] at hMpBnd ⊢
          dsimp only [decA, fb3aDecOptBool] at hMpBnd ⊢; rw [hDecY dOut_A, fb3aRunRAMHandleLoop_pure, pure_bind] at hMpBnd ⊢; dsimp only at hMpBnd ⊢
          let K_rest_fin : Option (List Bool × RAMCfg P.R₁.r) → OracleComp (unifSpec + W₁) Bool := fun o =>
            (match o with | none => pure ([], RAMSnapshot.empty P.R₁.r) | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩)) >>= fun q => pure (ws₁.cOut.decodeOut q.1)
          let K_exit_fin : Option (List Bool × RAMCfg P.R₁.r) × FB3AObsState P → OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool := fun p =>
            simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
              (((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (K_rest_fin p.1))).run p.2) >>= fb3aObsFinComp P S MP)
          have hUnfoldFin : (evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP P.R₁.tFin snap1 (ws₁.cAOut.encode y) >>= fun q => pure (ws₁.cOut.decodeOut q.1)) =
              (ramExec (spec := W₁) P.w P.R₁.finishP P.R₁.tFin c1_fin0 >>= K_rest_fin) := by
            rw [S1.hAOutEnc, fb3aEvalRAMPhase_eq_bind_ramExec hLoadF0, bind_assoc]
            exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by cases o <;> simp [K_rest_fin]
          rw [hUnfoldFin] at hMpBnd ⊢
          have hRHS_fin :
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                (((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                  (ramExec (spec := W₁) P.w P.R₁.finishP P.R₁.tFin c1_fin0 >>= K_rest_fin))).run (some (snap2, caps, fuel_bh, c0, c1))) >>= fb3aObsFinComp P S MP) =
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                  (ramExec (spec := W₁) P.w P.R₁.finishP P.R₁.tFin c1_fin0))).run (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit_fin := by
            simp only [K_exit_fin, simulateQ_bind, StateT.run_bind, bind_assoc]
          rw [hRHS_fin]
          exact fb3aR1Phase_deq P G hPt MP hP hSpqr S_R2 hSR2Le hLen40_R2H hnKiFit hLenFit hTightAns hSlot1 (phIdx := 2) (by decide) rfl hLen40_R1F hR1FinP
            (K_rest := K_rest_fin) (K_exit := K_exit_fin) (fun o => by dsimp only [K_exit_fin, K_rest_fin]; cases o <;> (simp [fb3aObsFinComp]; exact DEqS.refl _))
            hFinH hFinCan hMpBnd (ramDataFits_ramLoad hFitsS1 hLoadF0) hFitsS2 hLoop2 hObs2 hRelF0 hpcF0 hTcF0' (by rw [hc1t]; omega)
            fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex hpcEx _ _ _ _ hFS2Ex hLoopEx _ hRelEx hOutEq hOutB _ htR1End hcMpLe hfLe hT2Le hc2Le hW2Le hCapLe htEx hTcEx _ _ _ => by
              dsimp only [K_exit_fin, K_rest_fin]; simp only [pure_bind, simulateQ_pure, StateT.run_pure, S1.hOutDec]
              exact fb3aR2Fin_roundtrip_obs P G hPt MP hP hSpqr S_R2 hSR2Le hLen40_R2F hnKiFit c_ex (decodeOrDefault false out_R1) hpcEx hRelEx.1 hRelEx.2.1 hFS2Ex
                ⟨hRelEx.2.2.2.1, hRelEx.2.2.2.2.1, hRelEx.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.2.2.1⟩
                hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.1 hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by rw [hOutEq]) hTcEx hLoopEx
                (by have h1 : fb3aStepGlueR1Mp * (c_R1_mp - c_mp_ex) + fb3aStepGlueR1Mp * c_mp_ex = fb3aStepGlueR1Mp * c_R1_mp := by rw [← Nat.mul_add, Nat.sub_add_cancel hcMpLe]
                    have h2 : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) + fb3aStepGlueBh P.nIO P.nAns1 * f_ex = fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh := by rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
                    rw [hc1t] at htEx; omega)
      | queryExit gq rem0 ptr len outR outLen k hk c_q hpA hpreA hFitsInA hDecA hGqLen dToQ hpcQ hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ htQ htcQ hRetAns =>
          have hRawA := fb3aRamExec_query_raw (spec := G_in) P.w T_A c_A hpA hpreA hFitsInA hDecA
          have hFuelPos : 0 < qFuel1 := by
            have ht0 := hTotBnd; rw [hRawA, simulateQ_bind, simulateQ_spec_query] at ht0; simp only [restrictAnsAt, bind_map_left] at ht0
            exact fb3aIsQueryBoundP_query_pos rfl ht0
          obtain ⟨qFuel', rfl⟩ : ∃ q', qFuel1 = q' + 1 := ⟨qFuel1 - 1, by omega⟩
          have hGlueASplit : fb3aStepGlueA P.n0 P.nAns0 P.w * (qFuel' + 1) = fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel' + (42 * P.n0 + 21 * (P.n0 + P.nAns0) + 2 * P.w + 50) := by unfold fb3aStepGlueA; ring
          obtain ⟨c1_load, c_h0, hLoad1, dAdvQ, hpcH0, hc1t, htH0, hFuelH0, hSOH0, hSRH0, hSQLH0, hSlot0H0, hMemLoH0, hFrH0, hKindPos, hSumDec, hStepMaxLe, hHdlH, hHdlCan, hRelH0, hTcH0'⟩ :=
            fb3aAdvLoop_query_entry_prep P G ans0 ws₁ S_R1 hSR1Le S1 hNE_W1 hSlot0 (maxTime_L := maxTime_L) hpA hpreA hFitsInA hDecA hKindBnd hInv1 hGqLen hpcQ hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ hTcL htcQ (by omega)
          let tH_R1 := stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq
          obtain ⟨_, _, _, _, _, _, _, _, hR1HdlP, _⟩ := P.prog_segments
          rw [(dToQ.trans dAdvQ).ramExec_eq]
          let contA : G_in.Range gq → OracleComp (unifSpec + G_in) Bool := fun a => decA <$>
            (let bits := BitCodec.encode (⟨gq, a⟩ : Σ q' : G_in.Domain, G_in.Range q'); let ws := packBits P.w bits; let nw := wordsFor P.w (c_A.data.regs len)
             if Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧ c_A.time + 1 + nw + ws.length ≤ T_A then
               ramExec (spec := G_in) P.w P.p_A T_A
                 ⟨c_A.pc + 1, ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) ws⟩,
                  c_A.time + 1 + nw + ws.length, c_A.queries + 1,
                  c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw) ∪ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length)⟩
             else pure none)
          let K_rest_q : Option (List Bool × RAMCfg P.R₁.r) → OracleComp (unifSpec + W₁) Bool := fun o =>
            let (outBits, snap1') := match o with | none => ([], RAMSnapshot.empty P.R₁.r) | some (out, c') => (out, ⟨c'.data, c'.touched⟩)
            runRAMHandleLoop (W_chal := W₁) P.w RAMMacros.none P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
              (contA (ws₁.game.decR gq outBits)) qFuel' snap1' >>= fun p =>
                evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q => pure (ws₁.cOut.decodeOut q.1)
          let K_exit_q : Option (List Bool × RAMCfg P.R₁.r) × FB3AObsState P → OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool := fun p =>
            simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
              (((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (K_rest_q p.1))).run p.2) >>= fb3aObsFinComp P S MP)
          have hUnfold : (runRAMHandleLoop (W_chal := W₁) P.w RAMMacros.none P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
              (decA <$> ramExec (spec := G_in) P.w P.p_A T_A c_A) (qFuel' + 1) snap1 >>= fun p =>
                evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q => pure (ws₁.cOut.decodeOut q.1)) =
              (ramExec (spec := W₁) P.w P.R₁.handleP tH_R1 c1_load >>= K_rest_q) := by
            rw [hRawA, map_bind, fb3aRunRAMHandleLoop_query_inr_succ, S1.hEncQ, fb3aEvalRAMPhase_eq_bind_ramExec hLoad1, bind_assoc, bind_assoc]
            exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by cases o <;> simp [K_rest_q, contA]
          rw [hUnfold] at hMpBnd ⊢
          have hRHS_q :
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                (((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (ramExec (spec := W₁) P.w P.R₁.handleP tH_R1 c1_load >>= K_rest_q))).run
                  (some (snap2, caps, fuel_bh, c0, c1))) >>= fb3aObsFinComp P S MP) =
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (ramExec (spec := W₁) P.w P.R₁.handleP tH_R1 c1_load))).run
                  (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit_q := by
            simp only [K_exit_q, simulateQ_bind, StateT.run_bind, bind_assoc]
          rw [hRHS_q]
          exact fb3aR1Phase_deq P G hPt MP hP hSpqr S_R2 hSR2Le hLen40_R2H hnKiFit hLenFit hTightAns hSlot1 (phIdx := 1) (by decide) rfl hLen40_R1H hR1HdlP
            (K_rest := K_rest_q) (K_exit := K_exit_q)
            (fun o => by dsimp only [K_exit_q]; rw [simulateQ_bind]; exact fb3aObsLift_none_deq P MP _ fun r => by simp [fb3aObsFinComp]; exact DEqS.refl _)
            hHdlH hHdlCan hMpBnd (ramDataFits_ramLoad hFitsS1 hLoad1) hFitsS2 hLoop2 hObs2 hRelH0 hpcH0 hTcH0' (by rw [hc1t]; omega)
            fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex hpcEx hPostEx hHonR1 hMpRest hFR1End hFS2Ex hLoopEx hObsEx hRelEx hOutEq hOutB _ htR1End hcMpLe hfLe hT2Le hc2Le hW2Le hCapLe htEx hTcEx hMemLoEx hSlot0Ex hPresEx => by
              have hSubMp : fb3aStepGlueR1Mp * (c_R1_mp - c_mp_ex) + fb3aStepGlueR1Mp * c_mp_ex = fb3aStepGlueR1Mp * c_R1_mp := by rw [← Nat.mul_add, Nat.sub_add_cancel hcMpLe]
              have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) + fb3aStepGlueBh P.nIO P.nAns1 * f_ex = fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh := by rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
              obtain ⟨hEncHon, hOutLe, hHonNext⟩ := S1.hHandleHonest qFuel' rem snap1 gq hHon1 hKindPos hGqLen _ (fb3aMem_supportHonest_evalRAMPhase hLoad1 hHonR1)
              dsimp only at hOutLe
              have hOutLeN0 : out_R1.length ≤ P.nAns0 := hOutLe.trans (hAns0Le gq)
              have hOLeq : c_ex.data.regs regALen = out_R1.length := by
                have h := unpackWords_length (w := P.w) (by have := G.hw_lo; omega) c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen); rw [hOutEq] at h; exact h.symm
              have hNotGt : ¬ (min P.nAns0 (2 ^ P.w - 1) < c_ex.data.regs regALen) := by have := Nat.two_pow_pos P.w; rw [Nat.min_eq_left (by omega)]; omega
              let ans := ws₁.game.decR gq out_R1; have hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ out_R1 := hEncHon.symm
              obtain ⟨hF1A, hF2A, htANext, hDstBankA, hHA', hCA', hFA', hDispFn⟩ := hRetAns ans out_R1 hEnc hOutLe
              obtain ⟨c_n, dPost, hpcN, hRelN, hTcN, htN⟩ :=
                fb3aAdvLoop_qret_prep P G hLen0Fit hSlot0 (maxTime_L := maxTime_L) (ptr := ptr) (len := len) (outLen := outLen)
                  hEnc hGqLen hOutLeN0 hNotGt hRelQ hFuelH0 hSOH0 hSRH0 hSQLH0 hSlot0H0 hMemLoH0 hFrH0 hpcEx hRelEx hOutEq hOutB hTcEx hMemLoEx hSlot0Ex hPresEx hDstBankA (by rw [hc1t] at htEx; omega) hDispFn
              rw [dPost.ramExec_eq]
              have hShortAns : ShortAnsAt G_in ans0 gq ans := by
                change (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ≤ (BitCodec.encode gq).length + ans0 gq; rw [hEnc]; simp; omega
              have hCondA : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ∧ Fits P.w (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) ∧ c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length ≤ T_A := ⟨hF1A, hF2A, htANext.2⟩
              let c_A_next : RAMCfg P.r_A :=
                { pc := c_A.pc + 1, data := ⟨Function.update c_A.data.regs outLen (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length, writeWords c_A.data.mem (c_A.data.regs outR) (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')))⟩
                  time := c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length
                  queries := c_A.queries + 1
                  touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)) ∪ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) }
              have hContAEq : contA ans = decA <$> ramExec (spec := G_in) P.w P.p_A T_A c_A_next := by dsimp only [contA, c_A_next]; simp only [hCondA, and_self, ↓reduceIte]
              dsimp only [K_exit_q, K_rest_q] at hMpRest ⊢; rw [hContAEq] at hMpRest ⊢
              have hTotNext : IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ans0) (ramExec (spec := G_in) P.w P.p_A T_A c_A_next))
                  (fun t => liftPred (fun _ => true) t = true) qFuel' := by
                have ht0 := hTotBnd; rw [hRawA, simulateQ_bind, simulateQ_spec_query] at ht0; simp only [restrictAnsAt, bind_map_left] at ht0
                have hqb := fb3aIsQueryBoundP_query_step ht0 ⟨ans, hShortAns⟩; simp only [hCondA, and_self, ↓reduceIte] at hqb; simpa [c_A_next] using hqb
              have hKindNext : ∀ k' : Fin S1.K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ans0) (ramExec (spec := G_in) P.w P.p_A T_A c_A_next))
                  (fun t => liftPred (fun q' => decide (S1.kindOf q' = k')) t = true) (Function.update rem (S1.kindOf gq) (rem (S1.kindOf gq) - 1) k') := fun k' => by
                have hk0 := hKindBnd k'; rw [hRawA, simulateQ_bind, simulateQ_spec_query] at hk0; simp only [restrictAnsAt, bind_map_left] at hk0
                have hqb := fb3aIsQueryBoundP_query_step hk0 ⟨ans, hShortAns⟩; simp only [hCondA, and_self, ↓reduceIte] at hqb
                by_cases hEqK : k' = S1.kindOf gq; subst hEqK; simpa [c_A_next] using hqb; rw [Function.update_of_ne hEqK]; simpa [c_A_next, Ne.symm hEqK] using hqb
              exact fb3aAdvLoop_deq P G hPt MP hP hSpqr ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1 hNE_W1 hDecEncG
                hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit hLen0Fit hTightAns hSlot0 hSlot1 dOut_A
                hHA' hCA' hTotNext hKindNext hMpRest hFA' hFR1End hFS2Ex hPostEx.2.2.2 hHonNext hLoopEx hObsEx hRelN hpcN hTcN
                (by dsimp only [c_A_next] at htANext ⊢; rw [hc1t] at htEx; omega)

set_option maxHeartbeats 1600000 in
/-- Whole-program `SafeFrom` certificate for `P.prog` starting from `ramLoad ... () = some c₀`
(`bootSeg → r2InitSeg → r1InitSeg → advSeg → advHaltSeg → r1FinSeg → r1HaltSeg → r2FinSeg →
finalHaltSeg`). -/
theorem fb3aProg_safe {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ 2 ^ 20)
    (ans0 : G_in.Domain → ℕ) (hAns0Le : ∀ gq, ans0 gq ≤ P.nAns0)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (hNE_W1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)))
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    (hLenA : P.p_A.length < 2 ^ P.w)
    (hLen40_R1 : P.R₁.initP.length < 2 ^ 40 ∧ P.R₁.handleP.length < 2 ^ 40 ∧
      P.R₁.finishP.length < 2 ^ 40)
    (hLen40_R2 : P.R₂.initP.length < 2 ^ 40 ∧ P.R₂.handleP.length < 2 ^ 40 ∧
      P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hLen0Fit : P.n0 + P.nAns0 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    (hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    (hCapsFit : P.qFuel1 < 2 ^ P.w ∧ P.c_R1_cap < 2 ^ P.w ∧ P.c_R2_cap < 2 ^ P.w ∧
      P.q_ro_cap < 2 ^ P.w ∧ P.q_send_cap < 2 ^ P.w ∧ P.q_recv_cap < 2 ^ P.w ∧
      P.q_on_cap < 2 ^ P.w ∧ P.q_tot_cap < 2 ^ P.w ∧ P.qTot_bh_cap < 2 ^ P.w ∧
      P.cnt0_cap < 2 ^ P.w ∧ P.cnt1_cap < 2 ^ P.w)
    {T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    {c_A0 : RAMCfg P.r_A}
    (hLoadA0 : ramLoad P.w (RAMSnapshot.empty P.r_A) (BitCodec.encode ()) = some c_A0)
    (hHaltsA0 : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) T_A c_A0)
    (hCanonA0 : ramCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A ans0 T_A c_A0)
    (hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) ans0)
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueR1Mp * P.c_R1_cap + fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ maxTime_L)
    {c₀ : RAMCfg P.regs}
    (hLoad₀ : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀) :
    SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
      maxTime_L (4096 * P.c_R1_cap + W_R2_tot) c₀ := by
  obtain ⟨c_boot, tI, cI, wI, c_R2_0, dBoot, hpcB, htB, htcB, hmemB, hFuelB, hCap1B, hBhTotB, hCnt0B, hCnt1B,
    hEmb1B, hAdvRegB, _, htILe, hcILe, hwILe, _, hc20t, hF20, hRel20, hHI2, hCan2, hCnt2, hWds2⟩ :=
    fb3aProg_boot_prep P G ansK hAnsKLe S_R2 hSR2Le hCapsFit (maxTime_L := maxTime_L) hKindChain hLoad₀ (by omega)
  obtain ⟨_, _, _, _, hR2InitP, _, _, hR1InitP, _⟩ := P.prog_segments
  refine SafeFrom.of_detNonQuery dBoot ?_
  rw [show 4096 * P.c_R1_cap + W_R2_tot = (4096 * P.c_R1_cap + (W_R2_tot - wI)) + wI by omega]
  exact fb3aR2Phase_safe P G (phIdx := 0) (by decide) rfl hLen40_R2.1 hnKiFit hR2InitP
    hHI2 hCan2 hCnt2 hWds2 hF20 hRel20 hpcB htcB (by dsimp only; rw [hc20t, htB]; omega)
    fun _ c_R2_end c_r1_0 caps₁ _ _ hpcR10 hLoop2_0 hFS2_0 hRel2_0 _ _ _ _ hCap1Le htR10 hTcR10 hMemOutR10 hPresR10 => by
      obtain ⟨c_R1_0, hLoad10, hpcR10', hc10t, hF10, hR1InitH, hRel10⟩ :=
        fb3aProg_r1Init_prep P G ans0 ws₁ S_R1 hSR1Le S1 hNE_W1 hmemB hCap1B hBhTotB hCnt0B hCnt1B hEmb1B hpcR10 hRel2_0 hMemOutR10 hPresR10
      refine SafeFrom.mono_words (W₁ := 0 + 4096 * P.c_R1_cap + (W_R2_tot - wI)) ?_ (by omega)
      exact fb3aR1Phase_safe P G ansK hAnsKLe S_R2 hSR2Le hLen40_R2.2.1 hnKiFit hLenFit hTightAns hSlot1
        (phIdx := 0) (by decide) rfl hLen40_R1.1 hR1InitP hR1InitH (S1.hInitCanon c_R1_0 hLoad10) hF10 hFS2_0 hLoop2_0 hRel10 hpcR10' hTcR10
        (by dsimp only at htR10 hCap1Le; rw [hc20t, htB] at htR10; rw [hc10t]; omega)
        fun _ c_R1_end c_adv0 c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex hpcAdv0 hPost1_0 hFS1_0 hFS2_1 hLoop2_1 hRel1_1 _ _ _ htR1End hcMpLe hfLe hT2Le hc2Le hW2Le hCap2Le htAdv0 hTcAdv0 hMemLoAdv0 _ hPresAdv0 => by
          obtain ⟨hpcAdv0', hcA0t, hFA0, hRelAdv0⟩ :=
            fb3aProg_adv_prep P G hLoadA0 hmemB hFuelB hAdvRegB hMemOutR10 hPresR10 hpcAdv0 hRel1_1 hMemLoAdv0 hPresAdv0
          rw [show 0 + 4096 * c_mp_ex + W_ex = 4096 * c_mp_ex + W_ex by omega]
          exact fb3aAdvLoop_safe P G ansK hAnsKLe ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1 hNE_W1 hDecEncG
            hLenA hLen40_R1.2.1 hLen40_R1.2.2 hLen40_R2.2.1 hLen40_R2.2.2 hnKiFit hLenFit hLen0Fit hTightAns hSlot0 hSlot1
            hHaltsA0 hCanonA0 hKindBnd0 hFA0 hFS1_0 hFS2_1 hPost1_0.2 hLoop2_1 hRelAdv0 hpcAdv0' hTcAdv0
            (by have h1 : fb3aStepGlueR1Mp * (P.c_R1_cap - c_mp_ex) + fb3aStepGlueR1Mp * c_mp_ex = fb3aStepGlueR1Mp * P.c_R1_cap := by rw [← Nat.mul_add, Nat.sub_add_cancel hcMpLe]
                have h2 : fb3aStepGlueBh P.nIO P.nAns1 * (P.qTot_bh_cap - f_ex) + fb3aStepGlueBh P.nIO P.nAns1 * f_ex = fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap := by rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
                dsimp only at htR10 hCap1Le; rw [hc10t] at htAdv0; rw [hc20t, htB] at htR10; rw [hcA0t]; omega)

set_option maxHeartbeats 1600000 in
/-- Whole-program observational `deqOnAnsAt` theorem for `P.prog`, equating
`simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (evalOracleRAM P.w RAMMacros.none P.prog false maxTime_L ())`
with `fb3aObsInitComp >>= StateT(fb3aObsLiftImpl) (simMPrimAdv (R₁.evalKernel A_ram)) >>= fb3aObsFinComp`! -/
theorem fb3aProg_obs_deq {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (ans0 : G_in.Domain → ℕ) (hAns0Le : ∀ gq, ans0 gq ≤ P.nAns0)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (hNE_W1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)))
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    (hLenA : P.p_A.length < 2 ^ P.w)
    (hLen40_R1 : P.R₁.initP.length < 2 ^ 40 ∧ P.R₁.handleP.length < 2 ^ 40 ∧
      P.R₁.finishP.length < 2 ^ 40)
    (hLen40_R2 : P.R₂.initP.length < 2 ^ 40 ∧ P.R₂.handleP.length < 2 ^ 40 ∧
      P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hLen0Fit : P.n0 + P.nAns0 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    (hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    (hCapsFit : P.qFuel1 < 2 ^ P.w ∧ P.c_R1_cap < 2 ^ P.w ∧ P.c_R2_cap < 2 ^ P.w ∧
      P.q_ro_cap < 2 ^ P.w ∧ P.q_send_cap < 2 ^ P.w ∧ P.q_recv_cap < 2 ^ P.w ∧
      P.q_on_cap < 2 ^ P.w ∧ P.q_tot_cap < 2 ^ P.w ∧ P.qTot_bh_cap < 2 ^ P.w ∧
      P.cnt0_cap < 2 ^ P.w ∧ P.cnt1_cap < 2 ^ P.w)
    (dOut_A : Bool)
    {T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    (hObsChain : KindObsChain S ℓ MP P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap P.R₂)
    {c_A0 : RAMCfg P.r_A}
    (hLoadA0 : ramLoad P.w (RAMSnapshot.empty P.r_A) (BitCodec.encode ()) = some c_A0)
    (hHaltsA0 : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) T_A c_A0)
    (hCanonA0 : ramCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A ans0 T_A c_A0)
    (hTotBnd0 : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) ans0)
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun _ => true) t = true) P.qFuel1)
    (hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) ans0)
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hMpKernel : IsQueryBoundP
      (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
        (P.R₁.evalKernel P.w RAMMacros.none ws₁
          (fun _ => evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) () P.qFuel1))
      (fun t => liftPred (clsPredTwoSum 0) t = true) P.c_R1_cap)
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueR1Mp * P.c_R1_cap + fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ maxTime_L) :
    let A_ram : Unit → OracleComp (unifSpec + G_in) Bool :=
      fun _ => evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()
    let B₁ : OracleComp (unifSpec + BhGA S ℓ) Bool :=
      simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1)
    deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (evalOracleRAM P.w RAMMacros.none P.prog false maxTime_L ()))
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B₁).run st₀) >>= fb3aObsFinComp P S MP) := by
  intro A_ram B₁
  let W₁ := MPrimGA ℓ Pt + BhGA S ℓ; let ansK := keyIndAnsBudget S
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
  let caps₀ : SixCaps := (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
  have hwLo := G.hw_lo
  obtain ⟨c₀, hLoad₀, _, _, _, _, _, _⟩ := fb3aRamLoad_unit_empty (r := P.regs) (w := P.w) (by omega)
  obtain ⟨c_boot, tI, cI, wI, c_R2_0, dBoot, hpcB, htB, htcB, hmemB, hFuelB, hCap1B, hBhTotB, hCnt0B, hCnt1B,
    hEmb1B, hAdvRegB, htIDecl, htILe, hcILe, hwILe, hLoad20, hc20t, hF20, hRel20, hHI2_ansB, hCan2, hCnt2, hWds2⟩ :=
    fb3aProg_boot_prep P G ansK (fun _ => by unfold ansK keyIndAnsBudget; omega) S_R2 hSR2Le hCapsFit (maxTime_L := maxTime_L) hKindChain hLoad₀ (by omega)
  unfold deqOnAnsAt
  rw [fb3aEvalOracleRAM_eq_map_ramExec hLoad₀, fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK, dBoot.ramExec_eq]
  obtain ⟨_, _, _, _, hR2InitP, _, _, hR1InitP, _⟩ := P.prog_segments
  unfold fb3aObsInitComp
  rw [simulateQ_bind, simulateQ_bind, fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps₀,
    fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2_ansB, runRestrictedSixCaps_map]
  conv_rhs => rw [simulateQ_map, bind_map_left]
  let F_init : List Bool → RAMSnapshot P.R₂.r → SixCaps → OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool :=
    fun _ snap2 caps₁ => simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (((simulateQ (fb3aObsLiftImpl P MP) B₁).run (some (snap2, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap))) >>= fb3aObsFinComp P S MP)
  have hPhase2Deq := fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 0) (by decide) rfl hLen40_R2.1 hnKiFit hR2InitP
    (maxTime_L := maxTime_L) (F_cont := F_init) hHI2_ansB hCan2 hCnt2 hWds2 hF20 hRel20 hpcB htcB (by dsimp only; rw [hc20t, htB]; omega)
    fun out_R2 c_R2_end c_r1_0 caps₁ hMemS hpcR10 hLoop2_0 hFS2_0 hRel2_0 _ _ hCap1Le htR10 hTcR10 hMemOutR10 hPresR10 => by
      have hMemCap : some ((out_R2, (⟨c_R2_end.data, c_R2_end.touched⟩ : RAMSnapshot P.R₂.r)), caps₁) ∈
          support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            (fb3aRunPhaseCapMP P.n_ki MP (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none P.R₂.initP P.R₂.tInit (RAMSnapshot.empty P.R₂.r) (BitCodec.encode ())) caps₀)) := by
        rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps₀,
          fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2_ansB, runRestrictedSixCaps_map, simulateQ_map, support_map, Set.mem_image]
        exact ⟨some (some (out_R2, c_R2_end), caps₁), hMemS, rfl⟩
      have hObs2_0 : KindObsLoop S ℓ MP P.w P.nIO P.R₂ P.qTot_bh_cap P.cnt0_cap P.cnt1_cap ⟨c_R2_end.data, c_R2_end.touched⟩ :=
        hObsChain _ (fb3aSupport_runPhaseCapMP_subset P.n_ki MP ansK _ _ hMemCap)
      obtain ⟨c_R1_0, hLoad10, hpcR10', hc10t, hF10, hR1InitH, hRel10⟩ :=
        fb3aProg_r1Init_prep P G ans0 ws₁ S_R1 hSR1Le S1 hNE_W1 hmemB hCap1B hBhTotB hCnt0B hCnt1B hEmb1B hpcR10 hRel2_0 hMemOutR10 hPresR10
      let decA : Option (List Bool × RAMCfg P.r_A) → Bool := fb3aDecOptBool dOut_A
      let K_rest_init : Option (List Bool × RAMCfg P.R₁.r) → OracleComp (unifSpec + W₁) Bool := fun o =>
        let snap1 := match o with | none => RAMSnapshot.empty P.R₁.r | some (_, c') => ⟨c'.data, c'.touched⟩
        runRAMHandleLoop (W_chal := W₁) P.w RAMMacros.none P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
          (decA <$> ramExec (spec := G_in) P.w P.p_A T_A c_A0) P.qFuel1 snap1 >>= fun p =>
            evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q => pure (ws₁.cOut.decodeOut q.1)
      let K_exit_init : Option (List Bool × RAMCfg P.R₁.r) × FB3AObsState P → OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool := fun p =>
        simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
          (((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (K_rest_init p.1))).run p.2) >>= fb3aObsFinComp P S MP)
      have hKernEq : P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1 = (ramExec (spec := W₁) P.w P.R₁.initP P.R₁.tInit c_R1_0 >>= K_rest_init) := by
        unfold OracleRAMTransducer.evalKernel; rw [S1.hInEnc, show ([] : List Bool) = BitCodec.encode () from rfl, fb3aEvalRAMPhase_eq_bind_ramExec hLoad10, bind_assoc]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by
          cases o <;> (dsimp only [K_rest_init, A_ram, decA]; rw [pure_bind, fb3aEvalOracleRAM_eq_map_ramExec hLoadA0])
      dsimp only [F_init, B₁]; rw [hKernEq]
      have hRHS_init :
          simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
            (((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (ramExec (spec := W₁) P.w P.R₁.initP P.R₁.tInit c_R1_0 >>= K_rest_init))).run
              (some (⟨c_R2_end.data, c_R2_end.touched⟩, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap))) >>= fb3aObsFinComp P S MP) =
          simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
            ((simulateQ (fb3aObsLiftImpl P MP) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (ramExec (spec := W₁) P.w P.R₁.initP P.R₁.tInit c_R1_0))).run
              (some (⟨c_R2_end.data, c_R2_end.touched⟩, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap))) >>= K_exit_init := by
        simp only [K_exit_init, simulateQ_bind, StateT.run_bind, bind_assoc]
      rw [hRHS_init]
      exact fb3aR1Phase_deq P G hPt MP hP hSpqr S_R2 hSR2Le hLen40_R2.2.1 hnKiFit hLenFit hTightAns hSlot1 (phIdx := 0) (by decide) rfl hLen40_R1.1 hR1InitP
        (K_rest := K_rest_init) (K_exit := K_exit_init)
        (fun o => by dsimp only [K_exit_init]; rw [simulateQ_bind]; exact fb3aObsLift_none_deq P MP _ fun r => by simp [fb3aObsFinComp]; exact DEqS.refl _)
        hR1InitH (S1.hInitCanon c_R1_0 hLoad10) (by rw [← hKernEq]; exact hMpKernel) hF10 hFS2_0 hLoop2_0 hObs2_0 hRel10 hpcR10' hTcR10
        (by dsimp only at htR10 hCap1Le; rw [hc20t, htB] at htR10; rw [hc10t]; omega)
        fun out_R1 c_R1_end c_adv0 c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex hpcAdv0 hPost1_0 hHon1_0 hMpRest hFS1_0 hFS2_1 hLoop2_1 hObs2_1 hRel1_1 _ _ _ htR1End hcMpLe hfLe hT2Le hc2Le hW2Le hCap2Le htAdv0 hTcAdv0 hMemLoAdv0 _ hPresAdv0 => by
          obtain ⟨hpcAdv0', hcA0t, hFA0, hRelAdv0⟩ :=
            fb3aProg_adv_prep P G hLoadA0 hmemB hFuelB hAdvRegB hMemOutR10 hPresR10 hpcAdv0 hRel1_1 hMemLoAdv0 hPresAdv0
          exact fb3aAdvLoop_deq P G hPt MP hP hSpqr ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1 hNE_W1 hDecEncG
            hLenA hLen40_R1.2.1 hLen40_R1.2.2 hLen40_R2.2.1 hLen40_R2.2.2 hnKiFit hLenFit hLen0Fit hTightAns hSlot0 hSlot1 dOut_A
            hHaltsA0 hCanonA0 hTotBnd0 hKindBnd0 hMpRest hFA0 hFS1_0 hFS2_1 hPost1_0.2
            (S1.hInitHonest _ (fb3aMem_supportHonest_evalRAMPhase hLoad10 hHon1_0)) hLoop2_1 hObs2_1 hRelAdv0 hpcAdv0' hTcAdv0
            (by have h1 : fb3aStepGlueR1Mp * (P.c_R1_cap - c_mp_ex) + fb3aStepGlueR1Mp * c_mp_ex = fb3aStepGlueR1Mp * P.c_R1_cap := by rw [← Nat.mul_add, Nat.sub_add_cancel hcMpLe]
                have h2 : fb3aStepGlueBh P.nIO P.nAns1 * (P.qTot_bh_cap - f_ex) + fb3aStepGlueBh P.nIO P.nAns1 * f_ex = fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap := by rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
                dsimp only at htR10 hCap1Le; rw [hc10t] at htAdv0; rw [hc20t, htB] at htR10; rw [hcA0t]; omega)
  have hDecExecEq : fb3aDecOptBool (r := P.regs) false = decodeExecBool := funext fun o => by cases o <;> rfl
  conv_lhs => rw [hDecExecEq, simulateQ_map]
  conv_rhs => rw [bind_assoc]
  exact hPhase2Deq.trans (fb3aDeqS_bind_of_mem_support _ fun o ho => by
    cases o with
    | none => simp only [Option.map_none, simulateQ_pure, pure_bind]; rw [simulateQ_bind]; exact fb3aObsLift_none_deq P MP _ fun r => by simp [fb3aObsFinComp]; exact DEqS.refl _
    | some p =>
        rcases p with ⟨o_ex, caps₁⟩
        cases o_ex with
        | none => exfalso; exact fb3aNone_not_mem_support_ramExec_of_halts hHI2_ansB (fb3aSupport_runRestrictedSixCaps_fst P.n_ki _ caps₀ (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ ho))
        | some oc => rcases oc with ⟨out_R, c_R_end⟩; dsimp only [Option.map, F_init]; simp only [simulateQ_pure, pure_bind]; exact DEqS.refl _)

end AdvLoopAndProg

/-! ## §5. Shared-RO `NoMPrimHkdfFree` Propagation for Flat Bank-`0..3` (`SharedRoNoHkdf`) -/

section SharedRoNoHkdf

private theorem fR_ne_of_valAdv {r_A : ℕ} {i j : Fin rChain} (h : i.val ≠ j.val) :
    (fR (r_A := r_A) i) ≠ fR j := fun heq => h (congrArg Fin.val (fR_injective heq))

private theorem embR2_ne_sysAdv (P : FB3AParams) (k : ℕ) (hk : k < 22) (d : Fin P.R₂.r) :
    sysReg (r_R := rChain) (r_A := P.r_A) k hk ≠ fR (embStage fb3aJ1 P.hr₂ d) :=
  sysReg_ne_fR k hk _

private theorem embR2_ne_guardAdv (P : FB3AParams) (k : ℕ) (hk : k < rChain) (hkLt : k < 384)
    (d : Fin P.R₂.r) :
    (fR (r_A := P.r_A) ⟨k, hk⟩) ≠ fR (embStage fb3aJ1 P.hr₂ d) :=
  fR_ne_of_valAdv (by simp [embStage, fb3aJ1]; omega)

private theorem embR1_ne_guardAdv (P : FB3AParams) (k : ℕ) (hk : k < rChain) (hkLt : k < 128)
    (d : Fin P.R₁.r) :
    (fR (r_A := P.r_A) ⟨k, hk⟩) ≠ fR (embStage fb3aJ0 P.hr₁ d) :=
  fR_ne_of_valAdv (by simp [embStage, fb3aJ0]; omega)

/-- Any terminating Bank-1 `R₁` execution whose canonical query buffers forbid `false :: _`
emits `0` `MPrimGA` (`clsPredTwoSum 0`) queries along all `restrictAnsAt` paths. -/
theorem fb3aIsQueryBoundP_zero_mp_of_onlyBh {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {r w maxTime Q S_mem : ℕ} {p : RAMProgram r}
    {ansW : (MPrimGA ℓ Pt + BhGA S ℓ).Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) w p maxTime Q S_mem ansW memOK post fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w
        (fun _ bs => match bs with | false :: _ => False | _ => True) p maxTime ansW fuel c →
      RAMDataFits w c.data →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ) ansW)
          (ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) w p maxTime c))
        (fun t => liftPred (clsPredTwoSum 0) t = true) 0
  | 0, _, hH, _, _ => False.elim hH
  | fuel + 1, c, hH, hCan, hFits => by
      let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
      have hNoFault : RAMStep.fault ∉ supportAnsAt (spec := W₁) ansW
          (ramStepWithin (spec := W₁) w RAMMacros.none maxTime p c) := hH.2.2.2.2.2 .fault
      have hStepDet : ∀ c' : RAMCfg r,
          ramStepWithin (spec := W₁) w RAMMacros.none maxTime p c = pure (.next c') →
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := W₁) ansW) (ramExec (spec := W₁) w p maxTime c))
            (fun t => liftPred (clsPredTwoSum 0) t = true) 0 := by
        intro c' hSt
        have hMem : RAMStep.next c' ∈ supportAnsAt (spec := W₁) ansW
            (ramStepWithin (spec := W₁) w RAMMacros.none maxTime p c) := by
          rw [hSt]; simp [supportAnsAt]
        have hEx : ramExec (spec := W₁) w p maxTime c = ramExec (spec := W₁) w p maxTime c' := by
          rw [ramExec_step w p maxTime c (by
            by_contra hGe
            have hGt : maxTime ≤ c.time := by omega
            have hNone : p[c.pc]? = none ∨ ∃ instr, p[c.pc]? = some instr := by
              cases hp : p[c.pc]? <;> simp
            rcases hNone with hp | ⟨instr, hp⟩
            · simp [ramStepWithin, hp] at hSt
            · have hPrePos : 1 ≤ ramInstrPreCost w RAMMacros.none instr c.data.regs := by
                cases instr <;> (simp [ramInstrPreCost]; try omega)
              have hN : ¬ (c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime) := by
                omega
              simp [ramStepWithin, hp, hN] at hSt), hSt, pure_bind]
        rw [hEx]
        exact fb3aIsQueryBoundP_zero_mp_of_onlyBh (hH.2.2.2.2.2 (.next c') hMem)
          (hCan.2 (.next c') hMem)
          ((ramDataFits_ramStepWithin hFits (supportAnsAt_subset_support ansW _ hMem)).1 c' rfl)
      cases hp : p[c.pc]? with
      | none => exact False.elim (hNoFault (by simp [ramStepWithin, hp, supportAnsAt]))
      | some instr =>
          have hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime := by
            by_contra hN; exact hNoFault (by simp [ramStepWithin, hp, hN, supportAnsAt])
          have hT1 : c.time + 1 ≤ maxTime := by
            cases instr <;> (simp [ramInstrPreCost] at hPre; omega)
          have hlt : c.time < maxTime := by omega
          cases instr with
          | const d v =>
              have hFv : Fits w v := by
                by_contra hN
                exact hNoFault (by simp [ramStepWithin, ramStep, hp, hPre, hN, supportAnsAt])
              exact hStepDet _ (by simp [ramStepWithin, ramStep, hp, hPre, hFv, hlt]; rfl)
          | copy d s =>
              exact hStepDet _ (by simp [ramStepWithin, ramStep, hp, hPre, hlt]; rfl)
          | bin op d i j =>
              have hFv : Fits w (op.eval (c.data.regs i) (c.data.regs j)) := by
                by_contra hN
                exact hNoFault (by simp [ramStepWithin, ramStep, hp, hPre, hN, supportAnsAt])
              exact hStepDet _ (by simp [ramStepWithin, ramStep, hp, hPre, hFv, hlt]; rfl)
          | load d a =>
              exact hStepDet _ (by simp [ramStepWithin, ramStep, hp, hPre, hlt]; rfl)
          | store a s =>
              exact hStepDet _ (by simp [ramStepWithin, ramStep, hp, hPre, hlt]; rfl)
          | jump t =>
              exact hStepDet _ (by simp [ramStepWithin, ramStep, hp, hPre, hlt]; rfl)
          | branch cnd t =>
              exact hStepDet _ (by simp [ramStepWithin, ramStep, hp, hPre, hlt]; rfl)
          | «macro» _ _ _ _ _ =>
              exact False.elim (hNoFault (by simp [ramStepWithin, ramStep, RAMMacros.none, hp, supportAnsAt]))
          | halt ptr len =>
              have hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
                by_contra hN
                exact hNoFault (by simp [ramStepWithin, ramStep, hp, hPre, hN, supportAnsAt])
              have hPreH : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime := by
                simp [ramInstrPreCost] at hPre; omega
              rw [ramExec_step w p maxTime c hlt]
              simp [ramStepWithin, ramStep, hp, hPre, hFitsIn, hPreH]
          | rand d s =>
              have hPre1 : c.time + 1 ≤ maxTime := hT1
              rw [fb3aRamExec_rand_raw (spec := W₁) w maxTime c hp hPre1 (hFits.1 s),
                simulateQ_bind, simulateQ_spec_query]
              simp only [restrictAnsAt]
              refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [liftPred]), fun v => ?_⟩
              simp only [liftPred, Bool.false_eq_true, ↓reduceIte]
              have hFv : Fits w v.val := by unfold Fits; have := v.isLt; have := hFits.1 s; unfold Fits at this; omega
              have hMem : RAMStep.next ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ ∈
                  supportAnsAt (spec := W₁) ansW
                    (ramStepWithin (spec := W₁) w RAMMacros.none maxTime p c) := by
                unfold ramStepWithin ramStep
                simp only [hp, ramInstrPreCost, hPre1, ↓reduceIte, bind_assoc, supportAnsAt,
                  simulateQ_bind, mem_support_bind_iff]
                exact ⟨v, by simp [restrictAnsAt], by simp [hFv, hPre1]⟩
              exact fb3aIsQueryBoundP_zero_mp_of_onlyBh (hH.2.2.2.2.2 (.next _) hMem)
                (hCan.2 (.next _) hMem)
                ((ramDataFits_ramStepWithin hFits (supportAnsAt_subset_support ansW _ hMem)).1 _ rfl)
          | query ptr len outR outLen =>
              have hPreQ : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime := by
                simpa [ramInstrPreCost] using hPre
              have hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
                by_contra hN
                exact hNoFault (by simp [ramStepWithin, ramStep, hp, ramInstrPreCost, hPreQ, hN, supportAnsAt])
              cases hDec : BitCodec.decode (α := W₁.Domain)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
              | none =>
                  exact False.elim (hNoFault (by
                    simp [ramStepWithin, ramStep, hp, ramInstrPreCost, hPreQ, hFitsIn, hDec, supportAnsAt]))
              | some qrem =>
                  rcases qrem with ⟨q, rem⟩
                  rcases q with mp | gq
                  · exfalso
                    have hNoFalse := hCan.1
                    simp only [hp] at hNoFalse
                    have hNF := hNoFalse (by omega)
                    cases hbs : unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len) with
                    | nil => rw [hbs] at hDec; simp [BitCodec.decode] at hDec
                    | cons b tl =>
                        cases b with
                        | false => rw [hbs] at hNF; exact hNF
                        | true =>
                            rw [hbs] at hDec
                            change (BitCodec.decode (α := (BhGA S ℓ).Domain) tl).map
                              (fun (x, r) => (Sum.inr x, r)) = some (.inl mp, rem) at hDec
                            cases hd0 : BitCodec.decode (α := (BhGA S ℓ).Domain) tl <;> simp [hd0] at hDec
                  · rw [fb3aRamExec_query_raw (spec := W₁) w maxTime c hp hPreQ hFitsIn hDec,
                      simulateQ_bind, simulateQ_spec_query]
                    simp only [restrictAnsAt, bind_map_left]
                    refine (isQueryBoundP_query_bind_iff _ _ _ _).2
                      ⟨Or.inl (by simp [liftPred, clsPredTwoSum]), fun ans => ?_⟩
                    simp only [liftPred, clsPredTwoSum, Bool.false_eq_true, ↓reduceIte]
                    split_ifs with hCond
                    · have hMem : RAMStep.next
                          { pc := c.pc + 1
                            data := ⟨Function.update c.data.regs outLen
                                (BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q')).length,
                              writeWords c.data.mem (c.data.regs outR)
                                (packBits w (BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q')))⟩
                            time := c.time + 1 + wordsFor w (c.data.regs len) +
                              (packBits w (BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length
                            queries := c.queries + 1
                            touched := c.touched ∪
                              Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                              Finset.Ico (c.data.regs outR) (c.data.regs outR +
                                (packBits w (BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length) } ∈
                          supportAnsAt (spec := W₁) ansW
                            (ramStepWithin (spec := W₁) w RAMMacros.none maxTime p c) := by
                        unfold ramStepWithin ramStep
                        simp only [hp, ramInstrPreCost, hPreQ, hFitsIn, hDec, ↓reduceIte, bind_assoc,
                          supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                        exact ⟨ans.1, by simp [restrictAnsAt], by simp [hCond]⟩
                      exact fb3aIsQueryBoundP_zero_mp_of_onlyBh (hH.2.2.2.2.2 (.next _) hMem)
                        (hCan.2 (.next _) hMem)
                        ((ramDataFits_ramStepWithin hFits (supportAnsAt_subset_support ansW _ hMem)).1 _ rfl)
                    · simp

/-- `NoMPrimHkdfFree` phase lifting for Bank-2 `relocR2Unit` (`r2InitSeg`, `r2HandleSeg`,
`r2FinSeg`) at any short-answer budget `ansB`. -/
theorem fb3aR2Phase_noHkdf {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    {p_R : RAMProgram P.R₂.r} {phIdx basePC exitPC : ℕ} (hPh : phIdx < 3)
    (hDispTgt : ([P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp][phIdx]'hPh) = relocR2DispPC basePC p_R)
    (hLen40 : p_R.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hProg : ProgAt P.prog basePC
      (relocR2Unit P.hr₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC p_R))
    {maxTime_R Q_R S_R maxTime_L : ℕ}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ}
    {post_R : List Bool → RAMSnapshot P.R₂.r → Prop} :
    ∀ {fuel c_mp w_mp : ℕ} {caps : SixCaps}
      {c_R : RAMCfg P.R₂.r} {c_L : RAMCfg P.regs},
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R Q_R S_R ansB
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R fuel c_R →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
        (fun _ qbs =>
          match qbs with
          | false :: _ => True
          | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        p_R maxTime_R ansB fuel c_R →
      ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel c_mp c_R →
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel w_mp c_R →
      NoMPrimHkdfFree
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R c_R)) →
      RAMDataFits P.w c_R.data →
      FB3AR2Rel P caps c_R c_L →
      c_L.pc = basePC + relocR2Off p_R c_R.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L →
      (∀ (out_R : List Bool) (c_R_end : RAMCfg P.R₂.r) (c_exit : RAMCfg P.regs)
         (caps_ex : SixCaps) (c_mp_ex w_mp_ex : ℕ),
        some (out_R, c_R_end) ∈ support
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R c_R)) →
        c_exit.pc = exitPC →
        post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ →
        RAMDataFits P.w c_R_end.data →
        FB3AR2Rel P caps_ex c_R_end c_exit →
        unpackWords P.w c_exit.data.mem (c_exit.data.regs regOutPtr)
          (c_exit.data.regs regOutLen) = out_R →
        2 * bankSz P.w ≤ c_exit.data.regs regOutPtr ∧
          c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz P.w →
        c_mp_ex ≤ c_mp → w_mp_ex ≤ w_mp → caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
        c_exit.time + 12 * c_mp_ex + 140 * caps_ex.2.2.2.2.2 ≤
          c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 3 →
        (∀ a ∈ c_exit.touched, a < 4 * bankSz P.w) →
        (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
          c_exit.data.mem addr = c_L.data.mem addr) →
        (∀ rg, IsR2PreservedReg P rg → c_exit.data.regs rg = c_L.data.regs rg) →
        NoMPrimHkdfFree
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_exit))) →
      NoMPrimHkdfFree
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L))
  | 0, _, _, _, _, _, hH, _, _, _, _, _, _, _, _, _, _ => False.elim hH
  | fuel + 1, c_mp, w_mp, caps, c_R, c_L, hH, hCan, hCnt, hWds, hNoR, hFR, hRel, hpc, hTc, hTime, hExit => by
      have hBkGe := G.bank_ge_32
      have hTcSub : ∀ {s : Finset ℕ},
          s ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w) →
          ∀ a ∈ s, a < 4 * bankSz P.w := by
        intro s hs a ha
        rcases Finset.mem_union.1 (hs ha) with ha1 | ha2
        · exact hTc a ha1
        · rw [Finset.mem_Ico] at ha2; omega
      rcases fb3aR2_step P G hPh hDispTgt hLen40 hnKiFit hProg
          hH hCan hCnt hWds hFR hRel hpc hTime with
        ⟨c_R', c_L', hH', hCan', hCnt', hWds', hFR', hExR, dL, hRel', hpc', hTS, ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ |
        ⟨d, s, nextR, nextL, _, _, _, _, _, hSimR, hSimL, hBr⟩ |
        ⟨out_R, c_R_end, c_exit, hExR, dEx, hPost, hFEnd, hREnd, hpcEx, hOEq, hOB, hTEx, ⟨htLt, htLe⟩, hTcEx, hMEx, hPrEx⟩ |
        ⟨q, _, c_ab, _, _, dAb, hpcAb, hSysAb, hTcAb, hTAb⟩ |
        ⟨_, _, _, _, q, rem, caps', c_q, nextR, _, nextL, _, _, _, _, _, _, _, _, hSimR, hSimL, hBr⟩
      · rw [dL.ramExec_eq]
        rw [hExR] at hNoR
        exact fb3aR2Phase_noHkdf P G hPh hDispTgt hLen40 hnKiFit hProg
          hH' hCan' hCnt' hWds' hNoR hFR' hRel' hpc' (hTcSub hTc') (by omega)
          fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex hMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
            hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex (by rwa [hExR]) h1 h2 h3 h4 h5 h6 h7 h8 h9
              (by omega) h11 (fun a ha => (h12 a ha).trans (hMOut a ha))
              (fun rg hP => (h13 rg hP).trans (hPr rg hP))
      · rw [hSimR] at hNoR
        have hNoR' := (noMPrimHkdfFree_query_bind_iff _ _).1 hNoR
        rw [hSimL]
        refine (noMPrimHkdfFree_query_bind_iff _ _).2 fun v => ?_
        obtain ⟨hH', hCan', hCnt', hWds', hFR', hRel', hpc', hTS, ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ := hBr v
        exact fb3aR2Phase_noHkdf P G hPh hDispTgt hLen40 hnKiFit hProg
          hH' hCan' hCnt' hWds' (hNoR' v) hFR' hRel' hpc' (hTcSub hTc') (by omega)
          fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex hMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
            hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex
              (by rw [hSimR, mem_support_bind_iff]; exact ⟨v, by simp, hMem⟩)
              h1 h2 h3 h4 h5 h6 h7 h8 h9 (by omega) h11 (fun a ha => (h12 a ha).trans (hMOut a ha))
              (fun rg hP => (h13 rg hP).trans (hPr rg hP))
      · rw [dEx.ramExec_eq]
        exact hExit out_R c_R_end c_exit caps c_mp w_mp (by rw [hExR]; simp)
          hpcEx hPost hFEnd hREnd hOEq hOB le_rfl le_rfl le_rfl (by omega) (hTcSub hTcEx) hMEx hPrEx
      · obtain ⟨_, c_end, hExAb⟩ := abortSeg_safe_and_exec (maxTime := maxTime_L) (W_rem := 0)
          P G ansB c_ab hpcAb hSysAb.1 hSysAb.2.1 (hTcSub hTcAb) (by omega)
        rw [dAb.ramExec_eq, hExAb, simulateQ_pure]
        exact noMPrimHkdfFree_pure _
      · rw [hSimR] at hNoR
        have hNoR' := (noMPrimHkdfFree_query_bind_iff _ _).1 hNoR
        rw [hSimL]
        refine (noMPrimHkdfFree_query_bind_iff _ _).2 ?_
        have hStepL : (∀ ans, NoMPrimHkdfFree
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R (nextR ans)))) →
            ∀ ans, NoMPrimHkdfFree
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
                (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L (nextL ans))) := by
          intro hNoAns ans
          rcases q with mp | kq
          · have hBrAns := hBr ans
            dsimp only [Sum.isLeft] at hBrAns; simp only [↓reduceIte] at hBrAns
            obtain ⟨_, _, _, _, _, ⟨hCMp1, hWMpLe, hCapTotEq, hTS⟩,
              hH', hCan', hCnt', hWds', hFR', hRel', hpc', ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ := hBrAns
            exact fb3aR2Phase_noHkdf P G hPh hDispTgt hLen40 hnKiFit hProg
              hH' hCan' hCnt' hWds' (hNoAns ans) hFR' hRel' hpc' (hTcSub hTc') (by omega)
              fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex hMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
                hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex
                  (by rw [hSimR, mem_support_bind_iff]; exact ⟨ans, by simp, hMem⟩)
                  h1 h2 h3 h4 h5 h6 (by omega) (by omega) (by omega) (by omega) h11
                  (fun a ha => (h12 a ha).trans (hMOut a ha))
                  (fun rg hP => (h13 rg hP).trans (hPr rg hP))
          · have hBrAns := hBr ans
            dsimp only [Sum.isLeft] at hBrAns; simp only [Bool.false_eq_true, ↓reduceIte] at hBrAns
            obtain ⟨_, _, _, _, _, ⟨hCap1, hCapDec, hTS⟩,
              hH', hCan', hCnt', hWds', hFR', hRel', hpc', ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ := hBrAns
            exact fb3aR2Phase_noHkdf P G hPh hDispTgt hLen40 hnKiFit hProg
              hH' hCan' hCnt' hWds' (hNoAns ans) hFR' hRel' hpc' (hTcSub hTc') (by omega)
              fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex hMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
                hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex
                  (by rw [hSimR, mem_support_bind_iff]; exact ⟨ans, by simp, hMem⟩)
                  h1 h2 h3 h4 h5 h6 h7 h8 (by omega) (by omega) h11
                  (fun a ha => (h12 a ha).trans (hMOut a ha))
                  (fun rg hP => (h13 rg hP).trans (hPr rg hP))
        rcases q with mp | kq
        · exact ⟨hNoR'.1, hStepL hNoR'.2⟩
        · exact hStepL hNoR'

/-- `NoMPrimHkdfFree` exit bridge from `r1HaltPC` through `r1HaltSeg → r2FinSeg → finalHaltSeg`. -/
theorem fb3aR2Fin_roundtrip_noHkdf {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansM : (MPrimGA ℓ Pt).Domain → ℕ)
    (hAnsMLe : ∀ mp, ansM mp ≤ mprimAnsBudget ℓ mp)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40 : P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    {maxTime_L : ℕ}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_h : RAMCfg P.regs)
    (hpcH : c_h.pc = P.r1HaltPC)
    (hSysH : FB3ASysInv P c_h.data)
    (hFitsH : RAMDataFits P.w c_h.data)
    (hFitsSnap : RAMDataFits P.w snap2.data)
    (hCapsH : c_h.data.regs fbCapR2Mp = caps.1 ∧ c_h.data.regs fbCapRo = caps.2.1 ∧
      c_h.data.regs fbCapSend = caps.2.2.1 ∧ c_h.data.regs fbCapRecv = caps.2.2.2.1 ∧
      c_h.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_h.data.regs fbCapTot = caps.2.2.2.2.2)
    (hEmbR2H : ∀ i : Fin P.R₂.r, c_h.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz P.w, c_h.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz P.w)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz P.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
      T_R2_rem c_R2_rem W_R2_rem snap2)
    (hNoLoop : KindNoHkdfLoop S ℓ P.w P.nIO (ansBudgetSum ansM (keyIndAnsBudget S)) P.R₂ fuel_bh c0 c1 snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum ansM (keyIndAnsBudget S)
    NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_h)) := by
  intro ansB
  have hBkGe := G.bank_ge_32
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20) q := by
    rintro (mp | kq)
    · exact hAnsMLe mp
    · dsimp [ansB, ansBudgetSum, keyIndAnsBudget]; omega
  let b_out := decodeOrDefault false (unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen))
  obtain ⟨c_R0, c_fin0, hLoad0, dR1H, hpcF0, hc0pc, hc0t, _, hc0r, hMemF0, _, _, hBankF0, hFrF0, _, hTcF0, htF0⟩ :=
    r1HaltSeg_det P G (maxTime := maxTime_L) snap2 c_h hpcH hSysH hMemSnapH (by omega)
  obtain ⟨tF, cF, wF, htFDecl, htFLe, hcFLe, _, ⟨c_R0', hLoadF, hHF⟩, hCanF, hCntF, hWdsF⟩ :=
    kindLoopWithin_finish_spec hLoop b_out
  have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadF.symm.trans hLoad0)
  subst c_R0'
  have hNoFinPhase : NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none P.R₂.finishP P.R₂.tFin
          snap2 (BitCodec.encode b_out))) := by
    cases fuel_bh with
    | zero => exact hNoLoop b_out
    | succ _ => exact hNoLoop.1 b_out
  have hHF_ansB := fb3aRamRunHaltsAt_mono_ans_mem hAnsLe
    (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHF
  rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoadF htFDecl hHF_ansB,
    noMPrimHkdfFree_map_iff] at hNoFinPhase
  obtain ⟨_, _, _, _, _, _, hFinP, _⟩ := P.prog_segments
  have hRelF0 : FB3AR2Rel P caps c_R0 c_fin0 :=
    ⟨hSysH.of_eq
       (hFrF0 _ (sysReg_ne_fR 0 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (sysReg_ne_fR 1 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (sysReg_ne_fR 2 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (sysReg_ne_fR 4 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (fR_ne_of_valAdv (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm)
       (hFrF0 _ (fR_ne_of_valAdv (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm),
     dR1H.preserves_ramDataFits hFitsH, hBankF0,
     (hFrF0 _ (fR_ne_of_valAdv (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.1,
     (hFrF0 _ (fR_ne_of_valAdv (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.1,
     (hFrF0 _ (fR_ne_of_valAdv (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.1,
     (hFrF0 _ (fR_ne_of_valAdv (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.2.1,
     (hFrF0 _ (fR_ne_of_valAdv (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.2.2.1,
     (hFrF0 _ (fR_ne_of_valAdv (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.2.2.2,
     fun i => (hFrF0 _ (embR2_ne_guardAdv P 35 (by decide) (by decide) i).symm
       (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans
       ((hEmbR2H i).trans (congrFun hc0r i).symm),
     hMemF0⟩
  have hTcF0' : ∀ a ∈ c_fin0.touched, a < 4 * bankSz P.w := by
    intro a ha
    have ha1 := hTcF0 ha
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha1
    rcases ha1 with (rfl | haH) | (rfl | rfl)
    · exact hAPtrLt
    · exact hTcH a haH
    · omega
    · omega
  rw [dR1H.ramExec_eq]
  exact fb3aR2Phase_noHkdf P G (phIdx := 2) (by decide) rfl hLen40 hnKiFit hFinP
    hHF_ansB
    (fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCanF c_R0 hLoadF))
    (fb3aRamMPrimCountAt_mono_ans hAnsLe (hCntF c_R0 hLoadF))
    (fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWdsF c_R0 hLoadF))
    hNoFinPhase
    (ramDataFits_ramLoad hFitsSnap hLoad0)
    hRelF0 (by rw [hpcF0, hc0pc, relocR2Off_zero, Nat.add_zero]) hTcF0'
    (by rw [hc0t]; omega)
    fun out_R _ c_ex _ _ _ _ hpcEx _ _ hREx hOEq hOB _ _ _ htEx hTcEx _ _ => by
      obtain ⟨_, b_res, c_end, hExFin, _⟩ := finalHaltSeg_safe_and_exec (maxTime := maxTime_L) (W_rem := 0)
        P G ansB c_ex out_R hpcEx hREx.1.1 hREx.1.2.1 hOEq (by omega) hTcEx (by rw [hc0t] at htEx; omega)
      rw [hExFin, simulateQ_pure]
      exact noMPrimHkdfFree_pure _

set_option maxHeartbeats 1600000 in
/-- `NoMPrimHkdfFree` roundtrip for `r1GameQSeg → r2HandleSeg → r1GameRetSeg`. -/
theorem fb3aR2Handle_roundtrip_noHkdf {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansM : (MPrimGA ℓ Pt).Domain → ℕ)
    (hAnsMLe : ∀ mp, ansM mp ≤ mprimAnsBudget ℓ mp)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40 : P.R₂.handleP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hSlot : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    {maxTime_L : ℕ}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_g : RAMCfg P.regs) (gq : (BhGA S ℓ).Domain)
    (phIdx : ℕ) (hPh : phIdx < 3)
    (hpcG : c_g.pc = P.r1GameQPC)
    (hSysG : FB3ASysInv P c_g.data)
    (hFitsG : RAMDataFits P.w c_g.data)
    (hFitsSnap : RAMDataFits P.w snap2.data)
    (hPhReg : c_g.data.regs (sSavePh fb3aJ0) = phIdx)
    (hCapsG : c_g.data.regs fbCapR2Mp = caps.1 ∧ c_g.data.regs fbCapRo = caps.2.1 ∧
      c_g.data.regs fbCapSend = caps.2.2.1 ∧ c_g.data.regs fbCapRecv = caps.2.2.2.1 ∧
      c_g.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_g.data.regs fbCapTot = caps.2.2.2.2.2)
    (hBhCntsG : c_g.data.regs fbBhTot = fuel_bh ∧ c_g.data.regs fbKindCnt0 = c0 ∧
      c_g.data.regs fbKindCnt1 = c1)
    (hEmbR2G : ∀ i : Fin P.R₂.r, c_g.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i)
    (hMemSnapG : ∀ u < bankSz P.w, c_g.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hUnpG : unpackWords P.w c_g.data.mem (c_g.data.regs regAPtr) (c_g.data.regs regALen) =
      true :: BitCodec.encode gq)
    (hGqLen : (BitCodec.encode gq).length ≤ P.nIO)
    (hSrcBank : bankSz P.w ≤ c_g.data.regs regAPtr ∧
      c_g.data.regs regAPtr + wordsFor P.w (c_g.data.regs regALen) ≤ 2 * bankSz P.w)
    (hTcG : ∀ a ∈ c_g.touched, a < 4 * bankSz P.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
      T_R2_rem c_R2_rem W_R2_rem snap2)
    (hNoLoop : KindNoHkdfLoop S ℓ P.w P.nIO (ansBudgetSum ansM (keyIndAnsBudget S)) P.R₂ fuel_bh c0 c1 snap2)
    (hTimeG : c_g.time + fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh + 22 * P.nIO +
      2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 80 ≤ maxTime_L)
    (hCont : ∀ (ans : (BhGA S ℓ).Range gq) (out_R : List Bool),
      BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
        BitCodec.encode gq ++ out_R →
      out_R.length ≤ bhAnsBudgetTight S ℓ gq →
      (bankSz P.w ≤ c_g.data.regs regAOut ∧
        c_g.data.regs regAOut + wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) ≤
          2 * bankSz P.w) ∧
      (∀ (snap2' : RAMSnapshot P.R₂.r) (caps_ex : SixCaps)
         (fuel' c0' c1' tH cH wH : ℕ) (c_disp : RAMCfg P.regs),
        fuel_bh = fuel' + 1 →
        stepBhCounts fuel_bh c0 c1 gq = some (fuel', c0', c1') →
        tH ≤ T_R2_rem → cH ≤ c_R2_rem → wH ≤ W_R2_rem →
        KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel' c0' c1'
          (T_R2_rem - tH) (c_R2_rem - cH) (W_R2_rem - wH) snap2' →
        KindNoHkdfLoop S ℓ P.w P.nIO (ansBudgetSum ansM (keyIndAnsBudget S)) P.R₂ fuel' c0' c1' snap2' →
        RAMDataFits P.w snap2'.data →
        c_disp.pc = ([P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp][phIdx]'hPh) →
        FB3ASysInv P c_disp.data →
        RAMDataFits P.w c_disp.data →
        c_disp.data.regs regRetIdx = c_g.data.regs regRetIdx →
        c_disp.data.regs regOutLen = (true :: (BitCodec.encode gq ++ out_R)).length →
        c_disp.data.regs fbCapR1Mp = c_g.data.regs fbCapR1Mp →
        c_disp.data.regs fbCapR2Mp = caps_ex.1 ∧ c_disp.data.regs fbCapRo = caps_ex.2.1 ∧
          c_disp.data.regs fbCapSend = caps_ex.2.2.1 ∧ c_disp.data.regs fbCapRecv = caps_ex.2.2.2.1 ∧
          c_disp.data.regs fbCapOn = caps_ex.2.2.2.2.1 ∧ c_disp.data.regs fbCapTot = caps_ex.2.2.2.2.2 →
        c_disp.data.regs fbBhTot = fuel' ∧ c_disp.data.regs fbKindCnt0 = c0' ∧
          c_disp.data.regs fbKindCnt1 = c1' →
        (∀ i : Fin P.R₂.r, c_disp.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2'.data.regs i) →
        (∀ u < bankSz P.w, c_disp.data.mem (2 * bankSz P.w + u) = snap2'.data.mem u) →
        (∀ i : Fin P.R₁.r, c_disp.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) =
          c_g.data.regs (fR (embStage fb3aJ0 P.hr₁ i))) →
        (∀ u < bankSz P.w, c_disp.data.mem (bankSz P.w + u) =
          writeWords c_g.data.mem (c_g.data.regs regAOut)
            (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) (bankSz P.w + u)) →
        (∀ addr < bankSz P.w, c_disp.data.mem addr = c_g.data.mem addr) →
        (∀ u < P.slotWords, c_disp.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
          c_g.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) →
        (∀ rg : Fin P.regs,
          (rg = regAdvSaveOut ∨ rg = regAdvSaveRet ∨ rg = regAdvSaveQLen ∨
            rg = sFuel1 fb3aJ0 ∨ ∃ j : Fin P.r_A, rg = fA j) →
          c_disp.data.regs rg = c_g.data.regs rg) →
        (∀ a ∈ c_disp.touched, a < 4 * bankSz P.w) →
        c_disp.time ≤ c_g.time + 44 * P.nIO + 22 * P.nAns1 + 82 +
          2 * tH + 12 * cH + 140 * (caps.2.2.2.2.2 - caps_ex.2.2.2.2.2) →
        caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
        NoMPrimHkdfFree
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum ansM (keyIndAnsBudget S)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_disp)))) :
    NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum ansM (keyIndAnsBudget S)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_g)) := by
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
    ansBudgetSum ansM (keyIndAnsBudget S)
  have hBkGe := G.bank_ge_32
  have hPow := G.pow_eq
  have hwLo := G.hw_lo
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20) q := by
    rintro (mp | kq)
    · exact hAnsMLe mp
    · dsimp [ansB, ansBudgetSum, keyIndAnsBudget]; omega
  have hSlotGq : wordsFor P.w (BitCodec.encode gq).length + 1 ≤ P.slotWords := by
    have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by omega)
    omega
  have hGQ := r1GameQSeg_det P G (maxTime := maxTime_L) snap2 c_g gq hpcG hSysG hFitsG
    hUnpG hSrcBank hSlotGq hMemSnapG (by omega)
  have hNotLenGt : ¬ (min P.nIO (2 ^ P.w - 1) < (BitCodec.encode gq).length) := by omega
  simp only [hNotLenGt, ↓reduceIte, hBhCntsG.1, hBhCntsG.2.1, hBhCntsG.2.2] at hGQ
  cases hSt : stepBhCounts fuel_bh c0 c1 gq with
  | none =>
      rw [hSt] at hGQ
      obtain ⟨c_ab, dGQ, hpcAb, hSysAb, hTcAb, htAb⟩ := hGQ
      obtain ⟨_, c_end, hExAb⟩ := abortSeg_safe_and_exec (maxTime := maxTime_L) (W_rem := 0)
        P G ansB c_ab hpcAb hSysAb.1 hSysAb.2.1
        (fun a ha => (hTcAb a ha).elim (hTcG a) id) (by omega)
      rw [dGQ.ramExec_eq, hExAb, simulateQ_pure]
      exact noMPrimHkdfFree_pure _
  | some tri =>
      rcases tri with ⟨fuel', c0', c1'⟩
      rw [hSt] at hGQ
      obtain ⟨c_R0, c_h0, hLoad0, dGQ, hpcH0, hc0pc, hc0t, _, hc0r, hSysH0, hFitsH0, hBankH0,
        hSO, hSR, hSQL, hF'H0, hC0'H0, hC1'H0, hSlot1H0, hMem2H0, hMemLoH0, hMemAdvH0,
        hFrH0, _, hTcH0, htH0⟩ := hGQ
      obtain ⟨hFuelEq, hKindPos, hC0Eq, hC1Eq⟩ := stepBhCounts_some_iff hSt
      subst hFuelEq
      obtain ⟨_, _, _, _, _, hHandleP, _⟩ := P.prog_segments
      obtain ⟨tH, cH, wH, htHDecl, htHLe, hcHLe, hwHLe, ⟨c_R0', hLoadH, hHH⟩, hCanH, hCntH, hWdsH⟩ :=
        hLoop.2 gq hGqLen hKindPos
      have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadH.symm.trans hLoad0)
      subst c_R0'
      obtain ⟨hNoHPhase, hNoHNext⟩ := hNoLoop.2 gq hGqLen hKindPos
      have hHH_ansB := fb3aRamRunHaltsAt_mono_ans_mem hAnsLe
        (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHH
      have hNoHExec : NoMPrimHkdfFree
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.handleP tH c_R0)) := by
        have h1 := hNoHPhase
        rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoadH htHDecl hHH_ansB,
          noMPrimHkdfFree_map_iff] at h1
        exact h1
      have hRelH0 : FB3AR2Rel P caps c_R0 c_h0 :=
        ⟨hSysH0, hFitsH0, hBankH0,
         (hFrH0 fbCapR2Mp (by simp [sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fbCapR2Mp, fR, sysReg, Fin.ext_iff])).trans hCapsG.1,
         (hFrH0 fbCapRo (by simp [sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fbCapRo, fR, sysReg, Fin.ext_iff])).trans hCapsG.2.1,
         (hFrH0 fbCapSend (by simp [sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fbCapSend, fR, sysReg, Fin.ext_iff])).trans hCapsG.2.2.1,
         (hFrH0 fbCapRecv (by simp [sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fbCapRecv, fR, sysReg, Fin.ext_iff])).trans hCapsG.2.2.2.1,
         (hFrH0 fbCapOn (by simp [sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fbCapOn, fR, sysReg, Fin.ext_iff])).trans hCapsG.2.2.2.2.1,
         (hFrH0 fbCapTot (by simp [sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fbCapTot, fR, sysReg, Fin.ext_iff])).trans hCapsG.2.2.2.2.2,
         fun i => (hFrH0 _ (by
           simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
           exact ⟨(embR2_ne_guardAdv P 19 (by decide) (by decide) i).symm,
             (embR2_ne_guardAdv P 20 (by decide) (by decide) i).symm,
             (embR2_ne_guardAdv P 22 (by decide) (by decide) i).symm,
             (embR2_ne_guardAdv P 48 (by decide) (by decide) i).symm,
             (embR2_ne_guardAdv P 49 (by decide) (by decide) i).symm,
             (embR2_ne_guardAdv P 50 (by decide) (by decide) i).symm,
             (embR2_ne_sysAdv P 14 (by decide) i).symm, (embR2_ne_sysAdv P 15 (by decide) i).symm,
             (embR2_ne_sysAdv P 5 (by decide) i).symm, (embR2_ne_sysAdv P 21 (by decide) i).symm,
             (embR2_ne_sysAdv P 20 (by decide) i).symm, (embR2_ne_sysAdv P 3 (by decide) i).symm,
             (embR2_ne_sysAdv P 19 (by decide) i).symm, (embR2_ne_sysAdv P 16 (by decide) i).symm,
             (embR2_ne_sysAdv P 17 (by decide) i).symm, (embR2_ne_sysAdv P 18 (by decide) i).symm⟩)).trans
           ((hEmbR2G i).trans (congrFun hc0r i).symm),
         hMem2H0⟩
      have hTcH0' : ∀ a ∈ c_h0.touched, a < 4 * bankSz P.w :=
        fun a ha => (hTcH0 a ha).elim (hTcG a) id
      have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * (fuel' + 1) =
          fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
        unfold fb3aStepGlueBh; ring
      rw [dGQ.ramExec_eq]
      exact fb3aR2Phase_noHkdf P G (phIdx := 1) (by decide) rfl hLen40 hnKiFit hHandleP
        hHH_ansB
        (fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCanH c_R0 hLoadH))
        (fb3aRamMPrimCountAt_mono_ans hAnsLe (hCntH c_R0 hLoadH))
        (fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWdsH c_R0 hLoadH))
        hNoHExec
        (ramDataFits_ramLoad hFitsSnap hLoad0)
        hRelH0 (by rw [hpcH0, hc0pc, relocR2Off_zero, Nat.add_zero]) hTcH0'
        (by rw [hc0t]; omega)
        fun out_R c_R_end c_ex caps_ex _ _ hMemR hpcEx hPost hFitsEnd hRelEx hOutEq hOutB _ _ hCapExLe
            htEx hTcEx hMemOutEx hPresEx => by
          by_cases hOutNil : out_R = []
          · have hOL0 : c_ex.data.regs regOutLen = 0 := by
              have h := unpackWords_length (w := P.w) (by omega) c_ex.data.mem
                (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen)
              rw [hOutEq, hOutNil] at h; simpa using h.symm
            obtain ⟨c_ab, dAb0, hpcAb, hDataAb, hTcAb, htAb⟩ :=
              r1GameRetSeg_abort_zero P (maxTime := maxTime_L) c_ex hpcEx hRelEx.1.1 hOL0
                (by rw [hc0t] at htEx; omega)
            obtain ⟨_, c_end, hExAb⟩ := abortSeg_safe_and_exec (maxTime := maxTime_L) (W_rem := 0)
              P G ansB c_ab hpcAb
              (hDataAb ▸ hRelEx.1.1) (hDataAb ▸ hRelEx.1.2.1)
              (hTcAb ▸ hTcEx) (by rw [hc0t] at htEx; omega)
            rw [dAb0.ramExec_eq, hExAb, simulateQ_pure]
            exact noMPrimHkdfFree_pure _
          · obtain ⟨⟨ans, hEnc⟩, hOutLenLe, _, hLoop'⟩ := hPost hOutNil
            rw [← hC0Eq, ← hC1Eq] at hLoop'
            have hMemEval : (out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot P.R₂.r)) ∈
                support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
                    P.R₂.handleP (stepFuel P.w P.R₂.tStep P.R₂.tStepK (CryptoVerification.E2E.RAM.bhGame S ℓ) gq)
                    snap2 (BitCodec.encode gq))) := by
              rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoadH htHDecl hHH_ansB,
                support_map, Set.mem_image]
              exact ⟨some (out_R, c_R_end), hMemR, rfl⟩
            have hNoLoop' : KindNoHkdfLoop S ℓ P.w P.nIO (ansBudgetSum ansM (keyIndAnsBudget S)) P.R₂ fuel' c0' c1'
                ⟨c_R_end.data, c_R_end.touched⟩ := by
              have h := hNoHNext (out_R, ⟨c_R_end.data, c_R_end.touched⟩) hMemEval
              rwa [← hC0Eq, ← hC1Eq] at h
            have hOLeq : c_ex.data.regs regOutLen = out_R.length := by
              have h := unpackWords_length (w := P.w) (by omega) c_ex.data.mem
                (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen)
              rw [hOutEq] at h; exact h.symm
            have hOutLenLeN1 : out_R.length ≤ P.nAns1 := le_trans hOutLenLe (hTightAns gq)
            have hContSpec := hCont ans out_R hEnc hOutLenLe
            have hPhEx : c_ex.data.regs (sSavePh fb3aJ0) = phIdx :=
              (hPresEx _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))).trans
                ((hFrH0 _ (by simp [sSavePh, sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fR, sysReg, Fin.ext_iff])).trans hPhReg)
            have hSOEx : c_ex.data.regs (sSaveOut fb3aJ0) = c_g.data.regs regAOut :=
              (hPresEx _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hSO
            have hSREx : c_ex.data.regs (sSaveRet fb3aJ0) = c_g.data.regs regRetIdx :=
              (hPresEx _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hSR
            have hSQLEx : c_ex.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length :=
              (hPresEx _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans hSQL
            have hSlot1Ex : unpackWords P.w c_ex.data.mem (fb3aR1QSlot P.w P.slotWords)
                (c_ex.data.regs (sSaveQLen fb3aJ0)) = BitCodec.encode gq := by
              rw [hSQLEx]
              refine (unpackWords_congr P.w (fb3aR1QSlot P.w P.slotWords) _ fun j _ => ?_).trans hSlot1H0
              exact hMemOutEx _ (Or.inr (by unfold fb3aR1QSlot fb3aSlot; omega))
            have hRet := r1GameRetSeg_det P G (maxTime := maxTime_L) c_ex (BitCodec.encode gq)
              phIdx hPh hpcEx hRelEx.1 hRelEx.2.1 hPhEx hSlot1Ex hOutB
              (by rw [hSOEx, hSQLEx, hOLeq]; exact hContSpec.1)
              (by rw [hSQLEx]; omega)
              (by rw [hSQLEx, hOLeq]
                  have := wordsFor_mono P.w (show (BitCodec.encode gq).length + out_R.length ≤ P.nIO + P.nAns1 by omega)
                  omega)
              (by rw [hSQLEx, hOLeq]; unfold Fits; omega)
              (by rw [hSQLEx, hOLeq]; rw [hc0t] at htEx; omega)
            have hNotAbort : ¬ (c_ex.data.regs regOutLen = 0 ∨ min P.nAns1 (2 ^ P.w - 1) < c_ex.data.regs regOutLen) := by
              rw [hOLeq]; rintro (h0 | hGt)
              · exact hOutNil (List.eq_nil_of_length_eq_zero h0)
              · omega
            simp only [hNotAbort, ↓reduceIte] at hRet
            obtain ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp, hOLDisp, hMemDisp,
              hFrDisp, _, hTcDisp, htDisp⟩ := hRet
            rw [hOutEq] at hOLDisp hMemDisp
            rw [dRet.ramExec_eq]
            have hDispOfEx : ∀ rg : Fin P.regs,
                rg ∉ ([regStage, regALen, regAOut, regOutPtr, regOutLen, regPaused, regRetIdx, regSrcB,
                  regCur, regTmp1, regTmp2, regTmp3] : List _) →
                c_disp.data.regs rg = c_ex.data.regs rg := hFrDisp
            have hDispPresG : ∀ rg : Fin P.regs,
                (rg = fbCapR1Mp ∨ rg = fbBhTot ∨ rg = fbKindCnt0 ∨ rg = fbKindCnt1 ∨
                 rg = regAdvSaveOut ∨ rg = regAdvSaveRet ∨ rg = regAdvSaveQLen ∨ rg = sFuel1 fb3aJ0 ∨
                 (∃ i : Fin P.R₁.r, rg = fR (embStage fb3aJ0 P.hr₁ i)) ∨
                 (∃ j : Fin P.r_A, rg = fA j)) →
                c_disp.data.regs rg = c_h0.data.regs rg := fun rg hrg => by
              have hNotMut : rg ∉ ([regStage, regALen, regAOut, regOutPtr, regOutLen, regPaused,
                  regRetIdx, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
                rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
                · simp [fbCapR1Mp, fR, sysReg, Fin.ext_iff]
                · simp [fbBhTot, fR, sysReg, Fin.ext_iff]
                · simp [fbKindCnt0, fR, sysReg, Fin.ext_iff]
                · simp [fbKindCnt1, fR, sysReg, Fin.ext_iff]
                · simp [regAdvSaveOut, fR, sysReg, Fin.ext_iff]
                · simp [regAdvSaveRet, fR, sysReg, Fin.ext_iff]
                · simp [regAdvSaveQLen, fR, sysReg, Fin.ext_iff]
                · simp [sFuel1, fR, sysReg, Fin.ext_iff]
                · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨(sysReg_ne_fR 5 (by decide) _).symm, (sysReg_ne_fR 11 (by decide) _).symm,
                    (sysReg_ne_fR 12 (by decide) _).symm, (sysReg_ne_fR 14 (by decide) _).symm,
                    (sysReg_ne_fR 15 (by decide) _).symm, (sysReg_ne_fR 21 (by decide) _).symm,
                    (sysReg_ne_fR 13 (by decide) _).symm, (sysReg_ne_fR 20 (by decide) _).symm,
                    (sysReg_ne_fR 19 (by decide) _).symm, (sysReg_ne_fR 16 (by decide) _).symm,
                    (sysReg_ne_fR 17 (by decide) _).symm, (sysReg_ne_fR 18 (by decide) _).symm⟩
                · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨(sysReg_ne_fA 5 (by decide) _).symm, (sysReg_ne_fA 11 (by decide) _).symm,
                    (sysReg_ne_fA 12 (by decide) _).symm, (sysReg_ne_fA 14 (by decide) _).symm,
                    (sysReg_ne_fA 15 (by decide) _).symm, (sysReg_ne_fA 21 (by decide) _).symm,
                    (sysReg_ne_fA 13 (by decide) _).symm, (sysReg_ne_fA 20 (by decide) _).symm,
                    (sysReg_ne_fA 19 (by decide) _).symm, (sysReg_ne_fA 16 (by decide) _).symm,
                    (sysReg_ne_fA 17 (by decide) _).symm, (sysReg_ne_fA 18 (by decide) _).symm⟩
              have hP2 : IsR2PreservedReg P rg := by
                rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))))))))))))
              exact (hDispOfEx rg hNotMut).trans (hPresEx rg hP2)
            have hPackLen : (packBits P.w (true :: (BitCodec.encode gq ++ out_R))).length =
                wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) := by
              rw [packBits_length (by omega)]; simp [Nat.add_comm]
            have hWriteOut : ∀ addr, (addr < bankSz P.w ∨ 2 * bankSz P.w ≤ addr) →
                writeWords c_ex.data.mem (c_ex.data.regs (sSaveOut fb3aJ0))
                  (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) addr = c_ex.data.mem addr := by
              intro addr hOut
              rw [hSOEx]
              exact writeWords_out _ _ _ _ (by rw [hPackLen]; rcases hOut with h | h <;> omega)
            exact hContSpec.2 ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH c_disp
              rfl hSt htHLe hcHLe hwHLe hLoop' hNoLoop' hFitsEnd hpcDisp hSysDisp hFitsDisp
              (hRetDisp.trans hSREx) hOLDisp
              ((hDispPresG _ (Or.inl rfl)).trans
                (hFrH0 _ (by simp [fbCapR1Mp, sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fR, sysReg, Fin.ext_iff])))
              ⟨(hDispOfEx fbCapR2Mp (by simp [fbCapR2Mp, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.1,
               (hDispOfEx fbCapRo (by simp [fbCapRo, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.1,
               (hDispOfEx fbCapSend (by simp [fbCapSend, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.2.1,
               (hDispOfEx fbCapRecv (by simp [fbCapRecv, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.2.2.1,
               (hDispOfEx fbCapOn (by simp [fbCapOn, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.2.2.2.1,
               (hDispOfEx fbCapTot (by simp [fbCapTot, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.2.2.2.2.1⟩
              ⟨(hDispPresG _ (Or.inr (Or.inl rfl))).trans hF'H0,
               (hDispPresG _ (Or.inr (Or.inr (Or.inl rfl)))).trans hC0'H0,
               (hDispPresG _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hC1'H0⟩
              (fun i => (hDispOfEx _ (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨(embR2_ne_sysAdv P 5 (by decide) i).symm, (embR2_ne_sysAdv P 11 (by decide) i).symm,
                  (embR2_ne_sysAdv P 12 (by decide) i).symm, (embR2_ne_sysAdv P 14 (by decide) i).symm,
                  (embR2_ne_sysAdv P 15 (by decide) i).symm, (embR2_ne_sysAdv P 21 (by decide) i).symm,
                  (embR2_ne_sysAdv P 13 (by decide) i).symm, (embR2_ne_sysAdv P 20 (by decide) i).symm,
                  (embR2_ne_sysAdv P 19 (by decide) i).symm, (embR2_ne_sysAdv P 16 (by decide) i).symm,
                  (embR2_ne_sysAdv P 17 (by decide) i).symm, (embR2_ne_sysAdv P 18 (by decide) i).symm⟩)).trans
                (hRelEx.2.2.2.2.2.2.2.2.2.1 i))
              (fun u hu => by
                rw [hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)),
                  hWriteOut _ (Or.inr (by omega))]
                exact hRelEx.2.2.2.2.2.2.2.2.2.2 u hu)
              (fun i => (hDispPresG _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))))))).trans
                (hFrH0 _ (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨(embR1_ne_guardAdv P 19 (by decide) (by decide) i).symm,
                    (embR1_ne_guardAdv P 20 (by decide) (by decide) i).symm,
                    (embR1_ne_guardAdv P 22 (by decide) (by decide) i).symm,
                    (embR1_ne_guardAdv P 48 (by decide) (by decide) i).symm,
                    (embR1_ne_guardAdv P 49 (by decide) (by decide) i).symm,
                    (embR1_ne_guardAdv P 50 (by decide) (by decide) i).symm,
                    (sysReg_ne_fR 14 (by decide) _).symm, (sysReg_ne_fR 15 (by decide) _).symm,
                    (sysReg_ne_fR 5 (by decide) _).symm, (sysReg_ne_fR 21 (by decide) _).symm,
                    (sysReg_ne_fR 20 (by decide) _).symm, (sysReg_ne_fR 3 (by decide) _).symm,
                    (sysReg_ne_fR 19 (by decide) _).symm, (sysReg_ne_fR 16 (by decide) _).symm,
                    (sysReg_ne_fR 17 (by decide) _).symm, (sysReg_ne_fR 18 (by decide) _).symm⟩)))
              (fun u hu => by
                rw [hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)), hSOEx]
                unfold writeWords
                split_ifs with hIn
                · rfl
                · exact (hMemOutEx _ (Or.inl (by omega))).trans (hMemLoH0 _ (by omega)))
              (fun addr haddr => by
                rw [hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)),
                  hWriteOut _ (Or.inl haddr)]
                exact (hMemOutEx _ (Or.inl (by omega))).trans (hMemLoH0 _ (by omega)))
              (fun u hu => by
                rw [hMemDisp _ (Or.inl (by unfold fb3aAdvQSlot fb3aR1AnsSlot fb3aSlot; omega)),
                  hWriteOut _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; omega))]
                exact (hMemOutEx _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; omega))).trans (hMemAdvH0 u hu))
              (fun rg hrg => by
                rcases hrg with rfl | rfl | rfl | rfl | ⟨j, rfl⟩
                · exact (hDispPresG _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans
                    (hFrH0 _ (by simp [regAdvSaveOut, sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fR, sysReg, Fin.ext_iff]))
                · exact (hDispPresG _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans
                    (hFrH0 _ (by simp [regAdvSaveRet, sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fR, sysReg, Fin.ext_iff]))
                · exact (hDispPresG _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans
                    (hFrH0 _ (by simp [regAdvSaveQLen, sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fR, sysReg, Fin.ext_iff]))
                · exact (hDispPresG _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))).trans
                    (hFrH0 _ (by simp [sFuel1, sSaveOut, sSaveRet, sSaveQLen, fbBhTot, fbKindCnt0, fbKindCnt1, fR, sysReg, Fin.ext_iff]))
                · exact (hDispPresG _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))))))))).trans
                    (hFrH0 _ (by
                      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                      exact ⟨(fR_ne_fA _ _).symm, (fR_ne_fA _ _).symm, (fR_ne_fA _ _).symm,
                        (fR_ne_fA _ _).symm, (fR_ne_fA _ _).symm, (fR_ne_fA _ _).symm,
                        (sysReg_ne_fA 14 (by decide) _).symm, (sysReg_ne_fA 15 (by decide) _).symm,
                        (sysReg_ne_fA 5 (by decide) _).symm, (sysReg_ne_fA 21 (by decide) _).symm,
                        (sysReg_ne_fA 20 (by decide) _).symm, (sysReg_ne_fA 3 (by decide) _).symm,
                        (sysReg_ne_fA 19 (by decide) _).symm, (sysReg_ne_fA 16 (by decide) _).symm,
                        (sysReg_ne_fA 17 (by decide) _).symm, (sysReg_ne_fA 18 (by decide) _).symm⟩)))
              (fun a ha => (hTcDisp a ha).elim (hTcEx a) id)
              (by rw [hSQLEx, hOLeq] at htDisp; rw [hc0t] at htEx; omega)
              hCapExLe

set_option maxHeartbeats 1600000 in
/-- `NoMPrimHkdfFree` phase lifting for Bank-1 `relocCallUnit2` (`r1InitSeg`, `r1HandleSeg`,
`r1FinSeg`) when `R₁` emits `0` `MPrimGA` queries (`hZeroMpR1`). -/
theorem fb3aR1Phase_noHkdf {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansM : (MPrimGA ℓ Pt).Domain → ℕ)
    (hAnsMLe : ∀ mp, ansM mp ≤ mprimAnsBudget ℓ mp)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40_R2 : P.R₂.handleP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hSlot : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    {p_R1 : RAMProgram P.R₁.r} {phIdx basePC exitPC : ℕ}
    (hPh : phIdx < 3)
    (hDispTgt : ([P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp][phIdx]'hPh) =
      relocCallDispPC2 basePC p_R1)
    (hLen40_R1 : p_R1.length < 2 ^ 40)
    (hProg : ProgAt P.prog basePC
      (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
        (bankSz P.w) (bankSz P.w) basePC (P.r1QPC + 6 * phIdx) exitPC P.abortPC p_R1))
    {maxTime_R1 Q_R1 S_R1 maxTime_L : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop} :
    ∀ {fuel c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
      {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
      {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs},
      ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 Q_R1 S_R1
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1 →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
        p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) fuel c_R1 →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)))
          (ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 c_R1))
        (fun t => liftPred (clsPredTwoSum 0) t = true) 0 →
      RAMDataFits P.w c_R1.data →
      RAMDataFits P.w snap2.data →
      KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R2_rem c_R2_rem W_R2_rem snap2 →
      KindNoHkdfLoop S ℓ P.w P.nIO (ansBudgetSum ansM (keyIndAnsBudget S)) P.R₂ fuel_bh c0 c1 snap2 →
      FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L →
      c_L.pc = basePC + callOff2 p_R1 c_R1.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + 2 * (maxTime_R1 - c_R1.time) + fb3aStepGlueR1Mp * c_R1_mp +
        fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh + 22 * P.nIO +
        2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 120 ≤ maxTime_L →
      (∀ (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs)
         (c_R1_mp_ex : ℕ) (snap2_ex : RAMSnapshot P.R₂.r) (caps_ex : SixCaps)
         (fuel_ex c0_ex c1_ex T_R2_ex c_R2_ex W_R2_ex : ℕ),
        c_ex.pc = exitPC →
        post_R1 out_R1 ⟨c_R1_end.data, c_R1_end.touched⟩ →
        RAMDataFits P.w c_R1_end.data →
        RAMDataFits P.w snap2_ex.data →
        KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_ex c0_ex c1_ex
          T_R2_ex c_R2_ex W_R2_ex snap2_ex →
        KindNoHkdfLoop S ℓ P.w P.nIO (ansBudgetSum ansM (keyIndAnsBudget S)) P.R₂ fuel_ex c0_ex c1_ex snap2_ex →
        FB3AR1Rel P c_R1_mp_ex snap2_ex caps_ex fuel_ex c0_ex c1_ex c_R1_end c_ex →
        unpackWords P.w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out_R1 →
        (bankSz P.w ≤ c_ex.data.regs regAPtr ∧
          c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ 2 * bankSz P.w) →
        c_R1.time ≤ c_R1_end.time →
        c_R1_end.time ≤ maxTime_R1 →
        c_R1_mp_ex ≤ c_R1_mp →
        fuel_ex ≤ fuel_bh →
        T_R2_ex ≤ T_R2_rem → c_R2_ex ≤ c_R2_rem → W_R2_ex ≤ W_R2_rem →
        caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
        c_ex.time ≤ c_L.time + 2 * (c_R1_end.time - c_R1.time) +
          fb3aStepGlueR1Mp * (c_R1_mp - c_R1_mp_ex) +
          fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - fuel_ex) +
          2 * (T_R2_rem - T_R2_ex) + 12 * (c_R2_rem - c_R2_ex) +
          140 * (caps.2.2.2.2.2 - caps_ex.2.2.2.2.2) + 6 →
        (∀ a ∈ c_ex.touched, a < 4 * bankSz P.w) →
        (∀ addr < bankSz P.w, c_ex.data.mem addr = c_L.data.mem addr) →
        (∀ u < P.slotWords, c_ex.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
          c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) →
        (∀ rg, IsR1PreservedReg P rg → c_ex.data.regs rg = c_L.data.regs rg) →
        NoMPrimHkdfFree
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum ansM (keyIndAnsBudget S)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_ex))) →
      NoMPrimHkdfFree
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum ansM (keyIndAnsBudget S)))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L))
  | 0, _, _, _, _, _, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel + 1, c_R1_mp, snap2, caps, fuel_bh, c0, c1, T_R2_rem, c_R2_rem, W_R2_rem, c_R1, c_L,
      hHalts, hCanon, hZeroMp, hFitsR, hFitsSnap, hLoop, hNoLoop, hRel, hpcL, hTcL, hTime, hExit => by
      let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
      let ansW1 : W₁.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
      let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
        ansBudgetSum ansM (keyIndAnsBudget S)
      have hTcSub : ∀ {t : Finset ℕ},
          t ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) →
          ∀ a ∈ t, a < 4 * bankSz P.w := fun ht a ha => by
        rcases Finset.mem_union.1 (ht ha) with h0 | h1
        · exact hTcL a h0
        · rw [Finset.mem_Ico] at h1; omega
      have hStep := fb3aR1_step (S := S) (ℓ := ℓ) (Pt := Pt) P G (keyIndAnsBudget S) p_R1 phIdx basePC
        exitPC hPh hDispTgt hLen40_R1 hProg (maxTime_L := maxTime_L) hHalts hCanon hFitsR hRel hpcL (by omega)
      cases hStep with
      | detStep c_R1' c_L' hExecR dNQ hH' hC' hF' hRel' hpc' ht' htR hTc' hMLo' hMS0' hPr' =>
          rw [dNQ.ramExec_eq]
          rw [hExecR] at hZeroMp
          exact fb3aR1Phase_noHkdf P G ansM hAnsMLe S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit hTightAns hSlot
            hPh hDispTgt hLen40_R1 hProg hH' hC' hZeroMp hF' hFitsSnap hLoop hNoLoop hRel' hpc'
            (hTcSub hTc') (by omega)
            fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h5n h6 h7 h8 h9a h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
              hExit out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h5n h6 h7 h8 (by omega) h9 h10 h11 h12 h13 h14 h15 (by omega) h17
                (fun a ha => (h18 a ha).trans (hMLo' a ha))
                (fun u hu => (h19 u hu).trans (hMS0' u hu))
                (fun rg hP => (h20 rg hP).trans (hPr' rg hP))
      | randStep d s nextR1 nextL hpL hRegS hFitS hTimeL hNextLDef hExecR _ hBr =>
          rw [simulateQ_ramExec_rand' (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansB := ansB)
            P.w maxTime_L c_L hpL hRegS hTimeL hFitS]
          refine (noMPrimHkdfFree_query_bind_iff _ _).2 fun v => ?_
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htR, hTc', hMLo', hMS0', hPr'⟩ := hBr v
          rw [← hNextLDef v]
          have hZeroV : IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := W₁) ansW1)
                (ramExec (spec := W₁) P.w p_R1 maxTime_R1 (nextR1 v)))
              (fun t => liftPred (clsPredTwoSum 0) t = true) 0 := by
            have h0 := hZeroMp
            rw [hExecR, simulateQ_bind, simulateQ_spec_query] at h0
            simp only [restrictAnsAt] at h0
            have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).2 v
            have hF0 : liftPred (clsPredTwoSum 0)
                (Sum.inl (c_R1.data.regs s) : (unifSpec + MainSecurity.specAnsAt W₁ ansW1).Domain) = false := rfl
            rw [hF0] at h1; simpa using h1
          exact fb3aR1Phase_noHkdf P G ansM hAnsMLe S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit hTightAns hSlot
            hPh hDispTgt hLen40_R1 hProg hH' hC' hZeroV hF' hFitsSnap hLoop hNoLoop hRel' hpc'
            (hTcSub hTc') (by omega)
            fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h5n h6 h7 h8 h9a h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
              hExit out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h5n h6 h7 h8 (by omega) h9 h10 h11 h12 h13 h14 h15 (by omega) h17
                (fun a ha => (h18 a ha).trans (hMLo' a ha))
                (fun u hu => (h19 u hu).trans (hMS0' u hu))
                (fun rg hP => (h20 rg hP).trans (hPr' rg hP))
      | haltExit out_R1 c_R1_end c_ex _ dNQ hPost hFEnd hRelEnd hpcEx hOutEq hOutB htEx htR
          hTcEx hMLoEx hMS0Ex hPrEx =>
          rw [dNQ.ramExec_eq]
          exact hExit out_R1 c_R1_end c_ex c_R1_mp snap2 caps fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem
            hpcEx hPost hFEnd hFitsSnap hLoop hNoLoop hRelEnd hOutEq hOutB (by omega) htR.2 le_rfl
            le_rfl le_rfl le_rfl le_rfl le_rfl (by omega) (hTcSub hTcEx) hMLoEx hMS0Ex hPrEx
      | mprimAbort mp rem ptr len outR outLen c_ab _ hpR hpreR hFitsInR hDecR _ _ _ _ _ =>
          exfalso
          have hRaw := fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR
          rw [hRaw, simulateQ_bind, simulateQ_spec_query] at hZeroMp
          simp only [restrictAnsAt, bind_map_left] at hZeroMp
          have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hZeroMp).1
          rcases h1 with hF | hPos
          · exact hF rfl
          · omega
      | mprimStep mp rem ptr len outR outLen _ _ _ _ _ hpR hpreR hFitsInR hDecR _ _ _ _ _ _ _ =>
          exfalso
          have hRaw := fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR
          rw [hRaw, simulateQ_bind, simulateQ_spec_query] at hZeroMp
          simp only [restrictAnsAt, bind_map_left] at hZeroMp
          have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hZeroMp).1
          rcases h1 with hF | hPos
          · exact hF rfl
          · omega
      | gameQuery gq rem ptr len outR outLen k hk c_g hpR hpreR hFitsInR hDecR hGqLen dToG hpcG
          hSysG hFitsG hCapsG hEmb2G hMem2G hEmb1G hMem1G hMemLoG hMemS0G hPresG hUnpG hSrcBG hRetG
          hPhG hTcG htG hSite hRetAns =>
          rw [dToG.ramExec_eq]
          exact fb3aR2Handle_roundtrip_noHkdf P G ansM hAnsMLe S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit
            hTightAns hSlot c_g gq phIdx hPh hpcG hSysG hFitsG hFitsSnap hPhG
            ⟨hCapsG.2.1, hCapsG.2.2.1, hCapsG.2.2.2.1, hCapsG.2.2.2.2.1, hCapsG.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.1⟩
            ⟨hCapsG.2.2.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.2.2.2⟩
            hEmb2G hMem2G hUnpG hGqLen hSrcBG (hTcSub hTcG) hLoop hNoLoop (by omega)
            fun ans out_R hEnc hOutLenLe => by
              obtain ⟨hF1, hF2R, htR, hDstB, hH', hC', hFR', hDispFn⟩ := hRetAns ans out_R hEnc hOutLenLe
              refine ⟨hDstB, fun snap2' caps_ex fuel' c0' c1' tH cH wH c_disp hFuelEq _ htHLe hcHLe hwHLe
                  hLoop' hNoLoop' hFitsSnap' hpcDisp hSysDisp hFitsDisp hRetDisp hOLDisp hCap1Disp
                  hCapsDisp hBhDisp hEmb2Disp hMem2Disp hEmb1Disp hMem1Disp hMemLoDisp hMemS0Disp
                  hPresDisp hTcDisp htDisp hCapExLe => ?_⟩
              have hBitsEq : BitCodec.encode (⟨.inr gq, ans⟩ :
                  Σ q' : W₁.Domain, W₁.Range q') = true :: (BitCodec.encode gq ++ out_R) := by
                change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = _; rw [hEnc]
              have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh =
                  fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
                rw [hFuelEq]; unfold fb3aStepGlueBh; ring
              have hShortW1 : ShortAnsAt W₁ ansW1 (.inr gq) ans := by
                change (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')).length ≤
                  (BitCodec.encode (Sum.inr gq : W₁.Domain)).length + ansW1 (.inr gq)
                rw [hBitsEq]
                change (true :: (BitCodec.encode gq ++ out_R)).length ≤
                  (true :: BitCodec.encode gq).length + bhAnsBudgetTight S ℓ gq
                simp; omega
              have hZeroNext : IsQueryBoundP
                  (simulateQ (restrictAnsAt (spec := W₁) ansW1)
                    (ramExec (spec := W₁) P.w p_R1 maxTime_R1
                      { pc := c_R1.pc + 1
                        data := ⟨Function.update c_R1.data.regs outLen
                            (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')).length,
                          writeWords c_R1.data.mem (c_R1.data.regs outR)
                            (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')))⟩
                        time := c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) +
                          (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length
                        queries := c_R1.queries + 1
                        touched := c_R1.touched ∪
                          Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) ∪
                          Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR +
                            (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length) }))
                  (fun t => liftPred (clsPredTwoSum 0) t = true) 0 := by
                have h0 := hZeroMp
                rw [fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR,
                  simulateQ_bind, simulateQ_spec_query] at h0
                simp only [restrictAnsAt, bind_map_left] at h0
                have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).2 ⟨ans, hShortW1⟩
                have hCond : Fits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')).length ∧
                    Fits P.w (c_R1.data.regs outR +
                      (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length) ∧
                    c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) +
                      (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length ≤ maxTime_R1 :=
                  ⟨hF1, hF2R, htR.2⟩
                simp only [liftPred, clsPredTwoSum, Bool.false_eq_true, ↓reduceIte, hCond, and_self] at h1
                exact h1
              obtain ⟨c_n, dBin, hpcN, hRelN, htcN, htN, hMemLoN, hMemS0N, hPresN⟩ :=
                hDispFn snap2' caps_ex fuel' c0' c1' c_disp
                  (hDispTgt ▸ hpcDisp) hSysDisp hFitsDisp (hRetDisp.trans hRetG)
                  (hOLDisp.trans (congrArg List.length hBitsEq.symm))
                  (hCap1Disp.trans hCapsG.1) hCapsDisp hBhDisp hEmb2Disp hMem2Disp
                  (fun i => (hEmb1Disp i).trans (hEmb1G i))
                  (fun u hu => by rw [hMem1Disp u hu, ← hBitsEq])
                  (fun addr haddr => (hMemLoDisp addr haddr).trans (hMemLoG addr haddr))
                  (fun u hu => (hMemS0Disp u hu).trans (hMemS0G u hu))
                  (fun rg hPr => (hPresDisp rg hPr).trans (hPresG rg hPr))
                  (by omega)
              rw [dBin.ramExec_eq]
              exact fb3aR1Phase_noHkdf P G ansM hAnsMLe S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit hTightAns hSlot
                hPh hDispTgt hLen40_R1 hProg hH' hC' hZeroNext hFR' hFitsSnap' hLoop' hNoLoop' hRelN hpcN
                (htcN ▸ hTcDisp) (by omega)
                fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    h1 h2 h3 h4 h5 h5n h6 h7 h8 h9a h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 => by
                  have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) =
                      fb3aStepGlueBh P.nIO P.nAns1 * (fuel' - f_ex) + (44 * P.nIO + 22 * P.nAns1 + 200) := by
                    have : fuel_bh - f_ex = (fuel' - f_ex) + 1 := by omega
                    rw [this, Nat.mul_succ]; unfold fb3aStepGlueBh; ring
                  exact hExit out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    h1 h2 h3 h4 h5 h5n h6 h7 h8 (by omega) h9 h10 (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) h17
                    (fun a ha => (h18 a ha).trans (hMemLoN a ha))
                    (fun u hu => (h19 u hu).trans (hMemS0N u hu))
                    (fun rg hP => (h20 rg hP).trans (hPresN rg hP))

set_option maxHeartbeats 1600000 in
/-- `NoMPrimHkdfFree` Bank-0 adversary loop simulation (`advSeg`), discharging both `haltExit`
(`advHaltSeg → r1FinSeg → r1HaltSeg → r2FinSeg → finalHaltSeg`) and `queryExit`
(`advQSeg → r1HandleSeg → advQRetSeg → advDisp`) when `R₁` forbids `MPrimGA` queries. -/
theorem fb3aAdvLoop_noHkdf {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansM : (MPrimGA ℓ Pt).Domain → ℕ)
    (hAnsMLe : ∀ mp, ansM mp ≤ mprimAnsBudget ℓ mp)
    (ans0 : G_in.Domain → ℕ) (hAns0Le : ∀ gq, ans0 gq ≤ P.nAns0)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (hOnlyBhHandle : ∀ (qRem' : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot P.R₁.r) (gq : G_in.Domain),
      S1.Inv_loop (qRem' + 1) rem snap → 0 < rem (S1.kindOf gq) → (BitCodec.encode gq).length ≤ P.n0 →
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq)
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) snap (BitCodec.encode gq))
    (hOnlyBhFin : ∀ (qRem : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot P.R₁.r) (bOut : Bool),
      S1.Inv_loop qRem rem snap →
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        P.R₁.finishP P.R₁.tFin
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) snap (BitCodec.encode bOut))
    (hNE_W1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)))
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    (hLenA : P.p_A.length < 2 ^ P.w)
    (hLen40_R1H : P.R₁.handleP.length < 2 ^ 40)
    (hLen40_R1F : P.R₁.finishP.length < 2 ^ 40)
    (hLen40_R2H : P.R₂.handleP.length < 2 ^ 40)
    (hLen40_R2F : P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hLen0Fit : P.n0 + P.nAns0 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    (hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    {T_A Q_A S_A maxTime_L : ℕ} :
    ∀ {fuel_A c_R1_mp : ℕ} {rem : Fin S1.K → ℕ}
      {snap1 : RAMSnapshot P.R₁.r} {snap2 : RAMSnapshot P.R₂.r}
      {caps : SixCaps} {fuel_bh c0 c1 qFuel1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
      {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs},
      ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A →
      ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A ans0 fuel_A c_A →
      (∀ k : Fin S1.K, IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_in) ans0)
          (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      RAMDataFits P.w c_A.data →
      RAMDataFits P.w snap1.data →
      RAMDataFits P.w snap2.data →
      S1.Inv_loop qFuel1 rem snap1 →
      KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R2_rem c_R2_rem W_R2_rem snap2 →
      KindNoHkdfLoop S ℓ P.w P.nIO (ansBudgetSum ansM (keyIndAnsBudget S)) P.R₂ fuel_bh c0 c1 snap2 →
      FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L →
      c_L.pc = P.advBasePC + c_A.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + (T_A - c_A.time) + fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel1 +
        2 * ((∑ k : Fin S1.K, rem k * S1.stepMax k) + P.R₁.tFin) +
        fb3aStepGlueR1Mp * c_R1_mp + fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh +
        22 * P.nIO + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 240 ≤ maxTime_L →
      NoMPrimHkdfFree
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum ansM (keyIndAnsBudget S)))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _, _, _ =>
      False.elim hHalts
  | fuel_A + 1, c_R1_mp, rem, snap1, snap2, caps, fuel_bh, c0, c1, qFuel1, T_R2_rem, c_R2_rem,
      W_R2_rem, c_A, c_L, hHalts, hCanon, hKindBnd, hFitsA, hFitsS1, hFitsS2, hInv1, hLoop2,
      hNoLoop2, hRel, hpcL, hTcL, hTime => by
      let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
      let ansW1 : W₁.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
      let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
        ansBudgetSum ansM (keyIndAnsBudget S)
      have hBkGe := G.bank_ge_32
      have hTcSub : ∀ {t : Finset ℕ},
          t ⊆ c_L.touched ∪ Finset.Ico 0 (bankSz P.w) → ∀ a ∈ t, a < 4 * bankSz P.w :=
        fun ht a ha => by
          rcases Finset.mem_union.1 (ht ha) with h0 | h1
          · exact hTcL a h0
          · rw [Finset.mem_Ico] at h1; omega
      have hStep := fb3aAdv_step (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt) P G
        (keyIndAnsBudget S) ans0 hDecEncG hLenA (maxTime_L := maxTime_L) hHalts hCanon hFitsA hRel hpcL (by omega)
      cases hStep with
      | detStep c_A' c_L' hExecA dNQ hH' hC' hF' hRel' hpc' ht' htA hTc' =>
          rw [dNQ.ramExec_eq]
          exact fb3aAdvLoop_noHkdf P G ansM hAnsMLe ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1 hOnlyBhHandle
            hOnlyBhFin hNE_W1 hDecEncG hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit
            hLenFit hLen0Fit hTightAns hSlot0 hSlot1 hH' hC'
            (fun k => by rw [← hExecA]; exact hKindBnd k) hF' hFitsS1 hFitsS2
            hInv1 hLoop2 hNoLoop2 hRel' hpc' (hTcSub hTc') (by omega)
      | randStep d s nextA nextL hpL hRegS hFitS hTimeL hNextLDef hExecA _ hBr =>
          rw [simulateQ_ramExec_rand' (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansB := ansB)
            P.w maxTime_L c_L hpL hRegS hTimeL hFitS]
          refine (noMPrimHkdfFree_query_bind_iff _ _).2 fun v => ?_
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htA, hTc'⟩ := hBr v
          have hKindV : ∀ k : Fin S1.K, IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := G_in) ans0)
                (ramExec (spec := G_in) P.w P.p_A T_A (nextA v)))
              (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := by
            intro k
            have hk0 := hKindBnd k
            rw [hExecA, simulateQ_bind, simulateQ_spec_query] at hk0
            have hF0 : liftPred (fun gq => decide (S1.kindOf gq = k))
                (Sum.inl (c_A.data.regs s) : (unifSpec + MainSecurity.specAnsAt G_in ans0).Domain) = false := rfl
            have hk0' : IsQueryBoundP
                ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in ans0)
                  (.inl (c_A.data.regs s))) : OracleComp _ _) >>= fun u =>
                  simulateQ (restrictAnsAt (spec := G_in) ans0)
                    (ramExec (spec := G_in) P.w P.p_A T_A (nextA u)))
                (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := by
              simpa [restrictAnsAt] using hk0
            have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk0').2 v
            rw [hF0] at hqb; simpa using hqb
          rw [← hNextLDef v]
          exact fb3aAdvLoop_noHkdf P G ansM hAnsMLe ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1 hOnlyBhHandle
            hOnlyBhFin hNE_W1 hDecEncG hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit
            hLenFit hLen0Fit hTightAns hSlot0 hSlot1 hH' hC' hKindV hF' hFitsS1 hFitsS2 hInv1
            hLoop2 hNoLoop2 hRel' hpc' (fun a ha => hTcL a (hTc' ha)) (by omega)
      | haltExit out_A y c_A_end c_h _ hDecY dToH hpcH hRelH hOutEq hAPtrLt htH htcH =>
          rw [dToH.ramExec_eq]
          obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1pc, hc1t, _, hc1r, hMem1F0, hMemOutF0, _,
            hFrF0, _, hTcF0, htF0⟩ :=
            advHaltSeg_det P G (maxTime := maxTime_L) snap1 c_h hpcH hRelH.1
              hRelH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
          rw [hOutEq, hDecY false] at hLoadF0
          obtain ⟨hFinSup, hFinCan⟩ := S1.hFin qFuel1 rem snap1 y hInv1
          have hFinH : ramRunHaltsAt W₁ P.w P.R₁.finishP P.R₁.tFin S1.qFin (bankSz P.w) ansW1
              (fun s => ∀ a ∈ s, a < bankSz P.w)
              (fun out σ => (∀ a ∈ σ.touched, a < S_R1) ∧ ∃ b tail, BitCodec.decode (α := Bool) out = some (b, tail))
              P.R₁.tFin c1_fin0 :=
            np_ramRunHaltsAt_iff.mpr (np_ramRunHaltsAt_of_phaseSupport hNE_W1 hLoadF0
              (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSR1Le) fun o ho => by
                obtain ⟨out, c, rfl, ht, hq, htc, hdec⟩ := hFinSup o ho
                exact ⟨out, c, rfl, ht, hq, htc, hdec⟩)
          have hZeroFin := fb3aIsQueryBoundP_zero_mp_of_onlyBh hFinH
            (hOnlyBhFin qFuel1 rem snap1 y hInv1 c1_fin0 hLoadF0)
            (ramDataFits_ramLoad hFitsS1 hLoadF0)
          have hRelF0 : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c1_fin0 c_f0 :=
            ⟨hRelH.1.of_eq
               (hFrF0 _ (sysReg_ne_fR 0 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
               (hFrF0 _ (sysReg_ne_fR 1 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
               (hFrF0 _ (sysReg_ne_fR 2 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
               (hFrF0 _ (sysReg_ne_fR 4 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
               (hFrF0 _ (by simp [sBank, sBit, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm)
               (hFrF0 _ (by simp [fbMaxKiLen, sBit, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm),
             dAdvH.preserves_ramDataFits hRelH.2.1,
             (hFrF0 _ (by simp [sBit, fb3aJ0, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hRelH.2.2.1,
             (hFrF0 _ (by simp [sBit, fb3aJ0, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hRelH.2.2.2.1,
             (hFrF0 _ (by simp [sBit, fb3aJ0, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hRelH.2.2.2.2.1,
             (hFrF0 _ (by simp [sBit, fb3aJ0, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hRelH.2.2.2.2.2.1,
             (hFrF0 _ (by simp [sBit, fb3aJ0, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hRelH.2.2.2.2.2.2.1,
             (hFrF0 _ (by simp [sBit, fb3aJ0, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hRelH.2.2.2.2.2.2.2.1,
             (hFrF0 _ (by simp [sBit, fb3aJ0, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hRelH.2.2.2.2.2.2.2.2.1,
             (hFrF0 _ (by simp [sBit, fb3aJ0, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hRelH.2.2.2.2.2.2.2.2.2.1,
             (hFrF0 _ (by simp [sBit, fb3aJ0, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hRelH.2.2.2.2.2.2.2.2.2.2.1,
             (hFrF0 _ (by simp [sBit, fb3aJ0, fR, Fin.ext_iff]) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hRelH.2.2.2.2.2.2.2.2.2.2.2.1,
             fun i => (hFrF0 _ (by simp [embStage, sBit, fb3aJ1, fb3aJ0, fR, Fin.ext_iff]; omega) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans (hRelH.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
             fun u hu => by rw [hMemOutF0 _ (Or.inr (by omega))]; exact hRelH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
             fun i => (hFrF0 _ (by simp [embStage, sBit, fb3aJ0, fR, Fin.ext_iff]; omega) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans ((hRelH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).trans (congrFun hc1r i).symm),
             hMem1F0⟩
          have hTcF0' : ∀ a ∈ c_f0.touched, a < 4 * bankSz P.w := fun a ha => by
            have ha1 := hTcF0 ha
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha1
            rcases ha1 with (rfl | haH) | (rfl | rfl)
            · omega
            · exact hTcL a (htcH ▸ haH)
            · omega
            · omega
          obtain ⟨_, _, _, _, _, _, _, _, _, hR1FinP, _⟩ := P.prog_segments
          rw [dAdvH.ramExec_eq]
          exact fb3aR1Phase_noHkdf P G ansM hAnsMLe S_R2 hSR2Le hLen40_R2H hnKiFit hLenFit hTightAns
            hSlot1 (phIdx := 2) (by decide) rfl hLen40_R1F hR1FinP hFinH (hFinCan c1_fin0 hLoadF0)
            hZeroFin (ramDataFits_ramLoad hFitsS1 hLoadF0) hFitsS2 hLoop2 hNoLoop2 hRelF0
            (by rw [hpcF0, hc1pc, callOff2_zero, Nat.add_zero]) hTcF0'
            (by rw [hc1t]; omega)
            fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                hpcEx _ _ hFS2Ex hLoopEx hNoLoopEx hRelEx _ hOutB _ htR1End hcMpLe hfLe hT2Le hc2Le hW2Le
                hCapLe htEx hTcEx _ _ _ => by
              exact fb3aR2Fin_roundtrip_noHkdf P G ansM hAnsMLe S_R2 hSR2Le hLen40_R2F hnKiFit
                c_ex hpcEx hRelEx.1 hRelEx.2.1 hFS2Ex
                ⟨hRelEx.2.2.2.1, hRelEx.2.2.2.2.1, hRelEx.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.1,
                 hRelEx.2.2.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.2.2.1⟩
                hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.1 hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                (by omega) hTcEx hLoopEx hNoLoopEx (by
                  have hSubMp : fb3aStepGlueR1Mp * (c_R1_mp - c_mp_ex) + fb3aStepGlueR1Mp * c_mp_ex =
                      fb3aStepGlueR1Mp * c_R1_mp := by rw [← Nat.mul_add, Nat.sub_add_cancel hcMpLe]
                  have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) +
                      fb3aStepGlueBh P.nIO P.nAns1 * f_ex =
                      fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
                  rw [hc1t] at htEx; omega)
      | queryExit gq rem0 ptr len outR outLen k hk c_q hpA hpreA hFitsInA hDecA hGqLen dToQ hpcQ
          hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ htQ htcQ hRetAns =>
          rw [dToQ.ramExec_eq]
          cases qFuel1 with
          | zero =>
              obtain ⟨c_ab, dAb, hpcAb, hDataAb, hTcAb, htAb⟩ :=
                advQSeg_abort_zero P (maxTime := maxTime_L) c_q hpcQ hRelQ.1
                  hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
              obtain ⟨_, c_end, hExAb⟩ := abortSeg_safe_and_exec (maxTime := maxTime_L) (W_rem := 0)
                P G ansB c_ab hpcAb (hDataAb ▸ hRelQ.1.1) (hDataAb ▸ hRelQ.1.2.1)
                (fun a ha => hTcL a (htcQ ▸ hTcAb ▸ ha)) (by omega)
              rw [dAb.ramExec_eq, hExAb, simulateQ_pure]
              exact noMPrimHkdfFree_pure _
          | succ qFuel' =>
              have hGlueASplit : fb3aStepGlueA P.n0 P.nAns0 P.w * (qFuel' + 1) =
                  fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel' +
                    (42 * P.n0 + 21 * (P.n0 + P.nAns0) + 2 * P.w + 50) := by
                unfold fb3aStepGlueA; ring
              have hSlotGq : wordsFor P.w (c_q.data.regs regALen) + 1 ≤ P.slotWords := by
                rw [hLenQ]; exact le_trans (Nat.add_le_add_right (wordsFor_mono P.w hGqLen) 1) hSlot0
              have hAdvQ := advQSeg_det P G (maxTime := maxTime_L) snap1 c_q hpcQ hRelQ.1 hRelQ.2.1
                hSrcBank hSlotGq hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hLenQ]; omega)
              rw [hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.1] at hAdvQ
              simp only [Nat.succ_ne_zero, ↓reduceIte] at hAdvQ
              obtain ⟨c1_load, c_h0, hLoad1, dAdvQ, hpcH0, hc1pc, hc1t, _, hc1r, hSysH0, hFitsH0,
                hFuelH0, hSOH0, hSRH0, hSQLH0, hSlot0H0, hMem1H0, hMemLoH0, hMem2H0, hFrH0, _,
                hTcH0, htH0⟩ := hAdvQ
              rw [hUnpQ] at hLoad1 hSlot0H0
              rw [hLenQ] at hSQLH0 htH0 hSlot0H0
              rw [hAOutQ] at hSOH0; rw [hRetQ] at hSRH0
              have hRawA := fb3aRamExec_query_raw (spec := G_in) P.w T_A c_A hpA hpreA hFitsInA hDecA
              have hKindPos : 0 < rem (S1.kindOf gq) := by
                have hk0 := hKindBnd (S1.kindOf gq)
                rw [hRawA, simulateQ_bind, simulateQ_spec_query] at hk0
                simp only [restrictAnsAt, bind_map_left] at hk0
                have hTrue : liftPred (fun t => decide (S1.kindOf t = S1.kindOf gq))
                    (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in ans0).Domain) = true := by
                  simp [liftPred]
                have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk0).1
                rcases h1 with hF | hPos
                · exact False.elim (hF hTrue)
                · exact hPos
              let rem' := Function.update rem (S1.kindOf gq) (rem (S1.kindOf gq) - 1)
              have hSumDec := fb3aSumUpdate_add rem S1.stepMax (S1.kindOf gq) hKindPos
              have hStepMaxLe := S1.hStepLe gq hGqLen
              obtain ⟨hHdlSup, hHdlCan⟩ := S1.hHandle qFuel' rem snap1 gq hInv1 hKindPos hGqLen
              let tH_R1 := stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq
              have hHdlH : ramRunHaltsAt W₁ P.w P.R₁.handleP tH_R1 (S1.qKind (S1.kindOf gq))
                  (bankSz P.w) ansW1 (fun s => ∀ a ∈ s, a < bankSz P.w)
                  (fun out σ => (∀ a ∈ σ.touched, a < S_R1) ∧
                    BitCodec.encode gq ++ out =
                      BitCodec.encode (⟨gq, ws₁.game.decR gq out⟩ : Σ q', G_in.Range q') ∧
                    out.length ≤ ans0 gq ∧
                    S1.Inv_loop qFuel' rem' σ)
                  tH_R1 c1_load :=
                np_ramRunHaltsAt_iff.mpr (np_ramRunHaltsAt_of_phaseSupport hNE_W1 hLoad1
                  (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSR1Le) fun o ho => by
                    obtain ⟨out, c, rfl, ht, hq, htc, henc, houtle, hinv⟩ := hHdlSup o ho
                    exact ⟨out, c, rfl, ht, hq, htc, henc, houtle, hinv⟩)
              have hZeroHdl := fb3aIsQueryBoundP_zero_mp_of_onlyBh hHdlH
                (hOnlyBhHandle qFuel' rem snap1 gq hInv1 hKindPos hGqLen c1_load hLoad1)
                (ramDataFits_ramLoad hFitsS1 hLoad1)
              have hRelH0 : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c1_load c_h0 :=
                ⟨hSysH0, hFitsH0,
                 (hFrH0 fbCapR1Mp (by simp [fbCapR1Mp, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fR, sysReg, Fin.ext_iff])).trans hRelQ.2.2.1,
                 (hFrH0 fbCapR2Mp (by simp [fbCapR2Mp, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fR, sysReg, Fin.ext_iff])).trans hRelQ.2.2.2.1,
                 (hFrH0 fbCapRo (by simp [fbCapRo, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fR, sysReg, Fin.ext_iff])).trans hRelQ.2.2.2.2.1,
                 (hFrH0 fbCapSend (by simp [fbCapSend, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fR, sysReg, Fin.ext_iff])).trans hRelQ.2.2.2.2.2.1,
                 (hFrH0 fbCapRecv (by simp [fbCapRecv, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fR, sysReg, Fin.ext_iff])).trans hRelQ.2.2.2.2.2.2.1,
                 (hFrH0 fbCapOn (by simp [fbCapOn, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fR, sysReg, Fin.ext_iff])).trans hRelQ.2.2.2.2.2.2.2.1,
                 (hFrH0 fbCapTot (by simp [fbCapTot, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fR, sysReg, Fin.ext_iff])).trans hRelQ.2.2.2.2.2.2.2.2.1,
                 (hFrH0 fbBhTot (by simp [fbBhTot, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fR, sysReg, Fin.ext_iff])).trans hRelQ.2.2.2.2.2.2.2.2.2.1,
                 (hFrH0 fbKindCnt0 (by simp [fbKindCnt0, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fR, sysReg, Fin.ext_iff])).trans hRelQ.2.2.2.2.2.2.2.2.2.2.1,
                 (hFrH0 fbKindCnt1 (by simp [fbKindCnt1, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fR, sysReg, Fin.ext_iff])).trans hRelQ.2.2.2.2.2.2.2.2.2.2.2.1,
                 fun i => (hFrH0 _ (by simp [embStage, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fb3aJ1, fb3aJ0, fR, sysReg, Fin.ext_iff]; omega)).trans (hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
                 fun u hu => (hMem2H0 u hu).trans (hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu),
                 fun i => (hFrH0 _ (by simp [embStage, sFuel1, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fb3aJ0, fR, sysReg, Fin.ext_iff]; omega)).trans ((hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).trans (congrFun hc1r i).symm),
                 hMem1H0⟩
              have hTcH0' : ∀ a ∈ c_h0.touched, a < 4 * bankSz P.w := fun a ha =>
                (hTcH0 a ha).elim (fun h => hTcL a (htcQ ▸ h)) id
              obtain ⟨_, _, _, _, _, _, _, _, hR1HdlP, _⟩ := P.prog_segments
              rw [dAdvQ.ramExec_eq]
              exact fb3aR1Phase_noHkdf P G ansM hAnsMLe S_R2 hSR2Le hLen40_R2H hnKiFit hLenFit hTightAns
                hSlot1 (phIdx := 1) (by decide) rfl hLen40_R1H hR1HdlP hHdlH (hHdlCan c1_load hLoad1)
                hZeroHdl (ramDataFits_ramLoad hFitsS1 hLoad1) hFitsS2 hLoop2 hNoLoop2 hRelH0
                (by rw [hpcH0, hc1pc, callOff2_zero, Nat.add_zero]) hTcH0'
                (by rw [hc1t]; omega)
                fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    hpcEx hPostEx hFR1End hFS2Ex hLoopEx hNoLoopEx hRelEx hOutEq hOutB _ htR1End
                    hcMpLe hfLe hT2Le hc2Le hW2Le hCapLe htEx hTcEx hMemLoEx hSlot0Ex hPresEx => by
                  have hSubMp : fb3aStepGlueR1Mp * (c_R1_mp - c_mp_ex) + fb3aStepGlueR1Mp * c_mp_ex =
                      fb3aStepGlueR1Mp * c_R1_mp := by rw [← Nat.mul_add, Nat.sub_add_cancel hcMpLe]
                  have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) +
                      fb3aStepGlueBh P.nIO P.nAns1 * f_ex =
                      fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
                  have hOLeq : c_ex.data.regs regALen = out_R1.length := by
                    have h := unpackWords_length (w := P.w) (by have := G.hw_lo; omega) c_ex.data.mem
                      (c_ex.data.regs regAPtr) (c_ex.data.regs regALen)
                    rw [hOutEq] at h; exact h.symm
                  by_cases hGt : min P.nAns0 (2 ^ P.w - 1) < c_ex.data.regs regALen
                  · obtain ⟨c_ab, dAb, hpcAb, hSysAb, hTcAb, htAb⟩ :=
                      advQRetSeg_abort_gt P (maxTime := maxTime_L) c_ex hpcEx hRelEx.1 hGt
                        (by rw [hc1t] at htEx; omega)
                    obtain ⟨_, c_end, hExAb⟩ := abortSeg_safe_and_exec (maxTime := maxTime_L) (W_rem := 0)
                      P G ansB c_ab hpcAb hSysAb.1 hSysAb.2.1 (hTcAb ▸ hTcEx) (by rw [hc1t] at htEx; omega)
                    rw [dAb.ramExec_eq, hExAb, simulateQ_pure]
                    exact noMPrimHkdfFree_pure _
                  · have hOutLeAns : out_R1.length ≤ ans0 gq := hPostEx.2.2.1
                    have hOutLe : out_R1.length ≤ P.nAns0 := hOutLeAns.trans (hAns0Le gq)
                    let ans := ws₁.game.decR gq out_R1
                    have hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q') =
                        BitCodec.encode gq ++ out_R1 := hPostEx.2.1.symm
                    obtain ⟨hF1A, hF2A, htANext, hDstBankA, hHA', hCA', hFA', hDispFn⟩ :=
                      hRetAns ans out_R1 hEnc hOutLeAns
                    have hSOEx : c_ex.data.regs regAdvSaveOut = c_A.data.regs outR :=
                      (hPresEx regAdvSaveOut (Or.inl rfl)).trans hSOH0
                    have hSREx : c_ex.data.regs regAdvSaveRet = k :=
                      (hPresEx regAdvSaveRet (Or.inr (Or.inl rfl))).trans hSRH0
                    have hSQLEx : c_ex.data.regs regAdvSaveQLen = (BitCodec.encode gq).length :=
                      (hPresEx regAdvSaveQLen (Or.inr (Or.inr (Or.inl rfl)))).trans hSQLH0
                    have hFuelEx : c_ex.data.regs (sFuel1 fb3aJ0) = qFuel' :=
                      (hPresEx (sFuel1 fb3aJ0) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans
                        (by simpa using hFuelH0)
                    have hSlot0Ex' : unpackWords P.w c_ex.data.mem (fb3aAdvQSlot P.w P.slotWords)
                        (c_ex.data.regs regAdvSaveQLen) = BitCodec.encode gq := by
                      rw [hSQLEx]
                      exact (unpackWords_congr P.w (fb3aAdvQSlot P.w P.slotWords)
                        (BitCodec.encode gq).length fun j hj =>
                          hSlot0Ex j (by have := wordsFor_mono P.w hGqLen; omega)).trans hSlot0H0
                    have hRet := advQRetSeg_det P G (maxTime := maxTime_L) c_ex (BitCodec.encode gq)
                      hpcEx hRelEx.1 hRelEx.2.1 hSlot0Ex' hOutB
                      (by rw [hSOEx, hSQLEx, hOLeq]; exact hDstBankA)
                      (by rw [hSQLEx]; have := wordsFor_mono P.w hGqLen; omega)
                      (by rw [hSQLEx, hOLeq]; unfold Fits; omega)
                      (by rw [hSQLEx, hOLeq]; rw [hc1t] at htEx; omega)
                    simp only [hGt, ↓reduceIte] at hRet
                    obtain ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp, hSrcBDisp,
                      hMemDisp, hFrDisp, _, hTcDisp, htDisp⟩ := hRet
                    rw [hOutEq] at hSrcBDisp hMemDisp
                    rw [hSOEx] at hMemDisp
                    rw [hSREx] at hRetDisp
                    rw [hSQLEx, hOLeq] at htDisp
                    have hEncLen : (BitCodec.encode gq ++ out_R1).length =
                        (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length := by rw [hEnc]
                    have hPackEq : packBits P.w (BitCodec.encode gq ++ out_R1) =
                        packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')) := by rw [hEnc]
                    have hDispOfEx : ∀ rg : Fin P.regs,
                        rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx, regSrcB,
                          regCur, regTmp1, regTmp2, regTmp3] : List _) →
                        c_disp.data.regs rg = c_ex.data.regs rg := hFrDisp
                    have hWriteOut : ∀ addr, bankSz P.w ≤ addr →
                        writeWords c_ex.data.mem (c_A.data.regs outR)
                          (packBits P.w (BitCodec.encode gq ++ out_R1)) addr = c_ex.data.mem addr := by
                      intro addr hge
                      refine writeWords_out _ _ _ _ (Or.inr ?_)
                      rw [packBits_length (by have := G.hw_lo; omega), List.length_append]; omega
                    obtain ⟨c_n, dBin, hpcN, hRelN, htcN, htN⟩ :=
                      hDispFn c_mp_ex ⟨c_R1_end.data, c_R1_end.touched⟩ s2_ex cap_ex f_ex c0_ex c1_ex
                        qFuel' c_disp hpcDisp hSysDisp hFitsDisp hRetDisp (hSrcBDisp.trans hEncLen)
                        ((hDispOfEx fbCapR1Mp (by simp [fbCapR1Mp, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.1)
                        ⟨(hDispOfEx fbCapR2Mp (by simp [fbCapR2Mp, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.1,
                         (hDispOfEx fbCapRo (by simp [fbCapRo, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.1,
                         (hDispOfEx fbCapSend (by simp [fbCapSend, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.2.1,
                         (hDispOfEx fbCapRecv (by simp [fbCapRecv, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.2.2.1,
                         (hDispOfEx fbCapOn (by simp [fbCapOn, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.2.2.2.1,
                         (hDispOfEx fbCapTot (by simp [fbCapTot, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.2.2.2.2.1⟩
                        ⟨(hDispOfEx fbBhTot (by simp [fbBhTot, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.2.2.2.2.2.1,
                         (hDispOfEx fbKindCnt0 (by simp [fbKindCnt0, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.2.2.2.2.2.2.1,
                         (hDispOfEx fbKindCnt1 (by simp [fbKindCnt1, fR, sysReg, Fin.ext_iff])).trans hRelEx.2.2.2.2.2.2.2.2.2.2.2.1⟩
                        ((hDispOfEx (sFuel1 fb3aJ0) (by simp [sFuel1, fb3aJ0, fR, sysReg, Fin.ext_iff])).trans hFuelEx)
                        (fun i => (hDispOfEx _ (by simp [fR, sysReg, Fin.ext_iff]; omega)).trans (hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.1 i))
                        (fun u hu => by rw [hMemDisp, hWriteOut _ (by omega)]; exact hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
                        (fun i => (hDispOfEx _ (by simp [fR, sysReg, Fin.ext_iff]; omega)).trans (hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i))
                        (fun u hu => by rw [hMemDisp, hWriteOut _ (by omega)]; exact hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
                        (fun j => (hDispOfEx _ (by
                          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                          exact ⟨(sysReg_ne_fA 14 (by decide) j).symm, (sysReg_ne_fA 15 (by decide) j).symm,
                            (sysReg_ne_fA 5 (by decide) j).symm, (sysReg_ne_fA 11 (by decide) j).symm,
                            (sysReg_ne_fA 12 (by decide) j).symm, (sysReg_ne_fA 13 (by decide) j).symm,
                            (sysReg_ne_fA 20 (by decide) j).symm, (sysReg_ne_fA 19 (by decide) j).symm,
                            (sysReg_ne_fA 16 (by decide) j).symm, (sysReg_ne_fA 17 (by decide) j).symm,
                            (sysReg_ne_fA 18 (by decide) j).symm⟩)).trans
                          ((hPresEx _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))))).trans
                            ((hFrH0 _ (by
                              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                              exact ⟨(fR_ne_fA _ j).symm, (fR_ne_fA _ j).symm, (fR_ne_fA _ j).symm,
                                (fR_ne_fA _ j).symm, (sysReg_ne_fA 14 (by decide) j).symm,
                                (sysReg_ne_fA 15 (by decide) j).symm, (sysReg_ne_fA 20 (by decide) j).symm,
                                (sysReg_ne_fA 3 (by decide) j).symm, (sysReg_ne_fA 19 (by decide) j).symm,
                                (sysReg_ne_fA 16 (by decide) j).symm, (sysReg_ne_fA 17 (by decide) j).symm,
                                (sysReg_ne_fA 18 (by decide) j).symm⟩)).trans
                              (hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j))))
                        (fun addr haddr => by
                          rw [hMemDisp, hPackEq]
                          unfold writeWords
                          split_ifs with hIn
                          · rfl
                          · exact (hMemLoEx addr haddr).trans
                              ((hMemLoH0 addr haddr).trans (hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 addr haddr)))
                        (by rw [hc1t] at htEx; omega)
                    have hShortAns : ShortAnsAt G_in ans0 gq ans := by
                      change (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ≤
                        (BitCodec.encode gq).length + ans0 gq
                      rw [hEnc]; simp; omega
                    have hKindNext : ∀ k' : Fin S1.K, IsQueryBoundP
                        (simulateQ (restrictAnsAt (spec := G_in) ans0)
                          (ramExec (spec := G_in) P.w P.p_A T_A
                            { pc := c_A.pc + 1
                              data := ⟨Function.update c_A.data.regs outLen
                                  (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length,
                                writeWords c_A.data.mem (c_A.data.regs outR)
                                  (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')))⟩
                              time := c_A.time + 1 + wordsFor P.w (c_A.data.regs len) +
                                (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length
                              queries := c_A.queries + 1
                              touched := c_A.touched ∪
                                Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)) ∪
                                Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR +
                                  (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) }))
                        (fun t => liftPred (fun q' => decide (S1.kindOf q' = k')) t = true) (rem' k') := by
                      intro k'
                      have hk0 := hKindBnd k'
                      rw [hRawA, simulateQ_bind, simulateQ_spec_query] at hk0
                      simp only [restrictAnsAt, bind_map_left] at hk0
                      have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk0).2 ⟨ans, hShortAns⟩
                      have hCondA : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ∧
                          Fits P.w (c_A.data.regs outR +
                            (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) ∧
                          c_A.time + 1 + wordsFor P.w (c_A.data.regs len) +
                            (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length ≤ T_A :=
                        ⟨hF1A, hF2A, htANext.2⟩
                      simp only [hCondA, and_self, ↓reduceIte] at hqb
                      dsimp only [rem']
                      by_cases hEqK : k' = S1.kindOf gq
                      · subst hEqK; rw [Function.update_self]
                        have hT : liftPred (fun q' => decide (S1.kindOf q' = S1.kindOf gq))
                            (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in ans0).Domain) = true := by
                          simp [liftPred]
                        rw [hT] at hqb; simpa using hqb
                      · rw [Function.update_of_ne hEqK]
                        have hF : liftPred (fun q' => decide (S1.kindOf q' = k'))
                            (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in ans0).Domain) = false := by
                          simp [liftPred, Ne.symm hEqK]
                        rw [hF] at hqb; simpa using hqb
                    rw [(dRet.trans dBin).ramExec_eq]
                    exact fb3aAdvLoop_noHkdf P G ansM hAnsMLe ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1
                      hOnlyBhHandle hOnlyBhFin hNE_W1 hDecEncG hLenA hLen40_R1H hLen40_R1F
                      hLen40_R2H hLen40_R2F hnKiFit hLenFit hLen0Fit hTightAns hSlot0 hSlot1
                      hHA' hCA' hKindNext hFA' hFR1End hFS2Ex hPostEx.2.2.2 hLoopEx hNoLoopEx hRelN hpcN
                      (fun a ha => (hTcDisp a (htcN ▸ ha)).elim (hTcEx a) id)
                      (by dsimp only [rem']; rw [hc1t] at htEx; omega)

set_option maxHeartbeats 1600000 in
/-- Whole-program `NoMPrimHkdfFree` certificate for `P.prog` starting from
`ramLoad ... () = some c₀` when `R₁` emits `0` `MPrimGA` queries and `R₂` satisfies
`KindNoHkdfChain`. -/
theorem fb3aProg_noHkdf {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansM : (MPrimGA ℓ Pt).Domain → ℕ)
    (hAnsMLe : ∀ mp, ansM mp ≤ mprimAnsBudget ℓ mp)
    (ans0 : G_in.Domain → ℕ) (hAns0Le : ∀ gq, ans0 gq ≤ P.nAns0)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : FB3AStage1Spec S ℓ Pt P.w P.n0 ans0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (hOnlyBhInit : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w
      (fun _ bs => match bs with | false :: _ => False | _ => True)
      P.R₁.initP P.R₁.tInit
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
      (RAMSnapshot.empty P.R₁.r) (BitCodec.encode ()))
    (hOnlyBhHandle : ∀ (qRem' : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot P.R₁.r) (gq : G_in.Domain),
      S1.Inv_loop (qRem' + 1) rem snap → 0 < rem (S1.kindOf gq) → (BitCodec.encode gq).length ≤ P.n0 →
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        P.R₁.handleP (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq)
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) snap (BitCodec.encode gq))
    (hOnlyBhFin : ∀ (qRem : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot P.R₁.r) (bOut : Bool),
      S1.Inv_loop qRem rem snap →
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        P.R₁.finishP P.R₁.tFin
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) snap (BitCodec.encode bOut))
    (hNE_W1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)))
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    (hLenA : P.p_A.length < 2 ^ P.w)
    (hLen40_R1 : P.R₁.initP.length < 2 ^ 40 ∧ P.R₁.handleP.length < 2 ^ 40 ∧
      P.R₁.finishP.length < 2 ^ 40)
    (hLen40_R2 : P.R₂.initP.length < 2 ^ 40 ∧ P.R₂.handleP.length < 2 ^ 40 ∧
      P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hLen0Fit : P.n0 + P.nAns0 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    (hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    (hCapsFit : P.qFuel1 < 2 ^ P.w ∧ P.c_R1_cap < 2 ^ P.w ∧ P.c_R2_cap < 2 ^ P.w ∧
      P.q_ro_cap < 2 ^ P.w ∧ P.q_send_cap < 2 ^ P.w ∧ P.q_recv_cap < 2 ^ P.w ∧
      P.q_on_cap < 2 ^ P.w ∧ P.q_tot_cap < 2 ^ P.w ∧ P.qTot_bh_cap < 2 ^ P.w ∧
      P.cnt0_cap < 2 ^ P.w ∧ P.cnt1_cap < 2 ^ P.w)
    {T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    (hNoChain : KindNoHkdfChain S ℓ P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap (ansBudgetSum ansM (keyIndAnsBudget S)) P.R₂)
    {c_A0 : RAMCfg P.r_A}
    (hLoadA0 : ramLoad P.w (RAMSnapshot.empty P.r_A) (BitCodec.encode ()) = some c_A0)
    (hHaltsA0 : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A ans0
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) T_A c_A0)
    (hCanonA0 : ramCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A ans0 T_A c_A0)
    (hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) ans0)
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueR1Mp * P.c_R1_cap + fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ maxTime_L)
    {c₀ : RAMCfg P.regs}
    (hLoad₀ : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀) :
    NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum ansM (keyIndAnsBudget S)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c₀)) := by
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
    ansBudgetSum ansM (keyIndAnsBudget S)
  have hwLo := G.hw_lo
  have hBkGe := G.bank_ge_32
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20) q := by
    rintro (mp | kq)
    · exact hAnsMLe mp
    · dsimp [ansB, ansBudgetSum, keyIndAnsBudget]; omega
  obtain ⟨c_boot, dBoot, hpcB, htB, _, htcB, hmemB, hSysB, hFitsB, hBankB, hFuelB, hCap1B,
    hCap2B, hCapRoB, hCapSdB, hCapRcB, hCapOnB, hCapTotB, hBhTotB, hCnt0B, hCnt1B,
    hEmb2B, hEmb1B, hAdvRegB⟩ :=
    bootSeg_det P G (maxTime := maxTime_L) c₀ hLoad₀ (by omega)
  have hMinEq : ∀ x, x < 2 ^ P.w → min x (2 ^ P.w - 1) = x := fun x hx => by omega
  rw [hMinEq _ hCapsFit.1] at hFuelB
  rw [hMinEq _ hCapsFit.2.1] at hCap1B
  rw [hMinEq _ hCapsFit.2.2.1] at hCap2B
  rw [hMinEq _ hCapsFit.2.2.2.1] at hCapRoB
  rw [hMinEq _ hCapsFit.2.2.2.2.1] at hCapSdB
  rw [hMinEq _ hCapsFit.2.2.2.2.2.1] at hCapRcB
  rw [hMinEq _ hCapsFit.2.2.2.2.2.2.1] at hCapOnB
  rw [hMinEq _ hCapsFit.2.2.2.2.2.2.2.1] at hCapTotB
  rw [hMinEq _ hCapsFit.2.2.2.2.2.2.2.2.1] at hBhTotB
  rw [hMinEq _ hCapsFit.2.2.2.2.2.2.2.2.2.1] at hCnt0B
  rw [hMinEq _ hCapsFit.2.2.2.2.2.2.2.2.2.2] at hCnt1B
  obtain ⟨tI, cI, wI, htIDecl, htILe, hcILe, hwILe, ⟨c_R2_0, hLoad20, hHI2⟩, hCan2, hCnt2, hWds2⟩ := hKindChain
  obtain ⟨c_R2_0', hLoad20', hc20pc, hc20t, _, _, hc20r, hc20m⟩ :=
    fb3aRamLoad_unit_empty (r := P.R₂.r) (w := P.w) (by omega)
  have hEq20 : c_R2_0' = c_R2_0 := Option.some.inj (hLoad20'.symm.trans hLoad20)
  subst hEq20
  have hHI2_ansB := fb3aRamRunHaltsAt_mono_ans_mem hAnsLe
    (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHI2
  have hNoInitExec : NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.initP tI c_R2_0')) := by
    have h1 := hNoChain.1
    rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2_ansB,
      noMPrimHkdfFree_map_iff] at h1
    exact h1
  let caps₀ : SixCaps := (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
  have hRel20 : FB3AR2Rel P caps₀ c_R2_0' c_boot :=
    ⟨hSysB, hFitsB, hBankB, hCap2B, hCapRoB, hCapSdB, hCapRcB, hCapOnB, hCapTotB,
     fun i => (hEmb2B i).trans (hc20r i).symm,
     fun u _ => by rw [hmemB, hc20m]⟩
  obtain ⟨_, _, _, _, hR2InitP, _, _, hR1InitP, _⟩ := P.prog_segments
  rw [dBoot.ramExec_eq]
  exact fb3aR2Phase_noHkdf P G (phIdx := 0) (by decide) rfl hLen40_R2.1 hnKiFit hR2InitP
    hHI2_ansB
    (fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCan2 c_R2_0' hLoad20))
    (fb3aRamMPrimCountAt_mono_ans hAnsLe (hCnt2 c_R2_0' hLoad20))
    (fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWds2 c_R2_0' hLoad20))
    hNoInitExec
    (ramDataFits_ramLoad (ramDataFits_empty P.w P.R₂.r) hLoad20)
    hRel20 (by rw [hpcB, hc20pc, relocR2Off_zero, Nat.add_zero])
    (fun a ha => by rw [htcB] at ha; simp at ha; subst ha; omega)
    (by dsimp only [caps₀]; rw [hc20t, htB]; omega)
    fun out_R2 c_R2_end c_r1_0 caps₁ c_mp_ex w_mp_ex hMem20 hpcR10 hLoop2_0 hFS2_0 hRel2_0
        _ _ _ _ hCap1Le htR10 hTcR10 hMemOutR10 hPresR10 => by
      have hMemEval20 : (out_R2, (⟨c_R2_end.data, c_R2_end.touched⟩ : RAMSnapshot P.R₂.r)) ∈
          support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
              P.R₂.initP P.R₂.tInit (RAMSnapshot.empty P.R₂.r) (BitCodec.encode ()))) := by
        rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2_ansB,
          support_map, Set.mem_image]
        exact ⟨some (out_R2, c_R2_end), hMem20, rfl⟩
      have hNoLoop2_0 := hNoChain.2 (out_R2, ⟨c_R2_end.data, c_R2_end.touched⟩) hMemEval20
      obtain ⟨c_R1_0, hLoad10, hc10pc, hc10t, _, _, hc10r, hc10m⟩ :=
        fb3aRamLoad_unit_empty (r := P.R₁.r) (w := P.w) (by omega)
      let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
      let ansW1 : W₁.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
      have hR1InitH : ramRunHaltsAt W₁ P.w P.R₁.initP P.R₁.tInit S1.qInit (bankSz P.w) ansW1
          (fun s => ∀ a ∈ s, a < bankSz P.w)
          (fun _ σ => (∀ a ∈ σ.touched, a < S_R1) ∧ S1.Inv_loop P.qFuel1 S1.counts σ)
          P.R₁.tInit c_R1_0 :=
        np_ramRunHaltsAt_iff.mpr (np_ramRunHaltsAt_of_phaseSupport hNE_W1 hLoad10
          (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSR1Le) fun o ho => by
            obtain ⟨out, c, rfl, ht, hq, htc, hinv⟩ := S1.hInitHalts o ho
            exact ⟨out, c, rfl, ht, hq, htc, hinv⟩)
      have hZeroInit := fb3aIsQueryBoundP_zero_mp_of_onlyBh hR1InitH
        (hOnlyBhInit c_R1_0 hLoad10) (ramDataFits_ramLoad (ramDataFits_empty P.w P.R₁.r) hLoad10)
      have hRel10 : FB3AR1Rel P P.c_R1_cap ⟨c_R2_end.data, c_R2_end.touched⟩ caps₁
          P.qTot_bh_cap P.cnt0_cap P.cnt1_cap c_R1_0 c_r1_0 :=
        ⟨hRel2_0.1, hRel2_0.2.1,
         (hPresR10 fbCapR1Mp (by simp [IsR2PreservedReg])).trans hCap1B,
         hRel2_0.2.2.2.1, hRel2_0.2.2.2.2.1, hRel2_0.2.2.2.2.2.1, hRel2_0.2.2.2.2.2.2.1,
         hRel2_0.2.2.2.2.2.2.2.1, hRel2_0.2.2.2.2.2.2.2.2.1,
         (hPresR10 fbBhTot (by simp [IsR2PreservedReg])).trans hBhTotB,
         (hPresR10 fbKindCnt0 (by simp [IsR2PreservedReg])).trans hCnt0B,
         (hPresR10 fbKindCnt1 (by simp [IsR2PreservedReg])).trans hCnt1B,
         hRel2_0.2.2.2.2.2.2.2.2.2.1, hRel2_0.2.2.2.2.2.2.2.2.2.2,
         fun i => (hPresR10 _ (by unfold IsR2PreservedReg; repeat (first | (left; exact ⟨i, rfl⟩) | right))).trans ((hEmb1B i).trans (hc10r i).symm),
         fun u hu => by rw [hMemOutR10 _ (Or.inl (by omega)), hmemB, hc10m]⟩
      exact fb3aR1Phase_noHkdf P G ansM hAnsMLe S_R2 hSR2Le hLen40_R2.2.1 hnKiFit hLenFit hTightAns
        hSlot1 (phIdx := 0) (by decide) rfl hLen40_R1.1 hR1InitP hR1InitH
        (S1.hInitCanon c_R1_0 hLoad10) hZeroInit
        (ramDataFits_ramLoad (ramDataFits_empty P.w P.R₁.r) hLoad10)
        hFS2_0 hLoop2_0 hNoLoop2_0 hRel10 (by rw [hpcR10, hc10pc, callOff2_zero, Nat.add_zero]) hTcR10
        (by dsimp only [caps₀] at htR10 hCap1Le; rw [hc20t, htB] at htR10; rw [hc10t]; omega)
        fun _ c_R1_end c_adv0 c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
            hpcAdv0 hPost1_0 hFS1_0 hFS2_1 hLoop2_1 hNoLoop2_1 hRel1_1 _ _ _ htR1End hcMpLe hfLe
            hT2Le hc2Le hW2Le hCap2Le htAdv0 hTcAdv0 hMemLoAdv0 _ hPresAdv0 => by
          obtain ⟨c_A0', hLoadA0', hcA0pc, hcA0t, _, _, hcA0r, hcA0m⟩ :=
            fb3aRamLoad_unit_empty (r := P.r_A) (w := P.w) (by omega)
          have hEqA0 : c_A0' = c_A0 := Option.some.inj (hLoadA0'.symm.trans hLoadA0)
          subst hEqA0
          have hRelAdv0 : FB3AAdvRel P c_mp_ex ⟨c_R1_end.data, c_R1_end.touched⟩ s2_ex cap_ex
              f_ex c0_ex c1_ex P.qFuel1 c_A0' c_adv0 :=
            ⟨hRel1_1.1, hRel1_1.2.1, hRel1_1.2.2.1, hRel1_1.2.2.2.1, hRel1_1.2.2.2.2.1,
             hRel1_1.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.2.1,
             hRel1_1.2.2.2.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.2.2.2.2.1,
             hRel1_1.2.2.2.2.2.2.2.2.2.2.2.1,
             (hPresAdv0 (sFuel1 fb3aJ0) (by simp [IsR1PreservedReg])).trans
               ((hPresR10 (sFuel1 fb3aJ0) (by simp [IsR2PreservedReg])).trans hFuelB),
             hRel1_1.2.2.2.2.2.2.2.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hRel1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRel1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
             fun j => (hPresAdv0 (fA j) (by simp [IsR1PreservedReg])).trans
               ((hPresR10 (fA j) (by simp [IsR2PreservedReg])).trans
                 ((hAdvRegB j).trans (hcA0r j).symm)),
             fun addr haddr => by
               rw [hMemLoAdv0 addr haddr, hMemOutR10 addr (Or.inl (by omega)), hmemB, hcA0m]⟩
          exact fb3aAdvLoop_noHkdf P G ansM hAnsMLe ans0 hAns0Le ws₁ S_R1 S_R2 hSR1Le hSR2Le S1 hOnlyBhHandle
            hOnlyBhFin hNE_W1 hDecEncG hLenA hLen40_R1.2.1 hLen40_R1.2.2 hLen40_R2.2.1 hLen40_R2.2.2
            hnKiFit hLenFit hLen0Fit hTightAns hSlot0 hSlot1 hHaltsA0 hCanonA0 hKindBnd0
            (ramDataFits_ramLoad (ramDataFits_empty P.w P.r_A) hLoadA0) hFS1_0 hFS2_1
            hPost1_0.2 hLoop2_1 hNoLoop2_1 hRelAdv0 (by rw [hpcAdv0, hcA0pc, Nat.add_zero]) hTcAdv0
            (by
              have hSubMp : fb3aStepGlueR1Mp * (P.c_R1_cap - c_mp_ex) + fb3aStepGlueR1Mp * c_mp_ex =
                  fb3aStepGlueR1Mp * P.c_R1_cap := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hcMpLe]
              have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (P.qTot_bh_cap - f_ex) +
                  fb3aStepGlueBh P.nIO P.nAns1 * f_ex =
                  fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
              dsimp only [caps₀] at htR10 hCap1Le
              rw [hc10t] at htAdv0; rw [hc20t, htB] at htR10; rw [hcA0t]; omega)

end SharedRoNoHkdf

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv

