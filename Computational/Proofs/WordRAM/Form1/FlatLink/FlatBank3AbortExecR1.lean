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
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.MapsCongr

/-!
# Bank-1 `R₁` Phase Execution & `r1GameQSeg → r2HandleSeg → r1GameRetSeg` Bridge (`FlatBank3AbortExecR1`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides:
1. `fb3aStepGlueBh`, `fb3aObsLiftImpl` + absorbing-state/bind lemmas, `r1GameRetSeg_abort_zero`,
   and the `r1GameQSeg → r2HandleSeg → r1GameRetSeg` roundtrip safe & observational theorems
   (`fb3aR2Handle_roundtrip_safe`, `fb3aR2Handle_roundtrip_obs`).
2. `fb3aStage1QBufOK` (parametric in `Pt`, matching `hop1QBufOK` at `X25519Pt`) and the `≤ 4096`
   per-`MPrimGA`-query word budget lemma `fb3aWordsFor_mprim_le`.
3. `compileCallQStub_detNonQuery` / `compileCallHStub_detNonQuery`, `FB3AR1Rel`, `IsR1PreservedReg`,
   single-step classification `fb3aR1_step`, `SafeFrom` phase lifting `fb3aR1Phase_safe`, and `DEqS`
   phase simulation `fb3aR1Phase_deq` for Bank-1 `relocCallUnit2` (`R₁.initP`, `R₁.handleP`,
   `R₁.finishP`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMBinOp RAMCfg
  RAMCond RAMData RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt ansBudgetSum
  decodeOrDefault evalRAMPhase packBits ramCanonQueriesWhere
  ramInstrPreCost ramLoad ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep
  ramStepWithin restrictAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives Setup keyIndSpec
  primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.RAM (bhGame)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle
  mprimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ProgAt.split_append binTreeAux
  liftPred ramExec ramExec_det_halt ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits clsPredTwoSum fA fR fR_injective
  fR_ne_fA linkRegs packBits_length packBits_mem_lt ramDataFits_ramLoad ramDataFits_ramStepWithin
  regALen regAOut regAPtr regBank regBankSz regCur regOne regOutLen regOutPtr regPaused regRetIdx
  regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero supportAnsAt_subset_support sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_bank_eq unpackWords_congr unpackWords_length
  wordsFor_mono wordsFor_zero writeWords_bank_eq writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispFuel_le_of_lt_pow
  advHaltSitesAux advQuerySitesAux le_two_pow_advDispFuel mapCond)
open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallHStub compileCallHStubsAux
  compileCallHStubsAux_length compileCallHStubsAux_progAt compileCallQStub compileCallQStubsAux
  compileCallQStubsAux_length compileCallQStubsAux_progAt idxTableCode regHubCaller)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callDispLeaves2 callInstrLen2 callOff2
  callOff2_succ callOff2_zero compileCallBodyAux2 compileCallBodyAux2_length
  compileCallBodyAux2_progAt compileCallInstr2 relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz embStage embStage_injective
  hrChain rChain regAdvSaveOut regAdvSaveQLen regAdvSaveRet sBit sFuel1 sSaveOut sSavePh
  sSaveQLen sSaveRet)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt
  bhAnsBudgetTight ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink (KindLoopWithin KindObsLoop
  RAMPhaseMPrimCountAt ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom FB3AParams
  fb3aAdvQSlot fb3aJ0 fb3aJ1 fb3aR1AnsSlot fb3aR1QSlot fb3aSlot fbBhTot fbCapOn fbCapR1Mp fbCapR2Mp
  fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbMaxKiLen mprimGuardQueryCode
  relocR2Off relocR2Off_zero)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery dnq_bin
  dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false dnq_branch_lt_true dnq_const dnq_copy
  dnq_jump dnq_load dnq_store isDetRAMInstr relocDetCode relocDetCode_length_le relocDetStep_dnq)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (FB3ASysInv
  SafeFrom SixCaps abortSeg_safe_and_exec bhDfltWF binTreeAux_detNonQuery decodeExecBool
  idxTableCode_detNonQuery mprimGuard_det r1GameQSeg_det r1GameRetSeg_det runRestrictedSixCaps
  runRestrictedSixCaps_map simulateQ_ramExec_query' simulateQ_ramExec_rand' stagePhaseRouter_det
  stepBhCounts stepBhCounts_some_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 (FB3AObsLive FB3AObsState
  FB3AR2Rel IsR2PreservedReg advQuerySitesAux_length_le decode_sum_inl_transfer
  encode_sum_inl_sigma_transfer fb3aDecode_inr_bhGA fb3aDeqS_bind_of_mem_support
  fb3aDeqS_coin_const fb3aNone_not_mem_support_ramExec_of_halts fb3aObsHandleImpl
  fb3aR2Phase_deq fb3aR2Phase_safe fb3aRamCanonQueriesWhere_mono_ans fb3aRamMPrimCountAt_mono_ans
  fb3aRamMPrimWordsAt_mono_ans fb3aRamRunHaltsAt_mono_ans_mem fb3aRunPhaseCapMP
  fb3aRunPhaseCapMP_evalRAMPhase_eq_ramExec fb3aSimMPrimShort fb3aSimulateQ_evalRAMPhase_eq_ramExec
  fb3aSimulateQ_restrictAnsAt_runPhaseCapMP fb3aSimulateQ_simMPrimShort
  fb3aSupport_runPhaseCapMP_subset fb3aSupport_runRestrictedSixCaps_fst)

/-! ## §1. Observational Lifting, `r1GameRetSeg_abort_zero`, & `R₂.handleP` Roundtrip Bridge -/

local macro "fb3aR1_reg_val" : tactic =>
  `(tactic| (
    simp only [FB3AParams.regs, sysReg, fR, fA, regZero, regOne, regW, regBank, regBankSz,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3,
      regCur, regSrcB, regStage, regPaused, regHubCaller, regAdvSaveOut, regAdvSaveRet,
      regAdvSaveQLen, sBank, sFuel1, sSaveOut, sSaveRet, sSaveQLen, sSavePh, sBit,
      fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, fb3aJ0, fb3aJ1, embStage, rChain, hrChain, linkRegs,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, true_or,
      or_true, Fin.val_mk, Fin.val_zero, Fin.val_one] at *
    try omega))

private theorem r1_ne_of_val {r : ℕ} {a b : Fin r} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem r1_not_mem_of_val {r : ℕ} {a : Fin r} {l : List (Fin r)}
    (h : a.val ∉ l.map Fin.val) : a ∉ l :=
  fun hm => h (List.mem_map.mpr ⟨a, hm, rfl⟩)

section R1GameHandleBridge

/-- Honest answer predicate on `MPrimGA ℓ Pt + BhGA S ℓ` (definitionally equal to
`CliHop1Linker.hop1HonestW w S ℓ` when `Pt = X25519Pt`). -/
abbrev fb3aHonestW (w : ℕ) (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (q : (MPrimGA ℓ Pt + BhGA S ℓ).Domain) →
      (MPrimGA ℓ Pt + BhGA S ℓ).Range q → Prop
  | .inl mq, a => ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mq a
  | .inr bq, a => ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) bq a ∧ BhAnsWordWFSat w S ℓ bq a

/-- Per-`BhGA`-query glue budget (excluding `R₁` and `R₂` own step budgets and `140 * Δcaps`). -/
@[expose] def fb3aStepGlueBh (nIO nAns1 : ℕ) : ℕ := 44 * nIO + 22 * nAns1 + 200

/-- Per-`R₁`-`MPrimGA`-query glue budget (stub + router + guard + idxTable + binTree ≤ 111 ≤ 120). -/
@[expose] def fb3aStepGlueR1Mp : ℕ := 120

/-- Fast 1-step Catch-C abort at `r1GameRetPC` when `regOutLen = 0` (needs no `hDstBank`!). -/
theorem r1GameRetSeg_abort_zero (P : FB3AParams) {maxTime : ℕ}
    (c : RAMCfg P.regs)
    (hpc : c.pc = P.r1GameRetPC)
    (hZ : c.data.regs regZero = 0)
    (hOL0 : c.data.regs regOutLen = 0)
    (hTime : c.time + 1 ≤ maxTime) :
    ∃ c_ab : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime c c_ab ∧
      c_ab.pc = P.abortPC ∧ c_ab.data = c.data ∧ c_ab.touched = c.touched ∧
      c_ab.time = c.time + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGRetP, _⟩ := P.prog_segments
  unfold FB3AParams.r1GameRetSeg at hGRetP
  obtain ⟨hP1, _⟩ := ProgAt.split_append hGRetP
  obtain ⟨hP2, _⟩ := ProgAt.split_append hP1
  obtain ⟨hP3, _⟩ := ProgAt.split_append hP2
  obtain ⟨hP4, _⟩ := ProgAt.split_append hP3
  obtain ⟨hHdrP, _⟩ := ProgAt.split_append hP4
  have hp0 : P.prog[P.r1GameRetPC]? = some (.branch (.eq regOutLen regZero) P.abortPC) := by
    simpa using hHdrP 0 (by simp)
  let c_ab : RAMCfg P.regs := ⟨P.abortPC, c.data, c.time + 1, c.queries, c.touched⟩
  have dAb : DetNonQuery P.w P.prog maxTime c c_ab := by
    simpa [c_ab, hpc] using
      dnq_branch_eq_true (w := P.w) (maxTime := maxTime) c (by rw [hpc]; exact hp0)
        (by rw [hOL0, hZ]) hTime
  exact ⟨c_ab, dAb, rfl, rfl, rfl, rfl⟩

/-- Combined `unifSpec + BhGA S ℓ` → `StateT (FB3AObsState P) (OracleComp (unifSpec + keyIndSpec S))`
query implementation driving Bank-2 `R₂` observations. -/
@[expose] def fb3aObsLiftImpl {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + BhGA S ℓ)
      (StateT (FB3AObsState P) (OracleComp (unifSpec + keyIndSpec S))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S))).liftTarget
      (StateT (FB3AObsState P) (OracleComp (unifSpec + keyIndSpec S))) +
    fb3aObsHandleImpl P S MP

/-- `restrictAnsAt`-clamped counterpart of `fb3aObsHandleImpl`. -/
def fb3aObsHandleImplClamped {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (BhGA S ℓ)
      (StateT (FB3AObsState P)
        (OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))) :=
  fun gq => StateT.mk fun st =>
    simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      ((fb3aObsHandleImpl P S MP gq).run st)

/-- `restrictAnsAt`-clamped combined `unifSpec + BhGA S ℓ` query implementation. -/
def fb3aObsLiftImplClamped {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + BhGA S ℓ)
      (StateT (FB3AObsState P)
        (OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))) :=
  (QueryImpl.ofLift unifSpec
      (OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))).liftTarget
      (StateT (FB3AObsState P)
        (OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))) +
    fb3aObsHandleImplClamped (S := S) P MP

/-- Commuting `simulateQ (restrictAnsAt (keyIndAnsBudget S))` inside `fb3aObsLiftImpl`. -/
theorem fb3aObsLift_restrict_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (Y : OracleComp (unifSpec + BhGA S ℓ) α) (st : FB3AObsState P) :
    simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      ((simulateQ (fb3aObsLiftImpl P MP) Y).run st) =
    (simulateQ (fb3aObsLiftImplClamped P MP) Y).run st := by
  induction Y using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind q mx ih =>
      rcases q with u | gq
      · change simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
            (((fun v => (v, st)) <$>
              (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u) :
                OracleComp (unifSpec + keyIndSpec S) _)) >>= fun p =>
              (simulateQ (fb3aObsLiftImpl P MP) (mx p.1)).run p.2) =
          ((fun v => (v, st)) <$>
            (OracleSpec.query
              (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) (.inl u) :
              OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) _)) >>=
            fun p => (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2
        simp only [bind_map_left, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact congrArg _ (funext fun v => ih v st)
      · change simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
            ((fb3aObsHandleImpl P S MP gq).run st >>= fun p =>
              (simulateQ (fb3aObsLiftImpl P MP) (mx p.1)).run p.2) =
          (fb3aObsHandleImplClamped (S := S) P MP gq).run st >>= fun p =>
            (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2
        simp only [fb3aObsHandleImplClamped, StateT.run_mk, simulateQ_bind]
        exact congrArg _ (funext fun p => ih p.1 p.2)

/-- Absorbing `none` state collapses any `fb3aObsLiftImpl` continuation to `pure false` (`DEqS`). -/
theorem fb3aObsLift_none_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (Y : OracleComp (unifSpec + BhGA S ℓ) α)
    {K_abs : α × FB3AObsState P →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool}
    (hAbsK : ∀ a, DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
      (pure false) (K_abs (a, none))) :
    DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
      (pure false)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        ((simulateQ (fb3aObsLiftImpl P MP) Y).run none) >>= K_abs) := by
  rw [fb3aObsLift_restrict_eq]
  induction Y using OracleComp.inductionOn with
  | pure a => simpa using hAbsK a
  | query_bind q mx ih =>
      rcases q with u | gq
      · change DEqS _ (pure false)
            (((fun v => (v, (none : FB3AObsState P))) <$>
              (liftM (OracleSpec.query
                (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S))
                (.inl u)) : OracleComp _ _)) >>= fun p =>
              (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2 >>= K_abs)
        rw [bind_map_left]
        exact (fb3aDeqS_coin_const _ u false).symm.trans (DEqS.bind (DEqS.refl _) fun v => ih v)
      · change DEqS _ (pure false)
            ((fb3aObsHandleImplClamped (S := S) P MP gq).run none >>= fun p =>
              (simulateQ (fb3aObsLiftImplClamped P MP) (mx p.1)).run p.2 >>= K_abs)
        simp only [fb3aObsHandleImplClamped, fb3aObsHandleImpl, StateT.run_mk, simulateQ_pure,
          pure_bind]
        exact ih (bhDfltWF S ℓ gq)

/-- Helper: `simulateQ (fb3aObsLiftImpl P MP)` on a pure `ProbComp` lifted into `unifSpec + BhGA`
leaves the `FB3AObsState` untouched and lifts the `ProbComp` into `unifSpec + keyIndSpec S`. -/
theorem fb3aObsLift_liftM_probComp {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (X : ProbComp α) (st : FB3AObsState P) :
    (simulateQ (fb3aObsLiftImpl P MP)
      (liftM X : OracleComp (unifSpec + BhGA S ℓ) α)).run st =
    (fun a => (a, st)) <$> (liftM X : OracleComp (unifSpec + keyIndSpec S) α) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n mx ih =>
      change (simulateQ (fb3aObsLiftImpl P MP)
        ((liftM ((unifSpec + BhGA S ℓ).query (.inl n)) : OracleComp (unifSpec + BhGA S ℓ) _) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + BhGA S ℓ) α))).run st =
        (fun a => (a, st)) <$>
          ((liftM ((unifSpec + keyIndSpec S).query (.inl n)) :
              OracleComp (unifSpec + keyIndSpec S) _) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + keyIndSpec S) α))
      simp only [fb3aObsLiftImpl, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
        QueryImpl.add_apply, StateT.run_monadLift, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply, map_bind, bind_assoc, pure_bind]
      exact congrArg _ (funext fun v => ih v)

/-- Helper: unfolding `simulateQ (fb3aObsLiftImpl P MP)` over `simMPrimAdv` on `.inr (.inl mp)`
matches `fb3aSimMPrimShort`'s `ShortAnsAt`-attached distribution on `MPrimGA ℓ Pt`. -/
theorem fb3aObsLift_simMPrim_query_inl {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (mp : (MPrimGA ℓ Pt).Domain) {α : Type}
    (k : (MPrimGA ℓ Pt).Range mp → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) α)
    (st : FB3AObsState P) :
    let ansK := keyIndAnsBudget S
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      ((simulateQ (fb3aObsLiftImpl P MP)
        (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inr (.inl mp)) :
            OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) ((MPrimGA ℓ Pt).Range mp)) >>= k))).run st) =
    (simS (.inr (.inl mp)) :
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
        { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB (.inl mp) a }) >>=
      fun ans =>
        simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          ((simulateQ (fb3aObsLiftImpl P MP)
            (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (k ans.1))).run st) := by
  intro ansK ansB simS
  have hQEq : simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp))) =
      Subtype.val <$> (simS (.inr (.inl mp)) :
        OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
          { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB (.inl mp) a }) := by
    have h0 := fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK
      (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mp)) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) ((MPrimGA ℓ Pt).Range mp))
    rw [simulateQ_spec_query, simulateQ_spec_query] at h0
    change simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp))) =
      simulateQ simS (Subtype.val <$>
        (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inr (.inl mp)) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
            { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB (.inl mp) a })) at h0
    rw [simulateQ_map, simulateQ_spec_query] at h0
    exact h0
  rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind, simulateQ_bind]
  have hLiftMp : (simulateQ (fb3aObsLiftImpl P MP)
      (simMPrimAdv ℓ Pt MP (BhGA S ℓ) (.inr (.inl mp)))).run st =
      (fun a => (a, st)) <$> simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp)) := by
    rcases mp with p | sp <;> exact fb3aObsLift_liftM_probComp P MP _ st
  rw [hLiftMp, simulateQ_map, hQEq, Functor.map_map, bind_map_left]
  rfl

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
          ramExec (spec := spec) w p maxTime
            { pc := c.pc + 1
              data := ⟨Function.update c.data.regs outLen bits.length,
                writeWords c.data.mem (c.data.regs outR) ws⟩
              time := c.time + 1 + nw + ws.length
              queries := c.queries + 1
              touched := c.touched ∪
                Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
                Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
        else pure none := by
  have hlt : c.time < maxTime := by omega
  rw [ramExec_step w p maxTime c hlt]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hpre, hFitsIn, hDec, ↓reduceIte, bind_assoc]
  refine congrArg _ (funext fun a => ?_)
  by_cases h1 : Fits w (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ∧
      Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q'))).length)
  · by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q'))).length ≤ maxTime
    · simp only [h1.1, h1.2, h2, and_self, ↓reduceIte, pure_bind]
    · simp only [h1.1, h1.2, h2, and_self, and_false, ↓reduceIte, pure_bind]
  · have hNot : ¬ (Fits w (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ∧
        Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q'))).length) ∧
        c.time + 1 + wordsFor w (c.data.regs len) +
          (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q'))).length ≤ maxTime) :=
      fun h => h1 ⟨h.1, h.2.1⟩
    simp [h1, hNot]

/-- Raw `ramExec` expansion at a `.rand` instruction (without `restrictAnsAt`). -/
theorem fb3aRamExec_rand_raw {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} (c : RAMCfg r)
    {d s : Fin r}
    (hp : p[c.pc]? = some (.rand d s))
    (hpre : c.time + 1 ≤ maxTime)
    (hFitS : Fits w (c.data.regs s)) :
    ramExec (spec := spec) w p maxTime c =
      (OracleSpec.query (spec := unifSpec + spec) (.inl (c.data.regs s)) :
        OracleComp (unifSpec + spec) (Fin (c.data.regs s + 1))) >>= fun v =>
        ramExec (spec := spec) w p maxTime
          ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ := by
  have hlt : c.time < maxTime := by omega
  rw [ramExec_step w p maxTime c hlt]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hpre, ↓reduceIte, bind_assoc]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
  have hvFit : Fits w v.val := by unfold Fits at hFitS ⊢; have := v.isLt; omega
  simp [hvFit, hpre]

/-- Shared `r1GameQSeg → r2HandleSeg` entry bridge for `stepBhCounts = some (fuel', c0', c1')`. -/
private theorem fb3aR2Handle_entry_prep {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ 2 ^ 20)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hSlot : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    {maxTime_L : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 fuel' c0' c1' T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_g : RAMCfg P.regs) (gq : (BhGA S ℓ).Domain)
    (hpcG : c_g.pc = P.r1GameQPC) (hSysG : FB3ASysInv P c_g.data)
    (hFitsG : RAMDataFits P.w c_g.data) (hFitsSnap : RAMDataFits P.w snap2.data)
    (hCapsG : c_g.data.regs fbCapR2Mp = caps.1 ∧ c_g.data.regs fbCapRo = caps.2.1 ∧
      c_g.data.regs fbCapSend = caps.2.2.1 ∧ c_g.data.regs fbCapRecv = caps.2.2.2.1 ∧
      c_g.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_g.data.regs fbCapTot = caps.2.2.2.2.2)
    (hBhCntsG : c_g.data.regs fbBhTot = fuel_bh ∧ c_g.data.regs fbKindCnt0 = c0 ∧ c_g.data.regs fbKindCnt1 = c1)
    (hEmbR2G : ∀ i : Fin P.R₂.r, c_g.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i)
    (hMemSnapG : ∀ u < bankSz P.w, c_g.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hUnpG : unpackWords P.w c_g.data.mem (c_g.data.regs regAPtr) (c_g.data.regs regALen) = true :: BitCodec.encode gq)
    (hGqLen : (BitCodec.encode gq).length ≤ P.nIO)
    (hSrcBank : bankSz P.w ≤ c_g.data.regs regAPtr ∧
      c_g.data.regs regAPtr + wordsFor P.w (c_g.data.regs regALen) ≤ 2 * bankSz P.w)
    (hTcG : ∀ a ∈ c_g.touched, a < 4 * bankSz P.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeG : c_g.time + fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh + 22 * P.nIO +
      2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 80 ≤ maxTime_L)
    (hSt : stepBhCounts fuel_bh c0 c1 gq = some (fuel', c0', c1')) :
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    ∃ (tH cH wH : ℕ) (c_R0 : RAMCfg P.R₂.r) (c_h0 : RAMCfg P.regs),
      fuel_bh = fuel' + 1 ∧
      (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) ∧
      c0' = (if bhQueryKind gq = 1 then c0 else c0 - 1) ∧
      c1' = (if bhQueryKind gq = 1 then c1 - 1 else c1) ∧
      tH ≤ stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq ∧
      tH ≤ T_R2_rem ∧ cH ≤ c_R2_rem ∧ wH ≤ W_R2_rem ∧
      ramLoad P.w snap2 (BitCodec.encode gq) = some c_R0 ∧
      DetNonQuery P.w P.prog maxTime_L c_g c_h0 ∧
      c_h0.pc = P.r2HandlePC + relocR2Off P.R₂.handleP c_R0.pc ∧ c_R0.time = 0 ∧
      c_h0.time + 2 * (tH - c_R0.time) + 12 * cH + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L ∧
      c_h0.time ≤ c_g.time + 22 * P.nIO + 40 ∧
      (∀ a ∈ c_h0.touched, a < 4 * bankSz P.w) ∧
      RAMDataFits P.w c_R0.data ∧ FB3AR2Rel P caps c_R0 c_h0 ∧
      c_h0.data.regs (sSaveOut fb3aJ0) = c_g.data.regs regAOut ∧
      c_h0.data.regs (sSaveRet fb3aJ0) = c_g.data.regs regRetIdx ∧
      c_h0.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length ∧
      c_h0.data.regs fbBhTot = fuel' ∧ c_h0.data.regs fbKindCnt0 = c0' ∧ c_h0.data.regs fbKindCnt1 = c1' ∧
      unpackWords P.w c_h0.data.mem (fb3aR1QSlot P.w P.slotWords) (BitCodec.encode gq).length = BitCodec.encode gq ∧
      (∀ addr < 2 * bankSz P.w, c_h0.data.mem addr = c_g.data.mem addr) ∧
      (∀ u < P.slotWords, c_h0.data.mem (fb3aAdvQSlot P.w P.slotWords + u) = c_g.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
      (∀ rg : Fin P.regs,
        rg ∉ ([sSaveOut fb3aJ0, sSaveRet fb3aJ0, sSaveQLen fb3aJ0, fbBhTot, fbKindCnt0, fbKindCnt1,
          regOutPtr, regOutLen, regStage, regPaused, regSrcB, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_h0.data.regs rg = c_g.data.regs rg) ∧
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.handleP tH tH S_R2 ansB
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out_R snap' => out_R ≠ [] →
          (∃ ans, BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) = BitCodec.encode gq ++ out_R) ∧
          out_R.length ≤ bhAnsBudgetTight S ℓ gq ∧
          BhAnsWordWFSat P.w S ℓ gq ((bhGame S ℓ).decR gq out_R) ∧
          KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel'
            (if bhQueryKind gq = 1 then c0 else c0 - 1) (if bhQueryKind gq = 1 then c1 - 1 else c1)
            (T_R2_rem - tH) (c_R2_rem - cH) (W_R2_rem - wH) snap') tH c_R0 ∧
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
        (fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        P.R₂.handleP tH ansB tH c_R0 ∧
      ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.handleP tH ansB tH cH c_R0 ∧
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.handleP tH ansB tH wH c_R0 := by
  intro ansB
  have hBkGe := G.bank_ge_32; have hPow := G.pow_eq; have hwLo := G.hw_lo
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20) q := by
    rintro (mp | kq); exact le_rfl; exact hAnsKLe kq
  have hSlotGq : wordsFor P.w (BitCodec.encode gq).length + 1 ≤ P.slotWords := by
    have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by omega); omega
  have hGQ := r1GameQSeg_det P G (maxTime := maxTime_L) snap2 c_g gq hpcG hSysG hFitsG
    hUnpG hSrcBank hSlotGq hMemSnapG (by omega)
  have hNotLenGt : ¬ (min P.nIO (2 ^ P.w - 1) < (BitCodec.encode gq).length) := by omega
  simp only [hNotLenGt, ↓reduceIte, hBhCntsG.1, hBhCntsG.2.1, hBhCntsG.2.2, hSt] at hGQ
  obtain ⟨c_R0, c_h0, hLoad0, dGQ, hpcH0, hc0pc, hc0t, _, hc0r, hSysH0, hFitsH0, hBankH0,
    hSO, hSR, hSQL, hF'H0, hC0'H0, hC1'H0, hSlot1H0, hMem2H0, hMemLoH0, hMemAdvH0,
    hFrH0, _, hTcH0, htH0⟩ := hGQ
  obtain ⟨hFuelEq, hKindPos, hC0Eq, hC1Eq⟩ := stepBhCounts_some_iff hSt
  obtain ⟨tH, cH, wH, htHDecl, htHLe, hcHLe, hwHLe, ⟨c_R0', hLoadH, hHH⟩, hCanH, hCntH, hWdsH⟩ :=
    (hFuelEq ▸ hLoop).2 gq hGqLen hKindPos
  have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadH.symm.trans hLoad0); subst c_R0'
  have hRelH0 : FB3AR2Rel P caps c_R0 c_h0 :=
    ⟨hSysH0, hFitsH0, hBankH0,
     (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hCapsG.1,
     (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hCapsG.2.1,
     (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hCapsG.2.2.1,
     (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hCapsG.2.2.2.1,
     (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hCapsG.2.2.2.2.1,
     (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hCapsG.2.2.2.2.2,
     fun i => (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans ((hEmbR2G i).trans (congrFun hc0r i).symm),
     hMem2H0⟩
  have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh =
      fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
    rw [hFuelEq]; unfold fb3aStepGlueBh; ring
  exact ⟨tH, cH, wH, c_R0, c_h0, hFuelEq, hKindPos, hC0Eq, hC1Eq, htHDecl, htHLe, hcHLe, hwHLe, hLoadH, dGQ,
    by rw [hpcH0, hc0pc, relocR2Off_zero, Nat.add_zero], hc0t, by rw [hc0t]; omega, by omega,
    fun a ha => (hTcH0 a ha).elim (hTcG a) id, ramDataFits_ramLoad hFitsSnap hLoad0, hRelH0,
    hSO, hSR, hSQL, hF'H0, hC0'H0, hC1'H0, hSlot1H0, hMemLoH0, hMemAdvH0, hFrH0,
    fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ (hs : ∀ a ∈ _, a < S_R2) a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHH,
    fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCanH c_R0 hLoadH),
    fb3aRamMPrimCountAt_mono_ans hAnsLe (hCntH c_R0 hLoadH),
    fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWdsH c_R0 hLoadH)⟩

/-- Shared `r2HandleSeg → r1GameRetSeg → r1*Disp` exit bridge for non-empty `out_R`. -/
private theorem fb3aR2Handle_exit_prep {S : Setup} {ℓ : ℕ}
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hSlot : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    {maxTime_L fuel' c0' c1' tH cH : ℕ} {caps caps_ex : SixCaps}
    {c_R_end : RAMCfg P.R₂.r} {c_g c_h0 c_ex : RAMCfg P.regs}
    (gq : (BhGA S ℓ).Domain) (out_R : List Bool) (phIdx : ℕ) (hPh : phIdx < 3)
    (hGqLen : (BitCodec.encode gq).length ≤ P.nIO)
    (hOutNe : out_R ≠ []) (hOutLenLe : out_R.length ≤ P.nAns1)
    (hPhReg : c_g.data.regs (sSavePh fb3aJ0) = phIdx)
    (hSO : c_h0.data.regs (sSaveOut fb3aJ0) = c_g.data.regs regAOut)
    (hSR : c_h0.data.regs (sSaveRet fb3aJ0) = c_g.data.regs regRetIdx)
    (hSQL : c_h0.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length)
    (hF'H0 : c_h0.data.regs fbBhTot = fuel') (hC0'H0 : c_h0.data.regs fbKindCnt0 = c0')
    (hC1'H0 : c_h0.data.regs fbKindCnt1 = c1')
    (hSlot1H0 : unpackWords P.w c_h0.data.mem (fb3aR1QSlot P.w P.slotWords) (BitCodec.encode gq).length = BitCodec.encode gq)
    (hMemLoH0 : ∀ addr < 2 * bankSz P.w, c_h0.data.mem addr = c_g.data.mem addr)
    (hMemAdvH0 : ∀ u < P.slotWords, c_h0.data.mem (fb3aAdvQSlot P.w P.slotWords + u) = c_g.data.mem (fb3aAdvQSlot P.w P.slotWords + u))
    (hFrH0 : ∀ rg : Fin P.regs,
      rg ∉ ([sSaveOut fb3aJ0, sSaveRet fb3aJ0, sSaveQLen fb3aJ0, fbBhTot, fbKindCnt0, fbKindCnt1,
        regOutPtr, regOutLen, regStage, regPaused, regSrcB, regBank, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_h0.data.regs rg = c_g.data.regs rg)
    (hDstB : bankSz P.w ≤ c_g.data.regs regAOut ∧
      c_g.data.regs regAOut + wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) ≤ 2 * bankSz P.w)
    (hpcEx : c_ex.pc = P.r1GameRetPC) (hRelEx : FB3AR2Rel P caps_ex c_R_end c_ex)
    (hOutEq : unpackWords P.w c_ex.data.mem (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen) = out_R)
    (hOutB : 2 * bankSz P.w ≤ c_ex.data.regs regOutPtr ∧
      c_ex.data.regs regOutPtr + wordsFor P.w (c_ex.data.regs regOutLen) ≤ 3 * bankSz P.w)
    (hTcEx : ∀ a ∈ c_ex.touched, a < 4 * bankSz P.w)
    (hMemOutEx : ∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) → c_ex.data.mem addr = c_h0.data.mem addr)
    (hPresEx : ∀ rg, IsR2PreservedReg P rg → c_ex.data.regs rg = c_h0.data.regs rg)
    (htH0 : c_h0.time ≤ c_g.time + 22 * P.nIO + 40)
    (htEx : c_ex.time + 140 * caps_ex.2.2.2.2.2 ≤ c_h0.time + 2 * tH + 12 * cH + 140 * caps.2.2.2.2.2 + 3)
    (hTimeEx : c_ex.time + 22 * ((BitCodec.encode gq).length + out_R.length) + 57 ≤ maxTime_L) :
    ∃ c_disp : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime_L c_ex c_disp ∧
      c_disp.pc = ([P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp][phIdx]'hPh) ∧
      FB3ASysInv P c_disp.data ∧ RAMDataFits P.w c_disp.data ∧
      c_disp.data.regs regRetIdx = c_g.data.regs regRetIdx ∧
      c_disp.data.regs regOutLen = (true :: (BitCodec.encode gq ++ out_R)).length ∧
      c_disp.data.regs fbCapR1Mp = c_g.data.regs fbCapR1Mp ∧
      (c_disp.data.regs fbCapR2Mp = caps_ex.1 ∧ c_disp.data.regs fbCapRo = caps_ex.2.1 ∧
        c_disp.data.regs fbCapSend = caps_ex.2.2.1 ∧ c_disp.data.regs fbCapRecv = caps_ex.2.2.2.1 ∧
        c_disp.data.regs fbCapOn = caps_ex.2.2.2.2.1 ∧ c_disp.data.regs fbCapTot = caps_ex.2.2.2.2.2) ∧
      (c_disp.data.regs fbBhTot = fuel' ∧ c_disp.data.regs fbKindCnt0 = c0' ∧ c_disp.data.regs fbKindCnt1 = c1') ∧
      (∀ i : Fin P.R₂.r, c_disp.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = c_R_end.data.regs i) ∧
      (∀ u < bankSz P.w, c_disp.data.mem (2 * bankSz P.w + u) = c_R_end.data.mem u) ∧
      (∀ i : Fin P.R₁.r, c_disp.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = c_g.data.regs (fR (embStage fb3aJ0 P.hr₁ i))) ∧
      (∀ u < bankSz P.w, c_disp.data.mem (bankSz P.w + u) =
        writeWords c_g.data.mem (c_g.data.regs regAOut) (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) (bankSz P.w + u)) ∧
      (∀ addr < bankSz P.w, c_disp.data.mem addr = c_g.data.mem addr) ∧
      (∀ u < P.slotWords, c_disp.data.mem (fb3aAdvQSlot P.w P.slotWords + u) = c_g.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
      (∀ rg : Fin P.regs,
        (rg = regAdvSaveOut ∨ rg = regAdvSaveRet ∨ rg = regAdvSaveQLen ∨ rg = sFuel1 fb3aJ0 ∨ ∃ j : Fin P.r_A, rg = fA j) →
        c_disp.data.regs rg = c_g.data.regs rg) ∧
      (∀ a ∈ c_disp.touched, a < 4 * bankSz P.w) ∧
      c_disp.time ≤ c_g.time + 44 * P.nIO + 22 * P.nAns1 + 82 + 2 * tH + 12 * cH + 140 * (caps.2.2.2.2.2 - caps_ex.2.2.2.2.2) := by
  have hBkGe := G.bank_ge_32; have hPow := G.pow_eq; have hwLo := G.hw_lo
  have hOLeq : c_ex.data.regs regOutLen = out_R.length := by
    have h := unpackWords_length (w := P.w) (by omega) c_ex.data.mem (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen)
    rw [hOutEq] at h; exact h.symm
  have hPhEx : c_ex.data.regs (sSavePh fb3aJ0) = phIdx :=
    (hPresEx _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))).trans
      ((hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hPhReg)
  have hSOEx : c_ex.data.regs (sSaveOut fb3aJ0) = c_g.data.regs regAOut :=
    (hPresEx _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hSO
  have hSREx : c_ex.data.regs (sSaveRet fb3aJ0) = c_g.data.regs regRetIdx :=
    (hPresEx _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hSR
  have hSQLEx : c_ex.data.regs (sSaveQLen fb3aJ0) = (BitCodec.encode gq).length :=
    (hPresEx _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans hSQL
  have hSlot1Ex : unpackWords P.w c_ex.data.mem (fb3aR1QSlot P.w P.slotWords) (c_ex.data.regs (sSaveQLen fb3aJ0)) = BitCodec.encode gq := by
    rw [hSQLEx]
    exact (unpackWords_congr P.w (fb3aR1QSlot P.w P.slotWords) _ fun j _ => hMemOutEx _ (Or.inr (by unfold fb3aR1QSlot fb3aSlot; omega))).trans hSlot1H0
  have hRet := r1GameRetSeg_det P G (maxTime := maxTime_L) c_ex (BitCodec.encode gq) phIdx hPh hpcEx hRelEx.1 hRelEx.2.1
    hPhEx hSlot1Ex hOutB (by rw [hSOEx, hSQLEx, hOLeq]; exact hDstB)
    (by rw [hSQLEx]; have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by omega); omega)
    (by rw [hSQLEx, hOLeq]; have := wordsFor_mono P.w (show (BitCodec.encode gq).length + out_R.length ≤ P.nIO + P.nAns1 by omega); omega)
    (by rw [hSQLEx, hOLeq]; unfold Fits; omega) (by rw [hSQLEx, hOLeq]; omega)
  have hNotAbort : ¬ (c_ex.data.regs regOutLen = 0 ∨ min P.nAns1 (2 ^ P.w - 1) < c_ex.data.regs regOutLen) := by
    rw [hOLeq]; rintro (h0 | hGt); exact hOutNe (List.eq_nil_of_length_eq_zero h0); omega
  simp only [hNotAbort, ↓reduceIte] at hRet
  obtain ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp, hOLDisp, hMemDisp, hFrDisp, _, hTcDisp, htDisp⟩ := hRet
  rw [hOutEq] at hOLDisp hMemDisp
  have hDispPresH0 : ∀ rg : Fin P.regs, IsR2PreservedReg P rg → rg.val ≥ 23 → c_disp.data.regs rg = c_h0.data.regs rg :=
    fun rg hP2 hGe23 => (hFrDisp rg (r1_not_mem_of_val (by fb3aR1_reg_val))).trans (hPresEx rg hP2)
  have hPackLen : (packBits P.w (true :: (BitCodec.encode gq ++ out_R))).length = wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) := by
    rw [packBits_length (by omega)]; simp [Nat.add_comm]
  have hWriteOut : ∀ addr, (addr < bankSz P.w ∨ 2 * bankSz P.w ≤ addr) →
      writeWords c_ex.data.mem (c_ex.data.regs (sSaveOut fb3aJ0)) (packBits P.w (true :: (BitCodec.encode gq ++ out_R))) addr = c_ex.data.mem addr :=
    fun addr hOut => by rw [hSOEx]; exact writeWords_out _ _ _ _ (by rw [hPackLen]; rcases hOut with h | h <;> omega)
  refine ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp.trans hSREx, hOLDisp,
    (hDispPresH0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) (by fb3aR1_reg_val)).trans
      (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val))),
    ⟨(hFrDisp _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRelEx.2.2.2.1,
     (hFrDisp _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRelEx.2.2.2.2.1,
     (hFrDisp _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRelEx.2.2.2.2.2.1,
     (hFrDisp _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRelEx.2.2.2.2.2.2.1,
     (hFrDisp _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRelEx.2.2.2.2.2.2.2.1,
     (hFrDisp _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRelEx.2.2.2.2.2.2.2.2.1⟩,
    ⟨(hDispPresH0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) (by fb3aR1_reg_val)).trans hF'H0,
     (hDispPresH0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))) (by fb3aR1_reg_val)).trans hC0'H0,
     (hDispPresH0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))) (by fb3aR1_reg_val)).trans hC1'H0⟩,
    fun i => (hFrDisp _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans (hRelEx.2.2.2.2.2.2.2.2.2.1 i),
    fun u hu => by rw [hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)), hWriteOut _ (Or.inr (by omega))]; exact hRelEx.2.2.2.2.2.2.2.2.2.2 u hu,
    fun i => (hDispPresH0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))))))))))) (by fb3aR1_reg_val)).trans
      (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val))),
    fun u hu => by
      rw [hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)), hSOEx]
      unfold writeWords; split_ifs with hIn; rfl
      exact (hMemOutEx _ (Or.inl (by omega))).trans (hMemLoH0 _ (by omega)),
    fun addr haddr => by
      rw [hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)), hWriteOut _ (Or.inl haddr)]
      exact (hMemOutEx _ (Or.inl (by omega))).trans (hMemLoH0 _ (by omega)),
    fun u hu => by
      rw [hMemDisp _ (Or.inl (by unfold fb3aAdvQSlot fb3aR1AnsSlot fb3aSlot; omega)), hWriteOut _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; omega))]
      exact (hMemOutEx _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; omega))).trans (hMemAdvH0 u hu),
    fun rg hrg => by
      rcases hrg with rfl | rfl | rfl | rfl | ⟨j, rfl⟩
      · exact (hDispPresH0 _ (Or.inl rfl) (by fb3aR1_reg_val)).trans (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val)))
      · exact (hDispPresH0 _ (Or.inr (Or.inl rfl)) (by fb3aR1_reg_val)).trans (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val)))
      · exact (hDispPresH0 _ (Or.inr (Or.inr (Or.inl rfl))) (by fb3aR1_reg_val)).trans (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val)))
      · exact (hDispPresH0 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by fb3aR1_reg_val)).trans (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val)))
      · exact (hDispPresH0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))))))))))))) (by fb3aR1_reg_val)).trans
          (hFrH0 _ (r1_not_mem_of_val (by fb3aR1_reg_val))),
    fun a ha => (hTcDisp a ha).elim (hTcEx a) id,
    by rw [hSQLEx, hOLeq] at htDisp; omega⟩

set_option maxHeartbeats 1600000 in
/-- `SafeFrom` roundtrip for `r1GameQSeg → r2HandleSeg → r1GameRetSeg`:
enters at `c_g.pc = P.r1GameQPC`, either aborts cleanly (`stepBhCounts = none`, `R₂` cap abort,
or Catch-C `out_R = []`), or lands at `c_disp.pc = [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp][phIdx]`
having written `true :: (BitCodec.encode gq ++ out_R)` into Bank 1 at `c_g.data.regs regAOut`. -/
theorem fb3aR2Handle_roundtrip_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ 2 ^ 20)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40 : P.R₂.handleP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ P.nAns1)
    (hSlot : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    {maxTime_L W_other : ℕ}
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
        SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
          maxTime_L (W_other + (W_R2_rem - wH)) c_disp)) :
    SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
      maxTime_L (W_other + W_R2_rem) c_g := by
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  have hBkGe := G.bank_ge_32; have hPow := G.pow_eq; have hwLo := G.hw_lo
  cases hSt : stepBhCounts fuel_bh c0 c1 gq with
  | none =>
      have hSlotGq : wordsFor P.w (BitCodec.encode gq).length + 1 ≤ P.slotWords := by
        have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by omega); omega
      have hGQ := r1GameQSeg_det P G (maxTime := maxTime_L) snap2 c_g gq hpcG hSysG hFitsG hUnpG hSrcBank hSlotGq hMemSnapG (by omega)
      have hNotLenGt : ¬ (min P.nIO (2 ^ P.w - 1) < (BitCodec.encode gq).length) := by omega
      simp only [hNotLenGt, ↓reduceIte, hBhCntsG.1, hBhCntsG.2.1, hBhCntsG.2.2, hSt] at hGQ
      obtain ⟨c_ab, dGQ, hpcAb, hSysAb, hTcAb, htAb⟩ := hGQ
      exact SafeFrom.of_detNonQuery dGQ (abortSeg_safe_and_exec P G (maxTime := maxTime_L) ansB c_ab hpcAb hSysAb.1 hSysAb.2.1
        (fun a ha => (hTcAb a ha).elim (hTcG a) id) (by omega)).1
  | some tri =>
      rcases tri with ⟨fuel', c0', c1'⟩
      obtain ⟨tH, cH, wH, c_R0, c_h0, hFuelEq, _, hC0Eq, hC1Eq, _, htHLe, hcHLe, hwHLe, _, dGQ,
        hpcH0, hc0t, hT1, htH0, hTcH0', hFR0, hRelH0, hSO, hSR, hSQL, hF'H0, hC0'H0, hC1'H0, hSlot1H0,
        hMemLoH0, hMemAdvH0, hFrH0, hHH, hCanH, hCntH, hWdsH⟩ :=
        fb3aR2Handle_entry_prep P G ansK hAnsKLe S_R2 hSR2Le hLenFit hSlot c_g gq hpcG hSysG hFitsG hFitsSnap
          hCapsG hBhCntsG hEmbR2G hMemSnapG hUnpG hGqLen hSrcBank hTcG hLoop hTimeG hSt
      obtain ⟨_, _, _, _, _, hHandleP, _⟩ := P.prog_segments
      have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh = fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
        rw [hFuelEq]; unfold fb3aStepGlueBh; ring
      refine SafeFrom.of_detNonQuery dGQ (SafeFrom.mono_words (W₁ := (W_other + (W_R2_rem - wH)) + wH) ?_ (by omega))
      exact fb3aR2Phase_safe P G (phIdx := 1) (by decide) rfl hLen40 hnKiFit hHandleP hHH hCanH hCntH hWdsH hFR0 hRelH0 hpcH0 hTcH0' hT1
        fun out_R c_R_end c_ex caps_ex _ _ hpcEx hPost hFitsEnd hRelEx hOutEq hOutB _ _ hCapExLe htEx hTcEx hMemOutEx hPresEx => by
          by_cases hOutNil : out_R = []
          · have hOL0 : c_ex.data.regs regOutLen = 0 := by
              have h := unpackWords_length (w := P.w) (by omega) c_ex.data.mem (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen)
              rw [hOutEq, hOutNil] at h; simpa using h.symm
            obtain ⟨c_ab, dAb0, hpcAb, hDataAb, hTcAb, htAb⟩ := r1GameRetSeg_abort_zero P (maxTime := maxTime_L) c_ex hpcEx hRelEx.1.1 hOL0 (by rw [hc0t] at htEx; omega)
            exact SafeFrom.of_detNonQuery dAb0 (abortSeg_safe_and_exec P G (maxTime := maxTime_L) ansB c_ab hpcAb (hDataAb ▸ hRelEx.1.1) (hDataAb ▸ hRelEx.1.2.1) (hTcAb ▸ hTcEx) (by rw [hc0t] at htEx; omega)).1
          · obtain ⟨⟨ans, hEnc⟩, hOutLenLe, _, hLoop'⟩ := hPost hOutNil
            rw [← hC0Eq, ← hC1Eq] at hLoop'
            have hOutLenLeN1 : out_R.length ≤ P.nAns1 := le_trans hOutLenLe (hTightAns gq)
            have hContSpec := hCont ans out_R hEnc hOutLenLe
            obtain ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp, hOLDisp, hCap1Disp, hCapsDisp, hBhDisp,
              hEmb2Disp, hMem2Disp, hEmb1Disp, hMem1Disp, hMemLoDisp, hMemAdvDisp, hPresDisp, hTcDisp, htDisp⟩ :=
              fb3aR2Handle_exit_prep P G hLenFit hSlot (maxTime_L := maxTime_L) (tH := tH) (cH := cH) (caps := caps) gq out_R phIdx hPh hGqLen hOutNil hOutLenLeN1
                hPhReg hSO hSR hSQL hF'H0 hC0'H0 hC1'H0 hSlot1H0 hMemLoH0 hMemAdvH0 hFrH0 hContSpec.1
                hpcEx hRelEx hOutEq hOutB hTcEx hMemOutEx hPresEx htH0 (by rw [hc0t] at htEx; omega)
                (by rw [hc0t] at htEx; omega)
            exact SafeFrom.of_detNonQuery dRet (SafeFrom.mono_words (W₁ := W_other + (W_R2_rem - wH))
              (hContSpec.2 ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH c_disp
                hFuelEq hSt htHLe hcHLe hwHLe hLoop' hFitsEnd hpcDisp hSysDisp hFitsDisp hRetDisp hOLDisp
                hCap1Disp hCapsDisp hBhDisp hEmb2Disp hMem2Disp hEmb1Disp hMem1Disp hMemLoDisp hMemAdvDisp
                hPresDisp hTcDisp htDisp hCapExLe) (by omega))

set_option maxHeartbeats 1600000 in
/-- `DEqS` roundtrip for `r1GameQSeg → r2HandleSeg → r1GameRetSeg`, matching
`simulateQ (restrictAnsAt ansK) ((fb3aObsHandleImpl P S MP gq).run (some ...)) >>= K_state`. -/
theorem fb3aR2Handle_roundtrip_obs {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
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
    (K_state : (BhGA S ℓ).Range gq × FB3AObsState P →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool)
    (hAbsNone : ∀ a,
      DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
        (pure false) (K_state (a, none)))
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
    (hObsLoop : KindObsLoop S ℓ MP P.w P.nIO P.R₂ fuel_bh c0 c1 snap2)
    (hTimeG : c_g.time + fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh + 22 * P.nIO +
      2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 80 ≤ maxTime_L)
    (hCont : ∀ (ans : (BhGA S ℓ).Range gq) (out_R : List Bool),
      (bhGame S ℓ).decR gq out_R = ans →
      BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
        BitCodec.encode gq ++ out_R →
      out_R.length ≤ bhAnsBudgetTight S ℓ gq →
      BhAnsWordWFSat P.w S ℓ gq ans →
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
        KindObsLoop S ℓ MP P.w P.nIO P.R₂ fuel' c0' c1' snap2' →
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
        DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
          (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
            (decodeExecBool <$> simulateQ
              (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
                (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)))
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_disp)))
          (K_state (ans, some (snap2', caps_ex, fuel', c0', c1'))))) :
    DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
      (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
        (decodeExecBool <$> simulateQ
          (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_g)))
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        ((fb3aObsHandleImpl P S MP gq).run (some (snap2, caps, fuel_bh, c0, c1))) >>= K_state) := by
  let ansK := keyIndAnsBudget S
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
  have hBkGe := G.bank_ge_32; have hPow := G.pow_eq; have hwLo := G.hw_lo
  dsimp only [fb3aObsHandleImpl]; simp only [hGqLen, ↓reduceIte]
  cases hSt : stepBhCounts fuel_bh c0 c1 gq with
  | none =>
      have hSlotGq : wordsFor P.w (BitCodec.encode gq).length + 1 ≤ P.slotWords := by
        have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by omega); omega
      have hGQ := r1GameQSeg_det P G (maxTime := maxTime_L) snap2 c_g gq hpcG hSysG hFitsG hUnpG hSrcBank hSlotGq hMemSnapG (by omega)
      have hNotLenGt : ¬ (min P.nIO (2 ^ P.w - 1) < (BitCodec.encode gq).length) := by omega
      simp only [hNotLenGt, ↓reduceIte, hBhCntsG.1, hBhCntsG.2.1, hBhCntsG.2.2, hSt] at hGQ
      obtain ⟨c_ab, dGQ, hpcAb, hSysAb, hTcAb, htAb⟩ := hGQ
      rw [dGQ.ramExec_eq]
      obtain ⟨c_end, hAb⟩ := (abortSeg_safe_and_exec P G (maxTime := maxTime_L) (W_rem := 0) ansB c_ab hpcAb hSysAb.1 hSysAb.2.1
        (fun a ha => (hTcAb a ha).elim (hTcG a) id) (by omega)).2
      rw [hAb, simulateQ_pure, map_pure, simulateQ_pure]
      simp only [StateT.run_mk, hSt, simulateQ_pure, pure_bind, decodeExecBool, decodeOrDefault, BitCodec.decode]
      exact hAbsNone (bhDfltWF S ℓ gq)
  | some tri =>
      rcases tri with ⟨fuel', c0', c1'⟩
      obtain ⟨tH, cH, wH, c_R0, c_h0, hFuelEq, hKindPos, hC0Eq, hC1Eq, htHDecl, htHLe, hcHLe, hwHLe, hLoadH, dGQ,
        hpcH0, hc0t, hT1, htH0, hTcH0', hFR0, hRelH0, hSO, hSR, hSQL, hF'H0, hC0'H0, hC1'H0, hSlot1H0,
        hMemLoH0, hMemAdvH0, hFrH0, hHH_ansB, hCanH, hCntH, hWdsH⟩ :=
        fb3aR2Handle_entry_prep P G ansK (fun _ => by unfold ansK keyIndAnsBudget; omega) S_R2 hSR2Le hLenFit hSlot c_g gq
          hpcG hSysG hFitsG hFitsSnap hCapsG hBhCntsG hEmbR2G hMemSnapG hUnpG hGqLen hSrcBank hTcG hLoop hTimeG hSt
      obtain ⟨_, _, _, _, _, hHandleP, _⟩ := P.prog_segments
      have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh = fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
        rw [hFuelEq]; unfold fb3aStepGlueBh; ring
      rw [dGQ.ramExec_eq]
      let F_hdl : List Bool → RAMSnapshot P.R₂.r → SixCaps → OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool :=
        fun out_R snap' caps' =>
          if out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length then K_state (bhDfltWF S ℓ gq, none)
          else K_state ((bhGame S ℓ).decR gq out_R, some (snap', caps', fuel', c0', c1'))
      have hPhaseDeq := fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 1) (by decide) rfl hLen40 hnKiFit hHandleP
        (maxTime_L := maxTime_L) (F_cont := F_hdl) hHH_ansB hCanH hCntH hWdsH hFR0 hRelH0 hpcH0 hTcH0' hT1
        fun out_R c_R_end c_ex caps_ex hMemS hpcEx hPost hFitsEnd hRelEx hOutEq hOutB hCapExLe htEx hTcEx hMemOutEx hPresEx => by
          have hMemCap : some ((out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot P.R₂.r)), caps_ex) ∈
              support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (fb3aRunPhaseCapMP P.n_ki MP (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
                  P.R₂.handleP (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq) snap2 (BitCodec.encode gq)) caps)) := by
            rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps,
              fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoadH htHDecl hHH_ansB, runRestrictedSixCaps_map, simulateQ_map, support_map, Set.mem_image]
            exact ⟨some (some (out_R, c_R_end), caps_ex), hMemS, rfl⟩
          obtain ⟨hNeObs, ⟨ans_obs, hEncObs, hDecObs⟩, hOLeObs, _, hObsLoop'⟩ :=
            (hFuelEq ▸ hObsLoop) gq hGqLen hKindPos _ (fb3aSupport_runPhaseCapMP_subset P.n_ki MP ansK _ _ hMemCap)
          rw [← hC0Eq, ← hC1Eq] at hObsLoop'
          obtain ⟨_, _, hWfObs, hLoop'⟩ := hPost hNeObs; rw [hDecObs] at hWfObs; rw [← hC0Eq, ← hC1Eq] at hLoop'
          have hOutLenLeN1 : out_R.length ≤ P.nAns1 := le_trans hOLeObs (hTightAns gq)
          have hContSpec := hCont ans_obs out_R hDecObs hEncObs hOLeObs hWfObs
          obtain ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp, hOLDisp, hCap1Disp, hCapsDisp, hBhDisp,
            hEmb2Disp, hMem2Disp, hEmb1Disp, hMem1Disp, hMemLoDisp, hMemAdvDisp, hPresDisp, hTcDisp, htDisp⟩ :=
            fb3aR2Handle_exit_prep P G hLenFit hSlot (maxTime_L := maxTime_L) (tH := tH) (cH := cH) (caps := caps) gq out_R phIdx hPh hGqLen hNeObs hOutLenLeN1
              hPhReg hSO hSR hSQL hF'H0 hC0'H0 hC1'H0 hSlot1H0 hMemLoH0 hMemAdvH0 hFrH0 hContSpec.1
              hpcEx hRelEx hOutEq hOutB hTcEx hMemOutEx hPresEx htH0 (by rw [hc0t] at htEx; exact htEx)
              (by rw [hc0t] at htEx; omega)
          have hNotBad : ¬ (out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length) := by rintro (h0 | hGt); exact hNeObs h0; omega
          rw [dRet.ramExec_eq]; dsimp only [F_hdl]; simp only [hNotBad, ↓reduceIte, hDecObs]
          exact hContSpec.2 ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH c_disp
            hFuelEq hSt htHLe hcHLe hwHLe hLoop' hObsLoop' hFitsEnd hpcDisp hSysDisp hFitsDisp hRetDisp hOLDisp
            hCap1Disp hCapsDisp hBhDisp hEmb2Disp hMem2Disp hEmb1Disp hMem1Disp hMemLoDisp hMemAdvDisp
            hPresDisp hTcDisp htDisp hCapExLe
      simp only [StateT.run_mk, hSt, simulateQ_bind, bind_assoc]
      rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr (keyIndAnsBudget S) _ caps,
        fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoadH htHDecl hHH_ansB, runRestrictedSixCaps_map]
      conv_rhs => rw [simulateQ_map, bind_map_left]
      exact hPhaseDeq.trans (fb3aDeqS_bind_of_mem_support _ fun o ho => by
        rcases o with _ | ⟨_ | ⟨out_R, c_R_end⟩, caps_ex⟩
        · exact hAbsNone (bhDfltWF S ℓ gq)
        · exfalso
          exact fb3aNone_not_mem_support_ramExec_of_halts hHH_ansB
            (fb3aSupport_runRestrictedSixCaps_fst P.n_ki _ caps (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ ho))
        · dsimp only [Option.map, F_hdl]; split_ifs <;> exact DEqS.refl _)

end R1GameHandleBridge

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
        BitCodec.decode (α := (MPrimGA ℓ Pt + BhGA S ℓ).Domain) bs = some (.inl mq, rem) →
        (BitCodec.encode mq).length ≤ 1024 ∧ mprimAnsBudget ℓ mq ≤ 2 ^ 17
  | _ =>
      rawLen ≤ nIO + 1 ∧
      ∃ bq : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode bq

/-- Every `MPrimGA` query of Stage 1 satisfying `fb3aStage1QBufOK` uses `≤ 4096` total I/O words
(`nw + ws.length ≤ 4096`) for any `w ≥ 64`. -/
theorem fb3aWordsFor_mprim_le {S : Setup} {ℓ w rawLen : ℕ} {Pt : Type} [BitCodec Pt]
    {ansK : KeyIndQuery S → ℕ}
    (hw64 : 64 ≤ w) (hRaw : rawLen ≤ 1024)
    {mq : (MPrimGA ℓ Pt).Domain}
    (hMqLen : (BitCodec.encode mq).length ≤ 1024)
    (hMqAns : mprimAnsBudget ℓ mq ≤ 2 ^ 17)
    {ans : (MPrimGA ℓ Pt).Range mq}
    (hShort : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK) (.inl mq) ans) :
    wordsFor w rawLen +
      (packBits w (BitCodec.encode (⟨.inl mq, ans⟩ :
        Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
          (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length ≤ 4096 := by
  have hEncLen : (BitCodec.encode (⟨.inl mq, ans⟩ :
      Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
        (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length ≤ 1 + 1024 + 2 ^ 17 := by
    have h0 : (BitCodec.encode (.inl mq : (MPrimGA ℓ Pt + keyIndSpec S).Domain)).length =
        1 + (BitCodec.encode mq).length := by
      change (false :: BitCodec.encode mq).length = _; simp; omega
    have hS : _ ≤ (BitCodec.encode (.inl mq : (MPrimGA ℓ Pt + keyIndSpec S).Domain)).length +
        mprimAnsBudget ℓ mq := hShort
    omega
  rw [packBits_length (by omega)]
  have h1 : wordsFor w rawLen ≤ 17 := by
    have hle := wordsFor_mono w hRaw
    have hdiv : wordsFor w 1024 ≤ 17 := by
      simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.div_le_of_le_mul (by omega)
    omega
  have h2 : wordsFor w (BitCodec.encode (⟨.inl mq, ans⟩ :
      Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
        (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length ≤ 2066 := by
    have hle := wordsFor_mono w hEncLen
    have hdiv : wordsFor w (1 + 1024 + 2 ^ 17) ≤ 2066 := by
      simp only [wordsFor, show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.div_le_of_le_mul (by omega)
    omega
  omega

end Stage1BufSpec

/-! ## §3. Bank-1 `R₁` (`relocCallUnit2`) Stubs, Single Step, & Phase Lifting -/

section R1PhaseSim

/-- Shared 4-instruction `(regAPtr, regALen)` setup prefix of `compileCallQStub` & `compileCallHStub`. -/
private theorem compileCallPtrLen_dnq (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime off : ℕ}
    {ptr len : Fin P.R₁.r}
    (hp0 : P.prog[off]? = some (.const regAPtr (bankSz P.w)))
    (hp1 : P.prog[off + 1]? = some (.copy regALen (fR (embStage fb3aJ0 P.hr₁ len))))
    (hp2 : P.prog[off + 2]? = some (.branch (.eq regALen regZero) (off + 4)))
    (hp3 : P.prog[off + 3]? = some (.bin .add regAPtr regAPtr (fR (embStage fb3aJ0 P.hr₁ ptr))))
    (c : RAMCfg P.regs) (hpc : c.pc = off) (hZ : c.data.regs regZero = 0)
    (hPtrFit : c.data.regs (fR (embStage fb3aJ0 P.hr₁ len)) ≠ 0 →
      c.data.regs (fR (embStage fb3aJ0 P.hr₁ ptr)) < bankSz P.w)
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ s4 : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime c s4 ∧
      s4.pc = off + 4 ∧ s4.data.mem = c.data.mem ∧ s4.queries = c.queries ∧
      s4.touched = c.touched ∧ s4.time ≤ c.time + 4 ∧
      s4.data.regs regAPtr =
        (if c.data.regs (fR (embStage fb3aJ0 P.hr₁ len)) = 0 then bankSz P.w
         else bankSz P.w + c.data.regs (fR (embStage fb3aJ0 P.hr₁ ptr))) ∧
      s4.data.regs regALen = c.data.regs (fR (embStage fb3aJ0 P.hr₁ len)) ∧
      (∀ rg : Fin P.regs, rg ≠ regAPtr → rg ≠ regALen → s4.data.regs rg = c.data.regs rg) := by
  have hPow := G.pow_eq; have hBkGe := G.bank_ge_32
  have hFitB : Fits P.w (bankSz P.w) := by unfold Fits; omega
  let s1 : RAMCfg P.regs := ⟨off + 1, c.data.set regAPtr (bankSz P.w), c.time + 1, c.queries, c.touched⟩
  let s2 : RAMCfg P.regs := ⟨off + 2, s1.data.set regALen (c.data.regs (fR (embStage fb3aJ0 P.hr₁ len))), s1.time + 1, s1.queries, s1.touched⟩
  have d0 : DetNonQuery P.w P.prog maxTime c s1 := by simpa [s1, hpc] using dnq_const c (by rw [hpc]; exact hp0) hFitB (by omega)
  have d1 : DetNonQuery P.w P.prog maxTime s1 s2 :=
    dnq_copy s1 hp1 (by simp [s1, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : fR (embStage fb3aJ0 P.hr₁ len) ≠ regAPtr)]) (by dsimp [s1]; omega)
  have hZ2 : s2.data.regs regZero = 0 := by
    simp [s2, s1, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regZero : Fin P.regs) ≠ regALen),
      Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regZero : Fin P.regs) ≠ regAPtr), hZ]
  have hAL2 : s2.data.regs regALen = c.data.regs (fR (embStage fb3aJ0 P.hr₁ len)) := by simp [s2, RAMData.set]
  by_cases hl0 : c.data.regs (fR (embStage fb3aJ0 P.hr₁ len)) = 0
  · refine ⟨⟨off + 4, s2.data, s2.time + 1, s2.queries, s2.touched⟩,
      d0.trans (d1.trans (dnq_branch_eq_true s2 hp2 (by rw [hAL2, hZ2, hl0]) (by dsimp [s2, s1]; omega))),
      rfl, rfl, rfl, rfl, by dsimp [s2, s1]; omega,
      by simp [s2, s1, RAMData.set, hl0, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regAPtr : Fin P.regs) ≠ regALen)],
      hAL2, fun rg h1 h2 => by simp [s2, s1, RAMData.set, Function.update_of_ne h2, Function.update_of_ne h1]⟩
  · have hPtrLt := hPtrFit hl0
    let s3 : RAMCfg P.regs := ⟨off + 3, s2.data, s2.time + 1, s2.queries, s2.touched⟩
    let s4 : RAMCfg P.regs := ⟨off + 4, s3.data.set regAPtr (bankSz P.w + c.data.regs (fR (embStage fb3aJ0 P.hr₁ ptr))),
      s3.time + 1, s3.queries, s3.touched⟩
    have d2 := dnq_branch_eq_false (w := P.w) (maxTime := maxTime) s2 hp2 (by rw [hAL2, hZ2]; exact hl0) (by dsimp [s2, s1]; omega)
    have d3 : DetNonQuery P.w P.prog maxTime s3 s4 :=
      dnq_bin s3 hp3 (by
        simp [s3, s2, s1, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regAPtr : Fin P.regs) ≠ regALen),
          Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : fR (embStage fb3aJ0 P.hr₁ ptr) ≠ regALen),
          Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : fR (embStage fb3aJ0 P.hr₁ ptr) ≠ regAPtr)])
        (by unfold Fits; omega) (by dsimp [s3, s2, s1]; omega)
    exact ⟨s4, d0.trans (d1.trans (d2.trans d3)), rfl, rfl, rfl, rfl, by dsimp [s4, s3, s2, s1]; omega,
      by simp [s4, RAMData.set, hl0],
      by simp [s4, s3, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regALen : Fin P.regs) ≠ regAPtr), hAL2],
      fun rg h1 h2 => by simp [s4, s3, s2, s1, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]⟩

/-- 11-instruction `compileCallQStub` executes in `≤ 10` deterministic non-query steps. -/
theorem compileCallQStub_detNonQuery (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    {qCallPC off k pc : ℕ} {ptr len outR outLen : Fin P.R₁.r}
    (hProg : ProgAt P.prog off (compileCallQStub (r_A := P.r_A) (embStage fb3aJ0 P.hr₁)
      (bankSz P.w) (bankSz P.w) qCallPC off k (pc, ptr, len, outR, outLen)))
    (c : RAMCfg P.regs)
    (hpc : c.pc = off)
    (hZ : c.data.regs regZero = 0)
    (hPtrFit : c.data.regs (fR (embStage fb3aJ0 P.hr₁ len)) ≠ 0 →
      c.data.regs (fR (embStage fb3aJ0 P.hr₁ ptr)) < bankSz P.w)
    (hFitK : Fits P.w k)
    (hTime : c.time + 10 ≤ maxTime) :
    ∃ c' : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime c c' ∧
      c'.pc = qCallPC ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + 10 ∧
      c'.data.regs regAPtr =
        (if c.data.regs (fR (embStage fb3aJ0 P.hr₁ len)) = 0 then bankSz P.w
         else bankSz P.w + c.data.regs (fR (embStage fb3aJ0 P.hr₁ ptr))) ∧
      c'.data.regs regALen = c.data.regs (fR (embStage fb3aJ0 P.hr₁ len)) ∧
      c'.data.regs regAOut =
        (if c.data.regs (fR (embStage fb3aJ0 P.hr₁ outR)) < bankSz P.w
         then bankSz P.w + c.data.regs (fR (embStage fb3aJ0 P.hr₁ outR)) else bankSz P.w) ∧
      c'.data.regs regRetIdx = k ∧
      ∀ rg : Fin P.regs,
        rg ∉ ([regAPtr, regALen, regAOut, regTmp1, regRetIdx] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hPow := G.pow_eq; have hBkGe := G.bank_ge_32
  have hFitB : Fits P.w (bankSz P.w) := by unfold Fits; omega
  have hp : ∀ (i : ℕ) (hi : i < 11), P.prog[off + i]? = some ((compileCallQStub (r_A := P.r_A)
      (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w) qCallPC off k (pc, ptr, len, outR, outLen))[i]'(by simp [compileCallQStub]; exact hi)) :=
    fun i hi => hProg i (by simp [compileCallQStub]; exact hi)
  obtain ⟨s4, dP1, hpc4, hmem4, hq4, htc4, ht4, hAP4, hAL4, hFr4⟩ :=
    compileCallPtrLen_dnq P G (maxTime := maxTime) (by simpa [compileCallQStub] using hp 0 (by decide))
      (by simpa [compileCallQStub] using hp 1 (by decide)) (by simpa [compileCallQStub] using hp 2 (by decide))
      (by simpa [compileCallQStub] using hp 3 (by decide)) c hpc hZ hPtrFit (by omega)
  let s5 : RAMCfg P.regs := ⟨off + 5, s4.data.set regAOut (bankSz P.w), s4.time + 1, s4.queries, s4.touched⟩
  let s6 : RAMCfg P.regs := ⟨off + 6, s5.data.set regTmp1 (bankSz P.w), s5.time + 1, s5.queries, s5.touched⟩
  have d4 : DetNonQuery P.w P.prog maxTime s4 s5 := by
    simpa [s5, hpc4] using dnq_const s4 (by rw [hpc4]; exact hp 4 (by decide)) hFitB (by omega)
  have d5 : DetNonQuery P.w P.prog maxTime s5 s6 := dnq_const s5 (hp 5 (by decide)) hFitB (by dsimp [s5]; omega)
  have hOut6 : s6.data.regs (fR (embStage fb3aJ0 P.hr₁ outR)) = c.data.regs (fR (embStage fb3aJ0 P.hr₁ outR)) := by
    simp [s6, s5, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : fR (embStage fb3aJ0 P.hr₁ outR) ≠ regTmp1),
      Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : fR (embStage fb3aJ0 P.hr₁ outR) ≠ regAOut),
      hFr4 (fR (embStage fb3aJ0 P.hr₁ outR)) (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))]
  have hT1_6 : s6.data.regs regTmp1 = bankSz P.w := by simp [s6, RAMData.set]
  have hP2 : ∃ s9 : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime s6 s9 ∧ s9.pc = off + 9 ∧ s9.data.mem = c.data.mem ∧
      s9.queries = c.queries ∧ s9.touched = c.touched ∧ s9.time ≤ c.time + 8 ∧
      s9.data.regs regAPtr = s4.data.regs regAPtr ∧ s9.data.regs regALen = s4.data.regs regALen ∧
      s9.data.regs regAOut = (if c.data.regs (fR (embStage fb3aJ0 P.hr₁ outR)) < bankSz P.w
        then bankSz P.w + c.data.regs (fR (embStage fb3aJ0 P.hr₁ outR)) else bankSz P.w) ∧
      (∀ rg : Fin P.regs, rg ∉ ([regAPtr, regALen, regAOut, regTmp1] : List _) → s9.data.regs rg = c.data.regs rg) := by
    by_cases hOutLt : c.data.regs (fR (embStage fb3aJ0 P.hr₁ outR)) < bankSz P.w
    · let s8 : RAMCfg P.regs := ⟨off + 8, s6.data, s6.time + 1, s6.queries, s6.touched⟩
      let s9 : RAMCfg P.regs := ⟨off + 9, s8.data.set regAOut (bankSz P.w + c.data.regs (fR (embStage fb3aJ0 P.hr₁ outR))), s8.time + 1, s8.queries, s8.touched⟩
      have d6 := dnq_branch_lt_true (w := P.w) (maxTime := maxTime) s6 (hp 6 (by decide)) (by rw [hOut6, hT1_6]; exact hOutLt) (by dsimp [s6, s5]; omega)
      have d8 : DetNonQuery P.w P.prog maxTime s8 s9 :=
        dnq_bin s8 (hp 8 (by decide)) (by dsimp only [s8, RAMBinOp.eval]; rw [hOut6]; simp [s6, s5, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regAOut : Fin P.regs) ≠ regTmp1)])
          (by unfold Fits; omega) (by dsimp [s8, s6, s5]; omega)
      exact ⟨s9, d6.trans d8, rfl, hmem4, hq4, htc4, by dsimp [s9, s8, s6, s5]; omega,
        by simp [s9, s8, s6, s5, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regAPtr : Fin P.regs) ≠ regAOut), Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regAPtr : Fin P.regs) ≠ regTmp1)],
        by simp [s9, s8, s6, s5, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regALen : Fin P.regs) ≠ regAOut), Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regALen : Fin P.regs) ≠ regTmp1)],
        by simp [s9, RAMData.set, hOutLt], fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [s9, s8, s6, s5, RAMData.set, Function.update_of_ne hrg.2.2.1, Function.update_of_ne hrg.2.2.2, hFr4 rg hrg.1 hrg.2.1]⟩
    · let s7 : RAMCfg P.regs := ⟨off + 7, s6.data, s6.time + 1, s6.queries, s6.touched⟩
      exact ⟨⟨off + 9, s7.data, s7.time + 1, s7.queries, s7.touched⟩,
        (dnq_branch_lt_false s6 (hp 6 (by decide)) (by rw [hOut6, hT1_6]; exact hOutLt) (by dsimp [s6, s5]; omega)).trans (dnq_jump s7 (hp 7 (by decide)) (by dsimp [s7, s6, s5]; omega)),
        rfl, hmem4, hq4, htc4, by dsimp [s7, s6, s5]; omega,
        by simp [s7, s6, s5, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regAPtr : Fin P.regs) ≠ regTmp1), Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regAPtr : Fin P.regs) ≠ regAOut)],
        by simp [s7, s6, s5, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regALen : Fin P.regs) ≠ regTmp1), Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regALen : Fin P.regs) ≠ regAOut)],
        by simp [s7, s6, s5, RAMData.set, hOutLt, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regAOut : Fin P.regs) ≠ regTmp1)],
        fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [s7, s6, s5, RAMData.set, Function.update_of_ne hrg.2.2.2, Function.update_of_ne hrg.2.2.1, hFr4 rg hrg.1 hrg.2.1]⟩
  obtain ⟨s9, dP2, hpc9, hmem9, hq9, htc9, ht9, hAP9, hAL9, hAO9, hFr9⟩ := hP2
  let s10 : RAMCfg P.regs := ⟨off + 10, s9.data.set regRetIdx k, s9.time + 1, s9.queries, s9.touched⟩
  have d9 : DetNonQuery P.w P.prog maxTime s9 s10 := by simpa [s10, hpc9] using dnq_const s9 (by rw [hpc9]; exact hp 9 (by decide)) hFitK (by omega)
  have d10 := dnq_jump (w := P.w) (maxTime := maxTime) s10 (hp 10 (by decide)) (by dsimp [s10]; omega)
  exact ⟨_, dP1.trans (d4.trans (d5.trans (dP2.trans (d9.trans d10)))),
    rfl, hmem9, hq9, htc9, by dsimp [s10]; omega,
    by simp [s10, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regAPtr : Fin P.regs) ≠ regRetIdx), hAP9, hAP4],
    by simp [s10, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regALen : Fin P.regs) ≠ regRetIdx), hAL9, hAL4],
    by simp [s10, RAMData.set, Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val) : (regAOut : Fin P.regs) ≠ regRetIdx), hAO9],
    by simp [s10, RAMData.set], fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp [s10, RAMData.set, Function.update_of_ne hrg.2.2.2.2]; exact hFr9 rg (by simp [hrg])⟩

/-- 5-instruction `compileCallHStub` executes in `≤ 5` deterministic non-query steps. -/
theorem compileCallHStub_detNonQuery (P : FB3AParams) (G : FB3AGeom P.w P.slotWords) {maxTime : ℕ}
    {exitPC off pc : ℕ} {ptr len : Fin P.R₁.r}
    (hProg : ProgAt P.prog off (compileCallHStub (r_A := P.r_A) (embStage fb3aJ0 P.hr₁)
      (bankSz P.w) exitPC off (pc, ptr, len)))
    (c : RAMCfg P.regs)
    (hpc : c.pc = off)
    (hZ : c.data.regs regZero = 0)
    (hPtrFit : c.data.regs (fR (embStage fb3aJ0 P.hr₁ len)) ≠ 0 →
      c.data.regs (fR (embStage fb3aJ0 P.hr₁ ptr)) < bankSz P.w)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg P.regs,
      DetNonQuery P.w P.prog maxTime c c' ∧
      c'.pc = exitPC ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + 5 ∧
      c'.data.regs regAPtr =
        (if c.data.regs (fR (embStage fb3aJ0 P.hr₁ len)) = 0 then bankSz P.w
         else bankSz P.w + c.data.regs (fR (embStage fb3aJ0 P.hr₁ ptr))) ∧
      c'.data.regs regALen = c.data.regs (fR (embStage fb3aJ0 P.hr₁ len)) ∧
      ∀ rg : Fin P.regs, rg ≠ regAPtr → rg ≠ regALen → c'.data.regs rg = c.data.regs rg := by
  have hp : ∀ (i : ℕ) (hi : i < 5), P.prog[off + i]? = some ((compileCallHStub (r_A := P.r_A)
      (embStage fb3aJ0 P.hr₁) (bankSz P.w) exitPC off (pc, ptr, len))[i]'(by simp [compileCallHStub]; exact hi)) :=
    fun i hi => hProg i (by simp [compileCallHStub]; exact hi)
  obtain ⟨s4, d4, hpc4, hmem4, hq4, htc4, ht4, hAP4, hAL4, hFr4⟩ :=
    compileCallPtrLen_dnq P G (maxTime := maxTime) (by simpa [compileCallHStub] using hp 0 (by decide))
      (by simpa [compileCallHStub] using hp 1 (by decide)) (by simpa [compileCallHStub] using hp 2 (by decide))
      (by simpa [compileCallHStub] using hp 3 (by decide)) c hpc hZ hPtrFit (by omega)
  exact ⟨⟨exitPC, s4.data, s4.time + 1, s4.queries, s4.touched⟩,
    d4.trans (dnq_jump s4 (by rw [hpc4]; exact hp 4 (by decide)) (by omega)),
    rfl, hmem4, hq4, htc4, by dsimp; omega, hAP4, hAL4, hFr4⟩

/-- Bank-1 `R₁` simulation relation between raw `c_R1 : RAMCfg P.R₁.r` and linked `c_L : RAMCfg P.regs`,
simultaneously tracking Bank-2's live snapshot `snap2`, `R₁` MPrim cap `c_R1_mp`, `R₂` `SixCaps`,
and `(fuel_bh, c0, c1)`. -/
@[expose] def FB3AR1Rel (P : FB3AParams) (c_R1_mp : ℕ) (snap2 : RAMSnapshot P.R₂.r) (caps : SixCaps)
    (fuel_bh c0 c1 : ℕ) (c_R1 : RAMCfg P.R₁.r) (c_L : RAMCfg P.regs) : Prop :=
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
  (∀ i : Fin P.R₂.r, c_L.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i) ∧
  (∀ u < bankSz P.w, c_L.data.mem (2 * bankSz P.w + u) = snap2.data.mem u) ∧
  (∀ i : Fin P.R₁.r, c_L.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = c_R1.data.regs i) ∧
  (∀ u < bankSz P.w, c_L.data.mem (bankSz P.w + u) = c_R1.data.mem u)

/-- Registers preserved across every Bank-1 `R₁` phase (`A`'s registers + `A`-query save slots). -/
@[expose] def IsR1PreservedReg (P : FB3AParams) (rg : Fin P.regs) : Prop :=
  rg = regAdvSaveOut ∨ rg = regAdvSaveRet ∨ rg = regAdvSaveQLen ∨
  rg = sFuel1 fb3aJ0 ∨ (∃ j : Fin P.r_A, rg = fA j)

private theorem isR1PreservedReg_ne_of_val (P : FB3AParams) {rg x : Fin P.regs}
    (hP : IsR1PreservedReg P rg) (hx : x.val < 23 ∨ (40 ≤ x.val ∧ x.val < 2198)) : rg ≠ x := by
  intro heq; subst heq
  rcases hP with rfl | rfl | rfl | rfl | ⟨j, rfl⟩
  all_goals (try (have := j.isLt)); simp only [regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sFuel1, fb3aJ0, rChain, fR, fA, Fin.val_mk] at hx; omega

private theorem isR1PreservedReg_ne_low (P : FB3AParams) {rg : Fin P.regs}
    (hP : IsR1PreservedReg P rg) (x : Fin P.regs) (hx : x.val < 23) : rg ≠ x :=
  isR1PreservedReg_ne_of_val P hP (Or.inl hx)

private theorem isR1PreservedReg_ne_embR1 (P : FB3AParams) {rg : Fin P.regs}
    (hP : IsR1PreservedReg P rg) (d : Fin P.R₁.r) : rg ≠ fR (embStage fb3aJ0 P.hr₁ d) :=
  isR1PreservedReg_ne_of_val P hP (Or.inr ⟨by fb3aR1_reg_val, by have := d.isLt; have := P.hr₁; fb3aR1_reg_val⟩)

theorem isR1PreservedReg_disj (P : FB3AParams) {rg : Fin P.regs}
    (h : IsR1PreservedReg P rg) :
    rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧ rg ≠ regTmp3 ∧ rg ≠ regCur ∧ rg ≠ regSrcB ∧
    rg ≠ regAPtr ∧ rg ≠ regALen ∧ rg ≠ regAOut ∧ rg ≠ regRetIdx ∧
    rg ≠ regOutPtr ∧ rg ≠ regOutLen ∧ rg ≠ regHubCaller hrChain ∧
    rg ≠ sSavePh fb3aJ0 ∧ rg ≠ fbCapR1Mp ∧
    (∀ i : Fin P.R₁.r, rg ≠ fR (embStage fb3aJ0 P.hr₁ i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => isR1PreservedReg_ne_embR1 P h i⟩
  all_goals exact isR1PreservedReg_ne_of_val P h (by fb3aR1_reg_val)

private theorem embR1_ne_of_val (P : FB3AParams) {x : Fin P.regs} (hx : x.val < 150) (d : Fin P.R₁.r) :
    x ≠ fR (embStage fb3aJ0 P.hr₁ d) := r1_ne_of_val (by fb3aR1_reg_val)

/-- Rebuild `FB3AR1Rel` from a register frame outside a low-index scratch list `W` (all `< 150`). -/
private theorem FB3AR1Rel.of_frame {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 c_R1' : RAMCfg P.R₁.r} {c_L c_L' : RAMCfg P.regs}
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L)
    (W : List (Fin P.regs))
    (hFr : ∀ rg : Fin P.regs, rg ∉ W → c_L'.data.regs rg = c_L.data.regs rg)
    (hDisj : ∀ r ∈ W, r.val ∉ ([0, 1, 2, 4, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] : List ℕ) ∧ r.val < 150)
    (hFits' : RAMDataFits P.w c_L'.data)
    (hR1' : ∀ i : Fin P.R₁.r, c_R1'.data.regs i = c_R1.data.regs i)
    (hMem2' : ∀ u < bankSz P.w, c_L'.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hMem1' : ∀ u < bankSz P.w, c_L'.data.mem (bankSz P.w + u) = c_R1'.data.mem u) :
    FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L' := by
  have hKeep : ∀ rg : Fin P.regs,
      (rg.val ∈ ([0, 1, 2, 4, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] : List ℕ) ∨ 150 ≤ rg.val) →
      c_L'.data.regs rg = c_L.data.regs rg := fun rg hrg =>
    hFr rg fun hm => by have ⟨h1, h2⟩ := hDisj rg hm; rcases hrg with h | h; exact h1 h; omega
  exact ⟨hRel.1.of_eq (hKeep _ (Or.inl (by fb3aR1_reg_val))) (hKeep _ (Or.inl (by fb3aR1_reg_val)))
      (hKeep _ (Or.inl (by fb3aR1_reg_val))) (hKeep _ (Or.inl (by fb3aR1_reg_val)))
      (hKeep _ (Or.inl (by fb3aR1_reg_val))) (hKeep _ (Or.inl (by fb3aR1_reg_val))),
    hFits', (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1,
    fun i => (hKeep _ (Or.inr (by fb3aR1_reg_val))).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.1 i), hMem2',
    fun i => (hKeep _ (Or.inr (by fb3aR1_reg_val))).trans ((hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).trans (hR1' i).symm), hMem1'⟩

theorem FB3AR1Rel.set_embR1 {P : FB3AParams} {c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L)
    (d : Fin P.R₁.r) {v : ℕ} (hv : Fits P.w v)
    (c_R1' : RAMCfg P.R₁.r) (c_L' : RAMCfg P.regs)
    (hdR : c_R1'.data = c_R1.data.set d v)
    (hdL : c_L'.data = c_L.data.set (fR (embStage fb3aJ0 P.hr₁ d)) v) :
    FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L' := by
  have hKeep : ∀ rg : Fin P.regs, (rg.val < 150 ∨ 406 ≤ rg.val) → c_L'.data.regs rg = c_L.data.regs rg := fun rg hrg => by
    rw [hdL]; simp [RAMData.set, Function.update_of_ne (r1_ne_of_val (by have := d.isLt; have := P.hr₁; fb3aR1_reg_val) : rg ≠ fR (embStage fb3aJ0 P.hr₁ d))]
  exact ⟨hRel.1.of_eq (hKeep _ (Or.inl (by fb3aR1_reg_val))) (hKeep _ (Or.inl (by fb3aR1_reg_val)))
      (hKeep _ (Or.inl (by fb3aR1_reg_val))) (hKeep _ (Or.inl (by fb3aR1_reg_val)))
      (hKeep _ (Or.inl (by fb3aR1_reg_val))) (hKeep _ (Or.inl (by fb3aR1_reg_val))),
    ⟨fun rg => by rw [hdL]; dsimp only [RAMData.set]; by_cases h : rg = fR (embStage fb3aJ0 P.hr₁ d); subst h; rw [Function.update_self]; exact hv; rw [Function.update_of_ne h]; exact hRel.2.1.1 rg,
     by rw [hdL]; exact hRel.2.1.2⟩,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.1,
    (hKeep _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1,
    fun i => (hKeep _ (Or.inr (by fb3aR1_reg_val))).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
    fun u hu => by rw [hdL]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
    fun i => by
      rw [hdR, hdL]; dsimp only [RAMData.set]
      by_cases hEq : i = d; subst hEq; simp
      rw [Function.update_of_ne (fun h => hEq (embStage_injective fb3aJ0 P.hr₁ (fR_injective h))), Function.update_of_ne hEq]
      exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i,
    fun u hu => by rw [hdR, hdL]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu⟩

/-- Single-step classification outcome for Bank-1 `R₁` (`relocCallUnit2`). -/
inductive FB3AR1StepOutcome {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (ansK : KeyIndQuery S → ℕ) (p_R1 : RAMProgram P.R₁.r) (phIdx basePC exitPC : ℕ)
    (maxTime_R1 Q_R1 S_R1 maxTime_L : ℕ)
    (post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop)
    (fuel c_R1_mp : ℕ) (snap2 : RAMSnapshot P.R₂.r) (caps : SixCaps) (fuel_bh c0 c1 : ℕ)
    (c_R1 : RAMCfg P.R₁.r) (c_L : RAMCfg P.regs) : Prop where
  | detStep (c_R1' : RAMCfg P.R₁.r) (c_L' : RAMCfg P.regs)
      (hExecR : ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 c_R1 =
        ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 c_R1')
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_L')
      (hHalts' : ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 Q_R1 S_R1
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1')
      (hCanon' : ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
        p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) fuel c_R1')
      (hFitsR' : RAMDataFits P.w c_R1'.data)
      (hRel' : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L')
      (hpc' : c_L'.pc = basePC + callOff2 p_R1 c_R1'.pc)
      (hTime' : c_L'.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time))
      (hTimeR : c_R1.time < c_R1'.time ∧ c_R1'.time ≤ maxTime_R1)
      (hTouched : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w))
      (hMemLo : ∀ addr < bankSz P.w, c_L'.data.mem addr = c_L.data.mem addr)
      (hMemSlot0 : ∀ u < P.slotWords, c_L'.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
        c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u))
      (hPres : ∀ rg, IsR1PreservedReg P rg → c_L'.data.regs rg = c_L.data.regs rg)
  | randStep (d s : Fin P.R₁.r)
      (nextR1 : Fin (c_R1.data.regs s + 1) → RAMCfg P.R₁.r)
      (nextL : Fin (c_R1.data.regs s + 1) → RAMCfg P.regs)
      (hpL : P.prog[c_L.pc]? = some (.rand (fR (embStage fb3aJ0 P.hr₁ d)) (fR (embStage fb3aJ0 P.hr₁ s))))
      (hRegS : c_L.data.regs (fR (embStage fb3aJ0 P.hr₁ s)) = c_R1.data.regs s)
      (hFitS : Fits P.w (c_R1.data.regs s))
      (hTimeL : c_L.time + 1 ≤ maxTime_L)
      (hNextLDef : ∀ v, nextL v = ⟨c_L.pc + 1, c_L.data.set (fR (embStage fb3aJ0 P.hr₁ d)) v.val,
        c_L.time + 1, c_L.queries, c_L.touched⟩)
      (hExecR : ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 c_R1 =
        (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inl (c_R1.data.regs s)) :
          OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (Fin (c_R1.data.regs s + 1))) >>= fun v =>
          ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 (nextR1 v))
      (hSimL : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L) =
        (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)) (.inl (c_R1.data.regs s)) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)) (Fin (c_R1.data.regs s + 1))) >>=
          fun v =>
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L (nextL v)))
      (hBr : ∀ v,
        ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 Q_R1 S_R1
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
          (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel (nextR1 v) ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
          p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) fuel (nextR1 v) ∧
        RAMDataFits P.w (nextR1 v).data ∧
        FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 (nextR1 v) (nextL v) ∧
        (nextL v).pc = basePC + callOff2 p_R1 (nextR1 v).pc ∧
        (nextL v).time ≤ c_L.time + 2 * ((nextR1 v).time - c_R1.time) ∧
        (c_R1.time < (nextR1 v).time ∧ (nextR1 v).time ≤ maxTime_R1) ∧
        (nextL v).touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) ∧
        (∀ addr < bankSz P.w, (nextL v).data.mem addr = c_L.data.mem addr) ∧
        (∀ u < P.slotWords, (nextL v).data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
          c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
        (∀ rg, IsR1PreservedReg P rg → (nextL v).data.regs rg = c_L.data.regs rg))
  | haltExit (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_exit : RAMCfg P.regs)
      (hExecR : ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 c_R1 =
        pure (some (out_R1, c_R1_end)))
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_exit)
      (hPost : post_R1 out_R1 ⟨c_R1_end.data, c_R1_end.touched⟩)
      (hFitsEnd : RAMDataFits P.w c_R1_end.data)
      (hRelEnd : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1_end c_exit)
      (hpcEx : c_exit.pc = exitPC)
      (hOutEq : unpackWords P.w c_exit.data.mem (c_exit.data.regs regAPtr)
        (c_exit.data.regs regALen) = out_R1)
      (hOutBounds : bankSz P.w ≤ c_exit.data.regs regAPtr ∧
        c_exit.data.regs regAPtr + wordsFor P.w (c_exit.data.regs regALen) ≤ 2 * bankSz P.w)
      (hTimeEx : c_exit.time ≤ c_L.time + 2 * (c_R1_end.time - c_R1.time) + 6)
      (hTimeR : c_R1.time < c_R1_end.time ∧ c_R1_end.time ≤ maxTime_R1)
      (hTouched : c_exit.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w))
      (hMemLo : ∀ addr < bankSz P.w, c_exit.data.mem addr = c_L.data.mem addr)
      (hMemSlot0 : ∀ u < P.slotWords, c_exit.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
        c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u))
      (hPres : ∀ rg, IsR1PreservedReg P rg → c_exit.data.regs rg = c_L.data.regs rg)
  | mprimAbort (mp : (MPrimGA ℓ Pt).Domain) (rem : List Bool) (ptr len outR outLen : Fin P.R₁.r)
      (c_ab : RAMCfg P.regs)
      (hc0 : c_R1_mp = 0)
      (hp : p_R1[c_R1.pc]? = some (.query ptr len outR outLen))
      (hpre : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1)
      (hFitsIn : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)))
      (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + BhGA S ℓ).Domain)
        (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) =
        some (.inl mp, rem))
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_ab)
      (hpcAb : c_ab.pc = P.abortPC)
      (hSysAb : FB3ASysInv P c_ab.data)
      (hTouchedAb : c_ab.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w))
      (hTimeAb : c_ab.time ≤ c_L.time + 22)
  | mprimStep (mp : (MPrimGA ℓ Pt).Domain) (rem : List Bool) (ptr len outR outLen : Fin P.R₁.r)
      (c_q : RAMCfg P.regs)
      (nextR1 : { a : (MPrimGA ℓ Pt).Range mp //
        ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK) (.inl mp) a } → RAMCfg P.R₁.r)
      (c_after nextL : { a : (MPrimGA ℓ Pt).Range mp //
        ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK) (.inl mp) a } → RAMCfg P.regs)
      (hcPos : 1 ≤ c_R1_mp)
      (hpR : p_R1[c_R1.pc]? = some (.query ptr len outR outLen))
      (hpreR : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1)
      (hFitsInR : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)))
      (hDecR : BitCodec.decode (α := (MPrimGA ℓ Pt + BhGA S ℓ).Domain)
        (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) =
        some (.inl mp, rem))
      (hPreL : DetNonQuery P.w P.prog maxTime_L c_L c_q)
      (hpL : P.prog[c_q.pc]? = some (.query regAPtr regALen regAOut regOutLen))
      (hpreL : c_q.time + (1 + wordsFor P.w (c_q.data.regs regALen)) ≤ maxTime_L)
      (hFitsInL : Fits P.w (c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen)))
      (hDecL : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
        (unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) =
        some (.inl mp, rem))
      (hSimL : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L) =
        (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)) (.inr (.inl mp)) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)) _) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L (nextL ans)))
      (hBr : ∀ ans,
        let bits := BitCodec.encode (⟨.inl mp, ans.1⟩ :
          Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain, (MPrimGA ℓ Pt + keyIndSpec S).Range q')
        let ws := packBits P.w bits
        let nw := wordsFor P.w (c_q.data.regs regALen)
        c_after ans =
          { pc := c_q.pc + 1
            data := ⟨Function.update c_q.data.regs regOutLen bits.length,
              writeWords c_q.data.mem (c_q.data.regs regAOut) ws⟩
            time := c_q.time + 1 + nw + ws.length
            queries := c_q.queries + 1
            touched := c_q.touched ∪
              Finset.Ico (c_q.data.regs regAPtr) (c_q.data.regs regAPtr + nw) ∪
              Finset.Ico (c_q.data.regs regAOut) (c_q.data.regs regAOut + ws.length) } ∧
        nextR1 ans =
          { pc := c_R1.pc + 1
            data := ⟨Function.update c_R1.data.regs outLen bits.length,
              writeWords c_R1.data.mem (c_R1.data.regs outR) ws⟩
            time := c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) + ws.length
            queries := c_R1.queries + 1
            touched := c_R1.touched ∪
              Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) ∪
              Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length) } ∧
        Fits P.w bits.length ∧
        Fits P.w (c_R1.data.regs outR + ws.length) ∧
        Fits P.w (c_q.data.regs regAOut + ws.length) ∧
        (c_after ans).time ≤ maxTime_L ∧
        DetNonQuery P.w P.prog maxTime_L (c_after ans) (nextL ans) ∧
        nw + ws.length ≤ 4096 ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 Q_R1 S_R1
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
          (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel (nextR1 ans) ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
          p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) fuel (nextR1 ans) ∧
        RAMDataFits P.w (nextR1 ans).data ∧
        FB3AR1Rel P (c_R1_mp - 1) snap2 caps fuel_bh c0 c1 (nextR1 ans) (nextL ans) ∧
        (nextL ans).pc = basePC + callOff2 p_R1 (nextR1 ans).pc ∧
        (nextL ans).time ≤ c_L.time + 2 * ((nextR1 ans).time - c_R1.time) + fb3aStepGlueR1Mp ∧
        (c_R1.time < (nextR1 ans).time ∧ (nextR1 ans).time ≤ maxTime_R1) ∧
        (nextL ans).touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) ∧
        (∀ addr < bankSz P.w, (nextL ans).data.mem addr = c_L.data.mem addr) ∧
        (∀ u < P.slotWords, (nextL ans).data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
          c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
        (∀ rg, IsR1PreservedReg P rg → (nextL ans).data.regs rg = c_L.data.regs rg))
  | gameQuery (gq : (BhGA S ℓ).Domain) (rem : List Bool) (ptr len outR outLen : Fin P.R₁.r)
      (k : ℕ) (hk : k < (advQuerySitesAux 0 p_R1).length) (c_g : RAMCfg P.regs)
      (hpR : p_R1[c_R1.pc]? = some (.query ptr len outR outLen))
      (hpreR : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1)
      (hFitsInR : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)))
      (hDecR : BitCodec.decode (α := (MPrimGA ℓ Pt + BhGA S ℓ).Domain)
        (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) =
        some (.inr gq, rem))
      (hGqLen : (BitCodec.encode gq).length ≤ P.nIO)
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_g)
      (hpcG : c_g.pc = P.r1GameQPC)
      (hSysG : FB3ASysInv P c_g.data)
      (hFitsG : RAMDataFits P.w c_g.data)
      (hCapsG : c_g.data.regs fbCapR1Mp = c_R1_mp ∧
        c_g.data.regs fbCapR2Mp = caps.1 ∧ c_g.data.regs fbCapRo = caps.2.1 ∧
        c_g.data.regs fbCapSend = caps.2.2.1 ∧ c_g.data.regs fbCapRecv = caps.2.2.2.1 ∧
        c_g.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_g.data.regs fbCapTot = caps.2.2.2.2.2 ∧
        c_g.data.regs fbBhTot = fuel_bh ∧ c_g.data.regs fbKindCnt0 = c0 ∧
        c_g.data.regs fbKindCnt1 = c1)
      (hEmbR2G : ∀ i : Fin P.R₂.r, c_g.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i)
      (hMemSnapG : ∀ u < bankSz P.w, c_g.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
      (hEmbR1G : ∀ i : Fin P.R₁.r, c_g.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = c_R1.data.regs i)
      (hMemR1G : ∀ u < bankSz P.w, c_g.data.mem (bankSz P.w + u) = c_R1.data.mem u)
      (hMemLoG : ∀ addr < bankSz P.w, c_g.data.mem addr = c_L.data.mem addr)
      (hMemSlot0G : ∀ u < P.slotWords, c_g.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
        c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u))
      (hPresG : ∀ rg, IsR1PreservedReg P rg → c_g.data.regs rg = c_L.data.regs rg)
      (hUnpG : unpackWords P.w c_g.data.mem (c_g.data.regs regAPtr) (c_g.data.regs regALen) =
        true :: BitCodec.encode gq)
      (hSrcBankG : bankSz P.w ≤ c_g.data.regs regAPtr ∧
        c_g.data.regs regAPtr + wordsFor P.w (c_g.data.regs regALen) ≤ 2 * bankSz P.w)
      (hRetIdxG : c_g.data.regs regRetIdx = k)
      (hPhG : c_g.data.regs (sSavePh fb3aJ0) = phIdx)
      (hTouchedG : c_g.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w))
      (hTimeG : c_g.time ≤ c_L.time + 17)
      (hSite : (advQuerySitesAux 0 p_R1)[k]'hk = (c_R1.pc, ptr, len, outR, outLen))
      (hRetAns : ∀ (ans : (BhGA S ℓ).Range gq) (out_R : List Bool),
        BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
          BitCodec.encode gq ++ out_R →
        out_R.length ≤ bhAnsBudgetTight S ℓ gq →
        let bits := BitCodec.encode (⟨.inr gq, ans⟩ :
          Σ q' : (MPrimGA ℓ Pt + BhGA S ℓ).Domain, (MPrimGA ℓ Pt + BhGA S ℓ).Range q')
        let ws := packBits P.w bits
        let c_R1' : RAMCfg P.R₁.r :=
          { pc := c_R1.pc + 1
            data := ⟨Function.update c_R1.data.regs outLen bits.length,
              writeWords c_R1.data.mem (c_R1.data.regs outR) ws⟩
            time := c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) + ws.length
            queries := c_R1.queries + 1
            touched := c_R1.touched ∪
              Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) ∪
              Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length) }
        Fits P.w bits.length ∧
        Fits P.w (c_R1.data.regs outR + ws.length) ∧
        (c_R1.time < c_R1'.time ∧ c_R1'.time ≤ maxTime_R1) ∧
        (bankSz P.w ≤ c_g.data.regs regAOut ∧
          c_g.data.regs regAOut + wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) ≤
            2 * bankSz P.w) ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 Q_R1 S_R1
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
          (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1' ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
          p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) fuel c_R1' ∧
        RAMDataFits P.w c_R1'.data ∧
        (∀ (snap2' : RAMSnapshot P.R₂.r) (caps' : SixCaps) (fuel' c0' c1' : ℕ)
           (c_disp : RAMCfg P.regs),
          c_disp.pc = relocCallDispPC2 basePC p_R1 →
          FB3ASysInv P c_disp.data →
          RAMDataFits P.w c_disp.data →
          c_disp.data.regs regRetIdx = k →
          c_disp.data.regs regOutLen = bits.length →
          c_disp.data.regs fbCapR1Mp = c_R1_mp →
          c_disp.data.regs fbCapR2Mp = caps'.1 ∧ c_disp.data.regs fbCapRo = caps'.2.1 ∧
            c_disp.data.regs fbCapSend = caps'.2.2.1 ∧ c_disp.data.regs fbCapRecv = caps'.2.2.2.1 ∧
            c_disp.data.regs fbCapOn = caps'.2.2.2.2.1 ∧ c_disp.data.regs fbCapTot = caps'.2.2.2.2.2 →
          c_disp.data.regs fbBhTot = fuel' ∧ c_disp.data.regs fbKindCnt0 = c0' ∧
            c_disp.data.regs fbKindCnt1 = c1' →
          (∀ i : Fin P.R₂.r, c_disp.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2'.data.regs i) →
          (∀ u < bankSz P.w, c_disp.data.mem (2 * bankSz P.w + u) = snap2'.data.mem u) →
          (∀ i : Fin P.R₁.r, c_disp.data.regs (fR (embStage fb3aJ0 P.hr₁ i)) = c_R1.data.regs i) →
          (∀ u < bankSz P.w, c_disp.data.mem (bankSz P.w + u) =
            writeWords c_g.data.mem (c_g.data.regs regAOut) ws (bankSz P.w + u)) →
          (∀ addr < bankSz P.w, c_disp.data.mem addr = c_L.data.mem addr) →
          (∀ u < P.slotWords, c_disp.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
            c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) →
          (∀ rg, IsR1PreservedReg P rg → c_disp.data.regs rg = c_L.data.regs rg) →
          c_disp.time + 82 ≤ maxTime_L →
          ∃ c_n : RAMCfg P.regs,
            DetNonQuery P.w P.prog maxTime_L c_disp c_n ∧
            c_n.pc = basePC + callOff2 p_R1 c_R1'.pc ∧
            FB3AR1Rel P c_R1_mp snap2' caps' fuel' c0' c1' c_R1' c_n ∧
            c_n.touched = c_disp.touched ∧
            c_n.time ≤ c_disp.time + 82 ∧
            (∀ addr < bankSz P.w, c_n.data.mem addr = c_L.data.mem addr) ∧
            (∀ u < P.slotWords, c_n.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
              c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
            (∀ rg, IsR1PreservedReg P rg → c_n.data.regs rg = c_L.data.regs rg)))

set_option maxHeartbeats 2400000 in
/-- Single-step Bank-1 `R₁` (`relocCallUnit2`) simulation lemma! -/
theorem fb3aR1_step {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansK : KeyIndQuery S → ℕ)
    (p_R1 : RAMProgram P.R₁.r) (phIdx basePC exitPC : ℕ)
    (hPh : phIdx < 3)
    (hDispTgt : ([P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp][phIdx]'hPh) =
      relocCallDispPC2 basePC p_R1)
    (hLen40 : p_R1.length < 2 ^ 40)
    (hProg : ProgAt P.prog basePC
      (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
        (bankSz P.w) (bankSz P.w) basePC (P.r1QPC + 6 * phIdx) exitPC P.abortPC p_R1))
    {maxTime_R1 Q_R1 S_R1 maxTime_L : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {fuel c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps} {fuel_bh c0 c1 : ℕ}
    {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs}
    (hHalts : ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 Q_R1 S_R1
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 (fuel + 1) c_R1)
    (hCanon : ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
      p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) (fuel + 1) c_R1)
    (hFitsR : RAMDataFits P.w c_R1.data)
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L)
    (hpcL : c_L.pc = basePC + callOff2 p_R1 c_R1.pc)
    (hTime : c_L.time + 2 * (maxTime_R1 - c_R1.time) + fb3aStepGlueR1Mp * c_R1_mp + 40 ≤ maxTime_L) :
    FB3AR1StepOutcome (S := S) (ℓ := ℓ) (Pt := Pt) P ansK p_R1 phIdx basePC exitPC
      maxTime_R1 Q_R1 S_R1 maxTime_L post_R1 fuel c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L := by
  let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
  let W₂ := MPrimGA ℓ Pt + keyIndSpec S
  let ansW1 : W₁.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
  let ansB : W₂.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  have hwLo := G.hw_lo
  have hPow := G.pow_eq
  have hBkGe := G.bank_ge_32
  have hNoFault := hHalts.2.2.2.2.2 .fault
  -- Split `relocCallUnit2 = ((body ++ qStubs) ++ hStubs) ++ disp`
  unfold relocCallUnit2 at hProg
  obtain ⟨hP1, hDispP0⟩ := ProgAt.split_append hProg
  obtain ⟨hP2, hHStubsP0⟩ := ProgAt.split_append hP1
  obtain ⟨hBodyP, hQStubsP0⟩ := ProgAt.split_append hP2
  let qSites := advQuerySitesAux 0 p_R1
  let hSites := advHaltSitesAux 0 p_R1
  let qStubsBase := basePC + (p_R1.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  have hDispEq : dispBase = relocCallDispPC2 basePC p_R1 := rfl
  have hQStubsP : ProgAt P.prog qStubsBase
      (compileCallQStubsAux (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w)
        (P.r1QPC + 6 * phIdx) qStubsBase 0 qSites) := by
    simpa [qStubsBase, compileCallBodyAux2_length, Nat.add_assoc] using hQStubsP0
  have hHStubsP : ProgAt P.prog hStubsBase
      (compileCallHStubsAux (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (bankSz P.w) exitPC
        hStubsBase hSites) := by
    simpa [hStubsBase, qStubsBase, compileCallBodyAux2_length, compileCallQStubsAux_length,
      Nat.add_assoc] using hHStubsP0
  have hDispP : ProgAt P.prog (relocCallDispPC2 basePC p_R1)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0
        (relocCallDispPC2 basePC p_R1)
        (callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) basePC p_R1 qSites)) := by
    simpa [relocCallDispPC2, hStubsBase, qStubsBase, compileCallBodyAux2_length,
      compileCallQStubsAux_length, compileCallHStubsAux_length, Nat.add_assoc] using hDispP0
  have hpc_lt : c_R1.pc < p_R1.length := by
    by_contra hGe
    have hNone : p_R1[c_R1.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
    exact hNoFault (by simp [ramStepWithin, hNone, supportAnsAt])
  have hBodyInstr := compileCallBodyAux2_progAt (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
    basePC qStubsBase hStubsBase P.abortPC p_R1 basePC 0 0 0 p_R1 hBodyP c_R1.pc hpc_lt
  dsimp only at hBodyInstr
  change match p_R1[c_R1.pc]'hpc_lt with | _ => _ at hBodyInstr
  have hOffEq : basePC + ((p_R1.take c_R1.pc).map callInstrLen2).sum = c_L.pc := hpcL.symm
  have hStepTime1 : c_R1.time + 1 ≤ maxTime_R1 := by
    by_contra hGt
    have hPre : ¬ (c_R1.time + ramInstrPreCost P.w RAMMacros.none (p_R1[c_R1.pc]'hpc_lt) c_R1.data.regs ≤ maxTime_R1) := by
      cases p_R1[c_R1.pc]'hpc_lt <;> simp [ramInstrPreCost] <;> omega
    exact hNoFault (by simp [ramStepWithin, List.getElem?_eq_getElem hpc_lt, hPre, supportAnsAt])
  have hpc_succ : ∀ (c_R1' : RAMCfg P.R₁.r),
      ramRunHaltsAt W₁ P.w p_R1 maxTime_R1 Q_R1 S_R1 ansW1 (fun s => ∀ a ∈ s, a < bankSz P.w)
        post_R1 fuel c_R1' → c_R1'.pc < p_R1.length := fun c_R1' hH' => by
    cases fuel with
    | zero => exact False.elim hH'
    | succ _ =>
        by_contra hGe
        have hN : p_R1[c_R1'.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
        exact hH'.2.2.2.2.2 .fault (by simp [ramStepWithin, hN, supportAnsAt])
  have hStepDet : ∀ (c_R1' : RAMCfg P.R₁.r),
      ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1 = pure (.next c_R1') →
      ramExec (spec := W₁) P.w p_R1 maxTime_R1 c_R1 = ramExec (spec := W₁) P.w p_R1 maxTime_R1 c_R1' ∧
      ramRunHaltsAt W₁ P.w p_R1 maxTime_R1 Q_R1 S_R1 ansW1 (fun s => ∀ a ∈ s, a < bankSz P.w)
        post_R1 fuel c_R1' ∧
      ramCanonQueriesWhere W₁ P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO) p_R1 maxTime_R1 ansW1 fuel c_R1' ∧
      RAMDataFits P.w c_R1'.data := fun c_R1' hSt => by
    have hMem : RAMStep.next c_R1' ∈ supportAnsAt (spec := W₁) ansW1
        (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1) := by
      rw [hSt]; simp [supportAnsAt]
    refine ⟨by rw [ramExec_step P.w p_R1 maxTime_R1 c_R1 (by omega), hSt, pure_bind],
      hHalts.2.2.2.2.2 (.next c_R1') hMem, hCanon.2 (.next c_R1') hMem,
      (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansW1 _ hMem)).1 c_R1' rfl⟩
  have hMkDet : ∀ (c_R1' : RAMCfg P.R₁.r) (c_L' : RAMCfg P.regs),
      ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1 = pure (.next c_R1') →
      DetNonQuery P.w P.prog maxTime_L c_L c_L' →
      FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L' →
      c_L'.pc = basePC + callOff2 p_R1 c_R1'.pc →
      c_L'.time ≤ c_L.time + 2 * (c_R1'.time - c_R1.time) →
      (c_R1.time < c_R1'.time ∧ c_R1'.time ≤ maxTime_R1) →
      c_L'.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) →
      (∀ addr < bankSz P.w, c_L'.data.mem addr = c_L.data.mem addr) →
      (∀ u < P.slotWords, c_L'.data.mem (fb3aAdvQSlot P.w P.slotWords + u) = c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) →
      (∀ rg, IsR1PreservedReg P rg → c_L'.data.regs rg = c_L.data.regs rg) →
      FB3AR1StepOutcome (S := S) (ℓ := ℓ) (Pt := Pt) P ansK p_R1 phIdx basePC exitPC
        maxTime_R1 Q_R1 S_R1 maxTime_L post_R1 fuel c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L :=
    fun c_R1' c_L' hSt dL hRel' hpc' htL htR hTc' hMLo hMS0 hPr => by
      obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' hSt
      exact .detStep c_R1' c_L' hEx dL hH' hC' hF' hRel' hpc' htL htR hTc' hMLo hMS0 hPr
  by_cases hDet : isDetRAMInstr (p_R1[c_R1.pc]'hpc_lt) = true
  · let regOf : Fin P.R₁.r → Fin P.regs := fun i => fR (embStage fb3aJ0 P.hr₁ i)
    have hCode : ProgAt P.prog c_L.pc (relocDetCode regOf (some (regTmp1, sBank fb3aJ0)) p_R1.length basePC
        P.abortPC (callOff2 p_R1) (p_R1[c_R1.pc]'hpc_lt)) := by
      rw [← hOffEq]
      cases hI : p_R1[c_R1.pc]'hpc_lt with
      | branch cnd _ =>
          rw [hI] at hBodyInstr
          cases cnd <;> simpa [relocDetCode, compileCallInstr2, mapCond, regOf] using hBodyInstr
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ =>
          rw [hI] at hBodyInstr; simpa [relocDetCode, compileCallInstr2, regOf] using hBodyInstr
      | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
    have hOffSucc : callOff2 p_R1 (c_R1.pc + 1) = callOff2 p_R1 c_R1.pc +
        (relocDetCode regOf (some (regTmp1, sBank fb3aJ0)) p_R1.length basePC P.abortPC (callOff2 p_R1) (p_R1[c_R1.pc]'hpc_lt)).length := by
      rw [callOff2_succ p_R1 hpc_lt]
      cases hI : p_R1[c_R1.pc]'hpc_lt with
      | branch cnd _ => cases cnd <;> rfl
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ => rfl
      | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
    have hLenLe := relocDetCode_length_le regOf (some (regTmp1, sBank fb3aJ0)) p_R1.length basePC P.abortPC (callOff2 p_R1) _ hDet
    simp only [Option.isSome_some, ↓reduceIte] at hLenLe
    obtain ⟨c_R1', c_L', hSW, _, dL, hpc', htL', htR', htRLe, _, hRegs', hFr', hMem', hMemOut', hTc'⟩ :=
      relocDetStep_dnq (G := W₁) (w := P.w) (maxTime_L := maxTime_L) (bankBase := bankSz P.w) (bankSize := bankSz P.w)
        regOf (fun _ _ h => embStage_injective fb3aJ0 P.hr₁ (fR_injective h))
        (some (regTmp1, sBank fb3aJ0)) (callOff2 p_R1) (List.getElem?_eq_getElem hpc_lt) hDet hCode hpcL hOffSucc
        hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (fun _ h => by cases h; exact hRel.1.2.2.2.2.1)
        (fun _ i h => by cases h; exact (embR1_ne_of_val P (x := regTmp1) (by fb3aR1_reg_val) i).symm)
        (by simp) (by omega) (by omega)
        (fun h => hNoFault (by rw [h]; simp [supportAnsAt]))
        (fun c' hSt => by
          have hH' := (hStepDet c' hSt).2.1
          cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.2.2.1)
        (fun c' hSt => hpc_succ c' (hStepDet c' hSt).2.1)
    have hKeep : ∀ rg : Fin P.regs, (rg.val < 150 ∨ 406 ≤ rg.val) → rg.val ≠ 16 → c_L'.data.regs rg = c_L.data.regs rg :=
      fun rg hRg hNe16 => hFr' rg (fun i => r1_ne_of_val (by have := i.isLt; have := P.hr₁; dsimp only [regOf]; fb3aR1_reg_val))
        (fun _ h => by cases h; exact r1_ne_of_val (by fb3aR1_reg_val))
    have hRel' : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L' :=
      ⟨hRel.1.of_eq (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)) (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val))
        (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)) (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val))
        (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)) (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)),
       dL.preserves_ramDataFits hRel.2.1,
       (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)).trans hRel.2.2.1,
       (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)).trans hRel.2.2.2.1,
       (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)).trans hRel.2.2.2.2.1,
       (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)).trans hRel.2.2.2.2.2.1,
       (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)).trans hRel.2.2.2.2.2.2.1,
       (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)).trans hRel.2.2.2.2.2.2.2.1,
       (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)).trans hRel.2.2.2.2.2.2.2.2.1,
       (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.1,
       (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.2.1,
       (hKeep _ (Or.inl (by fb3aR1_reg_val)) (by fb3aR1_reg_val)).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1,
       fun i => (hKeep _ (Or.inr (by fb3aR1_reg_val)) (by fb3aR1_reg_val)).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
       fun u hu => (hMemOut' _ (Or.inr (by omega))).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu),
       hRegs', hMem'⟩
    exact hMkDet c_R1' c_L' hSW dL hRel' hpc' (by omega) ⟨by omega, htRLe⟩
      (by simpa [show bankSz P.w + bankSz P.w = 2 * bankSz P.w by omega] using hTc')
      (fun a ha => hMemOut' a (Or.inl ha))
      (fun u hu => hMemOut' _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; omega)))
      (fun rg hP => hFr' rg (fun i => isR1PreservedReg_ne_embR1 P hP i)
        (fun _ h => by cases h; exact isR1PreservedReg_ne_low P hP regTmp1 (by fb3aR1_reg_val)))
  cases hI : p_R1[c_R1.pc]'hpc_lt with
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
      simp [hI, isDetRAMInstr] at hDet
  | rand d s =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      have hp_R : p_R1[c_R1.pc]? = some (.rand d s) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hp_L : P.prog[c_L.pc]? = some (.rand (fR (embStage fb3aJ0 P.hr₁ d)) (fR (embStage fb3aJ0 P.hr₁ s))) := by
        rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 0 (by simp [compileCallInstr2])
      have hFitS : Fits P.w (c_R1.data.regs s) := hFitsR.1 s
      let nextR1 : Fin (c_R1.data.regs s + 1) → RAMCfg P.R₁.r := fun v => ⟨c_R1.pc + 1, c_R1.data.set d v.val, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
      let nextL : Fin (c_R1.data.regs s + 1) → RAMCfg P.regs := fun v => ⟨c_L.pc + 1, c_L.data.set (fR (embStage fb3aJ0 P.hr₁ d)) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩
      refine .randStep d s nextR1 nextL hp_L (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s) hFitS (by omega) (fun _ => rfl)
        (fb3aRamExec_rand_raw (spec := W₁) P.w maxTime_R1 c_R1 hp_R hStepTime1 hFitS)
        (simulateQ_ramExec_rand' (spec := W₂) (ansB := ansB) P.w maxTime_L c_L hp_L (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s) (by omega) hFitS) fun v => ?_
      have hvFit : Fits P.w v.val := by unfold Fits at hFitS ⊢; omega
      have hMemV : RAMStep.next (nextR1 v) ∈ supportAnsAt (spec := W₁) ansW1 (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1) := by
        unfold ramStepWithin ramStep; simp only [hp_R, ramInstrPreCost, hStepTime1, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
        exact ⟨v, by simp [restrictAnsAt], by simp [hvFit, nextR1, show c_R1.time < maxTime_R1 by omega]⟩
      exact ⟨hHalts.2.2.2.2.2 (.next (nextR1 v)) hMemV, hCanon.2 (.next (nextR1 v)) hMemV,
        (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansW1 _ hMemV)).1 (nextR1 v) rfl,
        hRel.set_embR1 d hvFit (nextR1 v) (nextL v) rfl rfl,
        by dsimp [nextL, nextR1]; rw [hpcL, callOff2_succ p_R1 hpc_lt, hI]; simp [callInstrLen2]; omega,
        by dsimp [nextL, nextR1]; omega, by dsimp [nextR1]; omega, Finset.subset_union_left, fun _ _ => rfl, fun _ _ => rfl,
        fun rg hP => by simp [nextL, RAMData.set, Function.update_of_ne (isR1PreservedReg_ne_embR1 P hP d)]⟩
  | «macro» id ptr len outR outLen =>
      exfalso; have hp_R : p_R1[c_R1.pc]? = some (.«macro» id ptr len outR outLen) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, RAMMacros.none, supportAnsAt])
  | halt ptr len =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      obtain ⟨m, hm, hJmpH, hSiteH⟩ := hBodyInstr
      have hp_R : p_R1[c_R1.pc]? = some (.halt ptr len) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hpre_R : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 := by
        by_contra hN; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hN, supportAnsAt])
      have hFitsIn_R : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) := by
        by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hN, supportAnsAt])
      let nw := wordsFor P.w (c_R1.data.regs len)
      let out_R1 := unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)
      let c_R1_end : RAMCfg P.R₁.r := { c_R1 with time := c_R1.time + 1 + nw, touched := c_R1.touched ∪ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw) }
      have hStepH : ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1 = pure (.halt out_R1 c_R1_end) := by
        simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, nw, out_R1, c_R1_end, Nat.add_assoc]
      obtain ⟨_, _, _, hMemEnd, hPostEnd⟩ := hHalts.2.2.2.2.2 (.halt out_R1 c_R1_end) (by rw [hStepH]; simp [supportAnsAt])
      have hRangeIn : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw), x < bankSz P.w := fun x hx => hMemEnd x (Finset.mem_union_right _ hx)
      have hPtrLt : c_R1.data.regs len ≠ 0 → c_R1.data.regs ptr < bankSz P.w := fun hne => by
        have hpos : 1 ≤ nw := by dsimp [nw]; simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
        exact hRangeIn (c_R1.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      let c_st : RAMCfg P.regs := ⟨hStubsBase + 5 * m, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
      have dJmp : DetNonQuery P.w P.prog maxTime_L c_L c_st := dnq_jump c_L (by rw [← hOffEq]; simpa using hJmpH 0 (by simp)) (by omega)
      have hHStubP := compileCallHStubsAux_progAt (embStage fb3aJ0 P.hr₁) (bankSz P.w) exitPC hStubsBase hSites hHStubsP m hm
      rw [hSiteH] at hHStubP
      obtain ⟨c_ex, dStub, hpcEx, hmemEx, _, htcEx, htEx, hAPEx, hALEx, hFrEx⟩ :=
        compileCallHStub_detNonQuery P G (maxTime := maxTime_L) hHStubP c_st rfl hRel.1.1
          (fun hne => by rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ptr]; rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len] at hne; exact hPtrLt hne) (by dsimp [c_st]; omega)
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len, hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ptr] at hAPEx
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len] at hALEx
      have hRelEnd : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1_end c_ex :=
        hRel.of_frame [regAPtr, regALen] (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFrEx rg h.1 h.2)
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> constructor <;> fb3aR1_reg_val)
          ((dJmp.trans dStub).preserves_ramDataFits hRel.2.1) (fun _ => rfl)
          (fun u hu => by rw [hmemEx]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
          (fun u hu => by rw [hmemEx]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
      have hOutB : bankSz P.w ≤ c_ex.data.regs regAPtr ∧ c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ 2 * bankSz P.w := by
        rw [hAPEx, hALEx]; by_cases hl0 : c_R1.data.regs len = 0
        · simp [hl0, wordsFor_zero]; omega
        · simp only [hl0, ↓reduceIte]
          have hpos : 1 ≤ nw := by dsimp [nw]; simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
          have hEnd := hRangeIn (c_R1.data.regs ptr + nw - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); dsimp [nw] at hEnd; omega
      exact .haltExit out_R1 c_R1_end c_ex (by rw [ramExec_step P.w p_R1 maxTime_R1 c_R1 (by omega), hStepH, pure_bind])
        (dJmp.trans dStub) hPostEnd hFitsR hRelEnd hpcEx
        (by rw [hmemEx, hAPEx, hALEx, Nat.add_comm (bankSz P.w)]; exact unpackWords_bank_eq hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hRangeIn)
        hOutB (by dsimp [c_st, c_R1_end] at htEx ⊢; omega) (by dsimp [c_R1_end]; omega)
        (fun x hx => Finset.mem_union_left _ (by rw [htcEx] at hx; exact hx))
        (fun _ _ => by rw [hmemEx]) (fun _ _ => by rw [hmemEx])
        (fun rg hP => hFrEx rg (isR1PreservedReg_ne_low P hP regAPtr (by fb3aR1_reg_val)) (isR1PreservedReg_ne_low P hP regALen (by fb3aR1_reg_val)))
  | query ptr len outR outLen =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      obtain ⟨k, hk, hJmpQ, hSiteQ⟩ := hBodyInstr
      have hp_R : p_R1[c_R1.pc]? = some (.query ptr len outR outLen) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hpre_R : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 := by
        by_contra hN; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hN, supportAnsAt])
      have hFitsIn_R : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) := by
        by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hN, supportAnsAt])
      have hQPre := hHalts.2.2.2.2.1; unfold ramQueryPreOK at hQPre; simp only [hp_R] at hQPre
      have hRangeIn : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)), x < bankSz P.w :=
        fun x hx => hQPre.2.2 x (Finset.mem_union_right _ hx)
      cases hDec_R : BitCodec.decode (α := W₁.Domain) (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) with
      | none => exfalso; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, supportAnsAt])
      | some p =>
      rcases p with ⟨q, rem⟩
      have hCanonHere := hCanon.1; simp only [hp_R] at hCanonHere; have hQBuf := hCanonHere (by omega)
      have hPtrLt : c_R1.data.regs len ≠ 0 → c_R1.data.regs ptr < bankSz P.w := fun hne => by
        have hpos : 1 ≤ wordsFor P.w (c_R1.data.regs len) := by simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
        exact hRangeIn (c_R1.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      have hSitesLen : qSites.length ≤ p_R1.length := advQuerySitesAux_length_le 0 p_R1
      have hPow40 : 2 ^ 40 < 2 ^ P.w := Nat.pow_lt_pow_right (by decide) (by omega)
      have hFitK : Fits P.w k := by unfold Fits; dsimp only [qSites] at hSitesLen; omega
      let c_st : RAMCfg P.regs := ⟨qStubsBase + 11 * k, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
      have dJmp : DetNonQuery P.w P.prog maxTime_L c_L c_st := dnq_jump c_L (by rw [← hOffEq]; simpa using hJmpQ 0 (by simp)) (by omega)
      have hQStubP := compileCallQStubsAux_progAt (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w) (P.r1QPC + 6 * phIdx) qStubsBase 0 qSites hQStubsP k hk
      rw [hSiteQ, Nat.zero_add] at hQStubP
      obtain ⟨c_rt, dStub, hpcRt, hmemRt, _, htcRt, htRt, hAPRt, hALRt, hAORt, hRetRt, hFrRt⟩ :=
        compileCallQStub_detNonQuery P G (maxTime := maxTime_L) hQStubP c_st rfl hRel.1.1
          (fun hne => by rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ptr]; rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len] at hne; exact hPtrLt hne)
          hFitK (by dsimp [c_st]; omega)
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len, hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ptr] at hAPRt
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len] at hALRt
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 outR] at hAORt
      have hSysRt : FB3ASysInv P c_rt.data :=
        hRel.1.of_eq (hFrRt _ (r1_not_mem_of_val (by fb3aR1_reg_val))) (hFrRt _ (r1_not_mem_of_val (by fb3aR1_reg_val)))
          (hFrRt _ (r1_not_mem_of_val (by fb3aR1_reg_val))) (hFrRt _ (r1_not_mem_of_val (by fb3aR1_reg_val)))
          (hFrRt _ (r1_not_mem_of_val (by fb3aR1_reg_val))) (hFrRt _ (r1_not_mem_of_val (by fb3aR1_reg_val)))
      have hUnpRt : unpackWords P.w c_rt.data.mem (c_rt.data.regs regAPtr) (c_rt.data.regs regALen) =
          unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len) := by
        rw [hmemRt, hAPRt, hALRt, Nat.add_comm (bankSz P.w)]; exact unpackWords_bank_eq hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hRangeIn
      have hAPInBank : bankSz P.w ≤ c_rt.data.regs regAPtr ∧ c_rt.data.regs regAPtr < 2 * bankSz P.w := by
        rw [hAPRt]; split_ifs with hl0; omega; have := hPtrLt hl0; omega
      have hSrcBankRt : bankSz P.w ≤ c_rt.data.regs regAPtr ∧ c_rt.data.regs regAPtr + wordsFor P.w (c_rt.data.regs regALen) ≤ 2 * bankSz P.w := by
        rw [hAPRt, hALRt]; split_ifs with hl0
        · simp [hl0, wordsFor_zero]; omega
        · have hpos : 1 ≤ wordsFor P.w (c_R1.data.regs len) := by simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
          have hEnd := hRangeIn (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len) - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
      let nextR1Aux : { a : W₁.Range q // ShortAnsAt W₁ ansW1 q a } → RAMCfg P.R₁.r := fun ans =>
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q')
        let ws := packBits P.w bits; let nw := wordsFor P.w (c_R1.data.regs len)
        { pc := c_R1.pc + 1, data := ⟨Function.update c_R1.data.regs outLen bits.length, writeWords c_R1.data.mem (c_R1.data.regs outR) ws⟩
          time := c_R1.time + 1 + nw + ws.length, queries := c_R1.queries + 1
          touched := c_R1.touched ∪ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw) ∪ Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length) }
      have hAnsR1 : ∀ ans : { a : W₁.Range q // ShortAnsAt W₁ ansW1 q a },
          let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q')
          let ws := packBits P.w bits
          Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧ (nextR1Aux ans).time ≤ maxTime_R1 ∧
          ramRunHaltsAt W₁ P.w p_R1 maxTime_R1 Q_R1 S_R1 ansW1 (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel (nextR1Aux ans) ∧
          ramCanonQueriesWhere W₁ P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO) p_R1 maxTime_R1 ansW1 fuel (nextR1Aux ans) ∧
          RAMDataFits P.w (nextR1Aux ans).data ∧
          (∀ x ∈ Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length), x < bankSz P.w) := by
        intro ans; dsimp only
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q'); let ws := packBits P.w bits
        have hF12T : Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧ (nextR1Aux ans).time ≤ maxTime_R1 := by
          by_contra hNot; apply hNoFault
          unfold ramStepWithin ramStep; simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
          refine ⟨ans.1, by simp [restrictAnsAt], ?_⟩; dsimp [bits, ws, nextR1Aux] at hNot ⊢
          by_cases h1 : Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length)
          · have h2 : ¬ (c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) + ws.length ≤ maxTime_R1) := fun ht => hNot ⟨h1.1, h1.2, ht⟩
            simp [bits, ws, h1.1, h1.2, h2]
          · simp [bits, ws, h1]
        have hMemAns : RAMStep.next (nextR1Aux ans) ∈ supportAnsAt (spec := W₁) ansW1 (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1) := by
          unfold ramStepWithin ramStep; simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
          exact ⟨ans.1, by simp [restrictAnsAt], by simp [bits, ws, nextR1Aux, hF12T.1, hF12T.2.1, hF12T.2.2]⟩
        have hHAns := hHalts.2.2.2.2.2 (.next (nextR1Aux ans)) hMemAns
        exact ⟨hF12T.1, hF12T.2.1, hF12T.2.2, hHAns, hCanon.2 (.next (nextR1Aux ans)) hMemAns,
          (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansW1 _ hMemAns)).1 (nextR1Aux ans) rfl,
          fun x hx => by cases fuel with | zero => exact False.elim hHAns | succ _ => exact hHAns.2.2.2.1 x (Finset.mem_union_right _ hx)⟩
      cases hBs : unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len) with
      | nil => exfalso; rw [hBs] at hDec_R; simp [BitCodec.decode] at hDec_R
      | cons hd tl =>
          obtain ⟨c_r2, dRouter, hpcR2, hmemR2, _, htcR2, htR2, hPhR2, hHCR2, hFrR2⟩ :=
            stagePhaseRouter_det P G (maxTime := maxTime_L) phIdx hPh c_rt hpcRt hSysRt (by rw [hUnpRt, hBs]) (by dsimp [c_st] at htRt; omega)
          have dToR2 := dJmp.trans (dStub.trans dRouter)
          have hR2OfL : ∀ rg : Fin P.regs,
              rg ∉ ([regAPtr, regALen, regAOut, regTmp1, regRetIdx, sSavePh fb3aJ0, regHubCaller hrChain] : List _) →
              c_r2.data.regs rg = c_L.data.regs rg := fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            exact (hFrR2 rg hrg.2.2.2.2.2.1 hrg.2.2.2.2.2.2 hrg.2.2.2.1).trans (hFrRt rg (by simp [hrg]))
          have hSysR2 : FB3ASysInv P c_r2.data :=
            hRel.1.of_eq (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))) (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val)))
              (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))) (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val)))
              (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))) (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val)))
          have hFitsR2 : RAMDataFits P.w c_r2.data := dToR2.preserves_ramDataFits hRel.2.1
          have hAPR2 : c_r2.data.regs regAPtr = c_rt.data.regs regAPtr := hFrR2 _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))
          have hALR2 : c_r2.data.regs regALen = c_R1.data.regs len := (hFrR2 _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))).trans hALRt
          have hAOR2 : c_r2.data.regs regAOut = c_rt.data.regs regAOut := hFrR2 _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))
          have hRetR2 : c_r2.data.regs regRetIdx = k := (hFrR2 _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))).trans hRetRt
          have hUnpR2 : unpackWords P.w c_r2.data.mem (c_r2.data.regs regAPtr) (c_r2.data.regs regALen) = hd :: tl := by
            rw [hmemR2, hAPR2, hALR2, ← hALRt, hUnpRt, hBs]
          have hTcR2Sub : c_r2.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) := fun x hx => by
            rw [htcR2, htcRt] at hx; rcases Finset.mem_insert.1 hx with rfl | hx0
            · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hAPInBank.1, hAPInBank.2⟩)
            · exact Finset.mem_union_left _ hx0
          cases hd with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hpcR2
              have hqIsL : ∃ mp : (MPrimGA ℓ Pt).Domain, q = .inl mp := by
                rw [hBs] at hDec_R
                change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) tl).map (fun (x, r) => (Sum.inl x, r)) = some (q, rem) at hDec_R
                cases hd0 : BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) tl with
                | none => rw [hd0] at hDec_R; simp at hDec_R
                | some xr => rw [hd0] at hDec_R; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hDec_R; exact ⟨xr.1, hDec_R.1.symm⟩
              obtain ⟨mp, rfl⟩ := hqIsL
              rw [hBs] at hQBuf; obtain ⟨hRaw1024, hMqSpec⟩ := hQBuf
              obtain ⟨hMqLen, hMqAns⟩ := hMqSpec mp rem (by rw [← hBs]; exact hDec_R)
              obtain ⟨_, _, hR1MpSeg, _⟩ := P.prog_segments; unfold FB3AParams.r1MPrimHubSeg at hR1MpSeg
              obtain ⟨hMpP, hIdxP0⟩ := ProgAt.split_append hR1MpSeg
              have hIdxP : ProgAt P.prog (P.r1MPrimHubPC + 7) (idxTableCode (regHubCaller hrChain) regTmp1 0 [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] P.abortPC) := by
                simpa [mprimGuardQueryCode] using hIdxP0
              have hMpRes := mprimGuard_det P (maxTime := maxTime_L)
                ⟨r1_ne_of_val (by fb3aR1_reg_val), r1_ne_of_val (by fb3aR1_reg_val), r1_ne_of_val (by fb3aR1_reg_val)⟩
                ⟨r1_ne_of_val (by fb3aR1_reg_val), r1_ne_of_val (by fb3aR1_reg_val), r1_ne_of_val (by fb3aR1_reg_val)⟩
                ⟨r1_ne_of_val (by fb3aR1_reg_val), r1_ne_of_val (by fb3aR1_reg_val)⟩
                hMpP c_r2 (by omega) hpcR2 hSysR2.1 hSysR2.2.1 hFitsR2 (by dsimp [c_st] at htRt; omega)
              rw [hUnpR2] at hMpRes; dsimp only at hMpRes
              have hCapR2 : c_r2.data.regs fbCapR1Mp = c_R1_mp := (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRel.2.2.1
              rw [hCapR2] at hMpRes
              by_cases hc0_mp : c_R1_mp = 0
              · simp only [hc0_mp, ↓reduceIte] at hMpRes
                obtain ⟨c_ab, dMp, hpcAb, _, _, htcAb, htAb, hFrAb⟩ := hMpRes
                have hSysAb : FB3ASysInv P c_ab.data :=
                  hSysR2.of_eq (hFrAb _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)))
                    (hFrAb _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)))
                    (hFrAb _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)))
                    (hFrAb _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)))
                    (hFrAb _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)))
                    (hFrAb _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)))
                exact .mprimAbort mp rem ptr len outR outLen c_ab hc0_mp hp_R hpre_R hFitsIn_R hDec_R (dToR2.trans dMp) hpcAb hSysAb
                  (fun x hx => by rw [htcAb] at hx; rcases Finset.mem_insert.1 hx with rfl | hx0; rw [hAPR2]; exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hAPInBank.1, hAPInBank.2⟩); exact hTcR2Sub hx0)
                  (by dsimp [c_st] at htRt; omega)
              · simp only [hc0_mp, ↓reduceIte] at hMpRes
                obtain ⟨c_q, dMp, hpcQ, hmemQ, _, htcQ, htQ, hCapQ, hFrQ⟩ := hMpRes
                have hQAP : c_q.data.regs regAPtr = c_rt.data.regs regAPtr := (hFrQ _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))).trans hAPR2
                have hQAL : c_q.data.regs regALen = c_R1.data.regs len := (hFrQ _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))).trans hALR2
                have hQAO : c_q.data.regs regAOut = c_rt.data.regs regAOut := (hFrQ _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))).trans hAOR2
                have hQRet : c_q.data.regs regRetIdx = k := (hFrQ _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))).trans hRetR2
                have hQHC : c_q.data.regs (regHubCaller hrChain) = phIdx := (hFrQ _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))).trans hHCR2
                have hUnpQ : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = false :: tl := by
                  rw [hmemQ, hQAP, hQAL, ← hAPR2, ← hALR2]; exact hUnpR2
                have hDecQ : BitCodec.decode (α := W₂.Domain) (unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) = some (.inl mp, rem) := by
                  rw [hUnpQ]; exact decode_sum_inl_transfer (by rw [← hBs]; exact hDec_R)
                have hpQ : P.prog[c_q.pc]? = some (.query regAPtr regALen regAOut regOutLen) := by rw [hpcQ]; simpa [mprimGuardQueryCode] using hMpP 6 (by simp)
                have hPreQ : c_q.time + (1 + wordsFor P.w (c_q.data.regs regALen)) ≤ maxTime_L := by rw [hQAL]; dsimp [c_st] at htRt; unfold fb3aStepGlueR1Mp at hTime; omega
                have hFitsInQ : Fits P.w (c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen)) := by rw [hQAP, hQAL, ← hALRt]; unfold Fits; omega
                have hFitsQ : RAMDataFits P.w c_q.data := dMp.preserves_ramDataFits hFitsR2
                let nextR1 : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt W₂ ansB (.inl mp) a } → RAMCfg P.R₁.r := fun ans => nextR1Aux ⟨ans.1, ans.2⟩
                let c_after : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt W₂ ansB (.inl mp) a } → RAMCfg P.regs := fun ans =>
                  let bits := BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₂.Domain, W₂.Range q')
                  let ws := packBits P.w bits; let nw := wordsFor P.w (c_q.data.regs regALen)
                  { pc := c_q.pc + 1, data := ⟨Function.update c_q.data.regs regOutLen bits.length, writeWords c_q.data.mem (c_q.data.regs regAOut) ws⟩
                    time := c_q.time + 1 + nw + ws.length, queries := c_q.queries + 1
                    touched := c_q.touched ∪ Finset.Ico (c_q.data.regs regAPtr) (c_q.data.regs regAPtr + nw) ∪ Finset.Ico (c_q.data.regs regAOut) (c_q.data.regs regAOut + ws.length) }
                have hPostEx : ∀ ans : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt W₂ ansB (.inl mp) a },
                    let bits := BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₂.Domain, W₂.Range q')
                    let ws := packBits P.w bits; let nw := wordsFor P.w (c_q.data.regs regALen)
                    ∃ c_n : RAMCfg P.regs,
                      Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧ Fits P.w (c_q.data.regs regAOut + ws.length) ∧
                      (c_after ans).time ≤ maxTime_L ∧ DetNonQuery P.w P.prog maxTime_L (c_after ans) c_n ∧ nw + ws.length ≤ 4096 ∧
                      ramRunHaltsAt W₁ P.w p_R1 maxTime_R1 Q_R1 S_R1 ansW1 (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel (nextR1 ans) ∧
                      ramCanonQueriesWhere W₁ P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO) p_R1 maxTime_R1 ansW1 fuel (nextR1 ans) ∧
                      RAMDataFits P.w (nextR1 ans).data ∧ FB3AR1Rel P (c_R1_mp - 1) snap2 caps fuel_bh c0 c1 (nextR1 ans) c_n ∧
                      c_n.pc = basePC + callOff2 p_R1 (nextR1 ans).pc ∧
                      c_n.time ≤ c_L.time + 2 * ((nextR1 ans).time - c_R1.time) + fb3aStepGlueR1Mp ∧
                      (c_R1.time < (nextR1 ans).time ∧ (nextR1 ans).time ≤ maxTime_R1) ∧
                      c_n.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) ∧
                      (∀ addr < bankSz P.w, c_n.data.mem addr = c_L.data.mem addr) ∧
                      (∀ u < P.slotWords, c_n.data.mem (fb3aAdvQSlot P.w P.slotWords + u) = c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) ∧
                      (∀ rg, IsR1PreservedReg P rg → c_n.data.regs rg = c_L.data.regs rg) := by
                  intro ans
                  obtain ⟨hF1, hF2R, htNR, hHAns, hCAns, hFR_n, hMemOutR⟩ := hAnsR1 ⟨ans.1, ans.2⟩; dsimp only at hF1 hF2R htNR hMemOutR
                  let bits := BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₂.Domain, W₂.Range q'); let ws := packBits P.w bits
                  have hBitsRfl : bits = BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q') := rfl
                  have hWsPos : 1 ≤ ws.length := by
                    dsimp [ws]; rw [packBits_length (by omega)]
                    have hbPos : 1 ≤ bits.length := by change 1 ≤ (false :: BitCodec.encode (⟨mp, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')).length; simp
                    simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
                  have hOutRLt : c_R1.data.regs outR < bankSz P.w := hMemOutR (c_R1.data.regs outR) (Finset.mem_Ico.2 ⟨le_rfl, by dsimp [ws, bits] at hWsPos; omega⟩)
                  have hOutEndLt : c_R1.data.regs outR + ws.length ≤ bankSz P.w := by
                    have := hMemOutR (c_R1.data.regs outR + ws.length - 1) (Finset.mem_Ico.2 ⟨by omega, by dsimp [ws, bits] at hWsPos ⊢; omega⟩); omega
                  have hAOEq : c_q.data.regs regAOut = bankSz P.w + c_R1.data.regs outR := by rw [hQAO, hAORt]; simp [hOutRLt]
                  have hF2L : Fits P.w (c_q.data.regs regAOut + ws.length) := by rw [hAOEq]; unfold Fits; omega
                  have hFuel40 : advDispFuel qSites.length ≤ 40 := advDispFuel_le_of_lt_pow (by decide) (lt_of_le_of_lt hSitesLen hLen40)
                  have hAfterT : (c_after ans).time + 6 + (2 * advDispFuel qSites.length + 2) ≤ maxTime_L := by
                    dsimp [c_after, nextR1, nextR1Aux, ws, bits] at htNR ⊢; dsimp [c_st] at htRt; unfold fb3aStepGlueR1Mp at hTime; rw [hQAL]; omega
                  obtain ⟨c_idx, dIdx, hpcIdx, hFrIdx, hmemIdx, _, htcIdx, htIdx⟩ :=
                    idxTableCode_detNonQuery (w := P.w) (maxTime := maxTime_L) (r1_ne_of_val (by fb3aR1_reg_val)) 0 phIdx (P.r1MPrimHubPC + 7) P.abortPC
                      [P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp] hPh hIdxP (c_after ans) (by dsimp [c_after]; omega)
                      (by dsimp [c_after]; rw [Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val))]; change c_q.data.regs (regHubCaller hrChain) = _; rw [hQHC]; omega)
                      (by unfold Fits; omega) (by omega)
                  rw [hDispTgt] at hpcIdx
                  let leaves := callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) basePC p_R1 qSites
                  have hLeavesLen : leaves.length = qSites.length := by simp [leaves, callDispLeaves2]
                  have hkLeaves : k < leaves.length := hLeavesLen ▸ hk
                  have hLeafEq : leaves[k]'hkLeaves = (fR (embStage fb3aJ0 P.hr₁ outLen), basePC + callOff2 p_R1 (c_R1.pc + 1)) := by
                    simp only [leaves, callDispLeaves2, List.getElem_map, qSites, hSiteQ, Nat.zero_add]
                  obtain ⟨c_n, dBin, hpcN, hmemN, _, htcN, htN, hOutN, hFrN⟩ :=
                    binTreeAux_detNonQuery (w := P.w) (maxTime := maxTime_L) regRetIdx regTmp1 regOutLen ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩
                      (advDispFuel qSites.length) 0 (relocCallDispPC2 basePC p_R1) leaves k hkLeaves
                      (by rw [hLeavesLen]; exact le_two_pow_advDispFuel _) (by unfold Fits; rw [Nat.zero_add, hLeavesLen]; omega)
                      hDispP c_idx hpcIdx (by rw [hFrIdx _ (r1_ne_of_val (by fb3aR1_reg_val))]; dsimp [c_after]; rw [Function.update_of_ne (r1_ne_of_val (by fb3aR1_reg_val)), hQRet]; omega) (by omega)
                  rw [hLeafEq] at hpcN hOutN hFrN
                  have hOL_idx : c_idx.data.regs regOutLen = bits.length := by rw [hFrIdx _ (r1_ne_of_val (by fb3aR1_reg_val))]; dsimp [c_after]; rw [Function.update_self]
                  have hOutN' : c_n.data.regs (fR (embStage fb3aJ0 P.hr₁ outLen)) = bits.length := by
                    have hNeT1 : fR (r_A := P.r_A) (embStage fb3aJ0 P.hr₁ outLen) ≠ regTmp1 := (embR1_ne_of_val P (x := regTmp1) (by fb3aR1_reg_val) outLen).symm
                    simpa only [hNeT1, ↓reduceIte, hOL_idx] using hOutN
                  have hRegPost : ∀ rg : Fin P.regs, rg ≠ fR (embStage fb3aJ0 P.hr₁ outLen) → rg ≠ regTmp1 → rg ≠ regOutLen →
                      c_n.data.regs rg = c_q.data.regs rg := fun rg h1 h2 h3 => by rw [hFrN rg h1 h2, hFrIdx rg h2]; dsimp [c_after]; rw [Function.update_of_ne h3]
                  have hRegOfL : ∀ rg : Fin P.regs,
                      rg ∉ ([fR (embStage fb3aJ0 P.hr₁ outLen), regTmp1, regTmp3, regCur, regAPtr, regALen, regAOut, regRetIdx, regOutLen, sSavePh fb3aJ0, regHubCaller hrChain, fbCapR1Mp] : List _) →
                      c_n.data.regs rg = c_L.data.regs rg := fun rg hrg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
                    exact (hRegPost rg hrg.1 hrg.2.1 hrg.2.2.2.2.2.2.2.2.1).trans ((hFrQ rg hrg.2.2.2.1 hrg.2.2.1 hrg.2.2.2.2.2.2.2.2.2.2.2).trans (hR2OfL rg (by simp [hrg])))
                  have hFitsAfter : RAMDataFits P.w (c_after ans).data :=
                    ⟨fun rg => by dsimp only [c_after]; by_cases hEq : rg = regOutLen; subst hEq; rw [Function.update_self]; exact hF1; rw [Function.update_of_ne hEq]; exact hFitsQ.1 rg,
                     fun addr => by
                      dsimp only [c_after]
                      by_cases hIn : c_q.data.regs regAOut ≤ addr ∧ addr < c_q.data.regs regAOut + ws.length
                      · have hGet := Computational.Proofs.WordRAM.Link.NativePhaseReloc.writeWords_in c_q.data.mem (c_q.data.regs regAOut) ws (addr - c_q.data.regs regAOut) (by omega)
                        rw [show c_q.data.regs regAOut + (addr - c_q.data.regs regAOut) = addr by omega] at hGet; rw [hGet]; exact packBits_mem_lt bits (List.getElem_mem _)
                      · rw [writeWords_out _ _ ws _ (by omega)]; exact hFitsQ.2 addr⟩
                  have dPost := dIdx.trans dBin
                  have hMemN_eq : c_n.data.mem = writeWords c_L.data.mem (c_R1.data.regs outR + bankSz P.w) ws := by
                    rw [hmemN, hmemIdx]; dsimp only [c_after]; rw [hmemQ, hmemR2, hmemRt, hAOEq, show bankSz P.w + c_R1.data.regs outR = c_R1.data.regs outR + bankSz P.w by omega]
                  have hKeepN : ∀ rg : Fin P.regs, (rg.val ∈ ([0, 1, 2, 4, 46, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72] : List ℕ) ∨ 406 ≤ rg.val) →
                      c_n.data.regs rg = c_L.data.regs rg := fun rg hrg =>
                    hRegOfL rg (r1_not_mem_of_val (by have := outLen.isLt; have := P.hr₁; fb3aR1_reg_val))
                  refine ⟨c_n, hF1, hF2R, hF2L, by omega, dPost, by rw [hQAL]; exact fb3aWordsFor_mprim_le hwLo hRaw1024 hMqLen hMqAns ans.2, hHAns, hCAns, hFR_n,
                    ⟨hRel.1.of_eq (hKeepN _ (Or.inl (by fb3aR1_reg_val))) (hKeepN _ (Or.inl (by fb3aR1_reg_val)))
                       (hKeepN _ (Or.inl (by fb3aR1_reg_val))) (hKeepN _ (Or.inl (by fb3aR1_reg_val)))
                       (hKeepN _ (Or.inl (by fb3aR1_reg_val))) (hKeepN _ (Or.inl (by fb3aR1_reg_val))),
                     dPost.preserves_ramDataFits hFitsAfter,
                     (hRegPost _ (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))).trans hCapQ,
                     (hKeepN _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.1, (hKeepN _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.1,
                     (hKeepN _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.1, (hKeepN _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.1,
                     (hKeepN _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.1, (hKeepN _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.1,
                     (hKeepN _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.1, (hKeepN _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.1,
                     (hKeepN _ (Or.inl (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1,
                     fun i => (hKeepN _ (Or.inr (by fb3aR1_reg_val))).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
                     fun u hu => by rw [hMemN_eq, writeWords_out _ _ ws _ (by omega)]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
                     fun i => by
                       dsimp only [nextR1, nextR1Aux]; by_cases hEq : i = outLen; subst hEq; rw [Function.update_self]; exact hOutN'
                       rw [Function.update_of_ne hEq]
                       exact (hRegOfL _ (r1_not_mem_of_val (by
                         have hNeVal : i.val ≠ outLen.val := fun h => hEq (Fin.ext h)
                         fb3aR1_reg_val))).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
                     fun u hu => by
                       rw [hMemN_eq]; dsimp only [nextR1, nextR1Aux, ws]; rw [hBitsRfl]
                       simpa [hOutRLt] using (writeWords_bank_eq (outR := c_R1.data.regs outR) hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hMemOutR).1 u hu⟩,
                    hpcN, by dsimp [c_after, nextR1, nextR1Aux, ws, bits] at htIdx htN ⊢; dsimp [c_st] at htRt; rw [hQAL] at htIdx; unfold fb3aStepGlueR1Mp; omega,
                    ⟨by dsimp [nextR1, nextR1Aux]; omega, htNR⟩,
                    fun x hx => by
                      rw [htcN, htcIdx] at hx; dsimp only [c_after] at hx; rw [htcQ, hQAP, hAOEq, hQAL, ← hALRt] at hx
                      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx
                      rcases hx with ((rfl | hx0) | ⟨hx1, hx2⟩) | ⟨hx1, hx2⟩
                      · rw [hAPR2]; exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hAPInBank.1, hAPInBank.2⟩)
                      · exact hTcR2Sub hx0
                      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
                      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by dsimp only [ws, bits] at hOutEndLt; omega⟩),
                    fun addr haddr => by rw [hMemN_eq, writeWords_out _ _ ws _ (by omega)],
                    fun u hu => by rw [hMemN_eq, writeWords_out _ _ ws _ (by unfold fb3aAdvQSlot fb3aSlot; omega)],
                    fun rg hP => hRegOfL rg (by
                      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                      refine ⟨isR1PreservedReg_ne_embR1 P hP outLen, ?_⟩
                      repeat (first | constructor; exact isR1PreservedReg_ne_of_val P hP (by fb3aR1_reg_val) | exact isR1PreservedReg_ne_of_val P hP (by fb3aR1_reg_val)))⟩
                choose nextL hNextSpec using hPostEx
                have hSimL : simulateQ (restrictAnsAt (spec := W₂) ansB) (ramExec (spec := W₂) P.w P.prog maxTime_L c_L) =
                    (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt W₂ ansB) (.inr (.inl mp)) :
                      OracleComp (unifSpec + MainSecurity.specAnsAt W₂ ansB) _) >>= fun ans =>
                      simulateQ (restrictAnsAt (spec := W₂) ansB) (ramExec (spec := W₂) P.w P.prog maxTime_L (nextL ans)) := by
                  rw [(dToR2.trans dMp).ramExec_eq, simulateQ_ramExec_query' P.w maxTime_L c_q hpQ hPreQ hFitsInQ hDecQ
                    fun ans => ⟨(hNextSpec ans).1, (hNextSpec ans).2.2.1, (hNextSpec ans).2.2.2.1⟩]
                  exact OracleComp.bind_congr_of_forall_mem_support _ fun ans _ => congrArg (simulateQ (restrictAnsAt ansB)) (hNextSpec ans).2.2.2.2.1.ramExec_eq
                refine .mprimStep mp rem ptr len outR outLen c_q nextR1 c_after nextL (by omega) hp_R hpre_R hFitsIn_R hDec_R (dToR2.trans dMp) hpQ hPreQ hFitsInQ hDecQ hSimL fun ans => ?_
                obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hNextSpec ans
                exact ⟨rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
          | true =>
              simp only [↓reduceIte] at hpcR2; rw [hBs] at hQBuf; obtain ⟨hRawLe, gq, hGqEq⟩ := hQBuf
              have hqEq : q = .inr gq := by
                rw [hBs, hGqEq, fb3aDecode_inr_bhGA gq] at hDec_R; simp only [Option.some.injEq, Prod.mk.injEq] at hDec_R; exact hDec_R.1.symm
              subst hqEq
              have hGqLen : (BitCodec.encode gq).length ≤ P.nIO := by
                have hL := unpackWords_length (w := P.w) (by omega) c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len); rw [hBs, hGqEq] at hL; simp at hL; omega
              refine .gameQuery gq rem ptr len outR outLen k hk c_r2 hp_R hpre_R hFitsIn_R hDec_R hGqLen dToR2 hpcR2 hSysR2 hFitsR2
                ⟨(hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRel.2.2.1,
                 (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRel.2.2.2.1, (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRel.2.2.2.2.1,
                 (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.1, (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.1,
                 (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.1, (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.1,
                 (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.1, (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.1,
                 (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1⟩
                (fun i => (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.1 i))
                (fun u hu => by rw [hmemR2, hmemRt]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
                (fun i => (hR2OfL _ (r1_not_mem_of_val (by fb3aR1_reg_val))).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i))
                (fun u hu => by rw [hmemR2, hmemRt]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
                (fun _ _ => by rw [hmemR2, hmemRt]) (fun _ _ => by rw [hmemR2, hmemRt])
                (fun rg hP => hR2OfL rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; repeat (first | constructor; exact isR1PreservedReg_ne_of_val P hP (by fb3aR1_reg_val) | exact isR1PreservedReg_ne_of_val P hP (by fb3aR1_reg_val))))
                (by rw [hUnpR2, hGqEq]) (by rw [hAPR2, hALR2, ← hALRt]; exact hSrcBankRt)
                hRetR2 hPhR2 hTcR2Sub (by dsimp [c_st] at htRt; omega) (by simpa using hSiteQ)
                fun ans out_R hEnc hOutLenLe => ?_
              have hShortAns : ShortAnsAt W₁ ansW1 (.inr gq) ans := by
                change (true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤ (true :: BitCodec.encode gq).length + bhAnsBudgetTight S ℓ gq
                rw [hEnc]; simp; omega
              obtain ⟨hF1, hF2R, htNR, hHAns, hCAns, hFR_n, hMemOutR⟩ := hAnsR1 ⟨ans, hShortAns⟩; dsimp only at hF1 hF2R htNR hMemOutR
              have hBitsEq : BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q') = true :: (BitCodec.encode gq ++ out_R) := by
                change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = _; rw [hEnc]
              have hWsLenEq : (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length = wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) := by
                rw [packBits_length (by omega), hBitsEq]; simp [Nat.add_comm]
              have hWsPos : 1 ≤ (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length := by
                rw [hWsLenEq]; simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
              have hOutRLt : c_R1.data.regs outR < bankSz P.w := hMemOutR (c_R1.data.regs outR) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
              have hOutEndLt : c_R1.data.regs outR + (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length ≤ bankSz P.w := by
                have := hMemOutR (c_R1.data.regs outR + (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
              have hAOEq : c_r2.data.regs regAOut = bankSz P.w + c_R1.data.regs outR := by rw [hAOR2, hAORt]; simp [hOutRLt]
              refine ⟨hF1, hF2R, ⟨by dsimp; omega, htNR⟩, ⟨by rw [hAOEq]; omega, by rw [hAOEq, ← hWsLenEq]; omega⟩, hHAns, hCAns, hFR_n, ?_⟩
              intro snap2' caps' fuel' c0' c1' c_disp hpcD hSysD hFitsD hRetD hOLD hCap1D hCapsD hBhD hEmb2D hMem2D hEmb1D hMem1D hMemLoD hMemSlotD hPresD htD
              have hFuel40 : advDispFuel qSites.length ≤ 40 := advDispFuel_le_of_lt_pow (by decide) (lt_of_le_of_lt hSitesLen hLen40)
              let leaves := callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) basePC p_R1 qSites
              have hLeavesLen : leaves.length = qSites.length := by simp [leaves, callDispLeaves2]
              have hkLeaves : k < leaves.length := hLeavesLen ▸ hk
              have hLeafEq : leaves[k]'hkLeaves = (fR (embStage fb3aJ0 P.hr₁ outLen), basePC + callOff2 p_R1 (c_R1.pc + 1)) := by
                simp only [leaves, callDispLeaves2, List.getElem_map, qSites, hSiteQ, Nat.zero_add]
              obtain ⟨c_n, dBin, hpcN, hmemN, _, htcN, htN, hOutN, hFrN⟩ :=
                binTreeAux_detNonQuery (w := P.w) (maxTime := maxTime_L) regRetIdx regTmp1 regOutLen ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩
                  (advDispFuel qSites.length) 0 (relocCallDispPC2 basePC p_R1) leaves k hkLeaves
                  (by rw [hLeavesLen]; exact le_two_pow_advDispFuel _) (by unfold Fits; rw [Nat.zero_add, hLeavesLen]; omega)
                  hDispP c_disp hpcD (by rw [hRetD]; omega) (by omega)
              rw [hLeafEq] at hpcN hOutN hFrN
              have hOutN' : c_n.data.regs (fR (embStage fb3aJ0 P.hr₁ outLen)) = (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')).length := by
                have hNeT1 : fR (r_A := P.r_A) (embStage fb3aJ0 P.hr₁ outLen) ≠ regTmp1 := (embR1_ne_of_val P (x := regTmp1) (by fb3aR1_reg_val) outLen).symm
                simpa only [hNeT1, ↓reduceIte, hOLD] using hOutN
              have hKeepD : ∀ rg : Fin P.regs, (rg.val ≠ 16 ∧ (rg.val < 150 ∨ 406 ≤ rg.val)) → c_n.data.regs rg = c_disp.data.regs rg :=
                fun rg ⟨h16, hRange⟩ => hFrN rg (r1_ne_of_val (by have := outLen.isLt; have := P.hr₁; fb3aR1_reg_val)) (r1_ne_of_val (by fb3aR1_reg_val))
              exact ⟨c_n, dBin, hpcN,
                ⟨hSysD.of_eq (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩) (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩)
                   (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩) (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩)
                   (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩) (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩),
                 dBin.preserves_ramDataFits hFitsD,
                 (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans hCap1D,
                 (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans hCapsD.1, (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans hCapsD.2.1,
                 (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans hCapsD.2.2.1, (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans hCapsD.2.2.2.1,
                 (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans hCapsD.2.2.2.2.1, (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans hCapsD.2.2.2.2.2,
                 (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans hBhD.1, (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans hBhD.2.1,
                 (hKeepD _ ⟨by fb3aR1_reg_val, Or.inl (by fb3aR1_reg_val)⟩).trans hBhD.2.2,
                 fun i => (hKeepD _ ⟨by fb3aR1_reg_val, Or.inr (by fb3aR1_reg_val)⟩).trans (hEmb2D i),
                 fun u hu => by rw [hmemN]; exact hMem2D u hu,
                 fun i => by
                   dsimp only; by_cases hEq : i = outLen; subst hEq; rw [Function.update_self]; exact hOutN'
                   rw [Function.update_of_ne hEq]
                   exact (hFrN _ (fun h => hEq (embStage_injective fb3aJ0 P.hr₁ (fR_injective h))) (embR1_ne_of_val P (x := regTmp1) (by fb3aR1_reg_val) i).symm).trans (hEmb1D i),
                 fun u hu => by
                   rw [hmemN, hMem1D u hu, hAOEq, hmemR2, hmemRt, show bankSz P.w + c_R1.data.regs outR = c_R1.data.regs outR + bankSz P.w by omega]
                   simpa [hOutRLt] using (writeWords_bank_eq (outR := c_R1.data.regs outR) hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hMemOutR).1 u hu⟩,
                htcN, by omega, fun addr haddr => by rw [hmemN]; exact hMemLoD addr haddr, fun u hu => by rw [hmemN]; exact hMemSlotD u hu,
                fun rg hP => (hFrN rg (isR1PreservedReg_ne_embR1 P hP outLen) (isR1PreservedReg_ne_low P hP regTmp1 (by fb3aR1_reg_val))).trans (hPresD rg hP)⟩

set_option maxHeartbeats 1600000 in
/-- `SafeFrom` phase lifting for Bank-1 `relocCallUnit2` (`r1InitSeg`, `r1HandleSeg`, `r1FinSeg`),
calling `fb3aR2Handle_roundtrip_safe` inline on every `BhGA` query of `R₁`! -/
theorem fb3aR1Phase_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ 2 ^ 20)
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
    {maxTime_R1 Q_R1 S_R1 maxTime_L W_other : ℕ}
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop} :
    ∀ {fuel c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
      {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
      {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs},
      ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 Q_R1 S_R1
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1 →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
        p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) fuel c_R1 →
      RAMDataFits P.w c_R1.data →
      RAMDataFits P.w snap2.data →
      KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R2_rem c_R2_rem W_R2_rem snap2 →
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
        SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
          maxTime_L (W_other + 4096 * c_R1_mp_ex + W_R2_ex) c_ex) →
      SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
        maxTime_L (W_other + 4096 * c_R1_mp + W_R2_rem) c_L
  | 0, _, _, _, _, _, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel + 1, c_R1_mp, snap2, caps, fuel_bh, c0, c1, T_R2_rem, c_R2_rem, W_R2_rem, c_R1, c_L,
      hHalts, hCanon, hFitsR, hFitsSnap, hLoop, hRel, hpcL, hTcL, hTime, hExit => by
      let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
        ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
      have hTcSub : ∀ {t : Finset ℕ},
          t ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) →
          ∀ a ∈ t, a < 4 * bankSz P.w := fun ht a ha => by
        rcases Finset.mem_union.1 (ht ha) with h0 | h1
        · exact hTcL a h0
        · rw [Finset.mem_Ico] at h1; omega
      have hStep := fb3aR1_step (S := S) (ℓ := ℓ) (Pt := Pt) P G ansK p_R1 phIdx basePC exitPC
        hPh hDispTgt hLen40_R1 hProg (maxTime_L := maxTime_L) hHalts hCanon hFitsR hRel hpcL (by omega)
      cases hStep with
      | detStep c_R1' c_L' _ dNQ hH' hC' hF' hRel' hpc' ht' htR hTc' hMLo' hMS0' hPr' =>
          refine SafeFrom.of_detNonQuery dNQ ?_
          exact fb3aR1Phase_safe P G ansK hAnsKLe S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit hTightAns hSlot
            hPh hDispTgt hLen40_R1 hProg hH' hC' hF' hFitsSnap hLoop hRel' hpc' (hTcSub hTc') (by omega)
            fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 h9a h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
              hExit out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 (by omega) h9 h10 h11 h12 h13 h14 h15 (by omega) h17
                (fun a ha => (h18 a ha).trans (hMLo' a ha))
                (fun u hu => (h19 u hu).trans (hMS0' u hu))
                (fun rg hP => (h20 rg hP).trans (hPr' rg hP))
      | randStep d s nextR1 nextL hpL hRegS hFitS hTimeL hNextLDef _ _ hBr =>
          refine SafeFrom.of_rand hpL hTimeL (by rw [hRegS]; exact hFitS) fun v => ?_
          let v' : Fin (c_R1.data.regs s + 1) := ⟨v.val, by rw [← hRegS]; exact v.isLt⟩
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htR, hTc', hMLo', hMS0', hPr'⟩ := hBr v'
          rw [← hNextLDef v']
          exact fb3aR1Phase_safe P G ansK hAnsKLe S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit hTightAns hSlot
            hPh hDispTgt hLen40_R1 hProg hH' hC' hF' hFitsSnap hLoop hRel' hpc' (hTcSub hTc') (by omega)
            fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 h9a h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
              hExit out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 (by omega) h9 h10 h11 h12 h13 h14 h15 (by omega) h17
                (fun a ha => (h18 a ha).trans (hMLo' a ha))
                (fun u hu => (h19 u hu).trans (hMS0' u hu))
                (fun rg hP => (h20 rg hP).trans (hPr' rg hP))
      | haltExit out_R1 c_R1_end c_ex _ dNQ hPost hFEnd hRelEnd hpcEx hOutEq hOutB htEx htR
          hTcEx hMLoEx hMS0Ex hPrEx =>
          refine SafeFrom.of_detNonQuery dNQ ?_
          exact hExit out_R1 c_R1_end c_ex c_R1_mp snap2 caps fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem
            hpcEx hPost hFEnd hFitsSnap hLoop hRelEnd hOutEq hOutB (by omega) htR.2 le_rfl le_rfl le_rfl le_rfl
            le_rfl le_rfl (by omega) (hTcSub hTcEx) hMLoEx hMS0Ex hPrEx
      | mprimAbort mp rem ptr len outR outLen c_ab _ _ _ _ _ dAb hpcAb hSysAb hTcAb htAb =>
          refine SafeFrom.of_detNonQuery dAb ?_
          exact (abortSeg_safe_and_exec P G (maxTime := maxTime_L) ansB c_ab hpcAb hSysAb.1 hSysAb.2.1 (hTcSub hTcAb) (by omega)).1
      | mprimStep mp rem ptr len outR outLen c_q nextR1 c_after nextL hcPos _ _ _ _ dPre
          hpL hpreL hFitsInL hDecL _ hBr =>
          refine SafeFrom.of_detNonQuery dPre ?_
          have hZero : (unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)).head? = some false := by
            cases hbs : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) with
            | nil => rw [hbs] at hDecL; simp [BitCodec.decode] at hDecL
            | cons b tl =>
                cases b with
                | false => rfl
                | true =>
                    rw [hbs] at hDecL
                    change (BitCodec.decode (α := (keyIndSpec S).Domain) tl).map
                      (fun (x, r) => (Sum.inr x, r)) = some (.inl mp, rem) at hDecL
                    cases hd0 : BitCodec.decode (α := (keyIndSpec S).Domain) tl <;> simp [hd0] at hDecL
          refine SafeFrom.of_query (q := .inl mp) hpL hpreL hFitsInL hDecL ?_ fun ans => ?_
          · cases hbs : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) with
            | nil => rw [hbs] at hZero; simp at hZero
            | cons b tl =>
                rw [hbs] at hZero; simp only [List.head?_cons, Option.some.injEq] at hZero
                subst hZero; trivial
          · obtain ⟨hcAfterEq, _, hF1, _, hF2L, hAT, dPost, hW4096, hH', hC', hF', hRel', hpc',
              ht', htR, hTc', hMLo', hMS0', hPr'⟩ := hBr ans
            refine ⟨hF1, hF2L, by rw [← hcAfterEq]; exact hAT, ?_⟩
            simp only [hZero, ↓reduceIte]
            have hW4096' : 4096 ≤ W_other + 4096 * c_R1_mp + W_R2_rem := by omega
            refine ⟨by omega, ?_⟩
            rw [← hcAfterEq]
            refine SafeFrom.of_detNonQuery dPost ?_
            have hWmono : W_other + 4096 * (c_R1_mp - 1) + W_R2_rem ≤
                W_other + 4096 * c_R1_mp + W_R2_rem -
                  (wordsFor P.w (c_q.data.regs regALen) +
                    (packBits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ :
                      Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
                        (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length) := by omega
            refine SafeFrom.mono_words ?_ hWmono
            have hGlueMul : fb3aStepGlueR1Mp * c_R1_mp = fb3aStepGlueR1Mp * (c_R1_mp - 1) + fb3aStepGlueR1Mp := by
              cases c_R1_mp with
              | zero => omega
              | succ k => simp [Nat.mul_succ]
            exact fb3aR1Phase_safe P G ansK hAnsKLe S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit hTightAns hSlot
              hPh hDispTgt hLen40_R1 hProg hH' hC' hF' hFitsSnap hLoop hRel' hpc' (hTcSub hTc')
              (by omega)
              fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                  h1 h2 h3 h4 h5 h6 h7 h8 h9a h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 => by
                have hSubMul : fb3aStepGlueR1Mp * (c_R1_mp - c_mp_ex) =
                    fb3aStepGlueR1Mp * (c_R1_mp - 1 - c_mp_ex) + fb3aStepGlueR1Mp := by
                  have : c_R1_mp - c_mp_ex = (c_R1_mp - 1 - c_mp_ex) + 1 := by omega
                  rw [this, Nat.mul_succ]
                exact hExit out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                  h1 h2 h3 h4 h5 h6 h7 h8 (by omega) h9 (by omega) h11 h12 h13 h14 h15 (by omega) h17
                  (fun a ha => (h18 a ha).trans (hMLo' a ha))
                  (fun u hu => (h19 u hu).trans (hMS0' u hu))
                  (fun rg hP => (h20 rg hP).trans (hPr' rg hP))
      | gameQuery gq rem ptr len outR outLen k hk c_g _ _ _ _ hGqLen dToG hpcG hSysG hFitsG
          hCapsG hEmb2G hMem2G hEmb1G hMem1G hMemLoG hMemS0G hPresG hUnpG hSrcBG hRetG hPhG hTcG htG
          hSite hRetAns =>
          refine SafeFrom.of_detNonQuery dToG ?_
          exact fb3aR2Handle_roundtrip_safe P G ansK hAnsKLe S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit
            hTightAns hSlot (W_other := W_other + 4096 * c_R1_mp) c_g gq phIdx hPh hpcG hSysG hFitsG
            hFitsSnap hPhG
            ⟨hCapsG.2.1, hCapsG.2.2.1, hCapsG.2.2.2.1, hCapsG.2.2.2.2.1, hCapsG.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.1⟩
            ⟨hCapsG.2.2.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.2.2.2⟩
            hEmb2G hMem2G hUnpG hGqLen hSrcBG (hTcSub hTcG) hLoop (by omega)
            fun ans out_R hEnc hOutLenLe => by
              obtain ⟨hF1, hF2R, htR, hDstB, hH', hC', hFR', hDispFn⟩ := hRetAns ans out_R hEnc hOutLenLe
              refine ⟨hDstB, fun snap2' caps_ex fuel' c0' c1' tH cH wH c_disp hFuelEq _ htHLe hcHLe hwHLe
                  hLoop' hFitsSnap' hpcDisp hSysDisp hFitsDisp hRetDisp hOLDisp hCap1Disp hCapsDisp
                  hBhDisp hEmb2Disp hMem2Disp hEmb1Disp hMem1Disp hMemLoDisp hMemS0Disp hPresDisp
                  hTcDisp htDisp hCapExLe => ?_⟩
              have hBitsEq : BitCodec.encode (⟨.inr gq, ans⟩ :
                  Σ q' : (MPrimGA ℓ Pt + BhGA S ℓ).Domain, (MPrimGA ℓ Pt + BhGA S ℓ).Range q') =
                  true :: (BitCodec.encode gq ++ out_R) := by
                change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = _; rw [hEnc]
              have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh =
                  fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
                rw [hFuelEq]; unfold fb3aStepGlueBh; ring
              rw [hDispTgt] at hpcDisp
              obtain ⟨c_n, dBin, hpcN, hRelN, hTcN, htN, hMLoN, hMS0N, hPrN⟩ :=
                hDispFn snap2' caps_ex fuel' c0' c1' c_disp hpcDisp hSysDisp hFitsDisp
                  (hRetDisp.trans hRetG) (by rw [hBitsEq]; exact hOLDisp)
                  (hCap1Disp.trans hCapsG.1) hCapsDisp hBhDisp hEmb2Disp hMem2Disp
                  (fun i => (hEmb1Disp i).trans (hEmb1G i))
                  (fun u hu => by rw [hBitsEq]; exact hMem1Disp u hu)
                  (fun a ha => (hMemLoDisp a ha).trans (hMemLoG a ha))
                  (fun u hu => (hMemS0Disp u hu).trans (hMemS0G u hu))
                  (fun rg hP => (hPresDisp rg hP).trans (hPresG rg hP))
                  (by omega)
              refine SafeFrom.of_detNonQuery dBin ?_
              exact fb3aR1Phase_safe P G ansK hAnsKLe S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit hTightAns hSlot
                hPh hDispTgt hLen40_R1 hProg hH' hC' hFR' hFitsSnap' hLoop' hRelN hpcN
                (hTcN ▸ hTcDisp) (by omega)
                fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    h1 h2 h3 h4 h5 h6 h7 h8 h9a h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 => by
                  have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) =
                      fb3aStepGlueBh P.nIO P.nAns1 * (fuel' - f_ex) + (44 * P.nIO + 22 * P.nAns1 + 200) := by
                    have : fuel_bh - f_ex = (fuel' - f_ex) + 1 := by omega
                    rw [this]; unfold fb3aStepGlueBh; ring
                  exact hExit out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    h1 h2 h3 h4 h5 h6 h7 h8 (by omega) h9 h10 (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) h17
                    (fun a ha => (h18 a ha).trans (hMLoN a ha))
                    (fun u hu => (h19 u hu).trans (hMS0N u hu))
                    (fun rg hP => (h20 rg hP).trans (hPrN rg hP))

set_option maxHeartbeats 1600000 in
/-- `DEqS` phase simulation for Bank-1 `relocCallUnit2` (`r1InitSeg`, `r1HandleSeg`, `r1FinSeg`),
threading a global `IsQueryBoundP` on `R₁`'s `MPrimGA` queries so `fbCapR1Mp = 0` never fires! -/
theorem fb3aR1Phase_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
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
    {post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop}
    {K_rest : Option (List Bool × RAMCfg P.R₁.r) →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool}
    {K_exit : Option (List Bool × RAMCfg P.R₁.r) × FB3AObsState P →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool}
    (hAbsExit : ∀ o, DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
      (pure false) (K_exit (o, none))) :
    ∀ {fuel c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
      {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
      {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs},
      ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 Q_R1 S_R1
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1 →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (fb3aStage1QBufOK (Pt := Pt) S ℓ P.nIO)
        p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)) fuel c_R1 →
      IsQueryBoundP
        (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
          (ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 c_R1 >>= K_rest))
        (fun t => liftPred (clsPredTwoSum 0) t = true) c_R1_mp →
      RAMDataFits P.w c_R1.data →
      RAMDataFits P.w snap2.data →
      KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R2_rem c_R2_rem W_R2_rem snap2 →
      KindObsLoop S ℓ MP P.w P.nIO P.R₂ fuel_bh c0 c1 snap2 →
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
        some (out_R1, c_R1_end) ∈ supportHonest (fb3aHonestW P.w S ℓ Pt)
          (ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 c_R1) →
        IsQueryBoundP
          (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
            (K_rest (some (out_R1, c_R1_end))))
          (fun t => liftPred (clsPredTwoSum 0) t = true) c_R1_mp_ex →
        RAMDataFits P.w c_R1_end.data →
        RAMDataFits P.w snap2_ex.data →
        KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_ex c0_ex c1_ex
          T_R2_ex c_R2_ex W_R2_ex snap2_ex →
        KindObsLoop S ℓ MP P.w P.nIO P.R₂ fuel_ex c0_ex c1_ex snap2_ex →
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
        DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
          (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
            (decodeExecBool <$> simulateQ
              (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
                (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)))
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_ex)))
          (K_exit (some (out_R1, c_R1_end), some (snap2_ex, caps_ex, fuel_ex, c0_ex, c1_ex)))) →
      DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)))
        (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
          (decodeExecBool <$> simulateQ
            (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L)))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
          ((simulateQ (fb3aObsLiftImpl P MP)
            (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
              (ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 c_R1))).run
            (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit)
  | 0, _, _, _, _, _, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel + 1, c_R1_mp, snap2, caps, fuel_bh, c0, c1, T_R2_rem, c_R2_rem, W_R2_rem, c_R1, c_L,
      hHalts, hCanon, hMpBnd, hFitsR, hFitsSnap, hLoop, hObsLoop, hRel, hpcL, hTcL, hTime, hExit => by
      let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
      let W₂ := MPrimGA ℓ Pt + keyIndSpec S
      let ansK := keyIndAnsBudget S
      let ansB : W₂.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
      let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
      have hTcSub : ∀ {t : Finset ℕ},
          t ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) →
          ∀ a ∈ t, a < 4 * bankSz P.w := fun ht a ha => by
        rcases Finset.mem_union.1 (ht ha) with h0 | h1
        · exact hTcL a h0
        · rw [Finset.mem_Ico] at h1; omega
      have hStep := fb3aR1_step (S := S) (ℓ := ℓ) (Pt := Pt) P G ansK p_R1 phIdx basePC exitPC
        hPh hDispTgt hLen40_R1 hProg (maxTime_L := maxTime_L) hHalts hCanon hFitsR hRel hpcL (by omega)
      cases hStep with
      | detStep c_R1' c_L' hExecR dNQ hH' hC' hF' hRel' hpc' ht' htR hTc' hMLo' hMS0' hPr' =>
          rw [dNQ.ramExec_eq, hExecR]
          rw [hExecR] at hMpBnd
          exact fb3aR1Phase_deq P G hPt MP hP hSpqr S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit
            hTightAns hSlot hPh hDispTgt hLen40_R1 hProg hAbsExit hH' hC' hMpBnd hF' hFitsSnap hLoop
            hObsLoop hRel' hpc' (hTcSub hTc') (by omega)
            fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 hHon h3 h4 h5 h6 h7 h8 h9 h10 h11a h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 =>
              hExit out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 (hExecR.symm ▸ hHon) h3 h4 h5 h6 h7 h8 h9 h10 (by omega) h11 h12 h13 h14 h15 h16 h17 (by omega) h19
                (fun a ha => (h20 a ha).trans (hMLo' a ha))
                (fun u hu => (h21 u hu).trans (hMS0' u hu))
                (fun rg hP => (h22 rg hP).trans (hPr' rg hP))
      | randStep _ s nextR1 nextL _ _ _ _ _ hExecR hSimL hBr =>
          rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query]
          rw [hExecR]
          rw [hExecR, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMpBnd
          have hMpV : ∀ v, IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
              (ramExec (spec := W₁) P.w p_R1 maxTime_R1 (nextR1 v) >>= K_rest))
              (fun t => liftPred (clsPredTwoSum 0) t = true) c_R1_mp := by
            intro v
            have h0 : liftPred (clsPredTwoSum 0)
                (Sum.inl (c_R1.data.regs s) : (unifSpec + specHonest W₁ (fb3aHonestW P.w S ℓ Pt)).Domain) = false := rfl
            have hMpBnd' : IsQueryBoundP
                ((OracleSpec.query (spec := unifSpec + specHonest W₁ (fb3aHonestW P.w S ℓ Pt))
                  (.inl (c_R1.data.regs s)) :
                  OracleComp (unifSpec + specHonest W₁ (fb3aHonestW P.w S ℓ Pt)) _) >>= fun u =>
                    simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
                      (ramExec (spec := W₁) P.w p_R1 maxTime_R1 (nextR1 u) >>= K_rest))
                (fun t => liftPred (clsPredTwoSum 0) t = true) c_R1_mp := by
              simpa [restrictHonest] using hMpBnd
            have hqb := ((isQueryBoundP_query_bind_iff (fun t => liftPred (clsPredTwoSum 0) t = true) _ _ _).1
              hMpBnd').2 v
            rw [h0] at hqb; simpa using hqb
          have hSimUnif : fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S)
                (.inl (c_R1.data.regs s)) =
              (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                (.inl (c_R1.data.regs s)) :
                OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                  (unifSpec.Range (c_R1.data.regs s))) := by
            have h := fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr (W := keyIndSpec S) ansK
              (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl (c_R1.data.regs s)))
            simpa [ansK, restrictAnsAt, simMPrimAdv] using h.symm
          rw [hSimUnif]
          have hRHS_unif :
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                ((simulateQ (fb3aObsLiftImpl P MP)
                  (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                    ((OracleSpec.query (spec := unifSpec + W₁) (.inl (c_R1.data.regs s)) :
                        OracleComp (unifSpec + W₁) _) >>=
                      fun v => ramExec (spec := W₁) P.w p_R1 maxTime_R1 (nextR1 v)))).run
                  (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit =
              (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                (.inl (c_R1.data.regs s)) :
                OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                  (unifSpec.Range (c_R1.data.regs s))) >>= fun v =>
                simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                  ((simulateQ (fb3aObsLiftImpl P MP)
                    (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                      (ramExec (spec := W₁) P.w p_R1 maxTime_R1 (nextR1 v)))).run
                    (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit := by
            rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
            change simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                ((fun v => (v, some (snap2, caps, fuel_bh, c0, c1))) <$>
                  (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl (c_R1.data.regs s)) :
                    OracleComp (unifSpec + keyIndSpec S) _)) >>= _ = _
            simp only [simulateQ_map, simulateQ_spec_query, restrictAnsAt]
            rfl
          rw [hRHS_unif]
          refine DEqS.bind (DEqS.refl _) fun v => ?_
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htR, hTc', hMLo', hMS0', hPr'⟩ := hBr v
          exact fb3aR1Phase_deq P G hPt MP hP hSpqr S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit
            hTightAns hSlot hPh hDispTgt hLen40_R1 hProg hAbsExit hH' hC' (hMpV v) hF' hFitsSnap
            hLoop hObsLoop hRel' hpc' (hTcSub hTc') (by omega)
            fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 hHon h3 h4 h5 h6 h7 h8 h9 h10 h11a h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 =>
              hExit out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 (by
                  rw [hExecR]; simp only [supportHonest, simulateQ_bind, mem_support_bind_iff]
                  exact ⟨v, by simp [restrictHonest], hHon⟩)
                h3 h4 h5 h6 h7 h8 h9 h10 (by omega) h11 h12 h13 h14 h15 h16 h17 (by omega) h19
                (fun a ha => (h20 a ha).trans (hMLo' a ha))
                (fun u hu => (h21 u hu).trans (hMS0' u hu))
                (fun rg hP => (h22 rg hP).trans (hPr' rg hP))
      | haltExit out_R1 c_R1_end c_ex hExecR dNQ hPost hFEnd hRelEnd hpcEx hOutEq hOutB htEx htR
          hTcEx hMLoEx hMS0Ex hPrEx =>
          rw [dNQ.ramExec_eq, hExecR]
          rw [hExecR, pure_bind] at hMpBnd
          simp only [simulateQ_pure, StateT.run_pure, pure_bind]
          exact hExit out_R1 c_R1_end c_ex c_R1_mp snap2 caps fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem
            hpcEx hPost (by rw [hExecR]; simp [supportHonest]) hMpBnd hFEnd hFitsSnap hLoop hObsLoop hRelEnd hOutEq hOutB (by omega) htR.2 le_rfl le_rfl
            le_rfl le_rfl le_rfl le_rfl (by omega) (hTcSub hTcEx) hMLoEx hMS0Ex hPrEx
      | mprimAbort mp rem ptr len outR outLen c_ab hc0 hpR hpreR hFitsInR hDecR _ _ _ _ _ =>
          exfalso
          have hRaw := fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR
          rw [hRaw, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMpBnd
          simp only [restrictHonest, bind_map_left] at hMpBnd
          have hTrue : liftPred (clsPredTwoSum 0)
              (Sum.inr (Sum.inl mp) : (unifSpec + specHonest W₁ (fb3aHonestW P.w S ℓ Pt)).Domain) = true := rfl
          have h1 := ((isQueryBoundP_query_bind_iff (fun t => liftPred (clsPredTwoSum 0) t = true) _ _ _).1 hMpBnd).1
          rcases h1 with hF | hPos
          · exact False.elim (hF hTrue)
          · omega
      | mprimStep mp rem ptr len outR outLen c_q nextR1 c_after nextL hcPos hpR hpreR hFitsInR hDecR
          _ _ _ _ _ hSimL hBr =>
          have hRaw := fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR
          rw [hRaw, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMpBnd
          simp only [restrictHonest, bind_map_left] at hMpBnd
          have hTrue : liftPred (clsPredTwoSum 0)
              (Sum.inr (Sum.inl mp) : (unifSpec + specHonest W₁ (fb3aHonestW P.w S ℓ Pt)).Domain) = true := rfl
          have hMpNext : ∀ ans : { a : (MPrimGA ℓ Pt).Range mp // ShortAnsAt W₂ ansB (.inl mp) a },
              IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt))
                (ramExec (spec := W₁) P.w p_R1 maxTime_R1 (nextR1 ans) >>= K_rest))
                (fun t => liftPred (clsPredTwoSum 0) t = true) (c_R1_mp - 1) := by
            intro ans
            obtain ⟨_, hNR, hF1, hF2R, _, _, _, _, _, _, _, _, _, _, ⟨_, htNR⟩, _, _, _, _⟩ := hBr ans
            have hMpSh : fb3aHonestW P.w S ℓ Pt (.inl mp) ans.1 := by
              have h := ans.2
              change (false :: BitCodec.encode (⟨mp, ans.1⟩ :
                Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')).length ≤
                (false :: BitCodec.encode mp).length + mprimAnsBudget ℓ mp at h
              change (BitCodec.encode (⟨mp, ans.1⟩ :
                Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')).length ≤
                (BitCodec.encode mp).length + mprimAnsBudget ℓ mp
              simp at h ⊢; omega
            have hqb := ((isQueryBoundP_query_bind_iff (fun t => liftPred (clsPredTwoSum 0) t = true) _ _ _).1 hMpBnd).2 ⟨ans.1, hMpSh⟩
            rw [hTrue] at hqb; simp only [↓reduceIte] at hqb
            have hCond : Fits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q')).length ∧
                Fits P.w (c_R1.data.regs outR + (packBits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length) ∧
                c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) +
                  (packBits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length ≤ maxTime_R1 :=
              ⟨hF1, hF2R, by rw [hNR] at htNR; exact htNR⟩
            simp only [hCond, and_self, ↓reduceIte] at hqb
            rw [hNR]; exact hqb
          rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query]
          rw [hRaw, fb3aObsLift_simMPrim_query_inl P hPt MP hP hSpqr mp _ (some (snap2, caps, fuel_bh, c0, c1)),
            bind_assoc]
          refine DEqS.bind (DEqS.refl _) fun ans => ?_
          obtain ⟨_, hNR, hF1, hF2R, _, _, _, _, hH', hC', hF', hRel', hpc', ht', ⟨htLt, htNR⟩,
            hTc', hMLo', hMS0', hPr'⟩ := hBr ans
          have hCond : Fits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q')).length ∧
              Fits P.w (c_R1.data.regs outR + (packBits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length) ∧
              c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) +
                (packBits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length ≤ maxTime_R1 :=
            ⟨hF1, hF2R, by rw [hNR] at htNR; exact htNR⟩
          simp only [hCond, and_self, ↓reduceIte]
          have hGlueMul : fb3aStepGlueR1Mp * c_R1_mp = fb3aStepGlueR1Mp * (c_R1_mp - 1) + fb3aStepGlueR1Mp := by
            cases c_R1_mp with
            | zero => omega
            | succ k => simp [Nat.mul_succ]
          have hNR' :
              ({ pc := c_R1.pc + 1
                 data := ⟨Function.update c_R1.data.regs outLen
                     (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + BhGA S ℓ).Domain,
                       (MPrimGA ℓ Pt + BhGA S ℓ).Range q')).length,
                   writeWords c_R1.data.mem (c_R1.data.regs outR)
                     (packBits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + BhGA S ℓ).Domain,
                       (MPrimGA ℓ Pt + BhGA S ℓ).Range q')))⟩
                 time := c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) +
                   (packBits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + BhGA S ℓ).Domain,
                     (MPrimGA ℓ Pt + BhGA S ℓ).Range q'))).length
                 queries := c_R1.queries + 1
                 touched := c_R1.touched ∪
                   Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) ∪
                   Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR +
                     (packBits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + BhGA S ℓ).Domain,
                       (MPrimGA ℓ Pt + BhGA S ℓ).Range q'))).length) } : RAMCfg P.R₁.r) =
              nextR1 ans := hNR.symm
          rw [hNR']
          exact fb3aR1Phase_deq P G hPt MP hP hSpqr S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit
            hTightAns hSlot hPh hDispTgt hLen40_R1 hProg hAbsExit hH' hC' (hMpNext ans) hF' hFitsSnap
            hLoop hObsLoop hRel' hpc' (hTcSub hTc') (by omega)
            fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 hHon h3 h4 h5 h6 h7 h8 h9 h10 h11a h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 => by
              have hSubMul : fb3aStepGlueR1Mp * (c_R1_mp - c_mp_ex) =
                  fb3aStepGlueR1Mp * (c_R1_mp - 1 - c_mp_ex) + fb3aStepGlueR1Mp := by
                have : c_R1_mp - c_mp_ex = (c_R1_mp - 1 - c_mp_ex) + 1 := by omega
                rw [this, Nat.mul_succ]
              have hHonStep : some (out_R1, c_R1_end) ∈ supportHonest (fb3aHonestW P.w S ℓ Pt)
                  (ramExec (spec := W₁) P.w p_R1 maxTime_R1 c_R1) := by
                have hMpSh : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mp ans.1 := by
                  have h := ans.2
                  change (false :: BitCodec.encode (⟨mp, ans.1⟩ :
                    Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')).length ≤
                    (false :: BitCodec.encode mp).length + mprimAnsBudget ℓ mp at h
                  change (BitCodec.encode (⟨mp, ans.1⟩ :
                    Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')).length ≤
                    (BitCodec.encode mp).length + mprimAnsBudget ℓ mp
                  simp at h ⊢; omega
                rw [hRaw]; simp only [supportHonest, simulateQ_bind, mem_support_bind_iff]
                refine ⟨ans.1, ?_, ?_⟩
                · simp only [simulateQ_spec_query, restrictHonest, support_map, Set.mem_image]
                  exact ⟨⟨ans.1, hMpSh⟩, by simp, rfl⟩
                · simp only [hCond, and_self, ↓reduceIte]; rw [hNR']; exact hHon
              exact hExit out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 hHonStep h3 h4 h5 h6 h7 h8 h9 h10 (by omega) h11 (by omega) h13 h14 h15 h16 h17 (by omega) h19
                (fun a ha => (h20 a ha).trans (hMLo' a ha))
                (fun u hu => (h21 u hu).trans (hMS0' u hu))
                (fun rg hP => (h22 rg hP).trans (hPr' rg hP))
      | gameQuery gq rem ptr len outR outLen k hk c_g hpR hpreR hFitsInR hDecR hGqLen dToG
          hpcG hSysG hFitsG hCapsG hEmb2G hMem2G hEmb1G hMem1G hMemLoG hMemS0G hPresG hUnpG hSrcBG
          hRetG hPhG hTcG htG hSite hRetAns =>
          have hRaw := fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR
          rw [hRaw, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hMpBnd
          simp only [restrictHonest, bind_map_left] at hMpBnd
          let contR1 : (BhGA S ℓ).Range gq → OracleComp (unifSpec + W₁) (Option (List Bool × RAMCfg P.R₁.r)) :=
            fun a =>
              let bits := BitCodec.encode (⟨.inr gq, a⟩ : Σ q' : W₁.Domain, W₁.Range q')
              let ws := packBits P.w bits
              let nw := wordsFor P.w (c_R1.data.regs len)
              if Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧
                 c_R1.time + 1 + nw + ws.length ≤ maxTime_R1 then
                ramExec (spec := W₁) P.w p_R1 maxTime_R1
                  { pc := c_R1.pc + 1
                    data := ⟨Function.update c_R1.data.regs outLen bits.length,
                      writeWords c_R1.data.mem (c_R1.data.regs outR) ws⟩
                    time := c_R1.time + 1 + nw + ws.length
                    queries := c_R1.queries + 1
                    touched := c_R1.touched ∪
                      Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw) ∪
                      Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length) }
              else pure none
          have hMpNext : ∀ (ans : (BhGA S ℓ).Range gq) (hHonGq : fb3aHonestW P.w S ℓ Pt (.inr gq) ans),
              IsQueryBoundP (simulateQ (restrictHonest (fb3aHonestW P.w S ℓ Pt)) (contR1 ans >>= K_rest))
                (fun t => liftPred (clsPredTwoSum 0) t = true) c_R1_mp := by
            intro ans hHonGq
            have hFalse : liftPred (clsPredTwoSum 0)
                (Sum.inr (Sum.inr gq) : (unifSpec + specHonest W₁ (fb3aHonestW P.w S ℓ Pt)).Domain) = false := rfl
            have hqb := ((isQueryBoundP_query_bind_iff (fun t => liftPred (clsPredTwoSum 0) t = true) _ _ _).1 hMpBnd).2 ⟨ans, hHonGq⟩
            rw [hFalse] at hqb; simpa only [Bool.false_eq_true, ↓reduceIte] using hqb
          rw [dToG.ramExec_eq, hRaw]
          let K_state : (BhGA S ℓ).Range gq × FB3AObsState P →
              OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool := fun p =>
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              ((simulateQ (fb3aObsLiftImpl P MP)
                (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (contR1 p.1))).run p.2) >>= K_exit
          have hRHS_gq :
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                ((simulateQ (fb3aObsLiftImpl P MP)
                  (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                    ((OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq)) :
                        OracleComp (unifSpec + W₁) _) >>= contR1))).run
                  (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit =
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                ((fb3aObsHandleImpl P S MP gq).run (some (snap2, caps, fuel_bh, c0, c1))) >>= K_state := by
            rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
            have hQ1 : simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                (OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq)) :
                  OracleComp (unifSpec + W₁) _) =
                (OracleSpec.query (spec := unifSpec + BhGA S ℓ) (.inr gq) :
                  OracleComp (unifSpec + BhGA S ℓ) _) := by
              rw [simulateQ_spec_query]; rfl
            rw [hQ1, simulateQ_spec_query]
            rfl
          change DEqS _ _
            (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
              ((simulateQ (fb3aObsLiftImpl P MP)
                (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                  ((OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq)) :
                      OracleComp (unifSpec + W₁) _) >>= contR1))).run
                (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit)
          rw [hRHS_gq]
          exact fb3aR2Handle_roundtrip_obs P G hPt MP hP hSpqr S_R2 hSR2Le hLen40_R2 hnKiFit
            hLenFit hTightAns hSlot (maxTime_L := maxTime_L) c_g gq phIdx hPh K_state
            (fun a => fb3aObsLift_none_deq P MP _ hAbsExit)
            hpcG hSysG hFitsG hFitsSnap hPhG
            ⟨hCapsG.2.1, hCapsG.2.2.1, hCapsG.2.2.2.1, hCapsG.2.2.2.2.1, hCapsG.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.1⟩
            ⟨hCapsG.2.2.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.2.2.2⟩
            hEmb2G hMem2G hUnpG hGqLen hSrcBG (hTcSub hTcG) hLoop hObsLoop (by omega)
            fun ans out_R hDecObs hEnc hOutLenLe hWfObs => by
              obtain ⟨hF1, hF2R, htR, hDstB, hH', hC', hFR', hDispFn⟩ := hRetAns ans out_R hEnc hOutLenLe
              refine ⟨hDstB, fun snap2' caps_ex fuel' c0' c1' tH cH wH c_disp hFuelEq _ htHLe hcHLe hwHLe
                  hLoop' hObsLoop' hFitsSnap' hpcDisp hSysDisp hFitsDisp hRetDisp hOLDisp hCap1Disp hCapsDisp
                  hBhDisp hEmb2Disp hMem2Disp hEmb1Disp hMem1Disp hMemLoDisp hMemS0Disp hPresDisp
                  hTcDisp htDisp hCapExLe => ?_⟩
              have hBitsEq : BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q') =
                  true :: (BitCodec.encode gq ++ out_R) := by
                change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = _; rw [hEnc]
              have hShortGq : ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) gq ans := by
                change (BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤
                  (BitCodec.encode gq).length + bhAnsBudgetTight S ℓ gq
                rw [hEnc]; simp; omega
              have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh =
                  fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
                rw [hFuelEq]; unfold fb3aStepGlueBh; ring
              rw [hDispTgt] at hpcDisp
              obtain ⟨c_n, dBin, hpcN, hRelN, hTcN, htN, hMLoN, hMS0N, hPrN⟩ :=
                hDispFn snap2' caps_ex fuel' c0' c1' c_disp hpcDisp hSysDisp hFitsDisp
                  (hRetDisp.trans hRetG) (by rw [hBitsEq]; exact hOLDisp)
                  (hCap1Disp.trans hCapsG.1) hCapsDisp hBhDisp hEmb2Disp hMem2Disp
                  (fun i => (hEmb1Disp i).trans (hEmb1G i))
                  (fun u hu => by rw [hBitsEq]; exact hMem1Disp u hu)
                  (fun a ha => (hMemLoDisp a ha).trans (hMemLoG a ha))
                  (fun u hu => (hMemS0Disp u hu).trans (hMemS0G u hu))
                  (fun rg hP => (hPresDisp rg hP).trans (hPresG rg hP))
                  (by omega)
              rw [dBin.ramExec_eq]
              have hContEq : contR1 ans = ramExec (spec := W₁) P.w p_R1 maxTime_R1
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
                        (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length) } := by
                dsimp only [contR1]
                have hC : Fits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')).length ∧
                    Fits P.w (c_R1.data.regs outR +
                      (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length) ∧
                    c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) +
                      (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length ≤ maxTime_R1 :=
                  ⟨hF1, hF2R, htR.2⟩
                simp only [hC, and_self, ↓reduceIte]
              dsimp only [K_state]
              rw [hContEq]
              have hMpNext' := hMpNext ans ⟨hShortGq, hWfObs⟩
              rw [hContEq] at hMpNext'
              exact fb3aR1Phase_deq P G hPt MP hP hSpqr S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit
                hTightAns hSlot hPh hDispTgt hLen40_R1 hProg hAbsExit hH' hC' hMpNext' hFR' hFitsSnap'
                hLoop' hObsLoop' hRelN hpcN (hTcN ▸ hTcDisp) (by omega)
                fun out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    h1 h2 hHon h3 h4 h5 h6 h7 h8 h9 h10 h11a h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 => by
                  have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) =
                      fb3aStepGlueBh P.nIO P.nAns1 * (fuel' - f_ex) + (44 * P.nIO + 22 * P.nAns1 + 200) := by
                    have : fuel_bh - f_ex = (fuel' - f_ex) + 1 := by omega
                    rw [this]; unfold fb3aStepGlueBh; ring
                  have hHonStep : some (out_R1, c_R1_end) ∈ supportHonest (fb3aHonestW P.w S ℓ Pt)
                      (ramExec (spec := W₁) P.w p_R1 maxTime_R1 c_R1) := by
                    rw [hRaw]; simp only [supportHonest, simulateQ_bind, mem_support_bind_iff]
                    refine ⟨ans, ?_, ?_⟩
                    · simp only [simulateQ_spec_query, restrictHonest, support_map, Set.mem_image]
                      exact ⟨⟨ans, ⟨hShortGq, hWfObs⟩⟩, by simp, rfl⟩
                    · change some (out_R1, c_R1_end) ∈ supportHonest (fb3aHonestW P.w S ℓ Pt) (contR1 ans)
                      rw [hContEq]; exact hHon
                  exact hExit out_R1 c_R1_end c_ex c_mp_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    h1 h2 hHonStep h3 h4 h5 h6 h7 h8 h9 h10 (by omega) h11 h12 (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) h19
                    (fun a ha => (h20 a ha).trans (hMLoN a ha))
                    (fun u hu => (h21 u hu).trans (hMS0N u hu))
                    (fun rg hP => (h22 rg hP).trans (hPrN rg hP))

end R1PhaseSim

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1
