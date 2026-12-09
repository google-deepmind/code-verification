/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import HndlKindLoopWithin, HndlKindChainWithin, HndlKindObsLoop, HndlKindObsChain, hndlKeyIndAnsBudget, hndlKeyIndAnsChal appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlBhAnsBudget appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv -- proof-setup: allow-public-import FB3AParams, FB3AGeom, SafeFrom, SixCaps, FB3AObsState, fb3aObsInitComp, fb3aObsHandleImpl, fb3aObsFinComp, fb3aObsLiftImpl, FB3AR1Rel, IsR1PreservedReg, FB3AAdvRel, fb3aStepGlueBh, fb3aStepGlueA, fb3aDecOptBool appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import deqOnAnsAt, BhAnsWordWFSat appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat

/-!
# HNDL Flat 3-Bank Whole-Program Execution & Observational Simulation (`HndlKindRamExec`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Adapts the read-only `FlatBank3AbortExec{R2,R1,Adv}` machinery to HNDL answer budgets
(`hndlKeyIndAnsBudget S bK`, `hndlKeyIndAnsChal S bK`, `hndlBhAnsBudget S ℓ b qStart`),
`HndlKindLoopWithin`/`HndlKindChainWithin`/`HndlKindObsLoop`/`HndlKindObsChain`, and the
`MPrimGA`-free Stage-1 transducer `hndlHop1Transducer`:

1. **§1 (`hndlObsLift_restrict_eq`, `hndlObsLift_none_deq`, `hndlKindLoopWithin_finish_spec`):**
   Parametric `restrictAnsAt`-commutation and absorbing-state collapse for `fb3aObsLiftImpl` at
   arbitrary `ansK : KeyIndQuery S → ℕ`.
2. **§2 (`hndlR2Fin_roundtrip_{safe,obs}`):**
   Bank-2 `r1HaltSeg → r2FinSeg → finalHaltSeg` safe and observational exit bridges using
   `fb3aR2Phase_{safe,deq}` read-only.
3. **§3 (`hndlR2Handle_roundtrip_{safe,obs}`):**
   Bank-2 `r1GameQSeg → r2HandleSeg → r1GameRetSeg` safe and observational roundtrip bridges.
4. **§4 (`HndlFB3AR1StepOutcome`, `hndlR1_step`, `hndlR1Phase_{safe,deq}`):**
   `BhGA`-only Bank-1 `relocCallUnit2` single-step and phase simulation (zero `MPrimGA` queries
   from `R₁`, so no `c_R1_mp` cap consumption and no `supportHonest` tracking!).
5. **§5 (`HndlFB3AStage1Spec`, `hndlAdvLoop_{safe,deq}`, `hndlProg_{safe,obs_deq}`):**
   Bank-0 adversary loop and whole-program `SafeFrom` + `deqOnAnsAt (hndlKeyIndAnsBudget S bK)`
   theorems reusing `fb3aAdv_step` read-only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRamExec

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMCfg RAMData RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt
  TransducerWireSpec ansBudgetSum decodeOrDefault evalOracleRAM evalRAMPhase packBits
  ramCanonQueriesWhere ramInstrPreCost ramLoad ramQueryPreOK ramRunHaltsAt ramRunPhase
  ramRunWithin ramStep ramStepWithin restrictAnsAt runRAMHandleLoop stepFuel supportAnsAt
  unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open CryptoVerification.E2E.RAM (bhGame)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ProgAt.split_append binTreeAux
  liftPred ramExec ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits fA fR fR_injective
  fR_ne_fA packBits_length ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStepWithin
  regALen regAOut regAPtr regBank regCur regOutLen regOutPtr regPaused regRetIdx regSrcB
  regStage regTmp1 regTmp2 regTmp3 regZero supportAnsAt_subset_support sysReg sysReg_ne
  sysReg_ne_fA sysReg_ne_fR unpackWords_bank_eq unpackWords_congr unpackWords_length
  wordsFor_mono wordsFor_zero writeWords_bank_eq writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispFuel_le_of_lt_pow
  advHaltSitesAux advQuerySitesAux le_two_pow_advDispFuel mapCond)
open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallHStubsAux
  compileCallHStubsAux_length compileCallHStubsAux_progAt compileCallQStubsAux
  compileCallQStubsAux_length compileCallQStubsAux_progAt regHubCaller)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callDispLeaves2 callInstrLen2 callOff2
  callOff2_succ callOff2_zero compileCallBodyAux2_length compileCallBodyAux2_progAt
  compileCallInstr2 relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz embStage embStage_injective
  hrChain rChain regAdvSaveOut regAdvSaveQLen regAdvSaveRet sBit sFuel1 sSaveOut sSavePh
  sSaveQLen sSaveRet)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt deqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (RAMPhaseMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom FB3AParams
  fb3aAdvQSlot fb3aJ0 fb3aJ1 fb3aR1AnsSlot fb3aR1QSlot fb3aSlot fbBhTot fbCapOn fbCapR1Mp
  fbCapR2Mp fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbMaxKiLen relocR2Off_zero)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery dnq_bin
  dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false dnq_branch_lt_true dnq_const dnq_copy
  dnq_jump dnq_load dnq_store)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (FB3ASysInv
  SafeFrom SixCaps abortSeg_safe_and_exec advHaltSeg_det advQRetSeg_det advQSeg_det bhDfltWF
  binTreeAux_detNonQuery bootSeg_det decodeExecBool
  finalHaltSeg_safe_and_exec r1GameQSeg_det r1GameRetSeg_det r1HaltSeg_det
  runRestrictedSixCaps runRestrictedSixCaps_map simulateQ_ramExec_rand' stagePhaseRouter_det
  stepBhCounts stepBhCounts_some_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 (FB3AObsState FB3AR2Rel
  IsR2PreservedReg advQuerySitesAux_length_le fb3aDecode_inr_bhGA fb3aDeqS_bind_of_mem_support
  fb3aDeqS_coin_const fb3aNone_not_mem_support_ramExec_of_halts fb3aObsFinComp fb3aObsHandleImpl
  fb3aObsInitComp fb3aR2Phase_deq fb3aR2Phase_safe fb3aRamCanonQueriesWhere_mono_ans
  fb3aRamMPrimCountAt_mono_ans fb3aRamMPrimWordsAt_mono_ans fb3aRamRunHaltsAt_mono_ans_mem
  fb3aRunPhaseCapMP fb3aRunPhaseCapMP_evalRAMPhase_eq_ramExec fb3aSimMPrimShort
  fb3aSimulateQ_evalRAMPhase_eq_ramExec fb3aSimulateQ_restrictAnsAt_runPhaseCapMP
  fb3aSimulateQ_simMPrimShort fb3aSupport_runPhaseCapMP_subset
  fb3aSupport_runRestrictedSixCaps_fst)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1 (FB3AR1Rel IsR1PreservedReg
  compileCallHStub_detNonQuery compileCallQStub_detNonQuery fb3aObsLiftImpl fb3aRamExec_query_raw
  fb3aRamExec_rand_raw fb3aStepGlueBh isR1PreservedReg_disj r1GameRetSeg_abort_zero)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv (FB3AAdvRel
  advQSeg_abort_zero fb3aAdv_step fb3aDecOptBool fb3aEvalOracleRAM_eq_map_ramExec
  fb3aEvalRAMPhase_eq_bind_ramExec fb3aRamLoad_unit_empty fb3aRunRAMHandleLoop_pure
  fb3aRunRAMHandleLoop_query_inl fb3aRunRAMHandleLoop_query_inr_succ fb3aStepGlueA
  fb3aSumUpdate_add)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (HndlKindChainWithin
  HndlKindLoopWithin HndlKindObsChain HndlKindObsLoop
  hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal hndlKeyIndAnsChal)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlBhAnsBudget hndlKeyIndAnsBudget)

/-! ## §1. Parametric Observational Lifting & `HndlKindLoopWithin` Helpers -/

section ObsHelpers

/-- `restrictAnsAt`-clamped counterpart of `fb3aObsHandleImpl` at arbitrary `ansK`. -/
def hndlObsHandleImplClamped {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (ansK : KeyIndQuery S → ℕ) :
    QueryImpl (BhGA S ℓ)
      (StateT (FB3AObsState P)
        (OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK))) :=
  fun gq => StateT.mk fun st =>
    simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      ((fb3aObsHandleImpl P S MP gq).run st)

/-- `restrictAnsAt`-clamped combined `unifSpec + BhGA S ℓ` query implementation at `ansK`. -/
def hndlObsLiftImplClamped {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (ansK : KeyIndQuery S → ℕ) :
    QueryImpl (unifSpec + BhGA S ℓ)
      (StateT (FB3AObsState P)
        (OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK))) :=
  (QueryImpl.ofLift unifSpec
      (OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK))).liftTarget
      (StateT (FB3AObsState P)
        (OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK))) +
    hndlObsHandleImplClamped (S := S) P MP ansK

/-- Commuting `simulateQ (restrictAnsAt ansK)` inside `fb3aObsLiftImpl`. -/
theorem hndlObsLift_restrict_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (ansK : KeyIndQuery S → ℕ) {α : Type}
    (Y : OracleComp (unifSpec + BhGA S ℓ) α) (st : FB3AObsState P) :
    simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      ((simulateQ (fb3aObsLiftImpl P MP) Y).run st) =
    (simulateQ (hndlObsLiftImplClamped P MP ansK) Y).run st := by
  induction Y using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind q mx ih =>
      rcases q with u | gq
      · change simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            (((fun v => (v, st)) <$>
              (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u) :
                OracleComp (unifSpec + keyIndSpec S) _)) >>= fun p =>
              (simulateQ (fb3aObsLiftImpl P MP) (mx p.1)).run p.2) =
          ((fun v => (v, st)) <$>
            (OracleSpec.query
              (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (.inl u) :
              OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) _)) >>=
            fun p => (simulateQ (hndlObsLiftImplClamped P MP ansK) (mx p.1)).run p.2
        simp only [bind_map_left, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact congrArg _ (funext fun v => ih v st)
      · change simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            ((fb3aObsHandleImpl P S MP gq).run st >>= fun p =>
              (simulateQ (fb3aObsLiftImpl P MP) (mx p.1)).run p.2) =
          (hndlObsHandleImplClamped (S := S) P MP ansK gq).run st >>= fun p =>
            (simulateQ (hndlObsLiftImplClamped P MP ansK) (mx p.1)).run p.2
        simp only [hndlObsHandleImplClamped, StateT.run_mk, simulateQ_bind]
        exact congrArg _ (funext fun p => ih p.1 p.2)

/-- Absorbing `none` state collapses any `fb3aObsLiftImpl` continuation to `pure false` (`DEqS`). -/
theorem hndlObsLift_none_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (ansK : KeyIndQuery S → ℕ) {α : Type}
    (Y : OracleComp (unifSpec + BhGA S ℓ) α)
    {K_abs : α × FB3AObsState P →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool}
    (hAbsK : ∀ a, DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
      (pure false) (K_abs (a, none))) :
    DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
      (pure false)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        ((simulateQ (fb3aObsLiftImpl P MP) Y).run none) >>= K_abs) := by
  rw [hndlObsLift_restrict_eq]
  induction Y using OracleComp.inductionOn with
  | pure a => simpa using hAbsK a
  | query_bind q mx ih =>
      rcases q with u | gq
      · change DEqS _ (pure false)
            (((fun v => (v, (none : FB3AObsState P))) <$>
              (liftM (OracleSpec.query
                (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                (.inl u)) : OracleComp _ _)) >>= fun p =>
              (simulateQ (hndlObsLiftImplClamped P MP ansK) (mx p.1)).run p.2 >>= K_abs)
        rw [bind_map_left]
        exact (fb3aDeqS_coin_const _ u false).symm.trans (DEqS.bind (DEqS.refl _) fun v => ih v)
      · change DEqS _ (pure false)
            ((hndlObsHandleImplClamped (S := S) P MP ansK gq).run none >>= fun p =>
              (simulateQ (hndlObsLiftImplClamped P MP ansK) (mx p.1)).run p.2 >>= K_abs)
        simp only [hndlObsHandleImplClamped, fb3aObsHandleImpl, StateT.run_mk, simulateQ_pure,
          pure_bind]
        exact ih (bhDfltWF S ℓ gq)

/-- Convert `HaltedCompNativeChain.ramMPrimCountAt` to definitionally identical
`ModelAdvKLink.ramMPrimCountAt`. -/
theorem hndlRamMPrimCountAt_to_modelAdvKLink {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} :
    ∀ {fuel c_rem : ℕ} {c : RAMCfg r},
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.ramMPrimCountAt
        spec w p maxTime ansB fuel c_rem c →
      Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat.ramMPrimCountAt
        spec w p maxTime ansB fuel c_rem c
  | 0, _, _, _ => trivial
  | fuel + 1, c_rem, c, h => fun st hst => by
      have h2 := h st hst
      cases st with
      | next c' =>
          cases hp : p[c.pc]? with
          | none => simp only [hp] at h2 ⊢; exact hndlRamMPrimCountAt_to_modelAdvKLink h2
          | some ins =>
              cases ins with
              | query ptr len o1 o2 =>
                  simp only [hp] at h2 ⊢
                  split_ifs at h2 ⊢
                  · exact ⟨h2.1, hndlRamMPrimCountAt_to_modelAdvKLink h2.2⟩
                  · exact hndlRamMPrimCountAt_to_modelAdvKLink h2
              | _ => simp only [hp] at h2 ⊢; exact hndlRamMPrimCountAt_to_modelAdvKLink h2
      | _ => trivial

/-- Extracting the `finishP` certificate from `HndlKindLoopWithin` for any fuel. -/
theorem hndlKindLoopWithin_finish_spec {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {b bK : QueryBudget} {qStart w nIO S_R fuel c0 c1 T_rem c_rem W_rem : ℕ}
    {R : OracleRAMTransducer} {snap : RAMSnapshot R.r}
    (h : HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart w nIO S_R R fuel c0 c1 T_rem c_rem W_rem
      snap)
    (b_out : Bool) :
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK)
    ∃ tF cF wF : ℕ,
      tF ≤ R.tFin ∧ tF ≤ T_rem ∧ cF ≤ c_rem ∧ wF ≤ W_rem ∧
      RAMPhaseHaltsStepAt W_chal w R.finishP tF tF S_R ansChal
        (fun touched => ∀ a ∈ touched, a < S_R) (fun _ _ => True)
        snap (BitCodec.encode b_out) ∧
      RAMPhaseCanonQueriesWhere W_chal w
        (fun _ qbs =>
          match qbs with
          | false :: _ => True
          | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        R.finishP tF ansChal snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimCountAt W_chal w R.finishP tF cF ansChal snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimWordsAt W_chal w R.finishP tF wF ansChal snap (BitCodec.encode b_out) := by
  have hRaw := match fuel, h with
    | 0, h => h b_out
    | _ + 1, h => h.1 b_out
  obtain ⟨tF, cF, wF, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hRaw
  exact ⟨tF, cF, wF, h1, h2, h3, h4, h5, h6,
    fun c0 hL => hndlRamMPrimCountAt_to_modelAdvKLink (h7 c0 hL), h8⟩

private theorem fR_ne_of_valH {r_A : ℕ} {i j : Fin rChain} (h : i.val ≠ j.val) :
    (fR (r_A := r_A) i) ≠ fR j := fun heq => h (congrArg Fin.val (fR_injective heq))

private theorem embR2_ne_sysH (P : FB3AParams) (k : ℕ) (hk : k < 22) (d : Fin P.R₂.r) :
    sysReg (r_R := rChain) (r_A := P.r_A) k hk ≠ fR (embStage fb3aJ1 P.hr₂ d) :=
  sysReg_ne_fR k hk _

private theorem embR2_ne_guardH (P : FB3AParams) (k : ℕ) (hk : k < rChain) (hkLt : k < 384)
    (d : Fin P.R₂.r) :
    (fR (r_A := P.r_A) ⟨k, hk⟩) ≠ fR (embStage fb3aJ1 P.hr₂ d) :=
  fR_ne_of_valH (by simp [embStage, fb3aJ1]; omega)

private theorem embR1_ne_guardH (P : FB3AParams) (k : ℕ) (hk : k < rChain) (hkLt : k < 128)
    (d : Fin P.R₁.r) :
    (fR (r_A := P.r_A) ⟨k, hk⟩) ≠ fR (embStage fb3aJ0 P.hr₁ d) :=
  fR_ne_of_valH (by simp [embStage, fb3aJ0]; omega)

private theorem embR1_ne_embR2H (P : FB3AParams) (i : Fin P.R₁.r) (j : Fin P.R₂.r) :
    (fR (r_A := P.r_A) (embStage fb3aJ0 P.hr₁ i)) ≠ fR (embStage fb3aJ1 P.hr₂ j) := by
  intro heq
  have h := congrArg Fin.val (fR_injective heq)
  have := i.isLt; have := j.isLt; have := P.hr₁; have := P.hr₂
  simp [embStage, fb3aJ0, fb3aJ1] at h; omega

end ObsHelpers

/-! ## §2. Bank-2 `r1HaltSeg → r2FinSeg → finalHaltSeg` Exit Bridges -/

section R2FinBridge

/-- `SafeFrom` exit bridge from `r1HaltPC` through `r1HaltSeg → r2FinSeg → finalHaltSeg`
under `HndlKindLoopWithin` and `hndlKeyIndAnsChal S bK`. -/
theorem hndlR2Fin_roundtrip_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (b bK : QueryBudget) (qStart : ℕ)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40 : P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    {maxTime_L W_other : ℕ}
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
    (hLoop : HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
      T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    SafeFrom P ansB maxTime_L (W_other + W_R2_rem) c_h := by
  intro ansB
  have hBkGe := G.bank_ge_32
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (mp | kq)
    · exact le_rfl
    · exact hAnsKLe kq
  let b_out := decodeOrDefault false (unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen))
  obtain ⟨c_R0, c_fin0, hLoad0, dR1H, hpcF0, hc0pc, hc0t, _, hc0r, hMemF0, _, _, hBankF0, hFrF0, _, hTcF0, htF0⟩ :=
    r1HaltSeg_det P G (maxTime := maxTime_L) snap2 c_h hpcH hSysH hMemSnapH (by omega)
  obtain ⟨tF, cF, wF, _, htFLe, hcFLe, hwFLe, ⟨c_R0', hLoadF, hHF⟩, hCanF, hCntF, hWdsF⟩ :=
    hndlKindLoopWithin_finish_spec hLoop b_out
  have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadF.symm.trans hLoad0)
  subst c_R0'
  obtain ⟨_, _, _, _, _, _, hFinP, _⟩ := P.prog_segments
  have hRelF0 : FB3AR2Rel P caps c_R0 c_fin0 :=
    ⟨hSysH.of_eq
       (hFrF0 _ (sysReg_ne_fR 0 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (sysReg_ne_fR 1 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (sysReg_ne_fR 2 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (sysReg_ne_fR 4 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm)
       (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm),
     dR1H.preserves_ramDataFits hFitsH, hBankF0,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.1,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.1,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.1,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.2.1,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.2.2.1,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.2.2.2,
     fun i => (hFrF0 _ (embR2_ne_guardH P 35 (by decide) (by decide) i).symm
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
  refine SafeFrom.of_detNonQuery dR1H (SafeFrom.mono_words ?_ (by omega : W_other + wF ≤ W_other + W_R2_rem))
  exact fb3aR2Phase_safe P G (phIdx := 2) (by decide) rfl hLen40 hnKiFit hFinP
    (fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHF)
    (fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCanF c_R0 hLoadF))
    (fb3aRamMPrimCountAt_mono_ans hAnsLe (hCntF c_R0 hLoadF))
    (fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWdsF c_R0 hLoadF))
    (ramDataFits_ramLoad hFitsSnap hLoad0)
    hRelF0 (by rw [hpcF0, hc0pc, relocR2Off_zero, Nat.add_zero]) hTcF0'
    (by rw [hc0t]; omega)
    fun out_R _ c_ex _ _ _ hpcEx _ _ hREx hOEq hOB _ _ _ htEx hTcEx _ _ => by
      exact (finalHaltSeg_safe_and_exec P G ansB c_ex out_R hpcEx hREx.1.1 hREx.1.2.1 hOEq
        (by omega) hTcEx (by rw [hc0t] at htEx; omega)).1

/-- `DEqS` exit bridge from `r1HaltPC` through `r1HaltSeg → r2FinSeg → finalHaltSeg`
matching `fb3aObsFinComp` at `hndlKeyIndAnsBudget S bK`. -/
theorem hndlR2Fin_roundtrip_obs {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (b bK : QueryBudget) (qStart : ℕ)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40 : P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    {maxTime_L : ℕ}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_h : RAMCfg P.regs) (b_out : Bool)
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
    (hOutDec : decodeOrDefault false
      (unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen)) = b_out)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz P.w)
    (hLoop : HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
      T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    let ansK := hndlKeyIndAnsBudget S bK
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
      (simulateQ simS
        (decodeExecBool <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_h)))
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (fb3aObsFinComp P S MP (b_out, some (snap2, caps, fuel_bh, c0, c1)))) := by
  intro ansK ansB simS
  have hBkGe := G.bank_ge_32
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (mp | kq)
    · exact le_rfl
    · exact hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S bK kq
  obtain ⟨c_R0, c_fin0, hLoad0, dR1H, hpcF0, hc0pc, hc0t, _, hc0r, hMemF0, _, _, hBankF0, hFrF0, _, hTcF0, htF0⟩ :=
    r1HaltSeg_det P G (maxTime := maxTime_L) snap2 c_h hpcH hSysH hMemSnapH (by omega)
  rw [hOutDec] at hLoad0
  obtain ⟨tF, cF, wF, htFDecl, htFLe, hcFLe, _, ⟨c_R0', hLoadF, hHF⟩, hCanF, hCntF, hWdsF⟩ :=
    hndlKindLoopWithin_finish_spec hLoop b_out
  have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadF.symm.trans hLoad0)
  subst c_R0'
  obtain ⟨_, _, _, _, _, _, hFinP, _⟩ := P.prog_segments
  have hRelF0 : FB3AR2Rel P caps c_R0 c_fin0 :=
    ⟨hSysH.of_eq
       (hFrF0 _ (sysReg_ne_fR 0 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (sysReg_ne_fR 1 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (sysReg_ne_fR 2 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (sysReg_ne_fR 4 (by decide) _) (sysReg_ne (by decide)) (sysReg_ne (by decide)))
       (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm)
       (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm),
     dR1H.preserves_ramDataFits hFitsH, hBankF0,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.1,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.1,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.1,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.2.1,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.2.2.1,
     (hFrF0 _ (fR_ne_of_valH (by decide)) (sysReg_ne_fR 3 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsH.2.2.2.2.2,
     fun i => (hFrF0 _ (embR2_ne_guardH P 35 (by decide) (by decide) i).symm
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
  have hHF_ansB := fb3aRamRunHaltsAt_mono_ans_mem hAnsLe
    (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHF
  rw [dR1H.ramExec_eq]
  unfold fb3aObsFinComp
  rw [simulateQ_bind]
  have hRew := fb3aRunPhaseCapMP_evalRAMPhase_eq_ramExec P.n_ki hPt MP hP hSpqr ansK
    hLoadF htFDecl hHF_ansB caps (G := fun p => pure (decodeOrDefault false p.1.1))
  have hRHS :
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (fb3aRunPhaseCapMP P.n_ki MP
          (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
            P.R₂.finishP P.R₂.tFin snap2 (BitCodec.encode b_out)) caps) >>= fun o =>
        simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          (match o with
           | none => pure false
           | some ((out_R, _), _) => pure (decodeOrDefault false out_R))) =
      (simulateQ simS
        (runRestrictedSixCaps P.n_ki
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.finishP tF c_R0))
          caps) >>= fun o =>
        match o with
        | none => pure false
        | some (some (out_R, _), _) => pure (decodeOrDefault false out_R)
        | some (none, _) => pure false) := by
    refine Eq.trans ?_ (hRew.trans ?_)
    · refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
      cases o with
      | none => simp
      | some p => rcases p with ⟨⟨out_R, _⟩, _⟩; simp
    · refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
      rcases o with _ | ⟨_ | ⟨out_R, _⟩, _⟩ <;> rfl
  have hPhaseDeq :
      DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
        (simulateQ simS
          (decodeExecBool <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_fin0)))
        (simulateQ simS
          (runRestrictedSixCaps P.n_ki
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.finishP tF c_R0))
            caps) >>= fun o =>
          match o with
          | none => pure false
          | some (some (out_R, _), _) => pure (decodeOrDefault false out_R)
          | some (none, _) => pure false) :=
    fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 2) (by decide) rfl hLen40 hnKiFit hFinP
      (maxTime_L := maxTime_L) (F_cont := fun out_R _ _ => pure (decodeOrDefault false out_R))
      hHF_ansB
      (fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCanF c_R0 hLoadF))
      (fb3aRamMPrimCountAt_mono_ans hAnsLe (hCntF c_R0 hLoadF))
      (fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWdsF c_R0 hLoadF))
      (ramDataFits_ramLoad hFitsSnap hLoad0)
      hRelF0 (by rw [hpcF0, hc0pc, relocR2Off_zero, Nat.add_zero]) hTcF0'
      (by rw [hc0t]; omega)
      fun out_R _ c_ex _ _ hpcEx _ _ hREx hOEq hOB _ htEx hTcEx _ _ => by
        obtain ⟨_, b_res, c_end, hExFin, hDecFin⟩ :=
          finalHaltSeg_safe_and_exec (maxTime := maxTime_L) (W_rem := 0) P G ansB c_ex out_R hpcEx
            hREx.1.1 hREx.1.2.1 hOEq (by omega) hTcEx (by rw [hc0t] at htEx; omega)
        rw [hExFin]
        simp only [simulateQ_pure, map_pure, decodeExecBool, hDecFin]
        exact DEqS.refl _
  exact Eq.mp (congrArg (DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK)) _) hRHS.symm)
    hPhaseDeq

end R2FinBridge

/-! ## §3. Bank-2 `r1GameQSeg → r2HandleSeg → r1GameRetSeg` Roundtrip Bridges -/

section R2HandleBridge

set_option maxHeartbeats 1600000 in
/-- `SafeFrom` roundtrip for `r1GameQSeg → r2HandleSeg → r1GameRetSeg` under HNDL budgets. -/
theorem hndlR2Handle_roundtrip_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (b bK : QueryBudget) (qStart : ℕ)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40 : P.R₂.handleP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1)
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
    (hLoop : HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
      T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeG : c_g.time + fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh + 22 * P.nIO +
      2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 80 ≤ maxTime_L)
    (hCont : ∀ (ans : (BhGA S ℓ).Range gq) (out_R : List Bool),
      BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
        BitCodec.encode gq ++ out_R →
      out_R.length ≤ hndlBhAnsBudget S ℓ b qStart gq →
      (bankSz P.w ≤ c_g.data.regs regAOut ∧
        c_g.data.regs regAOut + wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) ≤
          2 * bankSz P.w) ∧
      (∀ (snap2' : RAMSnapshot P.R₂.r) (caps_ex : SixCaps)
         (fuel' c0' c1' tH cH wH : ℕ) (c_disp : RAMCfg P.regs),
        fuel_bh = fuel' + 1 →
        stepBhCounts fuel_bh c0 c1 gq = some (fuel', c0', c1') →
        tH ≤ T_R2_rem → cH ≤ c_R2_rem → wH ≤ W_R2_rem →
        HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel' c0' c1'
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
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
    ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  have hBkGe := G.bank_ge_32
  have hPow := G.pow_eq
  have hwLo := G.hw_lo
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (mp | kq)
    · exact le_rfl
    · exact hAnsKLe kq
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
      refine SafeFrom.of_detNonQuery dGQ ?_
      exact (abortSeg_safe_and_exec P G (maxTime := maxTime_L) ansB c_ab hpcAb hSysAb.1 hSysAb.2.1
        (fun a ha => (hTcAb a ha).elim (hTcG a) id) (by omega)).1
  | some tri =>
      rcases tri with ⟨fuel', c0', c1'⟩
      rw [hSt] at hGQ
      obtain ⟨c_R0, c_h0, hLoad0, dGQ, hpcH0, hc0pc, hc0t, _, hc0r, hSysH0, hFitsH0, hBankH0,
        hSO, hSR, hSQL, hF'H0, hC0'H0, hC1'H0, hSlot1H0, hMem2H0, hMemLoH0, hMemAdvH0,
        hFrH0, _, hTcH0, htH0⟩ := hGQ
      obtain ⟨hFuelEq, hKindPos, hC0Eq, hC1Eq⟩ := stepBhCounts_some_iff hSt
      subst hFuelEq
      obtain ⟨_, _, _, _, _, hHandleP, _⟩ := P.prog_segments
      obtain ⟨tH, cH, wH, _, htHLe, hcHLe, hwHLe, ⟨c_R0', hLoadH, hHH⟩, hCanH, hCntH, hWdsH⟩ :=
        hLoop.2 gq hGqLen hKindPos
      have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadH.symm.trans hLoad0)
      subst c_R0'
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
           exact ⟨(embR2_ne_guardH P 19 (by decide) (by decide) i).symm,
             (embR2_ne_guardH P 20 (by decide) (by decide) i).symm,
             (embR2_ne_guardH P 22 (by decide) (by decide) i).symm,
             (embR2_ne_guardH P 48 (by decide) (by decide) i).symm,
             (embR2_ne_guardH P 49 (by decide) (by decide) i).symm,
             (embR2_ne_guardH P 50 (by decide) (by decide) i).symm,
             (embR2_ne_sysH P 14 (by decide) i).symm, (embR2_ne_sysH P 15 (by decide) i).symm,
             (embR2_ne_sysH P 5 (by decide) i).symm, (embR2_ne_sysH P 21 (by decide) i).symm,
             (embR2_ne_sysH P 20 (by decide) i).symm, (embR2_ne_sysH P 3 (by decide) i).symm,
             (embR2_ne_sysH P 19 (by decide) i).symm, (embR2_ne_sysH P 16 (by decide) i).symm,
             (embR2_ne_sysH P 17 (by decide) i).symm, (embR2_ne_sysH P 18 (by decide) i).symm⟩)).trans
           ((hEmbR2G i).trans (congrFun hc0r i).symm),
         hMem2H0⟩
      have hTcH0' : ∀ a ∈ c_h0.touched, a < 4 * bankSz P.w :=
        fun a ha => (hTcH0 a ha).elim (hTcG a) id
      have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * (fuel' + 1) =
          fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
        unfold fb3aStepGlueBh; ring
      have hWsplit : W_other + W_R2_rem = (W_other + (W_R2_rem - wH)) + wH := by omega
      refine SafeFrom.of_detNonQuery dGQ ?_
      rw [hWsplit]
      exact fb3aR2Phase_safe P G (phIdx := 1) (by decide) rfl hLen40 hnKiFit hHandleP
        (fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHH)
        (fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCanH c_R0 hLoadH))
        (fb3aRamMPrimCountAt_mono_ans hAnsLe (hndlRamMPrimCountAt_to_modelAdvKLink (hCntH c_R0 hLoadH)))
        (fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWdsH c_R0 hLoadH))
        (ramDataFits_ramLoad hFitsSnap hLoad0)
        hRelH0 (by rw [hpcH0, hc0pc, relocR2Off_zero, Nat.add_zero]) hTcH0'
        (by rw [hc0t]; omega)
        fun out_R c_R_end c_ex caps_ex _ _ hpcEx hPost hFitsEnd hRelEx hOutEq hOutB _ _ hCapExLe
            htEx hTcEx hMemOutEx hPresEx => by
          by_cases hOutNil : out_R = []
          · have hOL0 : c_ex.data.regs regOutLen = 0 := by
              have h := unpackWords_length (w := P.w) (by omega) c_ex.data.mem
                (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen)
              rw [hOutEq, hOutNil] at h; simpa using h.symm
            obtain ⟨c_ab, dAb0, hpcAb, hDataAb, hTcAb, htAb⟩ :=
              r1GameRetSeg_abort_zero P (maxTime := maxTime_L) c_ex hpcEx hRelEx.1.1 hOL0
                (by rw [hc0t] at htEx; omega)
            refine SafeFrom.of_detNonQuery dAb0 ?_
            exact (abortSeg_safe_and_exec P G (maxTime := maxTime_L) ansB c_ab hpcAb
              (hDataAb ▸ hRelEx.1.1) (hDataAb ▸ hRelEx.1.2.1)
              (hTcAb ▸ hTcEx) (by rw [hc0t] at htEx; omega)).1
          · obtain ⟨⟨ans, hEnc⟩, hOutLenLe, _, hLoop'⟩ := hPost hOutNil
            rw [← hC0Eq, ← hC1Eq] at hLoop'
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
            refine SafeFrom.of_detNonQuery dRet ?_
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
            refine SafeFrom.mono_words (W₁ := W_other + (W_R2_rem - wH)) ?_ (by omega)
            exact hContSpec.2 ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' tH cH wH c_disp
              rfl hSt htHLe hcHLe hwHLe hLoop' hFitsEnd hpcDisp hSysDisp hFitsDisp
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
                exact ⟨(embR2_ne_sysH P 5 (by decide) i).symm, (embR2_ne_sysH P 11 (by decide) i).symm,
                  (embR2_ne_sysH P 12 (by decide) i).symm, (embR2_ne_sysH P 14 (by decide) i).symm,
                  (embR2_ne_sysH P 15 (by decide) i).symm, (embR2_ne_sysH P 21 (by decide) i).symm,
                  (embR2_ne_sysH P 13 (by decide) i).symm, (embR2_ne_sysH P 20 (by decide) i).symm,
                  (embR2_ne_sysH P 19 (by decide) i).symm, (embR2_ne_sysH P 16 (by decide) i).symm,
                  (embR2_ne_sysH P 17 (by decide) i).symm, (embR2_ne_sysH P 18 (by decide) i).symm⟩)).trans
                (hRelEx.2.2.2.2.2.2.2.2.2.1 i))
              (fun u hu => by
                rw [hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)),
                  hWriteOut _ (Or.inr (by omega))]
                exact hRelEx.2.2.2.2.2.2.2.2.2.2 u hu)
              (fun i => (hDispPresG _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))))))).trans
                (hFrH0 _ (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨(embR1_ne_guardH P 19 (by decide) (by decide) i).symm,
                    (embR1_ne_guardH P 20 (by decide) (by decide) i).symm,
                    (embR1_ne_guardH P 22 (by decide) (by decide) i).symm,
                    (embR1_ne_guardH P 48 (by decide) (by decide) i).symm,
                    (embR1_ne_guardH P 49 (by decide) (by decide) i).symm,
                    (embR1_ne_guardH P 50 (by decide) (by decide) i).symm,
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
/-- `DEqS` roundtrip for `r1GameQSeg → r2HandleSeg → r1GameRetSeg` under HNDL budgets. -/
theorem hndlR2Handle_roundtrip_obs {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (b bK : QueryBudget) (qStart : ℕ)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40 : P.R₂.handleP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1)
    (hSlot : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    {maxTime_L : ℕ}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_g : RAMCfg P.regs) (gq : (BhGA S ℓ).Domain)
    (phIdx : ℕ) (hPh : phIdx < 3)
    (K_state : (BhGA S ℓ).Range gq × FB3AObsState P →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)) Bool)
    (hAbsNone : ∀ a,
      DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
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
    (hLoop : HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
      T_R2_rem c_R2_rem W_R2_rem snap2)
    (hObsLoop : HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ fuel_bh c0 c1 snap2)
    (hTimeG : c_g.time + fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh + 22 * P.nIO +
      2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 80 ≤ maxTime_L)
    (hCont : ∀ (ans : (BhGA S ℓ).Range gq) (out_R : List Bool),
      (bhGame S ℓ).decR gq out_R = ans →
      BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
        BitCodec.encode gq ++ out_R →
      out_R.length ≤ hndlBhAnsBudget S ℓ b qStart gq →
      BhAnsWordWFSat P.w S ℓ gq ans →
      (bankSz P.w ≤ c_g.data.regs regAOut ∧
        c_g.data.regs regAOut + wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) ≤
          2 * bankSz P.w) ∧
      (∀ (snap2' : RAMSnapshot P.R₂.r) (caps_ex : SixCaps)
         (fuel' c0' c1' tH cH wH : ℕ) (c_disp : RAMCfg P.regs),
        fuel_bh = fuel' + 1 →
        stepBhCounts fuel_bh c0 c1 gq = some (fuel', c0', c1') →
        tH ≤ T_R2_rem → cH ≤ c_R2_rem → wH ≤ W_R2_rem →
        HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel' c0' c1'
          (T_R2_rem - tH) (c_R2_rem - cH) (W_R2_rem - wH) snap2' →
        HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ fuel' c0' c1' snap2' →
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
        DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
          (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (hndlKeyIndAnsBudget S bK))
            (decodeExecBool <$> simulateQ
              (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
                (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlKeyIndAnsBudget S bK)))
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_disp)))
          (K_state (ans, some (snap2', caps_ex, fuel', c0', c1'))))) :
    DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
      (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (hndlKeyIndAnsBudget S bK))
        (decodeExecBool <$> simulateQ
          (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlKeyIndAnsBudget S bK)))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_g)))
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
        ((fb3aObsHandleImpl P S MP gq).run (some (snap2, caps, fuel_bh, c0, c1))) >>= K_state) := by
  let ansK := hndlKeyIndAnsBudget S bK
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
    ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
  have hBkGe := G.bank_ge_32
  have hPow := G.pow_eq
  have hwLo := G.hw_lo
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (mp | kq)
    · exact le_rfl
    · exact hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S bK kq
  have hSlotGq : wordsFor P.w (BitCodec.encode gq).length + 1 ≤ P.slotWords := by
    have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO + P.nAns1 by omega)
    omega
  have hGQ := r1GameQSeg_det P G (maxTime := maxTime_L) snap2 c_g gq hpcG hSysG hFitsG
    hUnpG hSrcBank hSlotGq hMemSnapG (by omega)
  have hNotLenGt : ¬ (min P.nIO (2 ^ P.w - 1) < (BitCodec.encode gq).length) := by omega
  simp only [hNotLenGt, ↓reduceIte, hBhCntsG.1, hBhCntsG.2.1, hBhCntsG.2.2] at hGQ
  dsimp only [fb3aObsHandleImpl]
  simp only [hGqLen, ↓reduceIte]
  cases hSt : stepBhCounts fuel_bh c0 c1 gq with
  | none =>
      rw [hSt] at hGQ
      obtain ⟨c_ab, dGQ, hpcAb, hSysAb, hTcAb, htAb⟩ := hGQ
      rw [dGQ.ramExec_eq]
      obtain ⟨c_end, hAb⟩ := (abortSeg_safe_and_exec P G (maxTime := maxTime_L) (W_rem := 0) ansB c_ab hpcAb
        hSysAb.1 hSysAb.2.1 (fun a ha => (hTcAb a ha).elim (hTcG a) id) (by omega)).2
      rw [hAb, simulateQ_pure, map_pure, simulateQ_pure]
      simp only [StateT.run_mk, hSt, simulateQ_pure, pure_bind, decodeExecBool, decodeOrDefault,
        BitCodec.decode]
      exact hAbsNone (bhDfltWF S ℓ gq)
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
           exact ⟨(embR2_ne_guardH P 19 (by decide) (by decide) i).symm,
             (embR2_ne_guardH P 20 (by decide) (by decide) i).symm,
             (embR2_ne_guardH P 22 (by decide) (by decide) i).symm,
             (embR2_ne_guardH P 48 (by decide) (by decide) i).symm,
             (embR2_ne_guardH P 49 (by decide) (by decide) i).symm,
             (embR2_ne_guardH P 50 (by decide) (by decide) i).symm,
             (embR2_ne_sysH P 14 (by decide) i).symm, (embR2_ne_sysH P 15 (by decide) i).symm,
             (embR2_ne_sysH P 5 (by decide) i).symm, (embR2_ne_sysH P 21 (by decide) i).symm,
             (embR2_ne_sysH P 20 (by decide) i).symm, (embR2_ne_sysH P 3 (by decide) i).symm,
             (embR2_ne_sysH P 19 (by decide) i).symm, (embR2_ne_sysH P 16 (by decide) i).symm,
             (embR2_ne_sysH P 17 (by decide) i).symm, (embR2_ne_sysH P 18 (by decide) i).symm⟩)).trans
           ((hEmbR2G i).trans (congrFun hc0r i).symm),
         hMem2H0⟩
      have hTcH0' : ∀ a ∈ c_h0.touched, a < 4 * bankSz P.w :=
        fun a ha => (hTcH0 a ha).elim (hTcG a) id
      have hGlueSplit : fb3aStepGlueBh P.nIO P.nAns1 * (fuel' + 1) =
          fb3aStepGlueBh P.nIO P.nAns1 * fuel' + (44 * P.nIO + 22 * P.nAns1 + 200) := by
        unfold fb3aStepGlueBh; ring
      have hHH_ansB := fb3aRamRunHaltsAt_mono_ans_mem hAnsLe
        (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHH
      rw [dGQ.ramExec_eq]
      let F_hdl : List Bool → RAMSnapshot P.R₂.r → SixCaps →
          OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool :=
        fun out_R snap' caps' =>
          if out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length then
            K_state (bhDfltWF S ℓ gq, none)
          else
            K_state ((bhGame S ℓ).decR gq out_R, some (snap', caps', fuel', c0', c1'))
      have hPhaseDeq :
          DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
            (simulateQ simS
              (decodeExecBool <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
                (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_h0)))
            (simulateQ simS
              (runRestrictedSixCaps P.n_ki
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
                  (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.handleP tH c_R0))
                caps) >>= fun o =>
              match o with
              | none => pure false
              | some (some (out_R, c_R_end), caps_ex) => F_hdl out_R ⟨c_R_end.data, c_R_end.touched⟩ caps_ex
              | some (none, _) => pure false) := by
        exact fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 1) (by decide) rfl hLen40 hnKiFit hHandleP
          (maxTime_L := maxTime_L) (F_cont := F_hdl)
          hHH_ansB
          (fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCanH c_R0 hLoadH))
          (fb3aRamMPrimCountAt_mono_ans hAnsLe (hndlRamMPrimCountAt_to_modelAdvKLink (hCntH c_R0 hLoadH)))
          (fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWdsH c_R0 hLoadH))
          (ramDataFits_ramLoad hFitsSnap hLoad0)
          hRelH0 (by rw [hpcH0, hc0pc, relocR2Off_zero, Nat.add_zero]) hTcH0'
          (by rw [hc0t]; omega)
          fun out_R c_R_end c_ex caps_ex hMemS hpcEx hPost hFitsEnd hRelEx hOutEq hOutB
              hCapExLe htEx hTcEx hMemOutEx hPresEx => by
            have hMemCap :
                some ((out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot P.R₂.r)), caps_ex) ∈
                  support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                    (fb3aRunPhaseCapMP P.n_ki MP
                      (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
                        P.R₂.handleP (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq)
                        snap2 (BitCodec.encode gq)) caps)) := by
              rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps,
                fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoadH htHDecl hHH_ansB,
                runRestrictedSixCaps_map, simulateQ_map, support_map, Set.mem_image]
              exact ⟨some (some (out_R, c_R_end), caps_ex), hMemS, rfl⟩
            obtain ⟨hNeObs, ⟨ans_obs, hEncObs, hDecObs⟩, hOLeObs, _, hObsLoop'⟩ :=
              hObsLoop gq hGqLen hKindPos _
                (fb3aSupport_runPhaseCapMP_subset P.n_ki MP ansK _ _ hMemCap)
            rw [← hC0Eq, ← hC1Eq] at hObsLoop'
            obtain ⟨_, _, hWfObs, hLoop'⟩ := hPost hNeObs
            rw [hDecObs] at hWfObs
            rw [← hC0Eq, ← hC1Eq] at hLoop'
            have hOLeq : c_ex.data.regs regOutLen = out_R.length := by
              have h := unpackWords_length (w := P.w) (by omega) c_ex.data.mem
                (c_ex.data.regs regOutPtr) (c_ex.data.regs regOutLen)
              rw [hOutEq] at h; exact h.symm
            have hOutLenLeN1 : out_R.length ≤ P.nAns1 := le_trans hOLeObs (hTightAns gq)
            have hContSpec := hCont ans_obs out_R hDecObs hEncObs hOLeObs hWfObs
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
              · exact hNeObs (List.eq_nil_of_length_eq_zero h0)
              · omega
            have hNotBad : ¬ (out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length) := by
              rintro (h0 | hGt)
              · exact hNeObs h0
              · omega
            simp only [hNotAbort, ↓reduceIte] at hRet
            obtain ⟨c_disp, dRet, hpcDisp, hSysDisp, hFitsDisp, hRetDisp, hOLDisp, hMemDisp,
              hFrDisp, _, hTcDisp, htDisp⟩ := hRet
            rw [hOutEq] at hOLDisp hMemDisp
            rw [dRet.ramExec_eq]
            dsimp only [F_hdl]
            simp only [hNotBad, ↓reduceIte, hDecObs]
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
              rfl hSt htHLe hcHLe hwHLe hLoop' hObsLoop' hFitsEnd hpcDisp hSysDisp hFitsDisp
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
                exact ⟨(embR2_ne_sysH P 5 (by decide) i).symm, (embR2_ne_sysH P 11 (by decide) i).symm,
                  (embR2_ne_sysH P 12 (by decide) i).symm, (embR2_ne_sysH P 14 (by decide) i).symm,
                  (embR2_ne_sysH P 15 (by decide) i).symm, (embR2_ne_sysH P 21 (by decide) i).symm,
                  (embR2_ne_sysH P 13 (by decide) i).symm, (embR2_ne_sysH P 20 (by decide) i).symm,
                  (embR2_ne_sysH P 19 (by decide) i).symm, (embR2_ne_sysH P 16 (by decide) i).symm,
                  (embR2_ne_sysH P 17 (by decide) i).symm, (embR2_ne_sysH P 18 (by decide) i).symm⟩)).trans
                (hRelEx.2.2.2.2.2.2.2.2.2.1 i))
              (fun u hu => by
                rw [hMemDisp _ (Or.inl (by unfold fb3aR1AnsSlot fb3aSlot; omega)),
                  hWriteOut _ (Or.inr (by omega))]
                exact hRelEx.2.2.2.2.2.2.2.2.2.2 u hu)
              (fun i => (hDispPresG _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))))))).trans
                (hFrH0 _ (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨(embR1_ne_guardH P 19 (by decide) (by decide) i).symm,
                    (embR1_ne_guardH P 20 (by decide) (by decide) i).symm,
                    (embR1_ne_guardH P 22 (by decide) (by decide) i).symm,
                    (embR1_ne_guardH P 48 (by decide) (by decide) i).symm,
                    (embR1_ne_guardH P 49 (by decide) (by decide) i).symm,
                    (embR1_ne_guardH P 50 (by decide) (by decide) i).symm,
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
      -- Rewrite RHS `fb3aObsHandleImpl` through `fb3aRunPhaseCapMP_evalRAMPhase_eq_ramExec`
      simp only [StateT.run_mk, hSt, simulateQ_bind, bind_assoc]
      conv_rhs =>
        rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps,
          fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoadH htHDecl hHH_ansB,
          runRestrictedSixCaps_map, simulateQ_map, bind_map_left]
      exact hPhaseDeq.trans (fb3aDeqS_bind_of_mem_support _ fun o ho => by
        cases o with
        | none =>
            simp only [Option.map_none, simulateQ_pure, pure_bind]
            exact hAbsNone (bhDfltWF S ℓ gq)
        | some p =>
            rcases p with ⟨o_ex, caps_ex⟩
            cases o_ex with
            | none =>
                exfalso
                have hSub := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset
                  _ _ ho
                exact fb3aNone_not_mem_support_ramExec_of_halts hHH_ansB
                  (fb3aSupport_runRestrictedSixCaps_fst P.n_ki _ caps hSub)
            | some oc =>
                rcases oc with ⟨out_R, c_R_end⟩
                dsimp only [Option.map, F_hdl]
                split_ifs <;> (simp only [simulateQ_pure, pure_bind]; exact DEqS.refl _))

end R2HandleBridge

/-! ## §4. Bank-1 `R₁` (`relocCallUnit2`) `BhGA`-Only Step & Phase Simulation -/

section R1PhaseSim

/-- `BhGA`-only Stage-1 query-buffer predicate (matching `hop1OnlyBhQBufOK` and
`hop1NoCorrKindMatchQBufOK`): `R₁` emits zero `MPrimGA` queries. -/
@[expose] def hndlStage1OnlyBhQBufOK (S : Setup) (ℓ nIO rawLen : ℕ) (bs : List Bool) : Prop :=
  rawLen ≤ nIO + 1 ∧ ∃ bq : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode bq

/-- 4-constructor single-step classification for `BhGA`-only Bank-1 `R₁` (`relocCallUnit2`). -/
inductive HndlFB3AR1StepOutcome {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (b : QueryBudget) (qStart : ℕ) (ansK : KeyIndQuery S → ℕ)
    (p_R1 : RAMProgram P.R₁.r) (phIdx basePC exitPC : ℕ)
    (maxTime_R1 Q_R1 S_R1 maxTime_L : ℕ)
    (post_R1 : List Bool → RAMSnapshot P.R₁.r → Prop)
    (fuel c_R1_mp : ℕ) (snap2 : RAMSnapshot P.R₂.r) (caps : SixCaps) (fuel_bh c0 c1 : ℕ)
    (c_R1 : RAMCfg P.R₁.r) (c_L : RAMCfg P.regs) : Prop where
  | detStep (c_R1' : RAMCfg P.R₁.r) (c_L' : RAMCfg P.regs)
      (hExecR : ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 c_R1 =
        ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 c_R1')
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_L')
      (hHalts' : ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 Q_R1 S_R1
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1')
      (hCanon' : ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w
        (hndlStage1OnlyBhQBufOK S ℓ P.nIO)
        p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
        fuel c_R1')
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
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
          (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel (nextR1 v) ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (hndlStage1OnlyBhQBufOK S ℓ P.nIO)
          p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
          fuel (nextR1 v) ∧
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
        out_R.length ≤ hndlBhAnsBudget S ℓ b qStart gq →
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
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
          (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1' ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (hndlStage1OnlyBhQBufOK S ℓ P.nIO)
          p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
          fuel c_R1' ∧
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
/-- Single-step Bank-1 `R₁` (`relocCallUnit2`) simulation for `BhGA`-only HNDL Stage 1. -/
theorem hndlR1_step {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (b : QueryBudget) (qStart : ℕ) (ansK : KeyIndQuery S → ℕ)
    (p_R1 : RAMProgram P.R₁.r) (phIdx basePC exitPC : ℕ)
    (hPh : phIdx < 3)
    (_hDispTgt : ([P.r1InitDisp, P.r1HandleDisp, P.r1FinDisp][phIdx]'hPh) =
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
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 (fuel + 1) c_R1)
    (hCanon : ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (hndlStage1OnlyBhQBufOK S ℓ P.nIO)
      p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      (fuel + 1) c_R1)
    (hFitsR : RAMDataFits P.w c_R1.data)
    (hRel : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L)
    (hpcL : c_L.pc = basePC + callOff2 p_R1 c_R1.pc)
    (hTime : c_L.time + 2 * (maxTime_R1 - c_R1.time) + 40 ≤ maxTime_L) :
    HndlFB3AR1StepOutcome (S := S) (ℓ := ℓ) (Pt := Pt) P b qStart ansK p_R1 phIdx basePC exitPC
      maxTime_R1 Q_R1 S_R1 maxTime_L post_R1 fuel c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L := by
  let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
  let W₂ := MPrimGA ℓ Pt + keyIndSpec S
  let ansW1 : W₁.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart)
  let ansB : W₂.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  have hwLo := G.hw_lo
  have hPow := G.pow_eq
  have hBkGe := G.bank_ge_32
  have hNoFault := hHalts.2.2.2.2.2 .fault
  unfold relocCallUnit2 at hProg
  obtain ⟨hP1, hDispP0⟩ := ProgAt.split_append hProg
  obtain ⟨hP2, hHStubsP0⟩ := ProgAt.split_append hP1
  obtain ⟨hBodyP, hQStubsP0⟩ := ProgAt.split_append hP2
  let qSites := advQuerySitesAux 0 p_R1
  let hSites := advHaltSitesAux 0 p_R1
  let qStubsBase := basePC + (p_R1.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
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
      ramCanonQueriesWhere W₁ P.w (hndlStage1OnlyBhQBufOK S ℓ P.nIO) p_R1 maxTime_R1 ansW1 fuel c_R1' ∧
      RAMDataFits P.w c_R1'.data := fun c_R1' hSt => by
    have hMem : RAMStep.next c_R1' ∈ supportAnsAt (spec := W₁) ansW1
        (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1) := by
      rw [hSt]; simp [supportAnsAt]
    refine ⟨by rw [ramExec_step P.w p_R1 maxTime_R1 c_R1 (by omega), hSt, pure_bind],
      hHalts.2.2.2.2.2 (.next c_R1') hMem, hCanon.2 (.next c_R1') hMem,
      (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansW1 _ hMem)).1 c_R1' rfl⟩
  cases hI : p_R1[c_R1.pc]'hpc_lt with
  | const d v =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      have hp_R : p_R1[c_R1.pc]? = some (.const d v) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hp_L : P.prog[c_L.pc]? = some (.const (fR (embStage fb3aJ0 P.hr₁ d)) v) := by
        rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 0 (by simp [compileCallInstr2])
      have hv : Fits P.w v := by
        by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, hN, supportAnsAt])
      let c_R1' : RAMCfg P.R₁.r := ⟨c_R1.pc + 1, c_R1.data.set d v, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
      let c_L' : RAMCfg P.regs := ⟨c_L.pc + 1, c_L.data.set (fR (embStage fb3aJ0 P.hr₁ d)) v, c_L.time + 1, c_L.queries, c_L.touched⟩
      obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, hv, c_R1'])
      exact .detStep c_R1' c_L' hEx (dnq_const c_L hp_L hv (by omega)) hH' hC' hF'
        (hRel.set_embR1 d hv c_R1' c_L' rfl rfl)
        (by dsimp [c_L', c_R1']; rw [hpcL, callOff2_succ p_R1 hpc_lt, hI]; simp [callInstrLen2]; omega)
        (by dsimp [c_L', c_R1']; omega) (by dsimp [c_R1']; omega)
        (fun x hx => Finset.mem_union_left _ hx) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun rg hP => by
          dsimp [c_L', RAMData.set]
          exact Function.update_of_ne ((isR1PreservedReg_disj P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2 d) _ _)
  | copy d s =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      have hp_R : p_R1[c_R1.pc]? = some (.copy d s) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hp_L : P.prog[c_L.pc]? = some (.copy (fR (embStage fb3aJ0 P.hr₁ d)) (fR (embStage fb3aJ0 P.hr₁ s))) := by
        rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 0 (by simp [compileCallInstr2])
      let c_R1' : RAMCfg P.R₁.r := ⟨c_R1.pc + 1, c_R1.data.set d (c_R1.data.regs s), c_R1.time + 1, c_R1.queries, c_R1.touched⟩
      let c_L' : RAMCfg P.regs := ⟨c_L.pc + 1, c_L.data.set (fR (embStage fb3aJ0 P.hr₁ d)) (c_R1.data.regs s), c_L.time + 1, c_L.queries, c_L.touched⟩
      obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, c_R1'])
      exact .detStep c_R1' c_L' hEx
        (dnq_copy c_L hp_L (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s) (by omega)) hH' hC' hF'
        (hRel.set_embR1 d (hFitsR.1 s) c_R1' c_L' rfl rfl)
        (by dsimp [c_L', c_R1']; rw [hpcL, callOff2_succ p_R1 hpc_lt, hI]; simp [callInstrLen2]; omega)
        (by dsimp [c_L', c_R1']; omega) (by dsimp [c_R1']; omega)
        (fun x hx => Finset.mem_union_left _ hx) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun rg hP => by
          dsimp [c_L', RAMData.set]
          exact Function.update_of_ne ((isR1PreservedReg_disj P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2 d) _ _)
  | bin op d s₁ s₂ =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      have hp_R : p_R1[c_R1.pc]? = some (.bin op d s₁ s₂) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hp_L : P.prog[c_L.pc]? = some (.bin op (fR (embStage fb3aJ0 P.hr₁ d))
          (fR (embStage fb3aJ0 P.hr₁ s₁)) (fR (embStage fb3aJ0 P.hr₁ s₂))) := by
        rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 0 (by simp [compileCallInstr2])
      let v := op.eval (c_R1.data.regs s₁) (c_R1.data.regs s₂)
      have hv : Fits P.w v := by
        by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, v, hN, supportAnsAt])
      let c_R1' : RAMCfg P.R₁.r := ⟨c_R1.pc + 1, c_R1.data.set d v, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
      let c_L' : RAMCfg P.regs := ⟨c_L.pc + 1, c_L.data.set (fR (embStage fb3aJ0 P.hr₁ d)) v, c_L.time + 1, c_L.queries, c_L.touched⟩
      obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, v, hv, c_R1'])
      exact .detStep c_R1' c_L' hEx
        (dnq_bin c_L hp_L (by rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s₁, hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s₂]) hv (by omega))
        hH' hC' hF' (hRel.set_embR1 d hv c_R1' c_L' rfl rfl)
        (by dsimp [c_L', c_R1']; rw [hpcL, callOff2_succ p_R1 hpc_lt, hI]; simp [callInstrLen2]; omega)
        (by dsimp [c_L', c_R1']; omega) (by dsimp [c_R1']; omega)
        (fun x hx => Finset.mem_union_left _ hx) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun rg hP => by
          dsimp [c_L', RAMData.set]
          exact Function.update_of_ne ((isR1PreservedReg_disj P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2 d) _ _)
  | load d a =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      have hp_R : p_R1[c_R1.pc]? = some (.load d a) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hp0 : P.prog[c_L.pc]? = some (.bin .add regTmp1 (fR (embStage fb3aJ0 P.hr₁ a)) (sBank fb3aJ0)) := by
        rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 0 (by simp [compileCallInstr2])
      have hp1 : P.prog[c_L.pc + 1]? = some (.load (fR (embStage fb3aJ0 P.hr₁ d)) regTmp1) := by
        rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 1 (by simp [compileCallInstr2])
      let c_R1' : RAMCfg P.R₁.r := ⟨c_R1.pc + 1, c_R1.data.set d (c_R1.data.mem (c_R1.data.regs a)),
        c_R1.time + 1, c_R1.queries, insert (c_R1.data.regs a) c_R1.touched⟩
      obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, c_R1'])
      have hALt : c_R1.data.regs a < bankSz P.w := by
        cases fuel with
        | zero => exact False.elim hH'
        | succ _ => exact hH'.2.2.2.1 _ (Finset.mem_insert_self _ _)
      have hFitAddr : Fits P.w (c_R1.data.regs a + bankSz P.w) := by unfold Fits; omega
      let c1_L : RAMCfg P.regs := ⟨c_L.pc + 1, c_L.data.set regTmp1 (c_R1.data.regs a + bankSz P.w),
        c_L.time + 1, c_L.queries, c_L.touched⟩
      let c_L' : RAMCfg P.regs := ⟨c_L.pc + 2, c1_L.data.set (fR (embStage fb3aJ0 P.hr₁ d)) (c_R1.data.mem (c_R1.data.regs a)),
        c1_L.time + 1, c1_L.queries, insert (c_R1.data.regs a + bankSz P.w) c1_L.touched⟩
      have d0 : DetNonQuery P.w P.prog maxTime_L c_L c1_L :=
        dnq_bin c_L hp0 (by rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a, hRel.1.2.2.2.2.1]; rfl) hFitAddr (by omega)
      have hMemEq : c1_L.data.mem (c_R1.data.regs a + bankSz P.w) = c_R1.data.mem (c_R1.data.regs a) := by
        dsimp only [c1_L, RAMData.set]
        rw [Nat.add_comm]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hALt
      have d1 : DetNonQuery P.w P.prog maxTime_L c1_L c_L' := by
        simpa [c_L', c1_L, RAMData.set, Nat.add_assoc] using
          dnq_load c1_L hp1 (by simp [c1_L, RAMData.set]) hMemEq (by dsimp [c1_L]; omega)
      have hRel1 : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c1_L :=
        ⟨hRel.1.set_of_not_sys regTmp1 _ (sysReg_ne (by decide)) (sysReg_ne (by decide))
           (sysReg_ne (by decide)) (sysReg_ne (by decide))
           (sysReg_ne_fR 16 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm,
         ⟨fun rg => by
           dsimp [c1_L, RAMData.set]; by_cases hEq : rg = regTmp1
           · subst hEq; rw [Function.update_self]; exact hFitAddr
           · rw [Function.update_of_ne hEq]; exact hRel.2.1.1 rg, hRel.2.1.2⟩,
         by dsimp only [c1_L, RAMData.set, fbCapR1Mp]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.1,
         by dsimp only [c1_L, RAMData.set, fbCapR2Mp]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.1,
         by dsimp only [c1_L, RAMData.set, fbCapRo]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.1,
         by dsimp only [c1_L, RAMData.set, fbCapSend]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.1,
         by dsimp only [c1_L, RAMData.set, fbCapRecv]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.1,
         by dsimp only [c1_L, RAMData.set, fbCapOn]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.2.1,
         by dsimp only [c1_L, RAMData.set, fbCapTot]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.2.2.1,
         by dsimp only [c1_L, RAMData.set, fbBhTot]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.2.2.2.1,
         by dsimp only [c1_L, RAMData.set, fbKindCnt0]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.2.2.2.2.1,
         by dsimp only [c1_L, RAMData.set, fbKindCnt1]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.1,
         fun i => by simp [c1_L, RAMData.set, Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRel.2.2.2.2.2.2.2.2.2.2.2.2.1 i],
         hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun i => by simp [c1_L, RAMData.set, Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i],
         hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      exact .detStep c_R1' c_L' hEx (d0.trans d1) hH' hC' hF'
        (hRel1.set_embR1 d (hFitsR.2 _) c_R1' c_L' rfl rfl)
        (by dsimp [c_L', c_R1']; rw [hpcL, callOff2_succ p_R1 hpc_lt, hI]; simp [callInstrLen2]; omega)
        (by dsimp [c_L', c1_L, c_R1']; omega) (by dsimp [c_R1']; omega)
        (fun x hx => by
          dsimp [c_L', c1_L] at hx; rcases Finset.mem_insert.1 hx with rfl | hx0
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          · exact Finset.mem_union_left _ hx0)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun rg hP => by
          have hd := isR1PreservedReg_disj P hP
          dsimp [c_L', c1_L, RAMData.set]
          rw [Function.update_of_ne (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2 d), Function.update_of_ne hd.1])
  | store a s =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      have hp_R : p_R1[c_R1.pc]? = some (.store a s) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hp0 : P.prog[c_L.pc]? = some (.bin .add regTmp1 (fR (embStage fb3aJ0 P.hr₁ a)) (sBank fb3aJ0)) := by
        rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 0 (by simp [compileCallInstr2])
      have hp1 : P.prog[c_L.pc + 1]? = some (.store regTmp1 (fR (embStage fb3aJ0 P.hr₁ s))) := by
        rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 1 (by simp [compileCallInstr2])
      let c_R1' : RAMCfg P.R₁.r := ⟨c_R1.pc + 1,
        ⟨c_R1.data.regs, Function.update c_R1.data.mem (c_R1.data.regs a) (c_R1.data.regs s)⟩,
        c_R1.time + 1, c_R1.queries, insert (c_R1.data.regs a) c_R1.touched⟩
      obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, c_R1'])
      have hALt : c_R1.data.regs a < bankSz P.w := by
        cases fuel with
        | zero => exact False.elim hH'
        | succ _ => exact hH'.2.2.2.1 _ (Finset.mem_insert_self _ _)
      have hFitAddr : Fits P.w (c_R1.data.regs a + bankSz P.w) := by unfold Fits; omega
      let c1_L : RAMCfg P.regs := ⟨c_L.pc + 1, c_L.data.set regTmp1 (c_R1.data.regs a + bankSz P.w),
        c_L.time + 1, c_L.queries, c_L.touched⟩
      let c_L' : RAMCfg P.regs := ⟨c_L.pc + 2,
        ⟨c1_L.data.regs, Function.update c1_L.data.mem (c_R1.data.regs a + bankSz P.w) (c_R1.data.regs s)⟩,
        c1_L.time + 1, c1_L.queries, insert (c_R1.data.regs a + bankSz P.w) c1_L.touched⟩
      have d0 : DetNonQuery P.w P.prog maxTime_L c_L c1_L :=
        dnq_bin c_L hp0 (by rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a, hRel.1.2.2.2.2.1]; rfl) hFitAddr (by omega)
      have d1 : DetNonQuery P.w P.prog maxTime_L c1_L c_L' := by
        have hS1 : c1_L.data.regs (fR (embStage fb3aJ0 P.hr₁ s)) = c_R1.data.regs s := by
          simp [c1_L, RAMData.set, Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm,
            hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s]
        simpa [c_L', c1_L, RAMData.set, Nat.add_assoc] using
          dnq_store c1_L hp1 (by simp [c1_L, RAMData.set]) hS1 (by dsimp [c1_L]; omega)
      have hRel' : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1' c_L' :=
        ⟨hRel.1.set_of_not_sys regTmp1 (c_R1.data.regs a + bankSz P.w) (sysReg_ne (by decide)) (sysReg_ne (by decide))
           (sysReg_ne (by decide)) (sysReg_ne (by decide))
           (sysReg_ne_fR 16 (by decide) _).symm (sysReg_ne_fR 16 (by decide) _).symm,
         ⟨fun rg => by
           dsimp [c_L', c1_L, RAMData.set]; by_cases hEq : rg = regTmp1
           · subst hEq; rw [Function.update_self]; exact hFitAddr
           · rw [Function.update_of_ne hEq]; exact hRel.2.1.1 rg,
          fun addr => by
           dsimp [c_L', c1_L, RAMData.set]; by_cases hEq : addr = c_R1.data.regs a + bankSz P.w
           · subst hEq; rw [Function.update_self]; exact hFitsR.1 s
           · rw [Function.update_of_ne hEq]; exact hRel.2.1.2 addr⟩,
         by dsimp only [c_L', c1_L, RAMData.set, fbCapR1Mp]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.1,
         by dsimp only [c_L', c1_L, RAMData.set, fbCapR2Mp]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.1,
         by dsimp only [c_L', c1_L, RAMData.set, fbCapRo]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.1,
         by dsimp only [c_L', c1_L, RAMData.set, fbCapSend]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.1,
         by dsimp only [c_L', c1_L, RAMData.set, fbCapRecv]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.1,
         by dsimp only [c_L', c1_L, RAMData.set, fbCapOn]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.2.1,
         by dsimp only [c_L', c1_L, RAMData.set, fbCapTot]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.2.2.1,
         by dsimp only [c_L', c1_L, RAMData.set, fbBhTot]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.2.2.2.1,
         by dsimp only [c_L', c1_L, RAMData.set, fbKindCnt0]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.2.2.2.2.1,
         by dsimp only [c_L', c1_L, RAMData.set, fbKindCnt1]; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.1,
         fun i => by simp [c_L', c1_L, RAMData.set, Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRel.2.2.2.2.2.2.2.2.2.2.2.2.1 i],
         fun u hu => by
           dsimp [c_L', c1_L, RAMData.set]
           rw [Function.update_of_ne (by omega)]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
         fun i => by simp [c_L', c1_L, c_R1', RAMData.set, Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i],
         fun u hu => by
           dsimp [c_L', c1_L, c_R1', RAMData.set]
           by_cases hEq : u = c_R1.data.regs a
           · subst hEq; rw [show bankSz P.w + c_R1.data.regs a = c_R1.data.regs a + bankSz P.w by omega,
               Function.update_self, Function.update_self]
           · rw [Function.update_of_ne (by omega), Function.update_of_ne hEq]
             exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu⟩
      exact .detStep c_R1' c_L' hEx (d0.trans d1) hH' hC' hF' hRel'
        (by dsimp [c_L', c_R1']; rw [hpcL, callOff2_succ p_R1 hpc_lt, hI]; simp [callInstrLen2]; omega)
        (by dsimp [c_L', c1_L, c_R1']; omega) (by dsimp [c_R1']; omega)
        (fun x hx => by
          dsimp [c_L', c1_L] at hx; rcases Finset.mem_insert.1 hx with rfl | hx0
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          · exact Finset.mem_union_left _ hx0)
        (fun addr haddr => by dsimp [c_L', c1_L, RAMData.set]; rw [Function.update_of_ne (by omega)])
        (fun u hu => by dsimp [c_L', c1_L, RAMData.set]; rw [Function.update_of_ne (by unfold fb3aAdvQSlot fb3aSlot; omega)])
        (fun rg hP => by dsimp [c_L', c1_L, RAMData.set]; rw [Function.update_of_ne (isR1PreservedReg_disj P hP).1])
  | jump t =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      have hp_R : p_R1[c_R1.pc]? = some (.jump t) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      let c_R1' : RAMCfg P.R₁.r := ⟨t, c_R1.data, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
      obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, c_R1'])
      have htLt : t < p_R1.length := hpc_succ c_R1' hH'
      have hp_L : P.prog[c_L.pc]? = some (.jump (basePC + callOff2 p_R1 t)) := by
        rw [← hOffEq]; simpa [compileCallInstr2, htLt] using hBodyInstr 0 (by simp [compileCallInstr2])
      let c_L' : RAMCfg P.regs := ⟨basePC + callOff2 p_R1 t, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
      exact .detStep c_R1' c_L' hEx (dnq_jump c_L hp_L (by omega)) hH' hC' hF' hRel rfl
        (by dsimp [c_L', c_R1']; omega) (by dsimp [c_R1']; omega)
        (fun x hx => Finset.mem_union_left _ hx) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | branch cnd t =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      have hp_R : p_R1[c_R1.pc]? = some (.branch cnd t) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hp_L : P.prog[c_L.pc]? = some (.branch (mapCond (fun i => fR (embStage fb3aJ0 P.hr₁ i)) cnd)
          (if t < p_R1.length then basePC + callOff2 p_R1 t else P.abortPC)) := by
        rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 0 (by simp [compileCallInstr2])
      cases cnd with
      | eq r₁ r₂ =>
          by_cases hEq : c_R1.data.regs r₁ = c_R1.data.regs r₂
          · let c_R1' : RAMCfg P.R₁.r := ⟨t, c_R1.data, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
            obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, hEq, c_R1'])
            have htLt : t < p_R1.length := hpc_succ c_R1' hH'
            simp only [mapCond, htLt, ↓reduceIte] at hp_L
            let c_L' : RAMCfg P.regs := ⟨basePC + callOff2 p_R1 t, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
            exact .detStep c_R1' c_L' hEx
              (dnq_branch_eq_true c_L hp_L (by rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₁, hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂, hEq]) (by omega))
              hH' hC' hF' hRel rfl (by dsimp [c_L', c_R1']; omega) (by dsimp [c_R1']; omega)
              (fun x hx => Finset.mem_union_left _ hx) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          · let c_R1' : RAMCfg P.R₁.r := ⟨c_R1.pc + 1, c_R1.data, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
            obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, hEq, c_R1'])
            simp only [mapCond] at hp_L
            let c_L' : RAMCfg P.regs := ⟨c_L.pc + 1, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
            exact .detStep c_R1' c_L' hEx
              (dnq_branch_eq_false c_L hp_L (by rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₁, hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂]; exact hEq) (by omega))
              hH' hC' hF' hRel
              (by dsimp [c_L', c_R1']; rw [hpcL, callOff2_succ p_R1 hpc_lt, hI]; simp [callInstrLen2]; omega)
              (by dsimp [c_L', c_R1']; omega) (by dsimp [c_R1']; omega)
              (fun x hx => Finset.mem_union_left _ hx) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      | lt r₁ r₂ =>
          by_cases hLt : c_R1.data.regs r₁ < c_R1.data.regs r₂
          · let c_R1' : RAMCfg P.R₁.r := ⟨t, c_R1.data, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
            obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, hLt, c_R1'])
            have htLt : t < p_R1.length := hpc_succ c_R1' hH'
            simp only [mapCond, htLt, ↓reduceIte] at hp_L
            let c_L' : RAMCfg P.regs := ⟨basePC + callOff2 p_R1 t, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
            exact .detStep c_R1' c_L' hEx
              (dnq_branch_lt_true c_L hp_L (by rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₁, hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂]; exact hLt) (by omega))
              hH' hC' hF' hRel rfl (by dsimp [c_L', c_R1']; omega) (by dsimp [c_R1']; omega)
              (fun x hx => Finset.mem_union_left _ hx) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          · let c_R1' : RAMCfg P.R₁.r := ⟨c_R1.pc + 1, c_R1.data, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
            obtain ⟨hEx, hH', hC', hF'⟩ := hStepDet c_R1' (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hStepTime1, hLt, c_R1'])
            simp only [mapCond] at hp_L
            let c_L' : RAMCfg P.regs := ⟨c_L.pc + 1, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
            exact .detStep c_R1' c_L' hEx
              (dnq_branch_lt_false c_L hp_L (by rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₁, hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r₂]; exact hLt) (by omega))
              hH' hC' hF' hRel
              (by dsimp [c_L', c_R1']; rw [hpcL, callOff2_succ p_R1 hpc_lt, hI]; simp [callInstrLen2]; omega)
              (by dsimp [c_L', c_R1']; omega) (by dsimp [c_R1']; omega)
              (fun x hx => Finset.mem_union_left _ hx) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  | rand d s =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      have hp_R : p_R1[c_R1.pc]? = some (.rand d s) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hp_L : P.prog[c_L.pc]? = some (.rand (fR (embStage fb3aJ0 P.hr₁ d)) (fR (embStage fb3aJ0 P.hr₁ s))) := by
        rw [← hOffEq]; simpa [compileCallInstr2] using hBodyInstr 0 (by simp [compileCallInstr2])
      have hFitS : Fits P.w (c_R1.data.regs s) := hFitsR.1 s
      let nextR1 : Fin (c_R1.data.regs s + 1) → RAMCfg P.R₁.r := fun v =>
        ⟨c_R1.pc + 1, c_R1.data.set d v.val, c_R1.time + 1, c_R1.queries, c_R1.touched⟩
      let nextL : Fin (c_R1.data.regs s + 1) → RAMCfg P.regs := fun v =>
        ⟨c_L.pc + 1, c_L.data.set (fR (embStage fb3aJ0 P.hr₁ d)) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩
      have hExecR := fb3aRamExec_rand_raw (spec := W₁) P.w maxTime_R1 c_R1 hp_R hStepTime1 hFitS
      have hSimL0 := simulateQ_ramExec_rand' (spec := W₂) (ansB := ansB) P.w maxTime_L c_L hp_L
        (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s) (by omega) hFitS
      refine .randStep d s nextR1 nextL hp_L (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s) hFitS (by omega)
        (fun _ => rfl) hExecR hSimL0 fun v => ?_
      have hvFit : Fits P.w v.val := by unfold Fits at hFitS ⊢; omega
      have hMemV : RAMStep.next (nextR1 v) ∈ supportAnsAt (spec := W₁) ansW1
          (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1) := by
        unfold ramStepWithin ramStep
        simp only [hp_R, ramInstrPreCost, hStepTime1, ↓reduceIte, bind_assoc,
          supportAnsAt, simulateQ_bind, mem_support_bind_iff]
        exact ⟨v, by simp [restrictAnsAt], by simp [hvFit, nextR1, show c_R1.time < maxTime_R1 by omega]⟩
      refine ⟨hHalts.2.2.2.2.2 (.next (nextR1 v)) hMemV, hCanon.2 (.next (nextR1 v)) hMemV,
        (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansW1 _ hMemV)).1 (nextR1 v) rfl,
        hRel.set_embR1 d hvFit (nextR1 v) (nextL v) rfl rfl,
        by dsimp [nextL, nextR1]; rw [hpcL, callOff2_succ p_R1 hpc_lt, hI]; simp [callInstrLen2]; omega,
        by dsimp [nextL, nextR1]; omega, by dsimp [nextR1]; omega,
        fun x hx => Finset.mem_union_left _ hx, fun _ _ => rfl, fun _ _ => rfl,
        fun rg hP => by
          dsimp [nextL, RAMData.set]
          exact Function.update_of_ne ((isR1PreservedReg_disj P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2 d) _ _⟩
  | «macro» id ptr len outR outLen =>
      exfalso
      have hp_R : p_R1[c_R1.pc]? = some (.«macro» id ptr len outR outLen) := by
        rw [List.getElem?_eq_getElem hpc_lt, hI]
      exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, RAMMacros.none, supportAnsAt])
  | halt ptr len =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      let m := Classical.choose hBodyInstr
      have hm : m < hSites.length := by
        obtain ⟨hm, _, _⟩ := Classical.choose_spec hBodyInstr; exact hm
      have hJmpH : ProgAt P.prog (basePC + ((p_R1.take c_R1.pc).map callInstrLen2).sum)
          [.jump (hStubsBase + 5 * (0 + m))] := by
        obtain ⟨_, hJmpH, _⟩ := Classical.choose_spec hBodyInstr; exact hJmpH
      have hSiteH : hSites[m]'hm = (0 + c_R1.pc, ptr, len) := by
        obtain ⟨_, _, hSiteH⟩ := Classical.choose_spec hBodyInstr; exact hSiteH
      have hp_R : p_R1[c_R1.pc]? = some (.halt ptr len) := by rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hpre_R : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 := by
        by_contra hN; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hN, supportAnsAt])
      have hFitsIn_R : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) := by
        by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hN, supportAnsAt])
      let nw := wordsFor P.w (c_R1.data.regs len)
      let out_R1 := unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)
      let c_R1_end : RAMCfg P.R₁.r :=
        { pc := c_R1.pc, data := c_R1.data, time := c_R1.time + 1 + nw, queries := c_R1.queries,
          touched := c_R1.touched ∪ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw) }
      have hStepH : ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1 =
          pure (.halt out_R1 c_R1_end) := by
        simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, nw, out_R1, c_R1_end, Nat.add_assoc]
      have hMemH : RAMStep.halt out_R1 c_R1_end ∈ supportAnsAt (spec := W₁) ansW1
          (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1) := by
        rw [hStepH]; simp [supportAnsAt]
      obtain ⟨_, _, _, hMemEnd, hPostEnd⟩ := hHalts.2.2.2.2.2 (.halt out_R1 c_R1_end) hMemH
      have hRangeIn : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw), x < bankSz P.w :=
        fun x hx => hMemEnd x (Finset.mem_union_right _ hx)
      have hPtrLt : c_R1.data.regs len ≠ 0 → c_R1.data.regs ptr < bankSz P.w := fun hne => by
        have hpos : 1 ≤ nw := by
          dsimp [nw]; simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]
          exact Nat.div_pos (by omega) (by omega)
        exact hRangeIn (c_R1.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      have hpJmp : P.prog[c_L.pc]? = some (.jump (hStubsBase + 5 * m)) := by
        rw [← hOffEq]; simpa using hJmpH 0 (by simp)
      let c_st : RAMCfg P.regs := ⟨hStubsBase + 5 * m, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
      have dJmp : DetNonQuery P.w P.prog maxTime_L c_L c_st := dnq_jump c_L hpJmp (by omega)
      have hHStubP := compileCallHStubsAux_progAt (embStage fb3aJ0 P.hr₁) (bankSz P.w) exitPC
        hStubsBase hSites hHStubsP m hm
      rw [hSiteH] at hHStubP
      obtain ⟨c_ex, dStub, hpcEx, hmemEx, hqEx, htcEx, htEx, hAPEx, hALEx, hFrEx⟩ :=
        compileCallHStub_detNonQuery P G (maxTime := maxTime_L) hHStubP c_st rfl hRel.1.1
          (fun hne => by
            rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ptr]
            rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len] at hne
            exact hPtrLt hne)
          (by dsimp [c_st]; omega)
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len, hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ptr] at hAPEx
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len] at hALEx
      have hRelEnd : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1_end c_ex :=
        ⟨hRel.1.of_eq
           (hFrEx _ (sysReg_ne (by decide)) (sysReg_ne (by decide)))
           (hFrEx _ (sysReg_ne (by decide)) (sysReg_ne (by decide)))
           (hFrEx _ (sysReg_ne (by decide)) (sysReg_ne (by decide)))
           (hFrEx _ (sysReg_ne (by decide)) (sysReg_ne (by decide)))
           (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm)
           (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm),
         (dJmp.trans dStub).preserves_ramDataFits hRel.2.1,
         (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans hRel.2.2.1,
         (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans hRel.2.2.2.1,
         (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans hRel.2.2.2.2.1,
         (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans hRel.2.2.2.2.2.1,
         (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans hRel.2.2.2.2.2.2.1,
         (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans hRel.2.2.2.2.2.2.2.1,
         (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans hRel.2.2.2.2.2.2.2.2.1,
         (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans hRel.2.2.2.2.2.2.2.2.2.1,
         (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans hRel.2.2.2.2.2.2.2.2.2.2.1,
         (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1,
         fun i => (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
         fun u hu => by rw [hmemEx]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
         fun i => (hFrEx _ (sysReg_ne_fR 10 (by decide) _).symm (sysReg_ne_fR 11 (by decide) _).symm).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
         fun u hu => by rw [hmemEx]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu⟩
      have hOutEq : unpackWords P.w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out_R1 := by
        rw [hmemEx, hAPEx, hALEx, Nat.add_comm (bankSz P.w)]
        exact unpackWords_bank_eq hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hRangeIn
      have hOutB : bankSz P.w ≤ c_ex.data.regs regAPtr ∧
          c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ 2 * bankSz P.w := by
        rw [hAPEx, hALEx]
        by_cases hl0 : c_R1.data.regs len = 0
        · simp [hl0, wordsFor_zero]; omega
        · simp only [hl0, ↓reduceIte]
          have hpos : 1 ≤ nw := by
            dsimp [nw]; simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]
            exact Nat.div_pos (by omega) (by omega)
          have hEnd := hRangeIn (c_R1.data.regs ptr + nw - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          dsimp [nw] at hEnd; omega
      exact .haltExit out_R1 c_R1_end c_ex
        (by rw [ramExec_step P.w p_R1 maxTime_R1 c_R1 (by omega), hStepH, pure_bind])
        (dJmp.trans dStub) hPostEnd hFitsR hRelEnd hpcEx hOutEq hOutB
        (by dsimp [c_st, c_R1_end] at htEx ⊢; omega) (by dsimp [c_R1_end]; omega)
        (fun x hx => Finset.mem_union_left _ (by rw [htcEx] at hx; exact hx))
        (fun _ _ => by rw [hmemEx]) (fun _ _ => by rw [hmemEx])
        (fun rg hP => by
          have hd := isR1PreservedReg_disj P hP
          exact hFrEx rg hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1)
  | query ptr len outR outLen =>
      rw [hI] at hBodyInstr; dsimp only at hBodyInstr
      let k := Classical.choose hBodyInstr
      have hk : k < qSites.length := by
        obtain ⟨hk, _, _⟩ := Classical.choose_spec hBodyInstr; exact hk
      have hJmpQ : ProgAt P.prog (basePC + ((p_R1.take c_R1.pc).map callInstrLen2).sum)
          [.jump (qStubsBase + 11 * (0 + k))] := by
        obtain ⟨_, hJmpQ, _⟩ := Classical.choose_spec hBodyInstr; exact hJmpQ
      have hSiteQ : qSites[k]'hk = (0 + c_R1.pc, ptr, len, outR, outLen) := by
        obtain ⟨_, _, hSiteQ⟩ := Classical.choose_spec hBodyInstr; exact hSiteQ
      have hp_R : p_R1[c_R1.pc]? = some (.query ptr len outR outLen) := by
        rw [List.getElem?_eq_getElem hpc_lt, hI]
      have hpre_R : c_R1.time + (1 + wordsFor P.w (c_R1.data.regs len)) ≤ maxTime_R1 := by
        by_contra hN; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hN, supportAnsAt])
      have hFitsIn_R : Fits P.w (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)) := by
        by_contra hN; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hN, supportAnsAt])
      have hQPre := hHalts.2.2.2.2.1
      unfold ramQueryPreOK at hQPre; simp only [hp_R] at hQPre
      have hRangeIn : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr)
          (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len)), x < bankSz P.w :=
        fun x hx => hQPre.2.2 x (Finset.mem_union_right _ hx)
      cases hDec_R : BitCodec.decode (α := W₁.Domain)
          (unpackWords P.w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) with
      | none =>
          exfalso
          exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, supportAnsAt])
      | some p =>
      rcases p with ⟨q, rem⟩
      have hCanonHere := hCanon.1; simp only [hp_R] at hCanonHere
      obtain ⟨hRawLe, gq, hGqEq⟩ := hCanonHere (by omega)
      have hqEq : q = .inr gq := by
        rw [hGqEq, fb3aDecode_inr_bhGA gq] at hDec_R
        simp only [Option.some.injEq, Prod.mk.injEq] at hDec_R
        exact hDec_R.1.symm
      subst hqEq
      have hGqLen : (BitCodec.encode gq).length ≤ P.nIO := by
        have hL := unpackWords_length (w := P.w) (by omega) c_R1.data.mem
          (c_R1.data.regs ptr) (c_R1.data.regs len)
        rw [hGqEq] at hL; simp at hL; omega
      have hPtrLt : c_R1.data.regs len ≠ 0 → c_R1.data.regs ptr < bankSz P.w := fun hne => by
        have hpos : 1 ≤ wordsFor P.w (c_R1.data.regs len) := by
          simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]
          exact Nat.div_pos (by omega) (by omega)
        exact hRangeIn (c_R1.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      have hSitesLen : qSites.length ≤ p_R1.length := advQuerySitesAux_length_le 0 p_R1
      have hPow40 : 2 ^ 40 < 2 ^ P.w := Nat.pow_lt_pow_right (by decide) (by omega)
      have hFitK : Fits P.w k := by unfold Fits; omega
      have hpJmp : P.prog[c_L.pc]? = some (.jump (qStubsBase + 11 * k)) := by
        rw [← hOffEq]; simpa using hJmpQ 0 (by simp)
      let c_st : RAMCfg P.regs := ⟨qStubsBase + 11 * k, c_L.data, c_L.time + 1, c_L.queries, c_L.touched⟩
      have dJmp : DetNonQuery P.w P.prog maxTime_L c_L c_st := dnq_jump c_L hpJmp (by omega)
      have hQStubP := compileCallQStubsAux_progAt (embStage fb3aJ0 P.hr₁) (bankSz P.w) (bankSz P.w)
        (P.r1QPC + 6 * phIdx) qStubsBase 0 qSites hQStubsP k hk
      rw [hSiteQ, Nat.zero_add] at hQStubP
      obtain ⟨c_rt, dStub, hpcRt, hmemRt, hqRt, htcRt, htRt, hAPRt, hALRt, hAORt, hRetRt, hFrRt⟩ :=
        compileCallQStub_detNonQuery P G (maxTime := maxTime_L) hQStubP c_st rfl hRel.1.1
          (fun hne => by
            rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ptr]
            rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len] at hne
            exact hPtrLt hne)
          hFitK (by dsimp [c_st]; omega)
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len, hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ptr] at hAPRt
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 len] at hALRt
      rw [hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 outR] at hAORt
      have hSysRt : FB3ASysInv P c_rt.data :=
        hRel.1.of_eq
          (hFrRt _ (by simp [sysReg, Fin.ext_iff])) (hFrRt _ (by simp [sysReg, Fin.ext_iff]))
          (hFrRt _ (by simp [sysReg, Fin.ext_iff])) (hFrRt _ (by simp [sysReg, Fin.ext_iff]))
          (hFrRt _ (by simp [sBank, fR, sysReg, Fin.ext_iff]))
          (hFrRt _ (by simp [fbMaxKiLen, fR, sysReg, Fin.ext_iff]))
      have hUnpRt : unpackWords P.w c_rt.data.mem (c_rt.data.regs regAPtr) (c_rt.data.regs regALen) =
          true :: BitCodec.encode gq := by
        rw [hmemRt, hAPRt, hALRt, Nat.add_comm (bankSz P.w)]
        exact (unpackWords_bank_eq hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hRangeIn).trans hGqEq
      have hAPInBank : bankSz P.w ≤ c_rt.data.regs regAPtr ∧ c_rt.data.regs regAPtr < 2 * bankSz P.w := by
        rw [hAPRt]; split_ifs with hl0
        · omega
        · have := hPtrLt hl0; omega
      have hSrcBankRt : bankSz P.w ≤ c_rt.data.regs regAPtr ∧
          c_rt.data.regs regAPtr + wordsFor P.w (c_rt.data.regs regALen) ≤ 2 * bankSz P.w := by
        rw [hAPRt, hALRt]; split_ifs with hl0
        · simp [hl0, wordsFor_zero]; omega
        · have hpos : 1 ≤ wordsFor P.w (c_R1.data.regs len) := by
            simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]
            exact Nat.div_pos (by omega) (by omega)
          have hEnd := hRangeIn (c_R1.data.regs ptr + wordsFor P.w (c_R1.data.regs len) - 1)
            (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          omega
      let nextR1Aux : { a : (BhGA S ℓ).Range gq // ShortAnsAt W₁ ansW1 (.inr gq) a } → RAMCfg P.R₁.r := fun ans =>
        let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q')
        let ws := packBits P.w bits
        let nw := wordsFor P.w (c_R1.data.regs len)
        { pc := c_R1.pc + 1
          data := ⟨Function.update c_R1.data.regs outLen bits.length,
            writeWords c_R1.data.mem (c_R1.data.regs outR) ws⟩
          time := c_R1.time + 1 + nw + ws.length
          queries := c_R1.queries + 1
          touched := c_R1.touched ∪
            Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + nw) ∪
            Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length) }
      have hAnsR1 : ∀ ans : { a : (BhGA S ℓ).Range gq // ShortAnsAt W₁ ansW1 (.inr gq) a },
          let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q')
          let ws := packBits P.w bits
          Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧
          (nextR1Aux ans).time ≤ maxTime_R1 ∧
          ramRunHaltsAt W₁ P.w p_R1 maxTime_R1 Q_R1 S_R1 ansW1 (fun s => ∀ a ∈ s, a < bankSz P.w)
            post_R1 fuel (nextR1Aux ans) ∧
          ramCanonQueriesWhere W₁ P.w (hndlStage1OnlyBhQBufOK S ℓ P.nIO) p_R1 maxTime_R1 ansW1 fuel (nextR1Aux ans) ∧
          RAMDataFits P.w (nextR1Aux ans).data ∧
          (∀ x ∈ Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length), x < bankSz P.w) := by
        intro ans; dsimp only
        let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q' : W₁.Domain, W₁.Range q')
        let ws := packBits P.w bits
        have hF12T : Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length) ∧
            (nextR1Aux ans).time ≤ maxTime_R1 := by
          by_contra hNot
          have hFlt : RAMStep.fault ∈ supportAnsAt (spec := W₁) ansW1
              (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1) := by
            unfold ramStepWithin ramStep
            simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc,
              supportAnsAt, simulateQ_bind, mem_support_bind_iff]
            refine ⟨ans.1, by simp [restrictAnsAt], ?_⟩
            dsimp [bits, ws, nextR1Aux] at hNot ⊢
            by_cases h1 : Fits P.w bits.length ∧ Fits P.w (c_R1.data.regs outR + ws.length)
            · have h2 : ¬ (c_R1.time + 1 + wordsFor P.w (c_R1.data.regs len) + ws.length ≤ maxTime_R1) :=
                fun ht => hNot ⟨h1.1, h1.2, ht⟩
              simp [bits, ws, h1.1, h1.2, h2]
            · simp [bits, ws, h1]
          exact hNoFault hFlt
        have hMemAns : RAMStep.next (nextR1Aux ans) ∈ supportAnsAt (spec := W₁) ansW1
            (ramStepWithin (spec := W₁) P.w RAMMacros.none maxTime_R1 p_R1 c_R1) := by
          unfold ramStepWithin ramStep
          simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc,
            supportAnsAt, simulateQ_bind, mem_support_bind_iff]
          exact ⟨ans.1, by simp [restrictAnsAt],
            by simp [bits, ws, nextR1Aux, hF12T.1, hF12T.2.1, hF12T.2.2]⟩
        have hHAns := hHalts.2.2.2.2.2 (.next (nextR1Aux ans)) hMemAns
        have hMemOutAns : ∀ x ∈ Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length), x < bankSz P.w := by
          intro x hx
          cases fuel with
          | zero => exact False.elim hHAns
          | succ _ => exact hHAns.2.2.2.1 x (Finset.mem_union_right _ hx)
        exact ⟨hF12T.1, hF12T.2.1, hF12T.2.2, hHAns, hCanon.2 (.next (nextR1Aux ans)) hMemAns,
          (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansW1 _ hMemAns)).1 (nextR1Aux ans) rfl,
          hMemOutAns⟩
      obtain ⟨c_r2, dRouter, hpcR2, hmemR2, hqR2, htcR2, htR2, hPhR2, hHCR2, hFrR2⟩ :=
        stagePhaseRouter_det P G (maxTime := maxTime_L) phIdx hPh c_rt hpcRt hSysRt
          hUnpRt (by dsimp [c_st] at htRt; omega)
      simp only [↓reduceIte] at hpcR2
      have dToR2 := dJmp.trans (dStub.trans dRouter)
      have hSysR2 : FB3ASysInv P c_r2.data :=
        hSysRt.of_eq
          (hFrR2 _ (sysReg_ne_fR 0 (by decide) _) (sysReg_ne_fR 0 (by decide) _) (sysReg_ne (by decide)))
          (hFrR2 _ (sysReg_ne_fR 1 (by decide) _) (sysReg_ne_fR 1 (by decide) _) (sysReg_ne (by decide)))
          (hFrR2 _ (sysReg_ne_fR 2 (by decide) _) (sysReg_ne_fR 2 (by decide) _) (sysReg_ne (by decide)))
          (hFrR2 _ (sysReg_ne_fR 4 (by decide) _) (sysReg_ne_fR 4 (by decide) _) (sysReg_ne (by decide)))
          (hFrR2 _ (by simp [sBank, sSavePh, fR, Fin.ext_iff]) (by simp [sBank, regHubCaller, fR, Fin.ext_iff]) (sysReg_ne_fR 16 (by decide) _).symm)
          (hFrR2 _ (by simp [fbMaxKiLen, sSavePh, fR, Fin.ext_iff]) (by simp [fbMaxKiLen, regHubCaller, fR, Fin.ext_iff]) (sysReg_ne_fR 16 (by decide) _).symm)
      have hFitsR2 : RAMDataFits P.w c_r2.data := dToR2.preserves_ramDataFits hRel.2.1
      have hAPR2 : c_r2.data.regs regAPtr = c_rt.data.regs regAPtr :=
        hFrR2 _ (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 10 (by decide) _) (sysReg_ne (by decide))
      have hALR2 : c_r2.data.regs regALen = c_R1.data.regs len :=
        (hFrR2 _ (sysReg_ne_fR 11 (by decide) _) (sysReg_ne_fR 11 (by decide) _) (sysReg_ne (by decide))).trans hALRt
      have hAOR2 : c_r2.data.regs regAOut = c_rt.data.regs regAOut :=
        hFrR2 _ (sysReg_ne_fR 12 (by decide) _) (sysReg_ne_fR 12 (by decide) _) (sysReg_ne (by decide))
      have hRetR2 : c_r2.data.regs regRetIdx = k :=
        (hFrR2 _ (sysReg_ne_fR 13 (by decide) _) (sysReg_ne_fR 13 (by decide) _) (sysReg_ne (by decide))).trans hRetRt
      have hR2OfL : ∀ rg : Fin P.regs,
          rg ∉ ([regAPtr, regALen, regAOut, regTmp1, regRetIdx, sSavePh fb3aJ0, regHubCaller hrChain] : List _) →
          c_r2.data.regs rg = c_L.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hFrR2 rg hrg.2.2.2.2.2.1 hrg.2.2.2.2.2.2 hrg.2.2.2.1).trans
          (hFrRt rg (by simp [hrg]))
      have hUnpR2 : unpackWords P.w c_r2.data.mem (c_r2.data.regs regAPtr) (c_r2.data.regs regALen) =
          true :: BitCodec.encode gq := by
        rw [hmemR2, hAPR2, hALR2, ← hALRt, hUnpRt]
      have hTcR2Sub : c_r2.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) := fun x hx => by
        rw [htcR2, htcRt] at hx
        rcases Finset.mem_insert.1 hx with rfl | hx0
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hAPInBank.1, hAPInBank.2⟩)
        · exact Finset.mem_union_left _ hx0
      refine .gameQuery gq rem ptr len outR outLen k hk c_r2
        hp_R hpre_R hFitsIn_R hDec_R hGqLen dToR2 hpcR2 hSysR2 hFitsR2
        ⟨(hR2OfL fbCapR1Mp (by simp [fbCapR1Mp, sSavePh, regHubCaller, fR, sysReg, Fin.ext_iff])).trans hRel.2.2.1,
         (hR2OfL fbCapR2Mp (by simp [fbCapR2Mp, sSavePh, regHubCaller, fR, sysReg, Fin.ext_iff])).trans hRel.2.2.2.1,
         (hR2OfL fbCapRo (by simp [fbCapRo, sSavePh, regHubCaller, fR, sysReg, Fin.ext_iff])).trans hRel.2.2.2.2.1,
         (hR2OfL fbCapSend (by simp [fbCapSend, sSavePh, regHubCaller, fR, sysReg, Fin.ext_iff])).trans hRel.2.2.2.2.2.1,
         (hR2OfL fbCapRecv (by simp [fbCapRecv, sSavePh, regHubCaller, fR, sysReg, Fin.ext_iff])).trans hRel.2.2.2.2.2.2.1,
         (hR2OfL fbCapOn (by simp [fbCapOn, sSavePh, regHubCaller, fR, sysReg, Fin.ext_iff])).trans hRel.2.2.2.2.2.2.2.1,
         (hR2OfL fbCapTot (by simp [fbCapTot, sSavePh, regHubCaller, fR, sysReg, Fin.ext_iff])).trans hRel.2.2.2.2.2.2.2.2.1,
         (hR2OfL fbBhTot (by simp [fbBhTot, sSavePh, regHubCaller, fR, sysReg, Fin.ext_iff])).trans hRel.2.2.2.2.2.2.2.2.2.1,
         (hR2OfL fbKindCnt0 (by simp [fbKindCnt0, sSavePh, regHubCaller, fR, sysReg, Fin.ext_iff])).trans hRel.2.2.2.2.2.2.2.2.2.2.1,
         (hR2OfL fbKindCnt1 (by simp [fbKindCnt1, sSavePh, regHubCaller, fR, sysReg, Fin.ext_iff])).trans hRel.2.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun i => (hR2OfL _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(sysReg_ne_fR 10 (by decide) _).symm, (sysReg_ne_fR 11 (by decide) _).symm, (sysReg_ne_fR 12 (by decide) _).symm, (sysReg_ne_fR 16 (by decide) _).symm, (sysReg_ne_fR 13 (by decide) _).symm, (embR2_ne_guardH P 21 (by decide) (by decide) i).symm, (embR2_ne_guardH P 0 (by decide) (by decide) i).symm⟩)).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.1 i))
        (fun u hu => by rw [hmemR2, hmemRt]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
        (fun i => (hR2OfL _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(sysReg_ne_fR 10 (by decide) _).symm, (sysReg_ne_fR 11 (by decide) _).symm, (sysReg_ne_fR 12 (by decide) _).symm, (sysReg_ne_fR 16 (by decide) _).symm, (sysReg_ne_fR 13 (by decide) _).symm, (embR1_ne_guardH P 21 (by decide) (by decide) i).symm, (embR1_ne_guardH P 0 (by decide) (by decide) i).symm⟩)).trans (hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i))
        (fun u hu => by rw [hmemR2, hmemRt]; exact hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
        (fun _ _ => by rw [hmemR2, hmemRt])
        (fun _ _ => by rw [hmemR2, hmemRt])
        (fun rg hP => by
          have hd := isR1PreservedReg_disj P hP
          exact hR2OfL rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1, hd.1, hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.1⟩))
        hUnpR2
        (by rw [hAPR2, hALR2, ← hALRt]; exact hSrcBankRt)
        hRetR2 hPhR2 hTcR2Sub (by dsimp [c_st] at htRt; omega) (by simpa using hSiteQ)
        fun ans out_R hEnc hOutLenLe => ?_
      have hShortAns : ShortAnsAt W₁ ansW1 (.inr gq) ans := by
        change (true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤
          (true :: BitCodec.encode gq).length + hndlBhAnsBudget S ℓ b qStart gq
        rw [hEnc]; simp; omega
      obtain ⟨hF1, hF2R, htNR, hHAns, hCAns, hFR_n, hMemOutR⟩ := hAnsR1 ⟨ans, hShortAns⟩
      dsimp only at hF1 hF2R htNR hMemOutR
      have hBitsEq : BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q') =
          true :: (BitCodec.encode gq ++ out_R) := by
        change true :: BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q') = _
        rw [hEnc]
      have hWsLenEq : (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length =
          wordsFor P.w ((BitCodec.encode gq).length + out_R.length + 1) := by
        rw [packBits_length (by omega), hBitsEq]; simp [Nat.add_comm]
      have hWsPos : 1 ≤ (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length := by
        rw [hWsLenEq]; simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]
        exact Nat.div_pos (by omega) (by omega)
      have hOutRLt : c_R1.data.regs outR < bankSz P.w :=
        hMemOutR (c_R1.data.regs outR) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      have hOutEndLt : c_R1.data.regs outR +
          (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length ≤ bankSz P.w := by
        have := hMemOutR (c_R1.data.regs outR +
          (packBits P.w (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q'))).length - 1)
          (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        omega
      have hAOEq : c_r2.data.regs regAOut = bankSz P.w + c_R1.data.regs outR := by
        rw [hAOR2, hAORt]; simp [hOutRLt]
      refine ⟨hF1, hF2R, ⟨by dsimp; omega, htNR⟩,
        ⟨by rw [hAOEq]; omega, by rw [hAOEq, ← hWsLenEq]; omega⟩, hHAns, hCAns, hFR_n, ?_⟩
      intro snap2' caps' fuel' c0' c1' c_disp hpcD hSysD hFitsD hRetD hOLD hCap1D hCapsD
        hBhD hEmb2D hMem2D hEmb1D hMem1D hMemLoD hMemSlotD hPresD htD
      have hFuel40 : advDispFuel qSites.length ≤ 40 :=
        advDispFuel_le_of_lt_pow (by decide) (lt_of_le_of_lt hSitesLen hLen40)
      let leaves := callDispLeaves2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) basePC p_R1 qSites
      have hLeavesLen : leaves.length = qSites.length := by simp [leaves, callDispLeaves2]
      have hkLeaves : k < leaves.length := hLeavesLen ▸ hk
      have hLeafEq : leaves[k]'hkLeaves =
          (fR (embStage fb3aJ0 P.hr₁ outLen), basePC + callOff2 p_R1 (c_R1.pc + 1)) := by
        simp only [leaves, callDispLeaves2, List.getElem_map, hSiteQ, Nat.zero_add]
      obtain ⟨c_n, dBin, hpcN, hmemN, _, htcN, htN, hOutN, hFrN⟩ :=
        binTreeAux_detNonQuery (w := P.w) (maxTime := maxTime_L)
          regRetIdx regTmp1 regOutLen ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩
          (advDispFuel qSites.length) 0 (relocCallDispPC2 basePC p_R1) leaves k hkLeaves
          (by rw [hLeavesLen]; exact le_two_pow_advDispFuel _)
          (by unfold Fits; rw [Nat.zero_add, hLeavesLen]; omega)
          hDispP c_disp hpcD (by rw [hRetD]; omega) (by omega)
      rw [hLeafEq] at hpcN hOutN hFrN
      have hOutN' : c_n.data.regs (fR (embStage fb3aJ0 P.hr₁ outLen)) =
          (BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q')).length := by
        have hNeT1 : fR (r_A := P.r_A) (embStage fb3aJ0 P.hr₁ outLen) ≠ regTmp1 :=
          (sysReg_ne_fR 16 (by decide) _).symm
        simpa only [hNeT1, ↓reduceIte, hOLD] using hOutN
      refine ⟨c_n, dBin, hpcN,
        ⟨hSysD.of_eq
           (hFrN _ (sysReg_ne_fR 0 (by decide) _) (sysReg_ne (by decide)))
           (hFrN _ (sysReg_ne_fR 1 (by decide) _) (sysReg_ne (by decide)))
           (hFrN _ (sysReg_ne_fR 2 (by decide) _) (sysReg_ne (by decide)))
           (hFrN _ (sysReg_ne_fR 4 (by decide) _) (sysReg_ne (by decide)))
           (hFrN _ (embR1_ne_guardH P 24 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm)
           (hFrN _ (embR1_ne_guardH P 40 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm),
         dBin.preserves_ramDataFits hFitsD,
         (hFrN _ (embR1_ne_guardH P 41 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm).trans hCap1D,
         (hFrN _ (embR1_ne_guardH P 42 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsD.1,
         (hFrN _ (embR1_ne_guardH P 43 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsD.2.1,
         (hFrN _ (embR1_ne_guardH P 44 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsD.2.2.1,
         (hFrN _ (embR1_ne_guardH P 45 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsD.2.2.2.1,
         (hFrN _ (embR1_ne_guardH P 46 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsD.2.2.2.2.1,
         (hFrN _ (embR1_ne_guardH P 47 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm).trans hCapsD.2.2.2.2.2,
         (hFrN _ (embR1_ne_guardH P 48 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm).trans hBhD.1,
         (hFrN _ (embR1_ne_guardH P 49 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm).trans hBhD.2.1,
         (hFrN _ (embR1_ne_guardH P 50 (by decide) (by decide) outLen) (sysReg_ne_fR 16 (by decide) _).symm).trans hBhD.2.2,
         fun i => (hFrN _ (embR1_ne_embR2H P outLen i).symm (sysReg_ne_fR 16 (by decide) _).symm).trans (hEmb2D i),
         fun u hu => by rw [hmemN]; exact hMem2D u hu,
         fun i => by
           dsimp only
           by_cases hEq : i = outLen
           · subst hEq; rw [Function.update_self]; exact hOutN'
           · have hNe : fR (r_A := P.r_A) (embStage fb3aJ0 P.hr₁ i) ≠ fR (embStage fb3aJ0 P.hr₁ outLen) :=
               fun h => hEq (embStage_injective fb3aJ0 P.hr₁ (fR_injective h))
             rw [Function.update_of_ne hEq]
             exact (hFrN _ hNe (sysReg_ne_fR 16 (by decide) _).symm).trans (hEmb1D i),
         fun u hu => by
           rw [hmemN, hMem1D u hu, hAOEq, hmemR2, hmemRt]
           rw [show bankSz P.w + c_R1.data.regs outR = c_R1.data.regs outR + bankSz P.w by omega]
           have hWB := (writeWords_bank_eq (outR := c_R1.data.regs outR)
             hRel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hMemOutR).1 u hu
           simpa [hOutRLt] using hWB⟩,
        htcN, by omega,
        fun addr haddr => by rw [hmemN]; exact hMemLoD addr haddr,
        fun u hu => by rw [hmemN]; exact hMemSlotD u hu,
        fun rg hP => by
          have hd := isR1PreservedReg_disj P hP
          exact (hFrN rg (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2 outLen) hd.1).trans (hPresD rg hP)⟩

set_option maxHeartbeats 1600000 in
/-- `SafeFrom` phase lifting for `BhGA`-only Bank-1 `relocCallUnit2` under HNDL budgets. -/
theorem hndlR1Phase_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (b bK : QueryBudget) (qStart : ℕ)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40_R2 : P.R₂.handleP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1)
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
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1 →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (hndlStage1OnlyBhQBufOK S ℓ P.nIO)
        p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
        fuel c_R1 →
      RAMDataFits P.w c_R1.data →
      RAMDataFits P.w snap2.data →
      HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R2_rem c_R2_rem W_R2_rem snap2 →
      FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L →
      c_L.pc = basePC + callOff2 p_R1 c_R1.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + 2 * (maxTime_R1 - c_R1.time) +
        fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh + 22 * P.nIO +
        2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 120 ≤ maxTime_L →
      (∀ (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs)
         (snap2_ex : RAMSnapshot P.R₂.r) (caps_ex : SixCaps)
         (fuel_ex c0_ex c1_ex T_R2_ex c_R2_ex W_R2_ex : ℕ),
        c_ex.pc = exitPC →
        post_R1 out_R1 ⟨c_R1_end.data, c_R1_end.touched⟩ →
        RAMDataFits P.w c_R1_end.data →
        RAMDataFits P.w snap2_ex.data →
        HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_ex c0_ex c1_ex
          T_R2_ex c_R2_ex W_R2_ex snap2_ex →
        FB3AR1Rel P c_R1_mp snap2_ex caps_ex fuel_ex c0_ex c1_ex c_R1_end c_ex →
        unpackWords P.w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out_R1 →
        (bankSz P.w ≤ c_ex.data.regs regAPtr ∧
          c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ 2 * bankSz P.w) →
        c_R1.time ≤ c_R1_end.time →
        c_R1_end.time ≤ maxTime_R1 →
        fuel_ex ≤ fuel_bh →
        T_R2_ex ≤ T_R2_rem → c_R2_ex ≤ c_R2_rem → W_R2_ex ≤ W_R2_rem →
        caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
        c_ex.time ≤ c_L.time + 2 * (c_R1_end.time - c_R1.time) +
          fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - fuel_ex) +
          2 * (T_R2_rem - T_R2_ex) + 12 * (c_R2_rem - c_R2_ex) +
          140 * (caps.2.2.2.2.2 - caps_ex.2.2.2.2.2) + 6 →
        (∀ a ∈ c_ex.touched, a < 4 * bankSz P.w) →
        (∀ addr < bankSz P.w, c_ex.data.mem addr = c_L.data.mem addr) →
        (∀ u < P.slotWords, c_ex.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
          c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) →
        (∀ rg, IsR1PreservedReg P rg → c_ex.data.regs rg = c_L.data.regs rg) →
        SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
          maxTime_L (W_other + W_R2_ex) c_ex) →
      SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
        maxTime_L (W_other + W_R2_rem) c_L
  | 0, _, _, _, _, _, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel + 1, c_R1_mp, snap2, caps, fuel_bh, c0, c1, T_R2_rem, c_R2_rem, W_R2_rem, c_R1, c_L,
      hHalts, hCanon, hFitsR, hFitsSnap, hLoop, hRel, hpcL, hTcL, hTime, hExit => by
      have hTcSub : ∀ {t : Finset ℕ},
          t ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) →
          ∀ a ∈ t, a < 4 * bankSz P.w := fun ht a ha => by
        rcases Finset.mem_union.1 (ht ha) with h0 | h1
        · exact hTcL a h0
        · rw [Finset.mem_Ico] at h1; omega
      have hStep := hndlR1_step (S := S) (ℓ := ℓ) (Pt := Pt) P G b qStart ansK p_R1 phIdx basePC
        exitPC hPh hDispTgt hLen40_R1 hProg (maxTime_L := maxTime_L) hHalts hCanon hFitsR hRel
        hpcL (by omega)
      cases hStep with
      | detStep c_R1' c_L' _ dNQ hH' hC' hF' hRel' hpc' ht' htR hTc' hMLo' hMS0' hPr' =>
          refine SafeFrom.of_detNonQuery dNQ ?_
          exact hndlR1Phase_safe P G b bK qStart ansK hAnsKLe S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit
            hTightAns hSlot hPh hDispTgt hLen40_R1 hProg hH' hC' hF' hFitsSnap hLoop hRel' hpc'
            (hTcSub hTc') (by omega)
            fun out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 h9a h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 =>
              hExit out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 (by omega) h9 h10 h11 h12 h13 h14 (by omega) h16
                (fun a ha => (h17 a ha).trans (hMLo' a ha))
                (fun u hu => (h18 u hu).trans (hMS0' u hu))
                (fun rg hP => (h19 rg hP).trans (hPr' rg hP))
      | randStep d s nextR1 nextL hpL hRegS hFitS hTimeL hNextLDef _ _ hBr =>
          refine SafeFrom.of_rand hpL hTimeL (by rw [hRegS]; exact hFitS) fun v => ?_
          let v' : Fin (c_R1.data.regs s + 1) := ⟨v.val, by rw [← hRegS]; exact v.isLt⟩
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htR, hTc', hMLo', hMS0', hPr'⟩ := hBr v'
          rw [← hNextLDef v']
          exact hndlR1Phase_safe P G b bK qStart ansK hAnsKLe S_R2 hSR2Le hLen40_R2 hnKiFit hLenFit
            hTightAns hSlot hPh hDispTgt hLen40_R1 hProg hH' hC' hF' hFitsSnap hLoop hRel' hpc'
            (hTcSub hTc') (by omega)
            fun out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 h9a h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 =>
              hExit out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 (by omega) h9 h10 h11 h12 h13 h14 (by omega) h16
                (fun a ha => (h17 a ha).trans (hMLo' a ha))
                (fun u hu => (h18 u hu).trans (hMS0' u hu))
                (fun rg hP => (h19 rg hP).trans (hPr' rg hP))
      | haltExit out_R1 c_R1_end c_ex _ dNQ hPost hFEnd hRelEnd hpcEx hOutEq hOutB htEx htR
          hTcEx hMLoEx hMS0Ex hPrEx =>
          refine SafeFrom.of_detNonQuery dNQ ?_
          exact hExit out_R1 c_R1_end c_ex snap2 caps fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem
            hpcEx hPost hFEnd hFitsSnap hLoop hRelEnd hOutEq hOutB (by omega) htR.2 le_rfl
            le_rfl le_rfl le_rfl le_rfl (by omega) (hTcSub hTcEx) hMLoEx hMS0Ex hPrEx
      | gameQuery gq rem ptr len outR outLen k hk c_g _ _ _ _ hGqLen dToG hpcG hSysG hFitsG
          hCapsG hEmb2G hMem2G hEmb1G hMem1G hMemLoG hMemS0G hPresG hUnpG hSrcBG hRetG hPhG hTcG htG
          hSite hRetAns =>
          refine SafeFrom.of_detNonQuery dToG ?_
          exact hndlR2Handle_roundtrip_safe P G b bK qStart ansK hAnsKLe S_R2 hSR2Le hLen40_R2
            hnKiFit hLenFit hTightAns hSlot (W_other := W_other) c_g gq phIdx hPh hpcG hSysG hFitsG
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
              exact hndlR1Phase_safe P G b bK qStart ansK hAnsKLe S_R2 hSR2Le hLen40_R2 hnKiFit
                hLenFit hTightAns hSlot hPh hDispTgt hLen40_R1 hProg hH' hC' hFR' hFitsSnap' hLoop'
                hRelN hpcN (hTcN ▸ hTcDisp) (by omega)
                fun out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    h1 h2 h3 h4 h5 h6 h7 h8 h9a h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 => by
                  have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) =
                      fb3aStepGlueBh P.nIO P.nAns1 * (fuel' - f_ex) + (44 * P.nIO + 22 * P.nAns1 + 200) := by
                    have : fuel_bh - f_ex = (fuel' - f_ex) + 1 := by omega
                    rw [this]; unfold fb3aStepGlueBh; ring
                  exact hExit out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    h1 h2 h3 h4 h5 h6 h7 h8 (by omega) h9 (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) h16
                    (fun a ha => (h17 a ha).trans (hMLoN a ha))
                    (fun u hu => (h18 u hu).trans (hMS0N u hu))
                    (fun rg hP => (h19 rg hP).trans (hPrN rg hP))

set_option maxHeartbeats 1600000 in
/-- `DEqS` phase simulation for `BhGA`-only Bank-1 `relocCallUnit2` under HNDL budgets
(no `K_rest`, no `hMpBnd`, no `supportHonest`!). -/
theorem hndlR1Phase_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (b bK : QueryBudget) (qStart : ℕ)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40_R2 : P.R₂.handleP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1)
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
    {K_exit : Option (List Bool × RAMCfg P.R₁.r) × FB3AObsState P →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)) Bool}
    (hAbsExit : ∀ o, DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
      (pure false) (K_exit (o, none))) :
    ∀ {fuel c_R1_mp : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
      {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
      {c_R1 : RAMCfg P.R₁.r} {c_L : RAMCfg P.regs},
      ramRunHaltsAt (MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 Q_R1 S_R1
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R1 fuel c_R1 →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) P.w (hndlStage1OnlyBhQBufOK S ℓ P.nIO)
        p_R1 maxTime_R1 (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
        fuel c_R1 →
      RAMDataFits P.w c_R1.data →
      RAMDataFits P.w snap2.data →
      HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R2_rem c_R2_rem W_R2_rem snap2 →
      HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ fuel_bh c0 c1 snap2 →
      FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c_R1 c_L →
      c_L.pc = basePC + callOff2 p_R1 c_R1.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + 2 * (maxTime_R1 - c_R1.time) +
        fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh + 22 * P.nIO +
        2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 120 ≤ maxTime_L →
      (∀ (out_R1 : List Bool) (c_R1_end : RAMCfg P.R₁.r) (c_ex : RAMCfg P.regs)
         (snap2_ex : RAMSnapshot P.R₂.r) (caps_ex : SixCaps)
         (fuel_ex c0_ex c1_ex T_R2_ex c_R2_ex W_R2_ex : ℕ),
        c_ex.pc = exitPC →
        post_R1 out_R1 ⟨c_R1_end.data, c_R1_end.touched⟩ →
        RAMDataFits P.w c_R1_end.data →
        RAMDataFits P.w snap2_ex.data →
        HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_ex c0_ex c1_ex
          T_R2_ex c_R2_ex W_R2_ex snap2_ex →
        HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ fuel_ex c0_ex c1_ex snap2_ex →
        FB3AR1Rel P c_R1_mp snap2_ex caps_ex fuel_ex c0_ex c1_ex c_R1_end c_ex →
        unpackWords P.w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out_R1 →
        (bankSz P.w ≤ c_ex.data.regs regAPtr ∧
          c_ex.data.regs regAPtr + wordsFor P.w (c_ex.data.regs regALen) ≤ 2 * bankSz P.w) →
        c_R1.time ≤ c_R1_end.time →
        c_R1_end.time ≤ maxTime_R1 →
        fuel_ex ≤ fuel_bh →
        T_R2_ex ≤ T_R2_rem → c_R2_ex ≤ c_R2_rem → W_R2_ex ≤ W_R2_rem →
        caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
        c_ex.time ≤ c_L.time + 2 * (c_R1_end.time - c_R1.time) +
          fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - fuel_ex) +
          2 * (T_R2_rem - T_R2_ex) + 12 * (c_R2_rem - c_R2_ex) +
          140 * (caps.2.2.2.2.2 - caps_ex.2.2.2.2.2) + 6 →
        (∀ a ∈ c_ex.touched, a < 4 * bankSz P.w) →
        (∀ addr < bankSz P.w, c_ex.data.mem addr = c_L.data.mem addr) →
        (∀ u < P.slotWords, c_ex.data.mem (fb3aAdvQSlot P.w P.slotWords + u) =
          c_L.data.mem (fb3aAdvQSlot P.w P.slotWords + u)) →
        (∀ rg, IsR1PreservedReg P rg → c_ex.data.regs rg = c_L.data.regs rg) →
        DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
          (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (hndlKeyIndAnsBudget S bK))
            (decodeExecBool <$> simulateQ
              (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
                (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlKeyIndAnsBudget S bK)))
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_ex)))
          (K_exit (some (out_R1, c_R1_end), some (snap2_ex, caps_ex, fuel_ex, c0_ex, c1_ex)))) →
      DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
        (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (hndlKeyIndAnsBudget S bK))
          (decodeExecBool <$> simulateQ
            (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlKeyIndAnsBudget S bK)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L)))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
          ((simulateQ (fb3aObsLiftImpl P MP)
            (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
              (ramExec (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w p_R1 maxTime_R1 c_R1))).run
            (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit)
  | 0, _, _, _, _, _, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _ => False.elim hHalts
  | fuel + 1, c_R1_mp, snap2, caps, fuel_bh, c0, c1, T_R2_rem, c_R2_rem, W_R2_rem, c_R1, c_L,
      hHalts, hCanon, hFitsR, hFitsSnap, hLoop, hObsLoop, hRel, hpcL, hTcL, hTime, hExit => by
      let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
      let ansK := hndlKeyIndAnsBudget S bK
      have hTcSub : ∀ {t : Finset ℕ},
          t ⊆ c_L.touched ∪ Finset.Ico (bankSz P.w) (2 * bankSz P.w) →
          ∀ a ∈ t, a < 4 * bankSz P.w := fun ht a ha => by
        rcases Finset.mem_union.1 (ht ha) with h0 | h1
        · exact hTcL a h0
        · rw [Finset.mem_Ico] at h1; omega
      have hStep := hndlR1_step (S := S) (ℓ := ℓ) (Pt := Pt) P G b qStart ansK p_R1 phIdx basePC
        exitPC hPh hDispTgt hLen40_R1 hProg (maxTime_L := maxTime_L) hHalts hCanon hFitsR hRel
        hpcL (by omega)
      cases hStep with
      | detStep c_R1' c_L' hExecR dNQ hH' hC' hF' hRel' hpc' ht' htR hTc' hMLo' hMS0' hPr' =>
          rw [dNQ.ramExec_eq, hExecR]
          exact hndlR1Phase_deq P G hPt MP hP hSpqr b bK qStart S_R2 hSR2Le hLen40_R2 hnKiFit
            hLenFit hTightAns hSlot hPh hDispTgt hLen40_R1 hProg hAbsExit hH' hC' hF' hFitsSnap
            hLoop hObsLoop hRel' hpc' (hTcSub hTc') (by omega)
            fun out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 h9 h10a h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
              hExit out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 h9 (by omega) h10 h11 h12 h13 h14 h15 (by omega) h17
                (fun a ha => (h18 a ha).trans (hMLo' a ha))
                (fun u hu => (h19 u hu).trans (hMS0' u hu))
                (fun rg hP => (h20 rg hP).trans (hPr' rg hP))
      | randStep _ s nextR1 nextL _ _ _ _ _ hExecR hSimL hBr =>
          rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query]
          rw [hExecR]
          have hSimUnif : fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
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
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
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
                simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                  ((simulateQ (fb3aObsLiftImpl P MP)
                    (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                      (ramExec (spec := W₁) P.w p_R1 maxTime_R1 (nextR1 v)))).run
                    (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit := by
            rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
            change simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                ((fun v => (v, some (snap2, caps, fuel_bh, c0, c1))) <$>
                  (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl (c_R1.data.regs s)) :
                    OracleComp (unifSpec + keyIndSpec S) _)) >>= _ = _
            simp only [simulateQ_map, simulateQ_spec_query, restrictAnsAt]
            rfl
          rw [hRHS_unif]
          refine DEqS.bind (DEqS.refl _) fun v => ?_
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htR, hTc', hMLo', hMS0', hPr'⟩ := hBr v
          exact hndlR1Phase_deq P G hPt MP hP hSpqr b bK qStart S_R2 hSR2Le hLen40_R2 hnKiFit
            hLenFit hTightAns hSlot hPh hDispTgt hLen40_R1 hProg hAbsExit hH' hC' hF' hFitsSnap
            hLoop hObsLoop hRel' hpc' (hTcSub hTc') (by omega)
            fun out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 h9 h10a h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
              hExit out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                h1 h2 h3 h4 h5 h6 h7 h8 h9 (by omega) h10 h11 h12 h13 h14 h15 (by omega) h17
                (fun a ha => (h18 a ha).trans (hMLo' a ha))
                (fun u hu => (h19 u hu).trans (hMS0' u hu))
                (fun rg hP => (h20 rg hP).trans (hPr' rg hP))
      | haltExit out_R1 c_R1_end c_ex hExecR dNQ hPost hFEnd hRelEnd hpcEx hOutEq hOutB htEx htR
          hTcEx hMLoEx hMS0Ex hPrEx =>
          rw [dNQ.ramExec_eq, hExecR]
          simp only [simulateQ_pure, StateT.run_pure, pure_bind]
          exact hExit out_R1 c_R1_end c_ex snap2 caps fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem
            hpcEx hPost hFEnd hFitsSnap hLoop hObsLoop hRelEnd hOutEq hOutB (by omega) htR.2 le_rfl
            le_rfl le_rfl le_rfl le_rfl (by omega) (hTcSub hTcEx) hMLoEx hMS0Ex hPrEx
      | gameQuery gq rem ptr len outR outLen k hk c_g hpR hpreR hFitsInR hDecR hGqLen dToG
          hpcG hSysG hFitsG hCapsG hEmb2G hMem2G hEmb1G hMem1G hMemLoG hMemS0G hPresG hUnpG hSrcBG
          hRetG hPhG hTcG htG hSite hRetAns =>
          have hRaw := fb3aRamExec_query_raw (spec := W₁) P.w maxTime_R1 c_R1 hpR hpreR hFitsInR hDecR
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
          rw [dToG.ramExec_eq, hRaw]
          let K_state : (BhGA S ℓ).Range gq × FB3AObsState P →
              OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool := fun p =>
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              ((simulateQ (fb3aObsLiftImpl P MP)
                (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (contR1 p.1))).run p.2) >>= K_exit
          have hRHS_gq :
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                ((simulateQ (fb3aObsLiftImpl P MP)
                  (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                    ((OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq)) :
                        OracleComp (unifSpec + W₁) _) >>= contR1))).run
                  (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit =
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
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
            (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              ((simulateQ (fb3aObsLiftImpl P MP)
                (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                  ((OracleSpec.query (spec := unifSpec + W₁) (.inr (.inr gq)) :
                      OracleComp (unifSpec + W₁) _) >>= contR1))).run
                (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit)
          rw [hRHS_gq]
          exact hndlR2Handle_roundtrip_obs P G hPt MP hP hSpqr b bK qStart S_R2 hSR2Le hLen40_R2
            hnKiFit hLenFit hTightAns hSlot (maxTime_L := maxTime_L) c_g gq phIdx hPh K_state
            (fun a => hndlObsLift_none_deq P MP ansK _ hAbsExit)
            hpcG hSysG hFitsG hFitsSnap hPhG
            ⟨hCapsG.2.1, hCapsG.2.2.1, hCapsG.2.2.2.1, hCapsG.2.2.2.2.1, hCapsG.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.1⟩
            ⟨hCapsG.2.2.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.2.2.1, hCapsG.2.2.2.2.2.2.2.2.2⟩
            hEmb2G hMem2G hUnpG hGqLen hSrcBG (hTcSub hTcG) hLoop hObsLoop (by omega)
            fun ans out_R _ hEnc hOutLenLe _ => by
              obtain ⟨hF1, hF2R, htR, hDstB, hH', hC', hFR', hDispFn⟩ := hRetAns ans out_R hEnc hOutLenLe
              refine ⟨hDstB, fun snap2' caps_ex fuel' c0' c1' tH cH wH c_disp hFuelEq _ htHLe hcHLe hwHLe
                  hLoop' hObsLoop' hFitsSnap' hpcDisp hSysDisp hFitsDisp hRetDisp hOLDisp hCap1Disp hCapsDisp
                  hBhDisp hEmb2Disp hMem2Disp hEmb1Disp hMem1Disp hMemLoDisp hMemS0Disp hPresDisp
                  hTcDisp htDisp hCapExLe => ?_⟩
              have hBitsEq : BitCodec.encode (⟨.inr gq, ans⟩ : Σ q' : W₁.Domain, W₁.Range q') =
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
              exact hndlR1Phase_deq P G hPt MP hP hSpqr b bK qStart S_R2 hSR2Le hLen40_R2 hnKiFit
                hLenFit hTightAns hSlot hPh hDispTgt hLen40_R1 hProg hAbsExit hH' hC' hFR'
                hFitsSnap' hLoop' hObsLoop' hRelN hpcN (hTcN ▸ hTcDisp) (by omega)
                fun out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10a h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 => by
                  have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) =
                      fb3aStepGlueBh P.nIO P.nAns1 * (fuel' - f_ex) + (44 * P.nIO + 22 * P.nAns1 + 200) := by
                    have : fuel_bh - f_ex = (fuel' - f_ex) + 1 := by omega
                    rw [this]; unfold fb3aStepGlueBh; ring
                  exact hExit out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    h1 h2 h3 h4 h5 h6 h7 h8 h9 (by omega) h10 (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) h17
                    (fun a ha => (h18 a ha).trans (hMLoN a ha))
                    (fun u hu => (h19 u hu).trans (hMS0N u hu))
                    (fun rg hP => (h20 rg hP).trans (hPrN rg hP))

end R1PhaseSim

/-! ## §5. Bank-0 `HndlFB3AStage1Spec`, Adversary Loop, & Whole-Program Theorems -/

section AdvLoopAndProg

/-- Direct `RAMPhaseHaltsStepAt` Stage-1 transducer specification bundle matching
`HndlHop1Wrap.hndlHop1_flatStage1_bundle` (`BhGA`-only queries, `out.length ≤ nAns0` on
all `supportAnsAt`). -/
structure HndlFB3AStage1Spec {ι_in ι_T₁ : Type} {G_in : OracleSpec ι_in} {T₁ : OracleSpec ι_T₁}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (b : QueryBudget) (qStart : ℕ)
    (w n0 nAns0 nIO qTot S_R1 : ℕ)
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (R₁ : OracleRAMTransducer) where
  K : ℕ
  kindOf : G_in.Domain → Fin K
  counts : Fin K → ℕ
  stepMax : Fin K → ℕ
  qInit : ℕ
  qKind : Fin K → ℕ
  qFin : ℕ
  S_mem_card : ℕ
  Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R₁.r → Prop
  hEncQ : ∀ gq : G_in.Domain, ws₁.game.encQ gq = BitCodec.encode gq
  hInEnc : ws₁.cIn.encode () = []
  hAOutEnc : ∀ b : Bool, ws₁.cAOut.encode b = BitCodec.encode b
  hOutDec : ∀ bs, ws₁.cOut.decodeOut bs = decodeOrDefault false bs
  hStepLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n0 →
    stepFuel w R₁.tStep R₁.tStepK ws₁.game gq ≤ stepMax (kindOf gq)
  hInitHalts : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w R₁.initP R₁.tInit qInit S_mem_card
    (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
    (fun s => ∀ a ∈ s, a < S_R1) (fun _ snap₀ => Inv_loop qTot counts snap₀)
    (RAMSnapshot.empty R₁.r) (BitCodec.encode ())
  hInitCanon : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w
    (hndlStage1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit
    (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
    (RAMSnapshot.empty R₁.r) (BitCodec.encode ())
  hHandle : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R₁.r) (gq : G_in.Domain),
    Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n0 →
    let tH := stepFuel w R₁.tStep R₁.tStepK ws₁.game gq
    RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w R₁.handleP tH (qKind (kindOf gq)) S_mem_card
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      (fun s => ∀ a ∈ s, a < S_R1)
      (fun out snap' =>
        out.length ≤ nAns0 ∧
        BitCodec.encode gq ++ out =
          BitCodec.encode (⟨gq, ws₁.game.decR gq out⟩ : Σ q', G_in.Range q') ∧
        Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) snap')
      snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w (hndlStage1OnlyBhQBufOK S ℓ nIO)
      R₁.handleP tH (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      snap (BitCodec.encode gq)
  hFin : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
    Inv_loop qRem rem snap →
    RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w R₁.finishP R₁.tFin qFin S_mem_card
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      (fun s => ∀ a ∈ s, a < S_R1)
      (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
      snap (BitCodec.encode bOut) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w (hndlStage1OnlyBhQBufOK S ℓ nIO)
      R₁.finishP R₁.tFin (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      snap (BitCodec.encode bOut)

set_option maxHeartbeats 1600000 in
/-- Bank-0 adversary loop `SafeFrom` lifting under HNDL budgets (`MPrimGA`-free Stage 1). -/
theorem hndlAdvLoop_safe {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (b bK : QueryBudget) (qStart : ℕ)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : HndlFB3AStage1Spec S ℓ Pt b qStart P.w P.n0 P.nAns0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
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
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1)
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    (hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    {T_A Q_A S_A maxTime_L : ℕ} :
    ∀ {fuel_A c_R1_mp : ℕ} {rem : Fin S1.K → ℕ}
      {snap1 : RAMSnapshot P.R₁.r} {snap2 : RAMSnapshot P.R₂.r}
      {caps : SixCaps} {fuel_bh c0 c1 qFuel1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
      {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs},
      ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A (fun _ => P.nAns0)
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A →
      ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A (fun _ => P.nAns0) fuel_A c_A →
      (∀ k : Fin S1.K, IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
          (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      RAMDataFits P.w c_A.data →
      RAMDataFits P.w snap1.data →
      RAMDataFits P.w snap2.data →
      S1.Inv_loop qFuel1 rem snap1 →
      HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R2_rem c_R2_rem W_R2_rem snap2 →
      FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L →
      c_L.pc = P.advBasePC + c_A.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + (T_A - c_A.time) + fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel1 +
        2 * ((∑ k : Fin S1.K, rem k * S1.stepMax k) + P.R₁.tFin) +
        fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh +
        22 * P.nIO + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 240 ≤ maxTime_L →
      SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
        maxTime_L W_R2_rem c_L
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _, _ =>
      False.elim hHalts
  | fuel_A + 1, c_R1_mp, rem, snap1, snap2, caps, fuel_bh, c0, c1, qFuel1, T_R2_rem, c_R2_rem,
      W_R2_rem, c_A, c_L, hHalts, hCanon, hKindBnd, hFitsA, hFitsS1, hFitsS2, hInv1, hLoop2,
      hRel, hpcL, hTcL, hTime => by
      let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
        ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
      have hBkGe := G.bank_ge_32
      have hTcSub : ∀ {t : Finset ℕ},
          t ⊆ c_L.touched ∪ Finset.Ico 0 (bankSz P.w) → ∀ a ∈ t, a < 4 * bankSz P.w :=
        fun ht a ha => by
          rcases Finset.mem_union.1 (ht ha) with h0 | h1
          · exact hTcL a h0
          · rw [Finset.mem_Ico] at h1; omega
      have hStep := fb3aAdv_step (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt) P G ansK
        (fun _ => P.nAns0) hDecEncG
        hLenA (maxTime_L := maxTime_L) hHalts hCanon hFitsA hRel hpcL (by omega)
      cases hStep with
      | detStep c_A' c_L' hExecA dNQ hH' hC' hF' hRel' hpc' ht' htA hTc' =>
          refine SafeFrom.of_detNonQuery dNQ ?_
          exact hndlAdvLoop_safe P G b bK qStart ansK hAnsKLe ws₁ S_R1 S_R2 hSR1Le hSR2Le S1
            hDecEncG hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit hLen0Fit
            hTightAns hSlot0 hSlot1 hH' hC' (fun k => by rw [← hExecA]; exact hKindBnd k) hF'
            hFitsS1 hFitsS2 hInv1 hLoop2 hRel' hpc' (hTcSub hTc') (by omega)
      | randStep d s nextA nextL hpL hRegS hFitS hTimeL hNextLDef hExecA _ hBr =>
          refine SafeFrom.of_rand hpL hTimeL (by rw [hRegS]; exact hFitS) fun v => ?_
          let v' : Fin (c_A.data.regs s + 1) := ⟨v.val, by rw [← hRegS]; exact v.isLt⟩
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htA, hTc'⟩ := hBr v'
          have hKindV : ∀ k : Fin S1.K, IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
                (ramExec (spec := G_in) P.w P.p_A T_A (nextA v')))
              (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := by
            intro k
            have hk0 := hKindBnd k
            rw [hExecA, simulateQ_bind, simulateQ_spec_query] at hk0
            have hF0 : liftPred (fun gq => decide (S1.kindOf gq = k))
                (Sum.inl (c_A.data.regs s) : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0)).Domain) = false := rfl
            have hk0' : IsQueryBoundP
                ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0))
                  (.inl (c_A.data.regs s))) : OracleComp _ _) >>= fun u =>
                  simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
                    (ramExec (spec := G_in) P.w P.p_A T_A (nextA u)))
                (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := by
              simpa [restrictAnsAt] using hk0
            have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk0').2 v'
            rw [hF0] at hqb; simpa using hqb
          rw [← hNextLDef v']
          exact hndlAdvLoop_safe P G b bK qStart ansK hAnsKLe ws₁ S_R1 S_R2 hSR1Le hSR2Le S1
            hDecEncG hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit hLen0Fit
            hTightAns hSlot0 hSlot1 hH' hC' hKindV hF' hFitsS1 hFitsS2 hInv1 hLoop2 hRel' hpc'
            (fun a ha => hTcL a (hTc' ha)) (by omega)
      | haltExit out_A y c_A_end c_h _ hDecY dToH hpcH hRelH hOutEq hAPtrLt htH htcH =>
          refine SafeFrom.of_detNonQuery dToH ?_
          obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1pc, hc1t, _, hc1r, hMem1F0, hMemOutF0, _,
            hFrF0, _, hTcF0, htF0⟩ :=
            advHaltSeg_det P G (maxTime := maxTime_L) snap1 c_h hpcH hRelH.1
              hRelH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
          rw [hOutEq, hDecY false] at hLoadF0
          obtain ⟨⟨c1_fin0', hLoadF0', hFinH0⟩, hFinCan⟩ := S1.hFin qFuel1 rem snap1 y hInv1
          have hEqF0 : c1_fin0' = c1_fin0 := Option.some.inj (hLoadF0'.symm.trans hLoadF0)
          subst hEqF0
          have hFinH := fb3aRamRunHaltsAt_mono_ans_mem (fun _ => le_rfl)
            (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR1Le) hFinH0
          have hRelF0 : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c1_fin0' c_f0 :=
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
          refine SafeFrom.of_detNonQuery dAdvH ?_
          rw [show W_R2_rem = 0 + W_R2_rem by omega]
          exact hndlR1Phase_safe P G b bK qStart ansK hAnsKLe S_R2 hSR2Le hLen40_R2H hnKiFit
            hLenFit hTightAns hSlot1 (phIdx := 2) (by decide) rfl hLen40_R1F hR1FinP hFinH
            (hFinCan c1_fin0' hLoadF0') (ramDataFits_ramLoad hFitsS1 hLoadF0) hFitsS2 hLoop2 hRelF0
            (by rw [hpcF0, hc1pc, callOff2_zero, Nat.add_zero]) hTcF0'
            (by rw [hc1t]; omega)
            fun out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                hpcEx _ _ hFS2Ex hLoopEx hRelEx _ hOutB _ htR1End hfLe hT2Le hc2Le hW2Le
                hCapLe htEx hTcEx _ _ _ => by
              exact hndlR2Fin_roundtrip_safe P G b bK qStart ansK hAnsKLe S_R2 hSR2Le hLen40_R2F
                hnKiFit (W_other := 0) c_ex hpcEx hRelEx.1 hRelEx.2.1 hFS2Ex
                ⟨hRelEx.2.2.2.1, hRelEx.2.2.2.2.1, hRelEx.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.1,
                 hRelEx.2.2.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.2.2.1⟩
                hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.1 hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                (by omega) hTcEx hLoopEx (by
                  have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) +
                      fb3aStepGlueBh P.nIO P.nAns1 * f_ex =
                      fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
                  rw [hc1t] at htEx; omega)
      | queryExit gq rem0 ptr len outR outLen k hk c_q hpA hpreA hFitsInA hDecA hGqLen dToQ hpcQ
          hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ htQ htcQ hRetAns =>
          refine SafeFrom.of_detNonQuery dToQ ?_
          cases qFuel1 with
          | zero =>
              obtain ⟨c_ab, dAb, hpcAb, hDataAb, hTcAb, htAb⟩ :=
                advQSeg_abort_zero P (maxTime := maxTime_L) c_q hpcQ hRelQ.1
                  hRelQ.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
              refine SafeFrom.of_detNonQuery dAb ?_
              exact (abortSeg_safe_and_exec P G (maxTime := maxTime_L) ansB c_ab hpcAb
                (hDataAb ▸ hRelQ.1.1) (hDataAb ▸ hRelQ.1.2.1)
                (fun a ha => hTcL a (htcQ ▸ hTcAb ▸ ha)) (by omega)).1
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
                    (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0)).Domain) = true := by
                  simp [liftPred]
                have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk0).1
                rcases h1 with hF | hPos
                · exact False.elim (hF hTrue)
                · exact hPos
              let rem' := Function.update rem (S1.kindOf gq) (rem (S1.kindOf gq) - 1)
              have hSumDec := fb3aSumUpdate_add rem S1.stepMax (S1.kindOf gq) hKindPos
              have hStepMaxLe := S1.hStepLe gq hGqLen
              obtain ⟨⟨c1_load', hLoad1', hHdlH0⟩, hHdlCan⟩ := S1.hHandle qFuel' rem snap1 gq hInv1 hKindPos hGqLen
              have hEq1 : c1_load' = c1_load := Option.some.inj (hLoad1'.symm.trans hLoad1)
              subst hEq1
              have hHdlH := fb3aRamRunHaltsAt_mono_ans_mem (fun _ => le_rfl)
                (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR1Le) hHdlH0
              have hRelH0 : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c1_load' c_h0 :=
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
              refine SafeFrom.of_detNonQuery dAdvQ ?_
              rw [show W_R2_rem = 0 + W_R2_rem by omega]
              exact hndlR1Phase_safe P G b bK qStart ansK hAnsKLe S_R2 hSR2Le hLen40_R2H hnKiFit
                hLenFit hTightAns hSlot1 (phIdx := 1) (by decide) rfl hLen40_R1H hR1HdlP hHdlH
                (hHdlCan c1_load' hLoad1') (ramDataFits_ramLoad hFitsS1 hLoad1) hFitsS2 hLoop2 hRelH0
                (by rw [hpcH0, hc1pc, callOff2_zero, Nat.add_zero]) hTcH0'
                (by rw [hc1t]; omega)
                fun out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                    hpcEx hPostEx hFR1End hFS2Ex hLoopEx hRelEx hOutEq hOutB _ htR1End hfLe
                    hT2Le hc2Le hW2Le hCapLe htEx hTcEx hMemLoEx hSlot0Ex hPresEx => by
                  have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) +
                      fb3aStepGlueBh P.nIO P.nAns1 * f_ex =
                      fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
                  have hOLeq : c_ex.data.regs regALen = out_R1.length := by
                    have h := unpackWords_length (w := P.w) (by have := G.hw_lo; omega) c_ex.data.mem
                      (c_ex.data.regs regAPtr) (c_ex.data.regs regALen)
                    rw [hOutEq] at h; exact h.symm
                  have hOutLe : out_R1.length ≤ P.nAns0 := hPostEx.1
                  have hNotGt : ¬ (min P.nAns0 (2 ^ P.w - 1) < c_ex.data.regs regALen) := by
                    have := Nat.two_pow_pos P.w
                    rw [Nat.min_eq_left (by omega)]; omega
                  let ans := ws₁.game.decR gq out_R1
                  have hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ++ out_R1 := hPostEx.2.1.symm
                  obtain ⟨hF1A, hF2A, htANext, hDstBankA, hHA', hCA', hFA', hDispFn⟩ :=
                    hRetAns ans out_R1 hEnc hOutLe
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
                  simp only [hNotGt, ↓reduceIte] at hRet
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
                    hDispFn c_R1_mp ⟨c_R1_end.data, c_R1_end.touched⟩ s2_ex cap_ex f_ex c0_ex c1_ex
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
                  have hShortAns : ShortAnsAt G_in (fun _ => P.nAns0) gq ans := by
                    change (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ≤
                      (BitCodec.encode gq).length + P.nAns0
                    rw [hEnc]; simp; omega
                  have hCondA : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ∧
                      Fits P.w (c_A.data.regs outR +
                        (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) ∧
                      c_A.time + 1 + wordsFor P.w (c_A.data.regs len) +
                        (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length ≤ T_A :=
                    ⟨hF1A, hF2A, htANext.2⟩
                  let c_A_next : RAMCfg P.r_A :=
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
                          (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) }
                  have hKindNext : ∀ k' : Fin S1.K, IsQueryBoundP
                      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
                        (ramExec (spec := G_in) P.w P.p_A T_A c_A_next))
                      (fun t => liftPred (fun q' => decide (S1.kindOf q' = k')) t = true) (rem' k') := by
                    intro k'
                    have hk0 := hKindBnd k'
                    rw [hRawA, simulateQ_bind, simulateQ_spec_query] at hk0
                    simp only [restrictAnsAt, bind_map_left] at hk0
                    have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk0).2 ⟨ans, hShortAns⟩
                    simp only [hCondA, and_self, ↓reduceIte] at hqb
                    dsimp only [rem']
                    by_cases hEqK : k' = S1.kindOf gq
                    · subst hEqK; rw [Function.update_self]
                      have hT : liftPred (fun q' => decide (S1.kindOf q' = S1.kindOf gq))
                          (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0)).Domain) = true := by
                        simp [liftPred]
                      rw [hT] at hqb; simpa [c_A_next] using hqb
                    · rw [Function.update_of_ne hEqK]
                      have hF : liftPred (fun q' => decide (S1.kindOf q' = k'))
                          (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0)).Domain) = false := by
                        simp [liftPred, Ne.symm hEqK]
                      rw [hF] at hqb; simpa [c_A_next] using hqb
                  refine SafeFrom.of_detNonQuery (dRet.trans dBin) ?_
                  rw [show 0 + W_ex = W_ex by omega]
                  exact hndlAdvLoop_safe P G b bK qStart ansK hAnsKLe ws₁ S_R1 S_R2 hSR1Le hSR2Le
                    S1 hDecEncG hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit
                    hLen0Fit hTightAns hSlot0 hSlot1 hHA' hCA' hKindNext hFA' hFR1End hFS2Ex
                    hPostEx.2.2 hLoopEx hRelN hpcN
                    (fun a ha => (hTcDisp a (htcN ▸ ha)).elim (hTcEx a) id)
                    (by dsimp only [rem', c_A_next]; rw [hc1t] at htEx; omega)

set_option maxHeartbeats 1600000 in
/-- Bank-0 adversary loop `DEqS` observational simulation under HNDL budgets (`MPrimGA`-free Stage 1). -/
theorem hndlAdvLoop_deq {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (b bK : QueryBudget) (qStart : ℕ)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : HndlFB3AStage1Spec S ℓ Pt b qStart P.w P.n0 P.nAns0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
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
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1)
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    (hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    (dOut_A : Bool)
    {T_A Q_A S_A maxTime_L : ℕ} :
    ∀ {fuel_A c_R1_mp : ℕ} {rem : Fin S1.K → ℕ}
      {snap1 : RAMSnapshot P.R₁.r} {snap2 : RAMSnapshot P.R₂.r}
      {caps : SixCaps} {fuel_bh c0 c1 qFuel1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
      {c_A : RAMCfg P.r_A} {c_L : RAMCfg P.regs},
      ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A (fun _ => P.nAns0)
        (fun s => ∀ a ∈ s, a < bankSz P.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A →
      ramCanonQueriesWhere G_in P.w
        (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
        P.p_A T_A (fun _ => P.nAns0) fuel_A c_A →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
          (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun _ => true) t = true) qFuel1 →
      (∀ k : Fin S1.K, IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
          (ramExec (spec := G_in) P.w P.p_A T_A c_A))
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      RAMDataFits P.w c_A.data →
      RAMDataFits P.w snap1.data →
      RAMDataFits P.w snap2.data →
      S1.Inv_loop qFuel1 rem snap1 →
      HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R2_rem c_R2_rem W_R2_rem snap2 →
      HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ fuel_bh c0 c1 snap2 →
      FB3AAdvRel P c_R1_mp snap1 snap2 caps fuel_bh c0 c1 qFuel1 c_A c_L →
      c_L.pc = P.advBasePC + c_A.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + (T_A - c_A.time) + fb3aStepGlueA P.n0 P.nAns0 P.w * qFuel1 +
        2 * ((∑ k : Fin S1.K, rem k * S1.stepMax k) + P.R₁.tFin) +
        fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh +
        22 * P.nIO + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 240 ≤ maxTime_L →
      DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)))
        (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) (hndlKeyIndAnsBudget S bK))
          (decodeExecBool <$> simulateQ
            (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlKeyIndAnsBudget S bK)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L)))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
          (((simulateQ (fb3aObsLiftImpl P MP)
            (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
              (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + BhGA S ℓ) P.w RAMMacros.none P.R₁.handleP
                (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
                (fb3aDecOptBool dOut_A <$> ramExec (spec := G_in) P.w P.p_A T_A c_A) qFuel1 snap1 >>= fun p =>
                  evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) P.w RAMMacros.none P.R₁.finishP
                    P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q =>
                  pure (ws₁.cOut.decodeOut q.1)))).run
            (some (snap2, caps, fuel_bh, c0, c1))) >>= fb3aObsFinComp P S MP))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHalts, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      False.elim hHalts
  | fuel_A + 1, c_R1_mp, rem, snap1, snap2, caps, fuel_bh, c0, c1, qFuel1, T_R2_rem, c_R2_rem,
      W_R2_rem, c_A, c_L, hHalts, hCanon, hTotBnd, hKindBnd, hFitsA, hFitsS1, hFitsS2, hInv1,
      hLoop2, hObs2, hRel, hpcL, hTcL, hTime => by
      let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
      let ansK := hndlKeyIndAnsBudget S bK
      let decA : Option (List Bool × RAMCfg P.r_A) → Bool := fb3aDecOptBool dOut_A
      have hBkGe := G.bank_ge_32
      have hTcSub : ∀ {t : Finset ℕ},
          t ⊆ c_L.touched ∪ Finset.Ico 0 (bankSz P.w) → ∀ a ∈ t, a < 4 * bankSz P.w :=
        fun ht a ha => by
          rcases Finset.mem_union.1 (ht ha) with h0 | h1
          · exact hTcL a h0
          · rw [Finset.mem_Ico] at h1; omega
      have hStep := fb3aAdv_step (G_in := G_in) (S := S) (ℓ := ℓ) (Pt := Pt) P G ansK
        (fun _ => P.nAns0) hDecEncG
        hLenA (maxTime_L := maxTime_L) hHalts hCanon hFitsA hRel hpcL (by omega)
      cases hStep with
      | detStep c_A' c_L' hExecA dNQ hH' hC' hF' hRel' hpc' ht' htA hTc' =>
          rw [dNQ.ramExec_eq, hExecA]
          exact hndlAdvLoop_deq P G hPt MP hP hSpqr b bK qStart ws₁ S_R1 S_R2 hSR1Le hSR2Le S1
            hDecEncG hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit hLen0Fit
            hTightAns hSlot0 hSlot1 dOut_A hH' hC' (by rw [← hExecA]; exact hTotBnd)
            (fun k => by rw [← hExecA]; exact hKindBnd k) hF' hFitsS1 hFitsS2 hInv1 hLoop2 hObs2
            hRel' hpc' (hTcSub hTc') (by omega)
      | randStep d s nextA nextL _ _ _ _ _ hExecA hSimL hBr =>
          rw [hSimL, map_bind, simulateQ_bind, simulateQ_spec_query]
          rw [hExecA, map_bind, fb3aRunRAMHandleLoop_query_inl, bind_assoc]
          have hTotV : ∀ v, IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
                (ramExec (spec := G_in) P.w P.p_A T_A (nextA v)))
              (fun t => liftPred (fun _ => true) t = true) qFuel1 := by
            intro v
            have ht0 := hTotBnd
            rw [hExecA, simulateQ_bind, simulateQ_spec_query] at ht0
            have hF0 : liftPred (fun _ : G_in.Domain => true)
                (Sum.inl (c_A.data.regs s) : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0)).Domain) = false := rfl
            have ht0' : IsQueryBoundP
                ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0))
                  (.inl (c_A.data.regs s))) : OracleComp _ _) >>= fun u =>
                  simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
                    (ramExec (spec := G_in) P.w P.p_A T_A (nextA u)))
                (fun t => liftPred (fun _ => true) t = true) qFuel1 := by
              simpa [restrictAnsAt] using ht0
            have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 ht0').2 v
            rw [hF0] at hqb; simpa using hqb
          have hKindV : ∀ v (k : Fin S1.K), IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
                (ramExec (spec := G_in) P.w P.p_A T_A (nextA v)))
              (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := by
            intro v k
            have hk0 := hKindBnd k
            rw [hExecA, simulateQ_bind, simulateQ_spec_query] at hk0
            have hF0 : liftPred (fun gq => decide (S1.kindOf gq = k))
                (Sum.inl (c_A.data.regs s) : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0)).Domain) = false := rfl
            have hk0' : IsQueryBoundP
                ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0))
                  (.inl (c_A.data.regs s))) : OracleComp _ _) >>= fun u =>
                  simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
                    (ramExec (spec := G_in) P.w P.p_A T_A (nextA u)))
                (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := by
              simpa [restrictAnsAt] using hk0
            have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk0').2 v
            rw [hF0] at hqb; simpa using hqb
          have hSimUnif : fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
                (.inl (c_A.data.regs s)) =
              (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                (.inl (c_A.data.regs s))) :
                OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                  (unifSpec.Range (c_A.data.regs s))) := by
            have h := fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr (W := keyIndSpec S) ansK
              (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl (c_A.data.regs s))))
            simpa [ansK, restrictAnsAt, simMPrimAdv] using h.symm
          rw [hSimUnif]
          have hRHS_unif :
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (((simulateQ (fb3aObsLiftImpl P MP)
                  (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                    ((liftM (OracleSpec.query (spec := unifSpec + W₁) (.inl (c_A.data.regs s))) :
                        OracleComp (unifSpec + W₁) _) >>= fun v =>
                      runRAMHandleLoop (W_chal := W₁) P.w RAMMacros.none P.R₁.handleP
                        (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
                        (decA <$> ramExec (spec := G_in) P.w P.p_A T_A (nextA v)) qFuel1 snap1 >>= fun p =>
                          evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP
                            P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q =>
                          pure (ws₁.cOut.decodeOut q.1)))).run
                  (some (snap2, caps, fuel_bh, c0, c1))) >>= fb3aObsFinComp P S MP) =
              (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                (.inl (c_A.data.regs s))) :
                OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
                  (unifSpec.Range (c_A.data.regs s))) >>= fun v =>
                simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                  (((simulateQ (fb3aObsLiftImpl P MP)
                    (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                      (runRAMHandleLoop (W_chal := W₁) P.w RAMMacros.none P.R₁.handleP
                        (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
                        (decA <$> ramExec (spec := G_in) P.w P.p_A T_A (nextA v)) qFuel1 snap1 >>= fun p =>
                          evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP
                            P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q =>
                          pure (ws₁.cOut.decodeOut q.1)))).run
                    (some (snap2, caps, fuel_bh, c0, c1))) >>= fb3aObsFinComp P S MP) := by
            simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
            change simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                ((fun v => (v, some (snap2, caps, fuel_bh, c0, c1))) <$>
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl (c_A.data.regs s))) :
                    OracleComp (unifSpec + keyIndSpec S) _)) >>= _ = _
            simp only [simulateQ_map, simulateQ_spec_query, restrictAnsAt]
            rfl
          rw [hRHS_unif]
          refine DEqS.bind (DEqS.refl _) fun v => ?_
          obtain ⟨hH', hC', hF', hRel', hpc', ht', htA, hTc'⟩ := hBr v
          exact hndlAdvLoop_deq P G hPt MP hP hSpqr b bK qStart ws₁ S_R1 S_R2 hSR1Le hSR2Le S1
            hDecEncG hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit hLen0Fit
            hTightAns hSlot0 hSlot1 dOut_A hH' hC' (hTotV v) (hKindV v) hF' hFitsS1 hFitsS2 hInv1
            hLoop2 hObs2 hRel' hpc' (fun a ha => hTcL a (hTc' ha)) (by omega)
      | haltExit out_A y c_A_end c_h hExecA hDecY dToH hpcH hRelH hOutEq hAPtrLt htH htcH =>
          obtain ⟨c1_fin0, c_f0, hLoadF0, dAdvH, hpcF0, hc1pc, hc1t, _, hc1r, hMem1F0, hMemOutF0, _,
            hFrF0, _, hTcF0, htF0⟩ :=
            advHaltSeg_det P G (maxTime := maxTime_L) snap1 c_h hpcH hRelH.1
              hRelH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
          rw [hOutEq, hDecY false] at hLoadF0
          obtain ⟨⟨c1_fin0', hLoadF0', hFinH0⟩, hFinCan⟩ := S1.hFin qFuel1 rem snap1 y hInv1
          have hEqF0 : c1_fin0' = c1_fin0 := Option.some.inj (hLoadF0'.symm.trans hLoadF0)
          subst hEqF0
          have hFinH := fb3aRamRunHaltsAt_mono_ans_mem (fun _ => le_rfl)
            (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR1Le) hFinH0
          have hRelF0 : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c1_fin0' c_f0 :=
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
          rw [(dToH.trans dAdvH).ramExec_eq]
          rw [hExecA, map_pure]
          dsimp only [decA, fb3aDecOptBool]
          rw [hDecY dOut_A, fb3aRunRAMHandleLoop_pure, pure_bind]
          dsimp only
          let K_rest_fin : Option (List Bool × RAMCfg P.R₁.r) → OracleComp (unifSpec + W₁) Bool :=
            fun o =>
              (match o with
               | none => pure ([], RAMSnapshot.empty P.R₁.r)
               | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩)) >>= fun q =>
                pure (ws₁.cOut.decodeOut q.1)
          let K_exit_fin : Option (List Bool × RAMCfg P.R₁.r) × FB3AObsState P →
              OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool :=
            fun p =>
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (((simulateQ (fb3aObsLiftImpl P MP)
                  (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (K_rest_fin p.1))).run p.2) >>=
                  fb3aObsFinComp P S MP)
          have hUnfoldFin :
              (evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP P.R₁.tFin snap1
                  (ws₁.cAOut.encode y) >>= fun q => pure (ws₁.cOut.decodeOut q.1)) =
              (ramExec (spec := W₁) P.w P.R₁.finishP P.R₁.tFin c1_fin0' >>= K_rest_fin) := by
            rw [S1.hAOutEnc, fb3aEvalRAMPhase_eq_bind_ramExec hLoadF0', bind_assoc]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
            cases o <;> simp [K_rest_fin]
          rw [hUnfoldFin]
          have hRHS_fin :
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (((simulateQ (fb3aObsLiftImpl P MP)
                  (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                    (ramExec (spec := W₁) P.w P.R₁.finishP P.R₁.tFin c1_fin0' >>= K_rest_fin))).run
                  (some (snap2, caps, fuel_bh, c0, c1))) >>= fb3aObsFinComp P S MP) =
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                ((simulateQ (fb3aObsLiftImpl P MP)
                  (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                    (ramExec (spec := W₁) P.w P.R₁.finishP P.R₁.tFin c1_fin0'))).run
                  (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit_fin := by
            simp only [K_exit_fin, simulateQ_bind, StateT.run_bind, bind_assoc]
          rw [hRHS_fin]
          exact hndlR1Phase_deq P G hPt MP hP hSpqr b bK qStart S_R2 hSR2Le hLen40_R2H hnKiFit
            hLenFit hTightAns hSlot1 (phIdx := 2) (by decide) rfl hLen40_R1F hR1FinP
            (K_exit := K_exit_fin)
            (fun o => by
              dsimp only [K_exit_fin, K_rest_fin]
              cases o <;> (simp [fb3aObsFinComp]; exact DEqS.refl _))
            hFinH (hFinCan c1_fin0' hLoadF0')
            (ramDataFits_ramLoad hFitsS1 hLoadF0) hFitsS2 hLoop2 hObs2 hRelF0
            (by rw [hpcF0, hc1pc, callOff2_zero, Nat.add_zero]) hTcF0'
            (by rw [hc1t]; omega)
            fun out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                hpcEx _ _ hFS2Ex hLoopEx _ hRelEx hOutEq hOutB _ htR1End hfLe
                hT2Le hc2Le hW2Le hCapLe htEx hTcEx _ _ _ => by
              dsimp only [K_exit_fin, K_rest_fin]
              simp only [pure_bind, simulateQ_pure, StateT.run_pure, S1.hOutDec]
              exact hndlR2Fin_roundtrip_obs P G hPt MP hP hSpqr b bK qStart S_R2 hSR2Le hLen40_R2F
                hnKiFit c_ex (decodeOrDefault false out_R1) hpcEx hRelEx.1 hRelEx.2.1 hFS2Ex
                ⟨hRelEx.2.2.2.1, hRelEx.2.2.2.2.1, hRelEx.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.1,
                 hRelEx.2.2.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.2.2.1⟩
                hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.1 hRelEx.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                (by omega) (by rw [hOutEq]) hTcEx hLoopEx (by
                  have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) +
                      fb3aStepGlueBh P.nIO P.nAns1 * f_ex =
                      fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
                  rw [hc1t] at htEx; omega)
      | queryExit gq rem0 ptr len outR outLen k hk c_q hpA hpreA hFitsInA hDecA hGqLen dToQ hpcQ
          hRelQ hUnpQ hLenQ hSrcBank hAOutQ hRetQ htQ htcQ hRetAns =>
          have hRawA := fb3aRamExec_query_raw (spec := G_in) P.w T_A c_A hpA hpreA hFitsInA hDecA
          have hFuelPos : 0 < qFuel1 := by
            have ht0 := hTotBnd
            rw [hRawA, simulateQ_bind, simulateQ_spec_query] at ht0
            simp only [restrictAnsAt, bind_map_left] at ht0
            have hT : liftPred (fun _ : G_in.Domain => true)
                (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0)).Domain) = true := rfl
            rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 ht0).1 with hF | hPos
            · exact False.elim (hF hT)
            · exact hPos
          obtain ⟨qFuel', rfl⟩ : ∃ q', qFuel1 = q' + 1 := ⟨qFuel1 - 1, by omega⟩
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
          have hKindPos : 0 < rem (S1.kindOf gq) := by
            have hk0 := hKindBnd (S1.kindOf gq)
            rw [hRawA, simulateQ_bind, simulateQ_spec_query] at hk0
            simp only [restrictAnsAt, bind_map_left] at hk0
            have hT : liftPred (fun t => decide (S1.kindOf t = S1.kindOf gq))
                (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0)).Domain) = true := by
              simp [liftPred]
            rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk0).1 with hF | hPos
            · exact False.elim (hF hT)
            · exact hPos
          let rem' := Function.update rem (S1.kindOf gq) (rem (S1.kindOf gq) - 1)
          have hSumDec := fb3aSumUpdate_add rem S1.stepMax (S1.kindOf gq) hKindPos
          have hStepMaxLe := S1.hStepLe gq hGqLen
          obtain ⟨⟨c1_load', hLoad1', hHdlH0⟩, hHdlCan⟩ := S1.hHandle qFuel' rem snap1 gq hInv1 hKindPos hGqLen
          have hEq1 : c1_load' = c1_load := Option.some.inj (hLoad1'.symm.trans hLoad1)
          subst hEq1
          let tH_R1 := stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game gq
          have hHdlH := fb3aRamRunHaltsAt_mono_ans_mem (fun _ => le_rfl)
            (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR1Le) hHdlH0
          have hRelH0 : FB3AR1Rel P c_R1_mp snap2 caps fuel_bh c0 c1 c1_load' c_h0 :=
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
          rw [(dToQ.trans dAdvQ).ramExec_eq]
          let contA : G_in.Range gq → OracleComp (unifSpec + G_in) Bool := fun a =>
            decA <$>
              (let bits := BitCodec.encode (⟨gq, a⟩ : Σ q' : G_in.Domain, G_in.Range q')
               let ws := packBits P.w bits
               let nw := wordsFor P.w (c_A.data.regs len)
               if Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧
                  c_A.time + 1 + nw + ws.length ≤ T_A then
                 ramExec (spec := G_in) P.w P.p_A T_A
                   { pc := c_A.pc + 1
                     data := ⟨Function.update c_A.data.regs outLen bits.length,
                       writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
                     time := c_A.time + 1 + nw + ws.length
                     queries := c_A.queries + 1
                     touched := c_A.touched ∪
                       Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw) ∪
                       Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
               else pure none)
          let K_rest_q : Option (List Bool × RAMCfg P.R₁.r) → OracleComp (unifSpec + W₁) Bool :=
            fun o =>
              let (outBits, snap1') :=
                match o with
                | none => ([], RAMSnapshot.empty P.R₁.r)
                | some (out, c') => (out, ⟨c'.data, c'.touched⟩)
              runRAMHandleLoop (W_chal := W₁) P.w RAMMacros.none P.R₁.handleP
                (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
                (contA (ws₁.game.decR gq outBits)) qFuel' snap1' >>= fun p =>
                  evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP
                    P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q =>
                  pure (ws₁.cOut.decodeOut q.1)
          let K_exit_q : Option (List Bool × RAMCfg P.R₁.r) × FB3AObsState P →
              OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool :=
            fun p =>
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (((simulateQ (fb3aObsLiftImpl P MP)
                  (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (K_rest_q p.1))).run p.2) >>=
                  fb3aObsFinComp P S MP)
          have hUnfold :
              (runRAMHandleLoop (W_chal := W₁) P.w RAMMacros.none P.R₁.handleP
                (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
                (decA <$> ramExec (spec := G_in) P.w P.p_A T_A c_A) (qFuel' + 1) snap1 >>= fun p =>
                  evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP
                    P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q =>
                  pure (ws₁.cOut.decodeOut q.1)) =
              (ramExec (spec := W₁) P.w P.R₁.handleP tH_R1 c1_load' >>= K_rest_q) := by
            rw [hRawA, map_bind, fb3aRunRAMHandleLoop_query_inr_succ, S1.hEncQ,
              fb3aEvalRAMPhase_eq_bind_ramExec hLoad1', bind_assoc, bind_assoc]
            dsimp only [tH_R1]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
            cases o <;> simp [K_rest_q, contA]
          rw [hUnfold]
          have hRHS_q :
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (((simulateQ (fb3aObsLiftImpl P MP)
                  (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                    (ramExec (spec := W₁) P.w P.R₁.handleP tH_R1 c1_load' >>= K_rest_q))).run
                  (some (snap2, caps, fuel_bh, c0, c1))) >>= fb3aObsFinComp P S MP) =
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                ((simulateQ (fb3aObsLiftImpl P MP)
                  (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                    (ramExec (spec := W₁) P.w P.R₁.handleP tH_R1 c1_load'))).run
                  (some (snap2, caps, fuel_bh, c0, c1))) >>= K_exit_q := by
            simp only [K_exit_q, simulateQ_bind, StateT.run_bind, bind_assoc]
          rw [hRHS_q]
          exact hndlR1Phase_deq P G hPt MP hP hSpqr b bK qStart S_R2 hSR2Le hLen40_R2H hnKiFit
            hLenFit hTightAns hSlot1 (phIdx := 1) (by decide) rfl hLen40_R1H hR1HdlP
            (K_exit := K_exit_q)
            (fun o => by
              dsimp only [K_exit_q]
              rw [simulateQ_bind]
              exact hndlObsLift_none_deq P MP ansK _ fun r => by simp [fb3aObsFinComp]; exact DEqS.refl _)
            hHdlH (hHdlCan c1_load' hLoad1')
            (ramDataFits_ramLoad hFitsS1 hLoad1) hFitsS2 hLoop2 hObs2 hRelH0
            (by rw [hpcH0, hc1pc, callOff2_zero, Nat.add_zero]) hTcH0'
            (by rw [hc1t]; omega)
            fun out_R1 c_R1_end c_ex s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
                hpcEx hPostEx hFR1End hFS2Ex hLoopEx hObsEx hRelEx hOutEq hOutB _
                htR1End hfLe hT2Le hc2Le hW2Le hCapLe htEx hTcEx hMemLoEx hSlot0Ex hPresEx => by
              have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (fuel_bh - f_ex) +
                  fb3aStepGlueBh P.nIO P.nAns1 * f_ex =
                  fb3aStepGlueBh P.nIO P.nAns1 * fuel_bh := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
              have hOLeq : c_ex.data.regs regALen = out_R1.length := by
                have h := unpackWords_length (w := P.w) (by have := G.hw_lo; omega) c_ex.data.mem
                  (c_ex.data.regs regAPtr) (c_ex.data.regs regALen)
                rw [hOutEq] at h; exact h.symm
              have hOutLe : out_R1.length ≤ P.nAns0 := hPostEx.1
              have hNotGt : ¬ (min P.nAns0 (2 ^ P.w - 1) < c_ex.data.regs regALen) := by
                have := Nat.two_pow_pos P.w
                rw [Nat.min_eq_left (by omega)]; omega
              let ans := ws₁.game.decR gq out_R1
              have hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ out_R1 := hPostEx.2.1.symm
              obtain ⟨hF1A, hF2A, htANext, hDstBankA, hHA', hCA', hFA', hDispFn⟩ :=
                hRetAns ans out_R1 hEnc hOutLe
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
              simp only [hNotGt, ↓reduceIte] at hRet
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
                hDispFn c_R1_mp ⟨c_R1_end.data, c_R1_end.touched⟩ s2_ex cap_ex f_ex c0_ex c1_ex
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
              rw [(dRet.trans dBin).ramExec_eq]
              have hShortAns : ShortAnsAt G_in (fun _ => P.nAns0) gq ans := by
                change (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ≤
                  (BitCodec.encode gq).length + P.nAns0
                rw [hEnc]; simp; omega
              have hCondA : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q')).length ∧
                  Fits P.w (c_A.data.regs outR +
                    (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) ∧
                  c_A.time + 1 + wordsFor P.w (c_A.data.regs len) +
                    (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length ≤ T_A :=
                ⟨hF1A, hF2A, htANext.2⟩
              let c_A_next : RAMCfg P.r_A :=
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
                      (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G_in.Range q'))).length) }
              have hContAEq : contA ans = decA <$> ramExec (spec := G_in) P.w P.p_A T_A c_A_next := by
                dsimp only [contA, c_A_next]; simp only [hCondA, and_self, ↓reduceIte]
              dsimp only [K_exit_q, K_rest_q]
              rw [hContAEq]
              have hTotNext : IsQueryBoundP
                  (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
                    (ramExec (spec := G_in) P.w P.p_A T_A c_A_next))
                  (fun t => liftPred (fun _ => true) t = true) qFuel' := by
                have ht0 := hTotBnd
                rw [hRawA, simulateQ_bind, simulateQ_spec_query] at ht0
                simp only [restrictAnsAt, bind_map_left] at ht0
                have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 ht0).2 ⟨ans, hShortAns⟩
                have hT : liftPred (fun _ : G_in.Domain => true)
                    (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0)).Domain) = true := rfl
                rw [hT] at hqb; simp only [hCondA, and_self, ↓reduceIte] at hqb; simpa [c_A_next] using hqb
              have hKindNext : ∀ k' : Fin S1.K, IsQueryBoundP
                  (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
                    (ramExec (spec := G_in) P.w P.p_A T_A c_A_next))
                  (fun t => liftPred (fun q' => decide (S1.kindOf q' = k')) t = true) (rem' k') := by
                intro k'
                have hk0 := hKindBnd k'
                rw [hRawA, simulateQ_bind, simulateQ_spec_query] at hk0
                simp only [restrictAnsAt, bind_map_left] at hk0
                have hqb := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk0).2 ⟨ans, hShortAns⟩
                simp only [hCondA, and_self, ↓reduceIte] at hqb
                dsimp only [rem']
                by_cases hEqK : k' = S1.kindOf gq
                · subst hEqK; rw [Function.update_self]
                  have hT : liftPred (fun q' => decide (S1.kindOf q' = S1.kindOf gq))
                      (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0)).Domain) = true := by
                    simp [liftPred]
                  rw [hT] at hqb; simpa [c_A_next] using hqb
                · rw [Function.update_of_ne hEqK]
                  have hF : liftPred (fun q' => decide (S1.kindOf q' = k'))
                      (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => P.nAns0)).Domain) = false := by
                    simp [liftPred, Ne.symm hEqK]
                  rw [hF] at hqb; simpa [c_A_next] using hqb
              exact hndlAdvLoop_deq P G hPt MP hP hSpqr b bK qStart ws₁ S_R1 S_R2 hSR1Le hSR2Le
                S1 hDecEncG hLenA hLen40_R1H hLen40_R1F hLen40_R2H hLen40_R2F hnKiFit hLenFit
                hLen0Fit hTightAns hSlot0 hSlot1 dOut_A hHA' hCA' hTotNext hKindNext hFA' hFR1End
                hFS2Ex hPostEx.2.2 hLoopEx hObsEx hRelN hpcN
                (fun a ha => (hTcDisp a (htcN ▸ ha)).elim (hTcEx a) id)
                (by dsimp only [rem', c_A_next]; rw [hc1t] at htEx; omega)

set_option maxHeartbeats 1600000 in
/-- Whole-program `SafeFrom` certificate for `P.prog` under HNDL budgets (`MPrimGA`-free Stage 1). -/
theorem hndlProg_safe {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (b bK : QueryBudget) (qStart : ℕ)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ hndlKeyIndAnsChal S bK kq)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : HndlFB3AStage1Spec S ℓ Pt b qStart P.w P.n0 P.nAns0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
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
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1)
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    (hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    (hCapsFit : P.qFuel1 < 2 ^ P.w ∧ P.c_R1_cap < 2 ^ P.w ∧ P.c_R2_cap < 2 ^ P.w ∧
      P.q_ro_cap < 2 ^ P.w ∧ P.q_send_cap < 2 ^ P.w ∧ P.q_recv_cap < 2 ^ P.w ∧
      P.q_on_cap < 2 ^ P.w ∧ P.q_tot_cap < 2 ^ P.w ∧ P.qTot_bh_cap < 2 ^ P.w ∧
      P.cnt0_cap < 2 ^ P.w ∧ P.cnt1_cap < 2 ^ P.w)
    {T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : HndlKindChainWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO P.qTot_bh_cap
      P.cnt0_cap P.cnt1_cap S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    {c_A0 : RAMCfg P.r_A}
    (hLoadA0 : ramLoad P.w (RAMSnapshot.empty P.r_A) (BitCodec.encode ()) = some c_A0)
    (hHaltsA0 : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A (fun _ => P.nAns0)
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) T_A c_A0)
    (hCanonA0 : ramCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A (fun _ => P.nAns0) T_A c_A0)
    (hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ maxTime_L)
    {c₀ : RAMCfg P.regs}
    (hLoad₀ : ramLoad P.w (RAMSnapshot.empty P.regs) (BitCodec.encode ()) = some c₀) :
    SafeFrom P (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
      maxTime_L W_R2_tot c₀ := by
  have hwLo := G.hw_lo
  have hBkGe := G.bank_ge_32
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK q ≤
        ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (mp | kq)
    · exact le_rfl
    · exact hAnsKLe kq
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
  obtain ⟨tI, cI, wI, _, htILe, hcILe, hwILe, ⟨c_R2_0, hLoad20, hHI2⟩, hCan2, hCnt2, hWds2⟩ := hKindChain
  obtain ⟨c_R2_0', hLoad20', hc20pc, hc20t, _, _, hc20r, hc20m⟩ :=
    fb3aRamLoad_unit_empty (r := P.R₂.r) (w := P.w) (by omega)
  have hEq20 : c_R2_0' = c_R2_0 := Option.some.inj (hLoad20'.symm.trans hLoad20)
  subst hEq20
  let caps₀ : SixCaps := (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
  have hRel20 : FB3AR2Rel P caps₀ c_R2_0' c_boot :=
    ⟨hSysB, hFitsB, hBankB, hCap2B, hCapRoB, hCapSdB, hCapRcB, hCapOnB, hCapTotB,
     fun i => (hEmb2B i).trans (hc20r i).symm,
     fun u _ => by rw [hmemB, hc20m]⟩
  obtain ⟨_, _, _, _, hR2InitP, _, _, hR1InitP, _⟩ := P.prog_segments
  refine SafeFrom.of_detNonQuery dBoot ?_
  have hWsplit : W_R2_tot = (W_R2_tot - wI) + wI := by omega
  rw [hWsplit]
  exact fb3aR2Phase_safe P G (phIdx := 0) (by decide) rfl hLen40_R2.1 hnKiFit hR2InitP
    (fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHI2)
    (fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCan2 c_R2_0' hLoad20))
    (fb3aRamMPrimCountAt_mono_ans hAnsLe (hndlRamMPrimCountAt_to_modelAdvKLink (hCnt2 c_R2_0' hLoad20)))
    (fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWds2 c_R2_0' hLoad20))
    (ramDataFits_ramLoad (ramDataFits_empty P.w P.R₂.r) hLoad20)
    hRel20 (by rw [hpcB, hc20pc, relocR2Off_zero, Nat.add_zero])
    (fun a ha => by rw [htcB] at ha; simp at ha; subst ha; omega)
    (by dsimp only [caps₀]; rw [hc20t, htB]; omega)
    fun _ c_R2_end c_r1_0 caps₁ c_mp_ex w_mp_ex hpcR10 hLoop2_0 hFS2_0 hRel2_0 _ _ _ _ hCap1Le htR10 hTcR10
        hMemOutR10 hPresR10 => by
      obtain ⟨c_R1_0, hLoad10, hc10pc, hc10t, _, _, hc10r, hc10m⟩ :=
        fb3aRamLoad_unit_empty (r := P.R₁.r) (w := P.w) (by omega)
      obtain ⟨c_R1_0', hLoad10', hR1InitH0⟩ := S1.hInitHalts
      have hEq10 : c_R1_0' = c_R1_0 := Option.some.inj (hLoad10'.symm.trans hLoad10)
      subst hEq10
      have hR1InitH := fb3aRamRunHaltsAt_mono_ans_mem (fun _ => le_rfl)
        (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR1Le) hR1InitH0
      have hRel10 : FB3AR1Rel P P.c_R1_cap ⟨c_R2_end.data, c_R2_end.touched⟩ caps₁
          P.qTot_bh_cap P.cnt0_cap P.cnt1_cap c_R1_0' c_r1_0 :=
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
      refine SafeFrom.mono_words (W₁ := 0 + (W_R2_tot - wI)) ?_ (by omega)
      exact hndlR1Phase_safe P G b bK qStart ansK hAnsKLe S_R2 hSR2Le hLen40_R2.2.1 hnKiFit
        hLenFit hTightAns hSlot1 (phIdx := 0) (by decide) rfl hLen40_R1.1 hR1InitP hR1InitH
        (S1.hInitCanon c_R1_0' hLoad10') (ramDataFits_ramLoad (ramDataFits_empty P.w P.R₁.r) hLoad10)
        hFS2_0 hLoop2_0 hRel10 (by rw [hpcR10, hc10pc, callOff2_zero, Nat.add_zero]) hTcR10
        (by dsimp only [caps₀] at htR10 hCap1Le; rw [hc20t, htB] at htR10; rw [hc10t]; omega)
        fun _ c_R1_end c_adv0 s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
            hpcAdv0 hPost1_0 hFS1_0 hFS2_1 hLoop2_1 hRel1_1 _ _ _ htR1End hfLe
            hT2Le hc2Le hW2Le hCap2Le htAdv0 hTcAdv0 hMemLoAdv0 _ hPresAdv0 => by
          obtain ⟨c_A0', hLoadA0', hcA0pc, hcA0t, _, _, hcA0r, hcA0m⟩ :=
            fb3aRamLoad_unit_empty (r := P.r_A) (w := P.w) (by omega)
          have hEqA0 : c_A0' = c_A0 := Option.some.inj (hLoadA0'.symm.trans hLoadA0)
          subst hEqA0
          have hRelAdv0 : FB3AAdvRel P P.c_R1_cap ⟨c_R1_end.data, c_R1_end.touched⟩ s2_ex cap_ex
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
          rw [show 0 + W_ex = W_ex by omega]
          exact hndlAdvLoop_safe P G b bK qStart ansK hAnsKLe ws₁ S_R1 S_R2 hSR1Le hSR2Le S1
            hDecEncG hLenA hLen40_R1.2.1 hLen40_R1.2.2 hLen40_R2.2.1 hLen40_R2.2.2 hnKiFit hLenFit
            hLen0Fit hTightAns hSlot0 hSlot1 hHaltsA0 hCanonA0 hKindBnd0
            (ramDataFits_ramLoad (ramDataFits_empty P.w P.r_A) hLoadA0) hFS1_0 hFS2_1
            hPost1_0 hLoop2_1 hRelAdv0 (by rw [hpcAdv0, hcA0pc, Nat.add_zero]) hTcAdv0
            (by
              have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (P.qTot_bh_cap - f_ex) +
                  fb3aStepGlueBh P.nIO P.nAns1 * f_ex =
                  fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
              dsimp only [caps₀] at htR10 hCap1Le
              rw [hc10t] at htAdv0; rw [hc20t, htB] at htR10; rw [hcA0t]; omega)

set_option maxHeartbeats 1600000 in
/-- Whole-program observational `deqOnAnsAt (hndlKeyIndAnsBudget S bK)` theorem for `P.prog`. -/
theorem hndlProg_obs_deq {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (b bK : QueryBudget) (qStart : ℕ)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : HndlFB3AStage1Spec S ℓ Pt b qStart P.w P.n0 P.nAns0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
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
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1)
    (hSlot0 : wordsFor P.w P.n0 + 1 ≤ P.slotWords)
    (hSlot1 : wordsFor P.w (P.nIO + P.nAns1) + 1 ≤ P.slotWords)
    (hCapsFit : P.qFuel1 < 2 ^ P.w ∧ P.c_R1_cap < 2 ^ P.w ∧ P.c_R2_cap < 2 ^ P.w ∧
      P.q_ro_cap < 2 ^ P.w ∧ P.q_send_cap < 2 ^ P.w ∧ P.q_recv_cap < 2 ^ P.w ∧
      P.q_on_cap < 2 ^ P.w ∧ P.q_tot_cap < 2 ^ P.w ∧ P.qTot_bh_cap < 2 ^ P.w ∧
      P.cnt0_cap < 2 ^ P.w ∧ P.cnt1_cap < 2 ^ P.w)
    (dOut_A : Bool)
    {T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : HndlKindChainWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO P.qTot_bh_cap
      P.cnt0_cap P.cnt1_cap S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    (hObsChain : HndlKindObsChain S ℓ MP b bK qStart P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      P.R₂)
    {c_A0 : RAMCfg P.r_A}
    (hLoadA0 : ramLoad P.w (RAMSnapshot.empty P.r_A) (BitCodec.encode ()) = some c_A0)
    (hHaltsA0 : ramRunHaltsAt G_in P.w P.p_A T_A Q_A S_A (fun _ => P.nAns0)
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) T_A c_A0)
    (hCanonA0 : ramCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A (fun _ => P.nAns0) T_A c_A0)
    (hTotBnd0 : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun _ => true) t = true) P.qFuel1)
    (hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ maxTime_L) :
    let A_ram : Unit → OracleComp (unifSpec + G_in) Bool :=
      fun _ => evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()
    let B₁ : OracleComp (unifSpec + BhGA S ℓ) Bool :=
      simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1)
    deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (evalOracleRAM P.w RAMMacros.none P.prog false maxTime_L ()))
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B₁).run st₀) >>= fb3aObsFinComp P S MP) := by
  intro A_ram B₁
  let W₁ := MPrimGA ℓ Pt + BhGA S ℓ
  let ansK := hndlKeyIndAnsBudget S bK
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
    ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
  have hwLo := G.hw_lo
  have hBkGe := G.bank_ge_32
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (mp | kq)
    · exact le_rfl
    · exact hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S bK kq
  obtain ⟨c₀, hLoad₀, _, _, _, _, _, _⟩ :=
    fb3aRamLoad_unit_empty (r := P.regs) (w := P.w) (by omega)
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
  unfold deqOnAnsAt
  rw [fb3aEvalOracleRAM_eq_map_ramExec hLoad₀,
    fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK,
    dBoot.ramExec_eq]
  obtain ⟨tI, cI, wI, htIDecl, htILe, hcILe, hwILe, ⟨c_R2_0, hLoad20, hHI2⟩, hCan2, hCnt2, hWds2⟩ :=
    hKindChain
  obtain ⟨c_R2_0', hLoad20', hc20pc, hc20t, _, _, hc20r, hc20m⟩ :=
    fb3aRamLoad_unit_empty (r := P.R₂.r) (w := P.w) (by omega)
  have hEq20 : c_R2_0' = c_R2_0 := Option.some.inj (hLoad20'.symm.trans hLoad20)
  subst hEq20
  let caps₀ : SixCaps := (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
  have hRel20 : FB3AR2Rel P caps₀ c_R2_0' c_boot :=
    ⟨hSysB, hFitsB, hBankB, hCap2B, hCapRoB, hCapSdB, hCapRcB, hCapOnB, hCapTotB,
     fun i => (hEmb2B i).trans (hc20r i).symm,
     fun u _ => by rw [hmemB, hc20m]⟩
  have hHI2_ansB := fb3aRamRunHaltsAt_mono_ans_mem hAnsLe
    (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHI2
  obtain ⟨_, _, _, _, hR2InitP, _, _, hR1InitP, _⟩ := P.prog_segments
  unfold fb3aObsInitComp
  rw [simulateQ_bind, simulateQ_bind,
    fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps₀,
    fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2_ansB,
    runRestrictedSixCaps_map]
  conv_rhs => rw [simulateQ_map, bind_map_left]
  let F_init : List Bool → RAMSnapshot P.R₂.r → SixCaps →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool :=
    fun _ snap2 caps₁ =>
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (((simulateQ (fb3aObsLiftImpl P MP) B₁).run
          (some (snap2, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap))) >>= fb3aObsFinComp P S MP)
  have hPhase2Deq :
      DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
        (simulateQ simS
          (decodeExecBool <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_boot)))
        (simulateQ simS
          (runRestrictedSixCaps P.n_ki
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.initP tI c_R2_0'))
            caps₀) >>= fun o =>
          match o with
          | none => pure false
          | some (some (out_R, c_R_end), caps₁) =>
              F_init out_R ⟨c_R_end.data, c_R_end.touched⟩ caps₁
          | some (none, _) => pure false) := by
    exact fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 0) (by decide) rfl hLen40_R2.1
      hnKiFit hR2InitP (maxTime_L := maxTime_L) (F_cont := F_init) hHI2_ansB
      (fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCan2 c_R2_0' hLoad20))
      (fb3aRamMPrimCountAt_mono_ans hAnsLe (hndlRamMPrimCountAt_to_modelAdvKLink (hCnt2 c_R2_0' hLoad20)))
      (fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWds2 c_R2_0' hLoad20))
      (ramDataFits_ramLoad (ramDataFits_empty P.w P.R₂.r) hLoad20)
      hRel20 (by rw [hpcB, hc20pc, relocR2Off_zero, Nat.add_zero])
      (fun a ha => by rw [htcB] at ha; simp at ha; subst ha; omega)
      (by dsimp only [caps₀]; rw [hc20t, htB]; omega)
      fun out_R2 c_R2_end c_r1_0 caps₁ hMemS hpcR10 hLoop2_0 hFS2_0 hRel2_0 _ _ hCap1Le htR10
          hTcR10 hMemOutR10 hPresR10 => by
        have hMemCap :
            some ((out_R2, (⟨c_R2_end.data, c_R2_end.touched⟩ : RAMSnapshot P.R₂.r)), caps₁) ∈
              support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (fb3aRunPhaseCapMP P.n_ki MP
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
                    P.R₂.initP P.R₂.tInit (RAMSnapshot.empty P.R₂.r) (BitCodec.encode ())) caps₀)) := by
          rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps₀,
            fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad20 htIDecl hHI2_ansB,
            runRestrictedSixCaps_map, simulateQ_map, support_map, Set.mem_image]
          exact ⟨some (some (out_R2, c_R2_end), caps₁), hMemS, rfl⟩
        have hObs2_0 : HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ P.qTot_bh_cap P.cnt0_cap
            P.cnt1_cap ⟨c_R2_end.data, c_R2_end.touched⟩ :=
          hObsChain _ (fb3aSupport_runPhaseCapMP_subset P.n_ki MP ansK _ _ hMemCap)
        obtain ⟨c_R1_0, hLoad10, hc10pc, hc10t, _, _, hc10r, hc10m⟩ :=
          fb3aRamLoad_unit_empty (r := P.R₁.r) (w := P.w) (by omega)
        obtain ⟨c_R1_0', hLoad10', hR1InitH0⟩ := S1.hInitHalts
        have hEq10 : c_R1_0' = c_R1_0 := Option.some.inj (hLoad10'.symm.trans hLoad10)
        subst hEq10
        have hR1InitH := fb3aRamRunHaltsAt_mono_ans_mem (fun _ => le_rfl)
          (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR1Le) hR1InitH0
        have hRel10 : FB3AR1Rel P P.c_R1_cap ⟨c_R2_end.data, c_R2_end.touched⟩ caps₁
            P.qTot_bh_cap P.cnt0_cap P.cnt1_cap c_R1_0' c_r1_0 :=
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
        let decA : Option (List Bool × RAMCfg P.r_A) → Bool := fb3aDecOptBool dOut_A
        let K_rest_init : Option (List Bool × RAMCfg P.R₁.r) → OracleComp (unifSpec + W₁) Bool :=
          fun o =>
            let snap1 := match o with
              | none => RAMSnapshot.empty P.R₁.r
              | some (_, c') => ⟨c'.data, c'.touched⟩
            runRAMHandleLoop (W_chal := W₁) P.w RAMMacros.none P.R₁.handleP
              (stepFuel P.w P.R₁.tStep P.R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
              (decA <$> ramExec (spec := G_in) P.w P.p_A T_A c_A0) P.qFuel1 snap1 >>= fun p =>
                evalRAMPhase (spec := W₁) P.w RAMMacros.none P.R₁.finishP
                  P.R₁.tFin p.2 (ws₁.cAOut.encode p.1) >>= fun q =>
                pure (ws₁.cOut.decodeOut q.1)
        let K_exit_init : Option (List Bool × RAMCfg P.R₁.r) × FB3AObsState P →
            OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool :=
          fun p =>
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              (((simulateQ (fb3aObsLiftImpl P MP)
                (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (K_rest_init p.1))).run p.2) >>=
                fb3aObsFinComp P S MP)
        have hKernEq : P.R₁.evalKernel P.w RAMMacros.none ws₁ A_ram () P.qFuel1 =
            (ramExec (spec := W₁) P.w P.R₁.initP P.R₁.tInit c_R1_0' >>= K_rest_init) := by
          unfold OracleRAMTransducer.evalKernel
          have hInEq : ws₁.cIn.encode () = BitCodec.encode () := S1.hInEnc
          rw [hInEq, fb3aEvalRAMPhase_eq_bind_ramExec hLoad10', bind_assoc]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
          cases o with
          | none =>
              dsimp only [K_rest_init, A_ram, decA]
              rw [pure_bind, fb3aEvalOracleRAM_eq_map_ramExec hLoadA0]
          | some p =>
              rcases p with ⟨out, c'⟩
              dsimp only [K_rest_init, A_ram, decA]
              rw [pure_bind, fb3aEvalOracleRAM_eq_map_ramExec hLoadA0]
        dsimp only [F_init, B₁]
        rw [hKernEq]
        have hRHS_init :
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              (((simulateQ (fb3aObsLiftImpl P MP)
                (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                  (ramExec (spec := W₁) P.w P.R₁.initP P.R₁.tInit c_R1_0' >>= K_rest_init))).run
                (some (⟨c_R2_end.data, c_R2_end.touched⟩, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap))) >>=
                fb3aObsFinComp P S MP) =
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              ((simulateQ (fb3aObsLiftImpl P MP)
                (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                  (ramExec (spec := W₁) P.w P.R₁.initP P.R₁.tInit c_R1_0'))).run
                (some (⟨c_R2_end.data, c_R2_end.touched⟩, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap))) >>=
              K_exit_init := by
          simp only [K_exit_init, simulateQ_bind, StateT.run_bind, bind_assoc]
        rw [hRHS_init]
        exact hndlR1Phase_deq P G hPt MP hP hSpqr b bK qStart S_R2 hSR2Le hLen40_R2.2.1 hnKiFit
          hLenFit hTightAns hSlot1 (phIdx := 0) (by decide) rfl hLen40_R1.1 hR1InitP
          (K_exit := K_exit_init)
          (fun o => by
            dsimp only [K_exit_init]
            rw [simulateQ_bind]
            exact hndlObsLift_none_deq P MP ansK _ fun r => by simp [fb3aObsFinComp]; exact DEqS.refl _)
          hR1InitH (S1.hInitCanon c_R1_0' hLoad10')
          (ramDataFits_ramLoad (ramDataFits_empty P.w P.R₁.r) hLoad10) hFS2_0 hLoop2_0 hObs2_0
          hRel10 (by rw [hpcR10, hc10pc, callOff2_zero, Nat.add_zero]) hTcR10
          (by dsimp only [caps₀] at htR10 hCap1Le; rw [hc20t, htB] at htR10; rw [hc10t]; omega)
          fun out_R1 c_R1_end c_adv0 s2_ex cap_ex f_ex c0_ex c1_ex T_ex c_ex2 W_ex
              hpcAdv0 hPost1_0 hFS1_0 hFS2_1 hLoop2_1 hObs2_1 hRel1_1 _ _ _ htR1End
              hfLe hT2Le hc2Le hW2Le hCap2Le htAdv0 hTcAdv0 hMemLoAdv0 _ hPresAdv0 => by
            obtain ⟨c_A0', hLoadA0', hcA0pc, hcA0t, _, _, hcA0r, hcA0m⟩ :=
              fb3aRamLoad_unit_empty (r := P.r_A) (w := P.w) (by omega)
            have hEqA0 : c_A0' = c_A0 := Option.some.inj (hLoadA0'.symm.trans hLoadA0)
            subst hEqA0
            have hRelAdv0 : FB3AAdvRel P P.c_R1_cap ⟨c_R1_end.data, c_R1_end.touched⟩ s2_ex cap_ex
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
            exact hndlAdvLoop_deq P G hPt MP hP hSpqr b bK qStart ws₁ S_R1 S_R2 hSR1Le hSR2Le S1
              hDecEncG hLenA hLen40_R1.2.1 hLen40_R1.2.2 hLen40_R2.2.1 hLen40_R2.2.2 hnKiFit
              hLenFit hLen0Fit hTightAns hSlot0 hSlot1 dOut_A hHaltsA0 hCanonA0 hTotBnd0 hKindBnd0
              (ramDataFits_ramLoad (ramDataFits_empty P.w P.r_A) hLoadA0) hFS1_0 hFS2_1
              hPost1_0 hLoop2_1 hObs2_1 hRelAdv0
              (by rw [hpcAdv0, hcA0pc, Nat.add_zero]) hTcAdv0
              (by
                have hSubBh : fb3aStepGlueBh P.nIO P.nAns1 * (P.qTot_bh_cap - f_ex) +
                    fb3aStepGlueBh P.nIO P.nAns1 * f_ex =
                    fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap := by
                  rw [← Nat.mul_add, Nat.sub_add_cancel hfLe]
                dsimp only [caps₀] at htR10 hCap1Le
                rw [hc10t] at htAdv0; rw [hc20t, htB] at htR10; rw [hcA0t]; omega)
  have hDecExecEq : fb3aDecOptBool (r := P.regs) false = decodeExecBool :=
    funext fun o => by cases o <;> rfl
  conv_lhs => rw [hDecExecEq, simulateQ_map]
  conv_rhs => rw [bind_assoc]
  exact hPhase2Deq.trans (fb3aDeqS_bind_of_mem_support _ fun o ho => by
    cases o with
    | none =>
        simp only [Option.map_none, simulateQ_pure, pure_bind]
        rw [simulateQ_bind]
        exact hndlObsLift_none_deq P MP ansK _ fun r => by simp [fb3aObsFinComp]; exact DEqS.refl _
    | some p =>
        rcases p with ⟨o_ex, caps₁⟩
        cases o_ex with
        | none =>
            exfalso
            have hSub := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset
              _ _ ho
            exact fb3aNone_not_mem_support_ramExec_of_halts hHI2_ansB
              (fb3aSupport_runRestrictedSixCaps_fst P.n_ki _ caps₀ hSub)
        | some oc =>
            rcases oc with ⟨out_R, c_R_end⟩
            dsimp only [Option.map, F_init]
            simp only [simulateQ_pure, pure_bind]
            exact DEqS.refl _)

end AdvLoopAndProg

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRamExec
