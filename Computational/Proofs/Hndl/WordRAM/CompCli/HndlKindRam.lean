/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import KeyInd1KeyHndlAdvantage, bhHndlKindRedWithSessionTracked, guardPostCorrCli appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound, hndlKeyIndAnsBudget appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import KeyIndHndlMPrimRAMWithinWords, KeyIndHndlMPrimRAMWithin, InSecKeyInd1KeyHndlMPrim appear in public signatures
public import Computational.Proofs.LibsignalCli.MainHaltedDefs -- proof-setup: allow-public-import kemFailCoreTracker appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import cliDslBA_hop1 appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import deqOnAnsAt appears in public signatures

import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.Hndl.CompCli.HndlOomHopA
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRamExec
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrap
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3Abort
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue
import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Bank-`0..3` HNDL Handshake (`bhHndlKindRedWithSessionTracked`) Word-RAM Linker (`HndlKindRam`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only, read-only reuse of existing `WordRAM/`).

Links `A` (Bank 0) + `hndlHop1Transducer` (Bank 1, `MPrimGA`-free, `.revealDhSecrets`-enabled,
`SM.corr`-stripped, `relocTransducer1BitsTight ≤ 129_000_000`) + `hndlKindWrapTransducer`
(Bank 2, `.revealDhSecrets`-forwarding, `relocTransducer1BitsTight ≤ 341_000_000`) via
`HndlKindRamExec.{hndlProg_safe, hndlProg_obs_deq}` into a single flat native Word-RAM
`BoundedAdv (KeyIndAdversary S) b_ki`:
- **`flatLink_cli_hndl_keyInd_raw`**: produces `(T_exec, c_exec, W_exec, advK_ram)` with
  * exact raw advice cap **`512 * D_A + 470_200_000`** bits and clean power-of-2 cap
    **`ramLinkFactor * D_A + 2 ^ 29`** (`64 MiB`, adversary exponent **1**),
  * split-aware time slack `T_exec + 64 * c_exec + 12 * W_exec ≤ cliTimeKi S ℓ qep b qStart qs T_A n_h`,
  * `KeyIndHndlMPrimRAMWithinWords` + `KeyIndHndlMPrimRAMWithin`,
  * `deqOnAnsAt (hndlKeyIndAnsBudget S b_ki)` and exact `KeyInd1KeyHndlAdvantage` equality to
    `bhHndlKindRedWithSessionTracked (kemFailCoreTracker ...) P realPEParams.C realPEParams.Q.K qep ... B_A`,
  * `InSecKeyInd1KeyHndlMPrim` upper bounds at both raw and `2 ^ 29` caps!
- **`flatLink_cli_hndl_keyInd`**: clean headline corollary bounding `KeyInd1KeyHndlAdvantage` by
  `InSecKeyInd1KeyHndlMPrim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRam

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinAns
  OracleRAMTransducer RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow ShortAnsAt
  TransducerWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLinkFactor ramLoad ramProgramBits
  ramRunHaltsAt ramStep ramStepWithin ramTime ramTime0 ramTimeK ramQueryIOK restrictAnsAt
  runRAMHandleLoop stepFuel supportAnsAt unpackWords wordsFor)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (GhostState)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery
  KeyIndResponse QueryBounded QueryBudget Setup isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery
  isKeyIndRoQuery isKeyIndSendQuery keyIndSpec primImpl)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  UnreachedPqxdhPrimitives bhKindCounts bhQueryKind cliGameAdversaryReassoc keyIndReductionBudget
  modelPrims)
open CryptoVerification.E2E.RAM (BhG adapterWire bhGame kindWire modelRAMTime modelRAMTimeByKind)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  cliAddrBudget cliAdvKMPrimCap cliModelPrimsA cliTimeKi cliWireMin modelAdvKMPrimCap
  modelStepCostMin mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (HaltedTargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.Hndl.CompCli.Defs (KeyInd1KeyHndlAdvantage
  bhHndlKindRedWithSessionTracked guardPostCorrCli guardPostCorrCliStep)
open Computational.Proofs.Hndl.CompCli.HndlOomHopA (
  cliGameAdversaryPerInstanceBounded_guardPostCorrCli)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base (hndlHop1BaseResidual)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlBhAnsBudget
  hndlBhAnsBudget_le_sessionGameAnsBound hndlBhGoodAns hndlCliWireBound hndlCliWireBound_ge_self
  hndlHop1StepMax hndlHop1Transducer hndlHop1_flatStage1_bundle
  hndlKeyIndAnsBudget)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (hop1KindMatchQBufOK)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (HndlKindChainWithin
  HndlKindLoopWithin HndlKindObsChain HndlKindObsLoop InSecKeyInd1KeyHndlMPrim
  KeyIndHndlMPrimRAMWithin KeyIndHndlMPrimRAMWithinWords hndlKeyIndAnsBudgetWords
  hndlKeyIndAnsBudgetWords_le_hndlKeyIndAnsChal hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal
  hndlKeyIndAnsChal hndlWrapKindRed hndlWrapKindRed_redsHalted_adv_eq_tracked
  hndlWrapKindRed_redsHalted_queryBounded keyInd1KeyHndl_advantage_eq_of_deqOnAnsAt
  le_inSecKeyInd1KeyHndlMPrim)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRamExec (HndlFB3AStage1Spec
  hndlKindLoopWithin_finish_spec hndlProg_obs_deq hndlProg_safe
  hndlRamMPrimCountAt_to_modelAdvKLink hndlStage1OnlyBhQBufOK)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes (hndlKindRes17)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrap (hndlKindWrapTransducer_bundle)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase (hndlKindWrapTransducer)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_eq
  encode_option_none_len modelPrims_spqrOutBounded mprim_shortAnsAt shortAns_modelDrSigma_iff
  shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (cliRAMWidthOK_model_of_addrBudget
  lawful_x25519Pt realSessionGroupAndKemOK x25519Pt_fixed_width)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (allBhKiQueriesFit_cliDslBA_hop1
  lawful_bhCliGA_domain)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1
  cliDslBA_hop1_allQueriesFit cliDslBA_hop1_perInstanceQueryBounds)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (AllQ allQ_map allQ_query
  allQ_query_bind_iff allQ_simulateQ)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight deqOnAnsAt deqOnAnsAt_stateT_of_deqOnAnsPred
  deqOnAnsPred eqOnAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed (kindP6Obligations_spec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (RAMPhaseMPrimCountAt
  ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3Abort (FB3ACapsFiveOK
  fb3aSafeFrom_to_phase_certs fb3aTimeSlack_le_cliTimeKi)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps (queryBounded_and_fit_prog)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom FB3AParams kiSubCls)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv (fb3aDecOptBool
  fb3aEvalOracleRAM_eq_map_ramExec fb3aRamLoad_unit_empty fb3aStepGlueA)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1 (fb3aObsLiftImpl
  fb3aStepGlueBh fb3aStepGlueR1Mp)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 (FB3AObsState
  fb3aDeqS_bind_of_mem_support fb3aNone_not_mem_support_ramExec_of_halts fb3aObsFinComp
  fb3aObsHandleImpl fb3aObsInitComp fb3aRamMPrimCountAt_mono_ans fb3aRamRunHaltsAt_mono_ans_mem
  fb3aRunPhaseCapMP fb3aSimMPrimShort fb3aSimulateQ_evalRAMPhase_eq_ramExec
  fb3aSimulateQ_restrictAnsAt_runPhaseCapMP fb3aSimulateQ_simMPrimShort
  fb3aSupport_runPhaseCapMP_subset)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (SixCaps bhDfltWF
  runRestrictedSixCaps runRestrictedSixCaps_pure runRestrictedSixCaps_query_inl
  runRestrictedSixCaps_query_inr simulateQ_ramExec_eq_of_halts_le stepBhCounts stepSixCaps)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz immCapC)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt wordsFor_le_self
  wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred ramExec
  ramExec_step)

/-! ## §1. Foundational HNDL `IsQueryBoundP` / `AllQ` / `CapsFiveOK` & Bank-2 Cap-Freedom -/

section ObsCapFreedom

private theorem hndlShortAnsNonemptyAt_mprim_keyInd {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {S : Setup} {ℓ : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ansK : KeyIndQuery S → ℕ} (hAnsK : ∀ kq, 2 ≤ ansK kq) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) ansK) := by
  have hMp := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  rintro (mp | kq)
  · obtain ⟨a, ha⟩ := OracleComp.support_nonempty
      ((primImpl MP.P + SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
        MP.sP.encT MP.sP.decT MP.sP.lam) mp)
    exact ⟨a, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK mp a).2
      (hMp mp a ha)⟩
  · refine ⟨.noneResp, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ)
      ansK kq .noneResp).2 ?_⟩
    rw [shortAnsAt_singleOracleSigma_iff]
    have h2 : (BitCodec.encode SignalPqxdh.KeyIndResponse.noneResp).length = 2 := by
      change (BitCodec.encode (0 : Nat)).length = 2
      rw [encode_nat_len_eq]; simp [MainSecurity.natToBits]
    exact h2 ▸ hAnsK kq

private theorem hndlIsQueryBoundP_mono_pred {ι : Type} {T : OracleSpec ι}
    {p₁ p₂ : ι → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hImp : ∀ t, p₂ t → p₁ t) {α : Type} (X : OracleComp T α) {n : ℕ}
    (h : IsQueryBoundP X p₁ n) : IsQueryBoundP X p₂ n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure _ => simp
  | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨h.1.imp (fun hnp hp2 => hnp (hImp t hp2)) id, fun u => ?_⟩
      by_cases hp2 : p₂ t
      · have hp1 := hImp t hp2
        simp only [hp2, ↓reduceIte]
        exact ih u (by simpa [hp1] using h.2 u)
      · simp only [hp2, ↓reduceIte]
        by_cases hp1 : p₁ t
        · exact isQueryBoundP_mono_nat (ih u (by simpa [hp1] using h.2 u)) (Nat.sub_le n 1)
        · exact ih u (by simpa [hp1] using h.2 u)

private theorem hndlIsQueryBoundP_of_eq_bound {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {p : ι → Prop} [DecidablePred p] {n m : ℕ}
    (h : IsQueryBoundP X p n) (heq : n = m) : IsQueryBoundP X p m :=
  heq ▸ h

private theorem hndlIsQueryBoundP_min {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {p : ι → Prop} [DecidablePred p] {n m : ℕ}
    (hn : IsQueryBoundP X p n) (hm : IsQueryBoundP X p m) :
    IsQueryBoundP X p (min n m) := by
  by_cases h : n ≤ m
  · rw [Nat.min_eq_left h]; exact hn
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact hm

private theorem hndlIsQueryBoundP_or_add {ι : Type} {T : OracleSpec ι}
    {P₁ P₂ P₃ : ι → Prop} [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (hImp : ∀ t, P₁ t → P₂ t ∨ P₃ t) {α : Type} (X : OracleComp T α) {a b : ℕ}
    (ha : IsQueryBoundP X P₂ a) (hb : IsQueryBoundP X P₃ b) :
    IsQueryBoundP X P₁ (a + b) := by
  induction X using OracleComp.inductionOn generalizing a b with
  | pure _ => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at ha hb ⊢
      by_cases h1 : P₁ t
      · rcases hImp t h1 with h2 | h3
        · have haPos : 1 ≤ a := by
            rcases ha.1 with hn | hp
            · exact False.elim (hn h2)
            · omega
          refine ⟨Or.inr (by omega), fun u => ?_⟩
          simp only [h1, ↓reduceIte]
          have ha' : IsQueryBoundP (mx u) P₂ (a - 1) := by simpa only [h2, ↓reduceIte] using ha.2 u
          have hb' : IsQueryBoundP (mx u) P₃ b := by
            by_cases h3' : P₃ t
            · exact isQueryBoundP_mono_nat (by simpa only [h3', ↓reduceIte] using hb.2 u) (Nat.sub_le _ _)
            · simpa only [h3', ↓reduceIte] using hb.2 u
          exact isQueryBoundP_mono_nat (ih u ha' hb') (by omega)
        · have hbPos : 1 ≤ b := by
            rcases hb.1 with hn | hp
            · exact False.elim (hn h3)
            · omega
          refine ⟨Or.inr (by omega), fun u => ?_⟩
          simp only [h1, ↓reduceIte]
          have hb' : IsQueryBoundP (mx u) P₃ (b - 1) := by simpa only [h3, ↓reduceIte] using hb.2 u
          have ha' : IsQueryBoundP (mx u) P₂ a := by
            by_cases h2' : P₂ t
            · exact isQueryBoundP_mono_nat (by simpa only [h2', ↓reduceIte] using ha.2 u) (Nat.sub_le _ _)
            · simpa only [h2', ↓reduceIte] using ha.2 u
          exact isQueryBoundP_mono_nat (ih u ha' hb') (by omega)
      · refine ⟨Or.inl h1, fun u => ?_⟩
        simp only [h1, ↓reduceIte]
        have ha' : IsQueryBoundP (mx u) P₂ a := by
          by_cases h2' : P₂ t
          · exact isQueryBoundP_mono_nat (by simpa only [h2', ↓reduceIte] using ha.2 u) (Nat.sub_le _ _)
          · simpa only [h2', ↓reduceIte] using ha.2 u
        have hb' : IsQueryBoundP (mx u) P₃ b := by
          by_cases h3' : P₃ t
          · exact isQueryBoundP_mono_nat (by simpa only [h3', ↓reduceIte] using hb.2 u) (Nat.sub_le _ _)
          · simpa only [h3', ↓reduceIte] using hb.2 u
        exact ih u ha' hb'

private theorem hndlIsQueryBoundP_restrictAnsAt_inr {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (Pr : W.Domain → Bool) {α : Type}
    (oa : OracleComp (unifSpec + W) α) {k : ℕ}
    (h : IsQueryBoundP oa (fun q => liftPred Pr q = true) k) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) oa)
      (fun q => liftPred Pr q = true) k := by
  induction oa using OracleComp.inductionOn generalizing k with
  | pure _ => simp
  | query_bind i mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      rcases i with u | wq
      · change IsQueryBoundP ((liftM ((unifSpec + MainSecurity.specAnsAt W ansW).query (.inl u)) :
            OracleComp (unifSpec + MainSecurity.specAnsAt W ansW) _) >>= _) _ k
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp [liftPred]), fun v => ih v (by simpa [liftPred] using h.2 v)⟩
      · change IsQueryBoundP
          ((Subtype.val <$>
              (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt W ansW) (.inr wq) :
                OracleComp (unifSpec + MainSecurity.specAnsAt W ansW) _)) >>=
            fun u => simulateQ (restrictAnsAt (spec := W) ansW) (mx u)) _ k
        rw [bind_map_left]
        change IsQueryBoundP ((liftM ((unifSpec + MainSecurity.specAnsAt W ansW).query (.inr wq)) :
            OracleComp (unifSpec + MainSecurity.specAnsAt W ansW) _) >>= _) _ k
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨h.1, fun ans => ih ans.1 (h.2 ans.1)⟩

private theorem hndlAllQ_of_allGameQueriesFit {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α : Type} (Pq : ℕ ⊕ G.Domain → Prop) (hL : ∀ u, Pq (.inl u))
    (hR : ∀ t, (BitCodec.encode t).length ≤ n → Pq (.inr t)) (oa : OracleComp (unifSpec + G) α)
    (h : AllGameQueriesFit n oa) : AllQ Pq oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | t
      · exact (allQ_query_bind_iff Pq (.inl u) mx).2 ⟨hL u, fun v => ih v (h v)⟩
      · exact (allQ_query_bind_iff Pq (.inr t) mx).2 ⟨hR t h.1, fun v => ih v (h.2 v)⟩

private theorem hndlAllQ_restrictAnsAt_ki {S : Setup} (n_ki : ℕ) (ansK : KeyIndQuery S → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + keyIndSpec S) α)
    (h : AllGameQueriesFit n_ki oa) :
    AllQ (fun q : ℕ ⊕ KeyIndQuery S =>
        match q with | .inl _ => True | .inr kq => (BitCodec.encode kq).length ≤ n_ki)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) oa) := by
  let Pq : ℕ ⊕ KeyIndQuery S → Prop :=
    fun q => match q with | .inl _ => True | .inr kq => (BitCodec.encode kq).length ≤ n_ki
  refine allQ_simulateQ Pq Pq _ (fun q hq => ?_) oa
    (hndlAllQ_of_allGameQueriesFit Pq (fun _ => trivial) (fun _ ht => ht) oa h)
  rcases q with u | kq
  · simpa [restrictAnsAt] using
      allQ_query (T := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Pq (.inl u) trivial
  · dsimp only [restrictAnsAt]
    exact allQ_map Pq
      (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (.inr kq) :
        OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) _)
      Subtype.val
      (allQ_query (T := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Pq (.inr kq) hq)

private theorem hndlIsQueryBoundP_liftM_prob_mem {ι : Type} {W' : OracleSpec ι}
    {Pr : ℕ ⊕ ι → Prop} [DecidablePred Pr] (hCoin : ∀ u, ¬ Pr (.inl u))
    {α β : Type} (p : ProbComp α) {F : α → OracleComp (unifSpec + W') β} {k : ℕ}
    (hB : IsQueryBoundP ((liftM p : OracleComp (unifSpec + W') α) >>= F) Pr k)
    {a : α} (ha : a ∈ support p) :
    IsQueryBoundP (F a) Pr k := by
  induction p using OracleComp.inductionOn with
  | pure x =>
      simp only [support_pure, Set.mem_singleton_iff] at ha
      subst ha; simpa using hB
  | query_bind u mx ih =>
      simp only [mem_support_bind_iff] at ha
      obtain ⟨v, _, hav⟩ := ha
      change IsQueryBoundP
        (((liftM ((unifSpec + W').query (.inl u)) : OracleComp (unifSpec + W') _) >>=
          fun v' => (liftM (mx v') : OracleComp (unifSpec + W') α)) >>= F) Pr k at hB
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at hB
      have hv := hB.2 v
      simp only [hCoin u, ↓reduceIte] at hv
      exact ih v hv hav

private theorem hndlAllQ_liftM_prob_mem {ι : Type} {W' : OracleSpec ι}
    {Pq : ℕ ⊕ ι → Prop} {α β : Type} (p : ProbComp α) {F : α → OracleComp (unifSpec + W') β}
    (hA : AllQ Pq ((liftM p : OracleComp (unifSpec + W') α) >>= F))
    {a : α} (ha : a ∈ support p) :
    AllQ Pq (F a) := by
  induction p using OracleComp.inductionOn with
  | pure x =>
      simp only [support_pure, Set.mem_singleton_iff] at ha
      subst ha; simpa using hA
  | query_bind u mx ih =>
      simp only [mem_support_bind_iff] at ha
      obtain ⟨v, _, hav⟩ := ha
      change AllQ Pq
        (((liftM ((unifSpec + W').query (.inl u)) : OracleComp (unifSpec + W') _) >>=
          fun v' => (liftM (mx v') : OracleComp (unifSpec + W') α)) >>= F) at hA
      rw [bind_assoc] at hA
      exact ih v (((allQ_query_bind_iff Pq (.inl u) _).1 hA).2 v) hav

private theorem hndlPost_of_some_mem_support_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r} {out : List Bool} {c_end : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q S ansB memOK post fuel c →
      some (out, c_end) ∈ support (simulateQ (restrictAnsAt (spec := spec) ansB)
        (ramExec (spec := spec) w p maxTime c)) →
      post out ⟨c_end.data, c_end.touched⟩
  | 0, _, _, _, hH, _ => False.elim hH
  | fuel + 1, c, out, c_end, hH, hMem => by
      have hLt : c.time < maxTime := by
        by_contra hGe
        have hF := Computational.Proofs.WordRAM.Link.NativeRelocCap.ramStepWithin_eq_fault_of_le
          (spec := spec) (w := w) (M := RAMMacros.none) (p := p) (Nat.le_of_not_lt hGe)
        exact hH.2.2.2.2.2 .fault (by rw [hF]; simp [supportAnsAt])
      rw [ramExec_step w p maxTime c hLt, simulateQ_bind, mem_support_bind_iff] at hMem
      obtain ⟨st, hst, hRest⟩ := hMem
      cases st with
      | fault => exact False.elim (hH.2.2.2.2.2 .fault hst)
      | halt out' c' =>
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq,
            Prod.mk.injEq] at hRest
          obtain ⟨rfl, rfl⟩ := hRest
          exact (hH.2.2.2.2.2 (.halt out c_end) hst).2.2.2.2
      | next c' =>
          exact hndlPost_of_some_mem_support_ramExec (hH.2.2.2.2.2 (.next c') hst) hRest

private theorem hndlPost_of_mem_support_evalRAMPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w t_act t_decl Q S : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r} {fuel : ℕ}
    (hLoad : ramLoad w snap bs = some c₀)
    (hLe : t_act ≤ t_decl)
    (hH : ramRunHaltsAt spec w p t_act Q S ansB memOK post fuel c₀)
    {out : List Bool} {snap' : RAMSnapshot r}
    (hMem : (out, snap') ∈ support (simulateQ (restrictAnsAt (spec := spec) ansB)
      (evalRAMPhase (spec := spec) w RAMMacros.none p t_decl snap bs))) :
    post out snap' := by
  rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad hLe hH, support_map, Set.mem_image] at hMem
  obtain ⟨o, ho, hEq⟩ := hMem
  cases o with
  | none => exact False.elim (fb3aNone_not_mem_support_ramExec_of_halts hH ho)
  | some oc =>
      rcases oc with ⟨out', c_end⟩
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact hndlPost_of_some_mem_support_ramExec hH ho

private theorem hndlRamStepWithin_nonQuery_nonRand_pure {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    (hNoQ : ∀ a b d e, p[c.pc]? ≠ some (.query a b d e))
    (hNoR : ∀ d s, p[c.pc]? ≠ some (.rand d s)) :
    ∃ st : RAMStep r, ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure st := by
  unfold ramStepWithin ramStep
  cases hp : p[c.pc]? with
  | none => exact ⟨.fault, by simp⟩
  | some ins =>
      cases ins with
      | query a b d e => exact absurd hp (hNoQ a b d e)
      | rand d s => exact absurd hp (hNoR d s)
      | halt ptr len =>
          dsimp only
          split_ifs
          · simp only [pure_bind]; split_ifs <;> exact ⟨_, rfl⟩
          · simp only [pure_bind]; exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
      | «macro» id ptr len out outLen =>
          dsimp only [RAMMacros.none]
          simp only [simulateQ_pure, pure_bind, ite_self]
          exact ⟨.fault, rfl⟩
      | _ =>
          dsimp only
          split_ifs
          all_goals
            (try (simp only [pure_bind]))
            (try split_ifs)
            (all_goals exact ⟨_, rfl⟩)

private theorem hndlIsQueryBoundP_of_ramMPrimCountAt {ι₁ ι₂ : Type}
    {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {ansB : (W₁ + W₂).Domain → ℕ} (hNE : ShortAnsNonemptyAt (W₁ + W₂) ansB)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel c_rem : ℕ} {c : RAMCfg r},
      ramRunHaltsAt (W₁ + W₂) w p maxTime Q S ansB memOK post fuel c →
      ramMPrimCountAt (W₁ + W₂) w p maxTime ansB fuel c_rem c →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W₁ + W₂) ansB)
          (ramExec (spec := W₁ + W₂) w p maxTime c))
        (fun q => q matches .inr (.inl _)) c_rem
  | 0, _, _, hH, _ => False.elim hH
  | fuel + 1, c_rem, c, hH, hCnt => by
      have hNoFault : ∀ {st : RAMStep r},
          ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c = pure st →
          st ≠ .fault := by
        intro st hSW hEq; subst hEq
        exact hH.2.2.2.2.2 .fault (by rw [hSW]; simp [supportAnsAt])
      have hLt : c.time < maxTime := by
        by_contra hGe
        exact hNoFault (Computational.Proofs.WordRAM.Link.NativeRelocCap.ramStepWithin_eq_fault_of_le
          (Nat.le_of_not_lt hGe)) rfl
      have hpc_lt := Computational.Proofs.WordRAM.Link.TransducerLink2.pc_lt_length_of_ramRunHaltsAt
        (W₁ + W₂) hH
      have hp_eq : p[c.pc]? = some p[c.pc] := List.getElem?_eq_getElem hpc_lt
      cases hIns : p[c.pc] with
      | rand d s =>
          have hp : p[c.pc]? = some (.rand d s) := hIns ▸ hp_eq
          have hPre : c.time + 1 ≤ maxTime := by
            by_contra h
            exact hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, h]) rfl
          have hSW : ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c =
              (liftM (OracleSpec.query (spec := unifSpec + (W₁ + W₂)) (.inl (c.data.regs s))) :
                OracleComp (unifSpec + (W₁ + W₂)) _) >>= fun v =>
                if Fits w v.val then
                  pure (.next ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩)
                else pure .fault := by
            unfold ramStepWithin ramStep
            simp only [hp, ramInstrPreCost, hPre, ↓reduceIte, bind_assoc]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
            split_ifs <;> simp [hPre]
          rw [ramExec_step w p maxTime c hLt, hSW, bind_assoc, simulateQ_bind,
            simulateQ_spec_query]
          change IsQueryBoundP ((liftM ((unifSpec + MainSecurity.specAnsAt (W₁ + W₂) ansB).query
            (.inl (c.data.regs s))) : OracleComp _ _) >>= _) _ c_rem
          rw [isQueryBoundP_query_bind_iff]
          refine ⟨Or.inl (by simp), fun v => ?_⟩
          have hFv : Fits w v.val := by
            by_contra hNF
            have hFlt : RAMStep.fault ∈ supportAnsAt (spec := W₁ + W₂) ansB
                (ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c) := by
              rw [hSW]; simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query,
                restrictAnsAt, mem_support_bind_iff]
              exact ⟨v, by simp, by simp [hNF]⟩
            exact hH.2.2.2.2.2 .fault hFlt
          simp only [hFv, ↓reduceIte, pure_bind]
          have hMemV : RAMStep.next ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩ ∈
              supportAnsAt (spec := W₁ + W₂) ansB
                (ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c) := by
            rw [hSW]; simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query,
              restrictAnsAt, mem_support_bind_iff]
            exact ⟨v, by simp, by simp [hFv]⟩
          exact hndlIsQueryBoundP_of_ramMPrimCountAt hNE
            (hH.2.2.2.2.2 _ hMemV) (by have hc0 := hCnt _ hMemV; simpa [hp] using hc0)
      | query ptr len outR outLen =>
          have hp : p[c.pc]? = some (.query ptr len outR outLen) := hIns ▸ hp_eq
          let nw := wordsFor w (c.data.regs len)
          have hPre : c.time + (1 + nw) ≤ maxTime := by
            by_contra h
            exact hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, nw, h]) rfl
          have hFA : Fits w (c.data.regs ptr + nw) := by
            by_contra h
            exact hNoFault (by
              unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, nw, h]) rfl
          let bs := unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)
          have hDecEx : ∃ q rem, BitCodec.decode (α := (W₁ + W₂).Domain) bs = some (q, rem) := by
            cases hd : BitCodec.decode (α := (W₁ + W₂).Domain) bs with
            | none =>
                exfalso
                exact hNoFault (by
                  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, nw, hFA, bs, hd]) rfl
            | some qr => exact ⟨qr.1, qr.2, rfl⟩
          obtain ⟨q, rem, hDec⟩ := hDecEx
          have hSW : ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c =
              (liftM (OracleSpec.query (spec := unifSpec + (W₁ + W₂)) (.inr q)) :
                OracleComp (unifSpec + (W₁ + W₂)) _) >>= fun a =>
                let bits := BitCodec.encode (⟨q, a⟩ : Σ q' : (W₁ + W₂).Domain, (W₁ + W₂).Range q')
                let ws := MainSecurity.packBits w bits
                if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
                   c.time + 1 + nw + ws.length ≤ maxTime then
                  pure (.next ⟨c.pc + 1,
                    ⟨Function.update c.data.regs outLen bits.length,
                      MainSecurity.writeWords c.data.mem (c.data.regs outR) ws⟩,
                    c.time + 1 + nw + ws.length,
                    c.queries + 1,
                    c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
                      Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length)⟩)
                else pure .fault := by
            unfold ramStepWithin ramStep
            simp only [hp, ramInstrPreCost, nw, hPre, hFA, bs, hDec, ↓reduceIte, bind_assoc]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
            split_ifs with h1 h2 h3 <;> simp_all [Finset.union_assoc]
          have hAnsOK : ∀ ans : { a : (W₁ + W₂).Range q // ShortAnsAt (W₁ + W₂) ansB q a },
              let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : (W₁ + W₂).Domain, (W₁ + W₂).Range q')
              let ws := MainSecurity.packBits w bits
              Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
              c.time + 1 + nw + ws.length ≤ maxTime := by
            intro ans
            by_contra hBad
            have hFlt : RAMStep.fault ∈ supportAnsAt (spec := W₁ + W₂) ansB
                (ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c) := by
              rw [hSW]; simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query,
                restrictAnsAt, bind_map_left, mem_support_bind_iff]
              exact ⟨ans, by simp, by simp [hBad]⟩
            exact hH.2.2.2.2.2 .fault hFlt
          rw [ramExec_step w p maxTime c hLt, hSW, bind_assoc, simulateQ_bind,
            simulateQ_spec_query]
          simp only [restrictAnsAt, bind_map_left]
          change IsQueryBoundP ((liftM ((unifSpec + MainSecurity.specAnsAt (W₁ + W₂) ansB).query
            (.inr q)) : OracleComp _ _) >>= _) _ c_rem
          rw [isQueryBoundP_query_bind_iff]
          have hMemAns : ∀ ans : { a : (W₁ + W₂).Range q // ShortAnsAt (W₁ + W₂) ansB q a },
              let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : (W₁ + W₂).Domain, (W₁ + W₂).Range q')
              let ws := MainSecurity.packBits w bits
              RAMStep.next ⟨c.pc + 1,
                ⟨Function.update c.data.regs outLen bits.length,
                  MainSecurity.writeWords c.data.mem (c.data.regs outR) ws⟩,
                c.time + 1 + nw + ws.length,
                c.queries + 1,
                c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
                  Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length)⟩ ∈
              supportAnsAt (spec := W₁ + W₂) ansB
                (ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c) := fun ans => by
            rw [hSW]; simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query,
              restrictAnsAt, bind_map_left, mem_support_bind_iff]
            exact ⟨ans, by simp, by simp [hAnsOK ans]⟩
          rcases q with q1 | q2
          · have hBS : bs.head? = some false := by
              cases hbs : bs with
              | nil => rw [hbs] at hDec; cases hDec
              | cons b tl =>
                  rw [hbs] at hDec
                  cases b
                  · rfl
                  · change (BitCodec.decode (α := W₂.Domain) tl).map
                      (fun (x, r) => (Sum.inr x, r)) = some (.inl q1, rem) at hDec
                    cases hd2 : BitCodec.decode (α := W₂.Domain) tl <;> simp [hd2] at hDec
            obtain ⟨a0, ha0⟩ := hNE (.inl q1)
            have hc0 := hCnt _ (hMemAns ⟨a0, ha0⟩)
            simp only [hp, bs, hBS, ↓reduceIte] at hc0
            refine ⟨Or.inr hc0.1, fun ans => ?_⟩
            simp only [hAnsOK ans, and_self, ↓reduceIte, pure_bind]
            have hcA := hCnt _ (hMemAns ans)
            simp only [hp, bs, hBS, ↓reduceIte] at hcA
            exact hndlIsQueryBoundP_of_ramMPrimCountAt hNE
              (hH.2.2.2.2.2 _ (hMemAns ans)) hcA.2
          · have hBS : bs.head? ≠ some false := by
              cases hbs : bs with
              | nil => rw [hbs] at hDec; cases hDec
              | cons b tl =>
                  rw [hbs] at hDec
                  cases b
                  · change (BitCodec.decode (α := W₁.Domain) tl).map
                      (fun (x, r) => (Sum.inl x, r)) = some (.inr q2, rem) at hDec
                    cases hd1 : BitCodec.decode (α := W₁.Domain) tl <;> simp [hd1] at hDec
                  · simp
            refine ⟨Or.inl (by simp), fun ans => ?_⟩
            simp only [hAnsOK ans, and_self, ↓reduceIte, pure_bind]
            have hcA := hCnt _ (hMemAns ans)
            simp only [hp, bs, hBS, ↓reduceIte] at hcA
            exact hndlIsQueryBoundP_of_ramMPrimCountAt hNE
              (hH.2.2.2.2.2 _ (hMemAns ans)) hcA
      | _ =>
          have hNoQ : ∀ a b d e, p[c.pc]? ≠ some (.query a b d e) := fun a b d e h => by
            rw [hp_eq, hIns] at h; cases h
          have hNoR : ∀ d s, p[c.pc]? ≠ some (.rand d s) := fun d s h => by
            rw [hp_eq, hIns] at h; cases h
          obtain ⟨st, hSW⟩ := hndlRamStepWithin_nonQuery_nonRand_pure (spec := W₁ + W₂)
            (w := w) (maxTime := maxTime) (p := p) (c := c) hNoQ hNoR
          rw [ramExec_step w p maxTime c hLt, hSW, pure_bind]
          cases st with
          | fault => exact absurd rfl (hNoFault hSW)
          | halt out c' => simp
          | next c' =>
              have hMemN : RAMStep.next c' ∈ supportAnsAt (spec := W₁ + W₂) ansB
                  (ramStepWithin (spec := W₁ + W₂) w RAMMacros.none maxTime p c) := by
                rw [hSW]; simp [supportAnsAt]
              have hcN := hCnt (.next c') hMemN
              rw [hp_eq, hIns] at hcN
              exact hndlIsQueryBoundP_of_ramMPrimCountAt hNE (hH.2.2.2.2.2 (.next c') hMemN) hcN

private theorem hndlBhDfltWF_good {S : Setup} {ℓ w : ℕ} {b : QueryBudget} {qStart : ℕ}
    (gq : (BhGA S ℓ).Domain) :
    hndlBhGoodAns w S ℓ b qStart gq (bhDfltWF S ℓ gq) := by
  have hAns2 : ∀ q : (BhGA S ℓ).Domain, 2 ≤ hndlBhAnsBudget S ℓ b qStart q := fun q => by
    rcases q with (kq | _) | ⟨_, (((_ | _) | _) | _) | _⟩
    · cases kq <;>
        dsimp [hndlBhAnsBudget, hndlKeyIndAnsBudget, bhAnsBudgetTight,
          SignalPqxdh.Security.Abstract.keyIndAnsBudget] <;> omega
    · dsimp [hndlBhAnsBudget, bhAnsBudgetTight]; omega
    · dsimp [hndlBhAnsBudget, bhAnsBudgetTight]; omega
    · dsimp [hndlBhAnsBudget, bhAnsBudgetTight]; omega
    · dsimp [hndlBhAnsBudget, bhAnsBudgetTight]; omega
    · dsimp [hndlBhAnsBudget, bhAnsBudgetTight]; omega
    · dsimp [hndlBhAnsBudget, bhAnsBudgetTight]; omega
  let N := hndlBhAnsBudget S ℓ b qStart gq
  have hN : 2 ≤ N := hAns2 gq
  have hSub : ShortAnsAt (BhGA S ℓ) (fun _ => N) gq (bhDfltWF S ℓ gq) →
      ShortAnsAt (BhGA S ℓ) (hndlBhAnsBudget S ℓ b qStart) gq (bhDfltWF S ℓ gq) := id
  have hSumBh : (fun _ : (BhGA S ℓ).Domain => N) =
      ansBudgetSum (ansBudgetSum (fun _ => N) (fun _ => N)) (fun _ => N) := by
    funext x; rcases x with (x | x) | x <;> rfl
  have hSumSm : (fun _ : (CryptoVerification.E2E.Abstract.SessGA ℓ).Domain => N) =
      ansBudgetSum (ansBudgetSum (ansBudgetSum (ansBudgetSum
        (fun _ => N) (fun _ => N)) (fun _ => N)) (fun _ => N)) (fun _ => N) := by
    funext x; rcases x with (((x | x) | x) | x) | x <;> rfl
  rcases gq with (kq | ctl) | ⟨i, (((sq1 | sq2) | sq3) | sq4) | sq5⟩
  · refine ⟨hSub ?_, trivial⟩
    rw [hSumBh, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_singleOracleSigma_iff]
    have h2 : (BitCodec.encode SignalPqxdh.KeyIndResponse.noneResp).length = 2 := by
      change (BitCodec.encode (0 : Nat)).length = 2
      rw [encode_nat_len_eq]; simp [MainSecurity.natToBits]
    dsimp [bhDfltWF]; omega
  · refine ⟨hSub ?_, fun _ h => by cases h⟩
    rw [hSumBh, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    dsimp [bhDfltWF]; rw [encode_option_none_len]; omega
  · refine ⟨hSub ?_, trivial⟩
    rw [hSumBh, shortAnsAt_sum_inr_iff]
    change MainSecurity.ShortAns _ N _ _
    rw [shortAns_modelDrSigma_iff]
    unfold MainSecurity.ShortAns
    rw [hSumSm, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inl_iff, shortAnsAt_singleOracleSigma_iff]
    dsimp [bhDfltWF]; rw [encode_option_none_len]; omega
  · refine ⟨hSub ?_, trivial⟩
    rw [hSumBh, shortAnsAt_sum_inr_iff]
    change MainSecurity.ShortAns _ N _ _
    rw [shortAns_modelDrSigma_iff]
    unfold MainSecurity.ShortAns
    rw [hSumSm, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    dsimp [bhDfltWF]; rw [encode_option_none_len]; omega
  · refine ⟨hSub ?_, fun _ _ _ h => by cases h⟩
    rw [hSumBh, shortAnsAt_sum_inr_iff]
    change MainSecurity.ShortAns _ N _ _
    rw [shortAns_modelDrSigma_iff]
    unfold MainSecurity.ShortAns
    rw [hSumSm, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff,
      shortAnsAt_singleOracleSigma_iff]
    dsimp [bhDfltWF]; rw [encode_option_none_len]; omega
  · refine ⟨hSub ?_, fun _ _ _ h => by cases h⟩
    rw [hSumBh, shortAnsAt_sum_inr_iff]
    change MainSecurity.ShortAns _ N _ _
    rw [shortAns_modelDrSigma_iff]
    unfold MainSecurity.ShortAns
    rw [hSumSm, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    dsimp [bhDfltWF]; rw [encode_option_none_len]; omega
  · refine ⟨hSub ?_, fun _ h => by cases h⟩
    rw [hSumBh, shortAnsAt_sum_inr_iff]
    change MainSecurity.ShortAns _ N _ _
    rw [shortAns_modelDrSigma_iff]
    unfold MainSecurity.ShortAns
    rw [hSumSm, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    dsimp [bhDfltWF]; rw [encode_option_none_len]; omega

private theorem hndlCapsFiveOK_of_resamp {S : Setup}
    (b_ki : QueryBudget) (n_ki c_R2_cap : ℕ)
    (oa_resamp oa_target : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hQB : QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki)
    (hFit : AllGameQueriesFit n_ki oa_resamp)
    (hEq : eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki) oa_resamp oa_target) :
    FB3ACapsFiveOK n_ki
      (c_R2_cap, min b_ki.q_ro b_ki.q_total, min S.N_send_tot b_ki.q_total,
       min S.N_recv_tot b_ki.q_total, min b_ki.q_on b_ki.q_total, b_ki.q_total)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)) oa_target) := by
  let ansK := hndlKeyIndAnsBudget S b_ki
  unfold eqOnAnsAt at hEq
  rw [← hEq]
  obtain ⟨hRo0, hSd0, hRc0, hTt0, hOn0⟩ := hQB
  have hTtR : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) oa_resamp)
      (fun q => liftPred (fun _ => true) q = true) b_ki.q_total :=
    hndlIsQueryBoundP_restrictAnsAt_inr ansK (fun _ => true) oa_resamp
      (hndlIsQueryBoundP_mono_pred
        (fun q hq => by rcases q with _ | _ <;> simp [liftPred, isGameQuery] at hq ⊢)
        oa_resamp hTt0)
  have hSub : ∀ (Pr : KeyIndQuery S → Bool) (PrG : ℕ ⊕ KeyIndQuery S → Prop)
      [DecidablePred PrG] (cap : ℕ),
      (∀ q, liftPred Pr q = true → PrG q) →
      IsQueryBoundP oa_resamp PrG cap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) oa_resamp)
        (fun q => liftPred Pr q = true) (min cap b_ki.q_total) := fun Pr PrG _ cap hImp hB =>
    hndlIsQueryBoundP_min
      (hndlIsQueryBoundP_restrictAnsAt_inr ansK Pr oa_resamp
        (hndlIsQueryBoundP_mono_pred hImp oa_resamp hB))
      (hndlIsQueryBoundP_mono_pred
        (fun q hq => by rcases q with _ | _ <;> simp [liftPred] at hq ⊢) _ hTtR)
  refine ⟨?_, ?_, ?_, ?_, hTtR, hndlAllQ_restrictAnsAt_ki n_ki ansK oa_resamp hFit⟩
  · exact hSub (fun kq => decide (kiSubCls kq = 2)) (isKeyIndRoQuery (S := S)) b_ki.q_ro
      (fun q hq => by
        rcases q with _ | kq
        · simp [liftPred] at hq
        · cases kq <;> simp [liftPred, kiSubCls, isKeyIndRoQuery] at hq ⊢) hRo0
  · exact hSub (fun kq => decide (kiSubCls kq = 0)) (isKeyIndSendQuery (S := S)) S.N_send_tot
      (fun q hq => by
        rcases q with _ | kq
        · simp [liftPred] at hq
        · cases kq <;> simp [liftPred, kiSubCls, isKeyIndSendQuery] at hq ⊢) hSd0
  · exact hSub (fun kq => decide (kiSubCls kq = 1)) (isKeyIndRecvQuery (S := S)) S.N_recv_tot
      (fun q hq => by
        rcases q with _ | kq
        · simp [liftPred] at hq
        · cases kq <;> simp [liftPred, kiSubCls, isKeyIndRecvQuery] at hq ⊢) hRc0
  · exact hSub (fun kq => decide (kiSubCls kq ≠ 2)) (isKeyIndOnlineQuery (S := S)) b_ki.q_on
      (fun q hq => by
        rcases q with _ | kq
        · simp [liftPred] at hq
        · cases kq <;> simp [liftPred, kiSubCls, isKeyIndOnlineQuery] at hq ⊢) hOn0

private theorem hndlOracleComp_map_subtype_val_inj {ι : Type} {T : OracleSpec.{0, 0} ι}
    {α : Type} {P : α → Prop} {x y : OracleComp T { a : α // P a }}
    (h : Subtype.val <$> x = Subtype.val <$> y) : x = y := by
  induction x generalizing y with
  | pure a =>
      cases y with
      | pure b =>
          change PFunctor.FreeM.pure a.1 = PFunctor.FreeM.pure b.1 at h
          injection h with hab
          exact congrArg PFunctor.FreeM.pure (Subtype.ext hab)
      | queryBind q' k' =>
          change PFunctor.FreeM.pure a.1 = OracleComp.queryBind (spec := T) q' _ at h
          cases h
  | queryBind q k ih =>
      cases y with
      | pure b =>
          change OracleComp.queryBind (spec := T) q _ = PFunctor.FreeM.pure b.1 at h
          cases h
      | queryBind q' k' =>
          change OracleComp.queryBind (spec := T) q (fun u => Subtype.val <$> k u) =
            OracleComp.queryBind (spec := T) q' (fun u => Subtype.val <$> k' u) at h
          injection h with hq hk
          subst hq
          have hk' := eq_of_heq hk
          exact congrArg (OracleComp.queryBind (spec := T) q)
            (funext fun u => ih u (congrFun hk' u))

private theorem hndlSimulateQ_restrictAnsAt_liftM_probComp {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) {α : Type} (c : ProbComp α) :
    simulateQ (restrictAnsAt (spec := W) ansW) (liftM c : OracleComp (unifSpec + W) α) =
      (liftM c : OracleComp (unifSpec + MainSecurity.specAnsAt W ansW) α) := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change simulateQ (restrictAnsAt (spec := W) ansW)
        ((liftM (OracleSpec.query (spec := unifSpec + W) (.inl u)) : OracleComp (unifSpec + W) _) >>=
          fun r => liftM (mx r)) =
        ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt W ansW) (.inl u)) :
          OracleComp (unifSpec + MainSecurity.specAnsAt W ansW) _) >>= fun r => liftM (mx r))
      rw [simulateQ_bind, simulateQ_spec_query]
      exact bind_congr fun r => ih r

private theorem hndlSimMPrimShort_inl {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ) (u : ℕ) :
    fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK (.inl u) =
      (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) (.inl u)) :
        OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) _) := by
  have h := fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr (W := keyIndSpec S) ansK
    (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)))
  simpa [restrictAnsAt, simMPrimAdv] using h.symm

private theorem hndlSimMPrimShort_inr_inl {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ) (mp : (MPrimGA ℓ Pt).Domain) :
    let impl : (q' : (MPrimGA ℓ Pt).Domain) → ProbComp ((MPrimGA ℓ Pt).Range q') :=
      primImpl MP.P +
        SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
          MP.sP.decT MP.sP.lam
    fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK (.inr (.inl mp)) =
      (liftM ((fun x : { a : (MPrimGA ℓ Pt).Range mp // a ∈ support (impl mp) } =>
        (⟨x.1, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK mp x.1).2
          (mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr mp x.1 x.2)⟩ :
          { a // ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) ansK) (.inl mp) a })) <$>
        MonadAttach.attach (impl mp)) :
        OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) _) := by
  intro impl
  refine hndlOracleComp_map_subtype_val_inj ?_
  have h := fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr (W := keyIndSpec S) ansK
    (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mp))))
  have hLHS : Subtype.val <$> fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK (.inr (.inl mp)) =
      (liftM (impl mp) : OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) _) := by
    have hL : simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mp))))) =
        (liftM (impl mp) : OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) _) := by
      rw [simulateQ_spec_query]
      rcases mp with p | p <;> exact hndlSimulateQ_restrictAnsAt_liftM_probComp ansK _
    have hR : simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) ansK))
          (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mp))))) =
        Subtype.val <$> fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK (.inr (.inl mp)) := by
      rw [simulateQ_spec_query]; dsimp only [restrictAnsAt]
      rw [simulateQ_map, simulateQ_HasQuery_query]
    rw [← hR, ← h, hL]
  have hMapLift : ∀ {α β : Type} (f : α → β) (c : ProbComp α),
      f <$> (liftM c : OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) α) =
      (liftM (f <$> c) : OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) β) := by
    intro α β f c
    induction c using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx _ => simp [map_eq_bind_pure_comp, bind_assoc]
  have hAtt : Subtype.val <$>
      ((fun x : { a : (MPrimGA ℓ Pt).Range mp // a ∈ support (impl mp) } =>
        (⟨x.1, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK mp x.1).2
          (mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr mp x.1 x.2)⟩ :
          { a // ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) ansK) (.inl mp) a })) <$>
        MonadAttach.attach (impl mp)) = impl mp :=
    (Functor.map_map _ _ _).trans WeaklyLawfulMonadAttach.map_attach
  rw [hLHS, hMapLift, hAtt]

private theorem hndlSimMPrimShort_inr_inr {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ) (kq : KeyIndQuery S) :
    fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK (.inr (.inr kq)) =
      (fun a : { x : KeyIndResponse // ShortAnsAt (keyIndSpec S) ansK kq x } =>
        (⟨a.1, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK kq a.1).2
          a.2⟩ :
          { x // ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) ansK) (.inr kq) x })) <$>
        (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
          (.inr kq)) : OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) _) := by
  refine hndlOracleComp_map_subtype_val_inj ?_
  have h := fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr (W := keyIndSpec S) ansK
    (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))))
  have hL : simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))))) =
      Subtype.val <$> (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
        (.inr kq)) : OracleComp _ _) := by
    rw [simulateQ_spec_query]; dsimp only [simMPrimAdv]; rw [simulateQ_HasQuery_query]; rfl
  have hR : simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) ansK))
        (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))))) =
      Subtype.val <$> fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK (.inr (.inr kq)) := by
    rw [simulateQ_spec_query]; dsimp only [restrictAnsAt]
    rw [simulateQ_map, simulateQ_HasQuery_query]
  rw [← hR, ← h, hL, Functor.map_map]

private theorem hndlRunRestrictedSixCaps_bind_eq_of_bounds {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {α β : Type} (v_dflt : β)
    (Z₁ : OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) ansK)) α)
    {c_Z1 : ℕ} {caps : SixCaps}
    (hMp : IsQueryBoundP Z₁ (fun q => q matches .inr (.inl _)) c_Z1)
    (hcLe : c_Z1 ≤ caps.1)
    {K_cap : α → SixCaps →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) β}
    {K_un : α → OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) β}
    (hCaps5 : FB3ACapsFiveOK n_ki caps
      (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁ >>= K_un))
    (hCont : ∀ (x : α) (caps' : SixCaps),
      x ∈ support (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁) →
      caps.1 - c_Z1 ≤ caps'.1 →
      FB3ACapsFiveOK n_ki caps' (K_un x) →
      K_cap x caps' = K_un x) :
    (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
      (runRestrictedSixCaps n_ki Z₁ caps) >>= fun o =>
      match o with
      | none => pure v_dflt
      | some (x, caps') => K_cap x caps') =
    (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) Z₁ >>= K_un) := by
  induction Z₁ using OracleComp.inductionOn generalizing c_Z1 caps with
  | pure x =>
      simp only [runRestrictedSixCaps_pure, simulateQ_pure, pure_bind] at hCaps5 ⊢
      exact hCont x caps (by simp) (Nat.sub_le _ _) hCaps5
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hMp
      rcases t with u | (mp | kq)
      · rw [runRestrictedSixCaps_query_inl]
        simp only [simulateQ_bind, simulateQ_query, hndlSimMPrimShort_inl, bind_assoc,
          OracleQuery.input_query, OracleQuery.cont_query, id_map] at hCaps5 ⊢
        obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hCaps5
        change IsQueryBoundP ((liftM ((unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK).query
          (.inl u)) : OracleComp _ _) >>= _) _ _ at bRo bSd bRc bOn bTt
        rw [isQueryBoundP_query_bind_iff] at bRo bSd bRc bOn bTt
        have bAllStep := (allQ_query_bind_iff
          (fun q : ℕ ⊕ KeyIndQuery S =>
            match q with | .inl _ => True | .inr kq => (BitCodec.encode kq).length ≤ n_ki)
          (.inl u) _).1 bAll
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        have hCapsV : FB3ACapsFiveOK n_ki caps
            (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) (mx v) >>= K_un) :=
          ⟨bRo.2 v, bSd.2 v, bRc.2 v, by simpa [liftPred] using bOn.2 v, bTt.2 v, bAllStep.2 v⟩
        exact ih v (by simpa using hMp.2 v) hcLe hCapsV fun x caps' hx hRem hC5 =>
          hCont x caps' (by
            simp only [simulateQ_bind, simulateQ_query, hndlSimMPrimShort_inl, mem_support_bind_iff,
              OracleQuery.input_query, OracleQuery.cont_query, id_map]
            exact ⟨v, by simp, hx⟩) hRem hC5
      · have hcPos : 1 ≤ c_Z1 := by
          rcases hMp.1 with hf | hp
          · exact False.elim (hf rfl)
          · exact hp
        have hc1Ne : caps.1 ≠ 0 := by omega
        have hStepEq : stepSixCaps (S := S) n_ki caps (.inl mp) = some (caps.1 - 1, caps.2) := by
          rcases caps with ⟨c0, c1, c2, c3, c4, c5⟩
          dsimp [stepSixCaps] at hc1Ne ⊢
          simp [hc1Ne]
        rw [runRestrictedSixCaps_query_inr, hStepEq]
        simp only [simulateQ_bind, simulateQ_query, hndlSimMPrimShort_inr_inl, bind_assoc,
          OracleQuery.input_query, OracleQuery.cont_query, id_map] at hCaps5 ⊢
        let impl : (q' : (MPrimGA ℓ Pt).Domain) → ProbComp ((MPrimGA ℓ Pt).Range q') :=
          primImpl MP.P +
            SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
              MP.sP.decT MP.sP.lam
        let p_mp : ProbComp
            ((MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ) ansK)).Range (.inl mp)) :=
          (fun x : { a : (MPrimGA ℓ Pt).Range mp // a ∈ support (impl mp) } =>
            ⟨x.1, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK mp x.1).2
              (mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr mp x.1 x.2)⟩) <$> MonadAttach.attach (impl mp)
        change ((liftM p_mp : OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) _) >>= _) =
          ((liftM p_mp : OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) _) >>= _)
        obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hCaps5
        refine OracleComp.bind_congr_of_forall_mem_support _ fun ans hans => ?_
        have hansP : ans ∈ support p_mp :=
          OracleComp.mem_support_of_mem_support_liftComp _ p_mp ans hans
        have hCapsAns : FB3ACapsFiveOK n_ki (caps.1 - 1, caps.2)
            (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK) (mx ans) >>= K_un) :=
          ⟨hndlIsQueryBoundP_liftM_prob_mem (fun _ => by simp [liftPred]) p_mp bRo hansP,
           hndlIsQueryBoundP_liftM_prob_mem (fun _ => by simp [liftPred]) p_mp bSd hansP,
           hndlIsQueryBoundP_liftM_prob_mem (fun _ => by simp [liftPred]) p_mp bRc hansP,
           hndlIsQueryBoundP_liftM_prob_mem (fun _ => by simp [liftPred]) p_mp bOn hansP,
           hndlIsQueryBoundP_liftM_prob_mem (fun _ => by simp [liftPred]) p_mp bTt hansP,
           hndlAllQ_liftM_prob_mem p_mp bAll hansP⟩
        exact ih ans (by simpa using hMp.2 ans) (by omega) hCapsAns fun x caps' hx hRem hC5 =>
          hCont x caps' (by
            simp only [simulateQ_bind, simulateQ_query, hndlSimMPrimShort_inr_inl, mem_support_bind_iff,
              OracleQuery.input_query, OracleQuery.cont_query, id_map]
            exact ⟨ans, hans, hx⟩) (by omega) hC5
      · simp only [simulateQ_bind, simulateQ_query, hndlSimMPrimShort_inr_inr, bind_map_left, bind_assoc,
          OracleQuery.input_query, OracleQuery.cont_query, id_map] at hCaps5
        obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hCaps5
        change IsQueryBoundP ((liftM ((unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK).query
          (.inr kq)) : OracleComp _ _) >>= _) _ _ at bRo bSd bRc bOn bTt
        rw [isQueryBoundP_query_bind_iff] at bRo bSd bRc bOn bTt
        have bAllStep := (allQ_query_bind_iff
          (fun q : ℕ ⊕ KeyIndQuery S =>
            match q with | .inl _ => True | .inr kq => (BitCodec.encode kq).length ≤ n_ki)
          (.inr kq) _).1 bAll
        have hLenKq : (BitCodec.encode kq).length ≤ n_ki := bAllStep.1
        have hNotGt : ¬ n_ki < (BitCodec.encode kq).length := by omega
        have hTotPos : 1 ≤ caps.2.2.2.2.2 := by
          rcases bTt.1 with hf | hp
          · exact False.elim (hf rfl)
          · exact hp
        have hTotNe : caps.2.2.2.2.2 ≠ 0 := by omega
        have hStepSome : ∃ caps' : SixCaps,
            stepSixCaps n_ki caps (.inr kq : (MPrimGA ℓ Pt + keyIndSpec S).Domain) = some caps' ∧
            caps'.1 = caps.1 ∧
            ∀ a : { x : KeyIndResponse // ShortAnsAt (keyIndSpec S) ansK kq x },
              FB3ACapsFiveOK n_ki caps'
                (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
                  (mx ⟨a.1, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S)
                    (mprimAnsBudget ℓ) ansK kq a.1).2 a.2⟩) >>= K_un) := by
          rcases caps with ⟨c0, c1, c2, c3, c4, c5⟩
          dsimp only at hTotPos hTotNe bRo bSd bRc bOn bTt
          by_cases hC2 : kiSubCls kq = 2
          · have hRoPos : 1 ≤ c1 := by
              rcases bRo.1 with hf | hp
              · exact False.elim (hf (by simp [liftPred, hC2]))
              · exact hp
            have hRoNe : c1 ≠ 0 := by omega
            refine ⟨(c0, c1 - 1, c2, c3, c4, c5 - 1),
              by simp [stepSixCaps, hNotGt, hTotNe, hC2, hRoNe], rfl, fun a => ?_⟩
            refine ⟨hndlIsQueryBoundP_of_eq_bound (bRo.2 a) (by simp [liftPred, hC2]),
              hndlIsQueryBoundP_of_eq_bound (bSd.2 a) (by simp [liftPred, show kiSubCls kq ≠ 0 by omega]),
              hndlIsQueryBoundP_of_eq_bound (bRc.2 a) (by simp [liftPred, show kiSubCls kq ≠ 1 by omega]),
              hndlIsQueryBoundP_of_eq_bound (bOn.2 a) (by simp [liftPred, hC2]),
              hndlIsQueryBoundP_of_eq_bound (bTt.2 a) (by simp [liftPred]),
              bAllStep.2 a⟩
          · have hOnPos : 1 ≤ c4 := by
              rcases bOn.1 with hf | hp
              · exact False.elim (hf (by simp [liftPred, hC2]))
              · exact hp
            have hOnNe : c4 ≠ 0 := by omega
            by_cases hC0 : kiSubCls kq = 0
            · have hSdPos : 1 ≤ c2 := by
                rcases bSd.1 with hf | hp
                · exact False.elim (hf (by simp [liftPred, hC0]))
                · exact hp
              have hSdNe : c2 ≠ 0 := by omega
              refine ⟨(c0, c1, c2 - 1, c3, c4 - 1, c5 - 1),
                by simp [stepSixCaps, hNotGt, hTotNe, hOnNe, hC0, hSdNe], rfl, fun a => ?_⟩
              refine ⟨hndlIsQueryBoundP_of_eq_bound (bRo.2 a) (by simp [liftPred, hC2]),
                hndlIsQueryBoundP_of_eq_bound (bSd.2 a) (by simp [liftPred, hC0]),
                hndlIsQueryBoundP_of_eq_bound (bRc.2 a) (by simp [liftPred, show kiSubCls kq ≠ 1 by omega]),
                hndlIsQueryBoundP_of_eq_bound (bOn.2 a) (by simp [liftPred, hC2]),
                hndlIsQueryBoundP_of_eq_bound (bTt.2 a) (by simp [liftPred]),
                bAllStep.2 a⟩
            · by_cases hC1 : kiSubCls kq = 1
              · have hRcPos : 1 ≤ c3 := by
                  rcases bRc.1 with hf | hp
                  · exact False.elim (hf (by simp [liftPred, hC1]))
                  · exact hp
                have hRcNe : c3 ≠ 0 := by omega
                refine ⟨(c0, c1, c2, c3 - 1, c4 - 1, c5 - 1),
                  by simp [stepSixCaps, hNotGt, hTotNe, hOnNe, hC1, hRcNe], rfl, fun a => ?_⟩
                refine ⟨hndlIsQueryBoundP_of_eq_bound (bRo.2 a) (by simp [liftPred, hC2]),
                  hndlIsQueryBoundP_of_eq_bound (bSd.2 a) (by simp [liftPred, hC0]),
                  hndlIsQueryBoundP_of_eq_bound (bRc.2 a) (by simp [liftPred, hC1]),
                  hndlIsQueryBoundP_of_eq_bound (bOn.2 a) (by simp [liftPred, hC2]),
                  hndlIsQueryBoundP_of_eq_bound (bTt.2 a) (by simp [liftPred]),
                  bAllStep.2 a⟩
              · refine ⟨(c0, c1, c2, c3, c4 - 1, c5 - 1),
                  by simp [stepSixCaps, hNotGt, hTotNe, hC2, hOnNe, hC0, hC1], rfl, fun a => ?_⟩
                refine ⟨hndlIsQueryBoundP_of_eq_bound (bRo.2 a) (by simp [liftPred, hC2]),
                  hndlIsQueryBoundP_of_eq_bound (bSd.2 a) (by simp [liftPred, hC0]),
                  hndlIsQueryBoundP_of_eq_bound (bRc.2 a) (by simp [liftPred, hC1]),
                  hndlIsQueryBoundP_of_eq_bound (bOn.2 a) (by simp [liftPred, hC2]),
                  hndlIsQueryBoundP_of_eq_bound (bTt.2 a) (by simp [liftPred]),
                  bAllStep.2 a⟩
        obtain ⟨caps', hStepEq, hC1Eq, hCapsA⟩ := hStepSome
        rw [runRestrictedSixCaps_query_inr, hStepEq]
        simp only [simulateQ_bind, simulateQ_query, hndlSimMPrimShort_inr_inr, bind_map_left, bind_assoc,
          OracleQuery.input_query, OracleQuery.cont_query, id_map]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
        exact ih _ (by simpa using hMp.2 _) (hC1Eq ▸ hcLe) (hCapsA a) fun x caps'' hx hRem hC5 =>
          hCont x caps'' (by
            simp only [simulateQ_bind, simulateQ_query, hndlSimMPrimShort_inr_inr, bind_map_left,
              mem_support_bind_iff, OracleQuery.input_query, OracleQuery.cont_query, id_map]
            exact ⟨a, by simp, hx⟩) (hC1Eq ▸ hRem) hC5

private def HndlObsInv {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (b bK : QueryBudget) (qStart : ℕ) : FB3AObsState P → Prop
  | none => True
  | some (snap, _, fuel_bh, c0, c1) =>
      HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ fuel_bh c0 c1 snap

private theorem hndlObsInitComp_inv {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (b bK : QueryBudget) (qStart : ℕ)
    (hObs : HndlKindObsChain S ℓ MP b bK qStart P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap P.R₂)
    {st₀ : FB3AObsState P}
    (hMem : st₀ ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
      (fb3aObsInitComp P S MP))) :
    HndlObsInv P S MP b bK qStart st₀ := by
  unfold fb3aObsInitComp at hMem
  rw [simulateQ_bind, mem_support_bind_iff] at hMem
  obtain ⟨o, ho, hRest⟩ := hMem
  cases o with
  | none =>
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
      subst hRest; trivial
  | some p =>
      rcases p with ⟨⟨aBits, snap₀⟩, caps₁⟩
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
      subst hRest
      exact hObs (aBits, snap₀)
        (fb3aSupport_runPhaseCapMP_subset P.n_ki MP (hndlKeyIndAnsBudget S bK) _ _ ho)

private theorem hndlObsHandleImpl_fit_inv {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (b bK : QueryBudget) (qStart : ℕ)
    (gq : (BhGA S ℓ).Domain) (st : FB3AObsState P) (hInv : HndlObsInv P S MP b bK qStart st) :
    ∀ x ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
        ((fb3aObsHandleImpl P S MP gq).run st)),
      hndlBhGoodAns P.w S ℓ b qStart gq x.1 ∧ HndlObsInv P S MP b bK qStart x.2 := by
  have hDflt := hndlBhDfltWF_good (S := S) (ℓ := ℓ) (w := P.w) (b := b) (qStart := qStart) gq
  intro x hx
  cases st with
  | none =>
      simp only [fb3aObsHandleImpl, StateT.run_mk, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at hx
      subst hx; exact ⟨hDflt, trivial⟩
  | some lv =>
      rcases lv with ⟨snap, caps, fuel_bh, c0, c1⟩
      dsimp only [fb3aObsHandleImpl, StateT.run_mk] at hx
      split_ifs at hx with hGq
      · cases hSB : stepBhCounts fuel_bh c0 c1 gq with
        | none =>
            rw [hSB] at hx
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
            subst hx; exact ⟨hDflt, trivial⟩
        | some fc =>
            rcases fc with ⟨fuel', c0', c1'⟩
            rw [hSB] at hx
            have hBhUnp : fuel_bh = fuel' + 1 ∧
                (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) ∧
                c0' = (if bhQueryKind gq = 1 then c0 else c0 - 1) ∧
                c1' = (if bhQueryKind gq = 1 then c1 - 1 else c1) := by
              unfold stepBhCounts at hSB
              by_cases hf0 : fuel_bh = 0
              · simp [hf0] at hSB
              · by_cases hk1 : bhQueryKind gq = 1
                · by_cases hc1_0 : c1 = 0
                  · simp [hf0, hk1, hc1_0] at hSB
                  · simp only [hf0, hk1, hc1_0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hSB
                    obtain ⟨rfl, rfl, rfl⟩ := hSB
                    exact ⟨by omega, by simp [hk1]; omega, by simp [hk1], by simp [hk1]⟩
                · by_cases hc0_0 : c0 = 0
                  · simp [hf0, hk1, hc0_0] at hSB
                  · simp only [hf0, hk1, hc0_0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hSB
                    obtain ⟨rfl, rfl, rfl⟩ := hSB
                    exact ⟨by omega, by simp [hk1]; omega, by simp [hk1], by simp [hk1]⟩
            rw [simulateQ_bind, mem_support_bind_iff] at hx
            obtain ⟨o, ho, hRest⟩ := hx
            cases o with
            | none =>
                simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
                subst hRest; exact ⟨hDflt, trivial⟩
            | some p =>
                rcases p with ⟨⟨out_R, snap'⟩, caps'⟩
                dsimp only at hRest
                split_ifs at hRest with hBad
                · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
                  subst hRest; exact ⟨hDflt, trivial⟩
                · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
                  subst hRest
                  dsimp only [HndlObsInv] at hInv ⊢
                  rw [hBhUnp.1] at hInv
                  have hMemP := fb3aSupport_runPhaseCapMP_subset P.n_ki MP
                    (hndlKeyIndAnsBudget S bK) _ _ ho
                  obtain ⟨_, ⟨ans, hEncAns, hDecEq⟩, hOLe, hWF, hLoop'⟩ :=
                    hInv gq hGq hBhUnp.2.1 (out_R, snap') hMemP
                  rw [← hBhUnp.2.2.1, ← hBhUnp.2.2.2] at hLoop'
                  refine ⟨⟨?_, hWF⟩, hLoop'⟩
                  unfold ShortAnsAt
                  rw [hDecEq, hEncAns, List.length_append]
                  omega
      · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact ⟨hDflt, trivial⟩

set_option maxHeartbeats 800000 in
/-- Bank-2 cap-freedom on `B_A` under HNDL answer budgets: along
`ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK)`, none of `P.prog`'s Bank-2 syntactic
6-cap guards or Catch-C guards fire on `B_A`. -/
private theorem hndlObsStateT_B_A_eq_evalKernel {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S_R2 : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (b bK : QueryBudget) (qStart : ℕ)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, hndlBhAnsBudget S ℓ b qStart gq ≤ P.nAns1)
    (hLenFit : 1 + P.nIO + P.nAns1 < 2 ^ P.w)
    {T_R2_exec W_R2_exec : ℕ}
    (hKindChain : HndlKindChainWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO P.qTot_bh_cap
      P.cnt0_cap P.cnt1_cap S_R2 T_R2_exec P.c_R2_cap W_R2_exec P.R₂)
    (hObsChain : HndlKindObsChain S ℓ MP b bK qStart P.w P.nIO P.qTot_bh_cap P.cnt0_cap P.cnt1_cap
      P.R₂)
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hBhTot : IsQueryBoundP B_A (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true)
      P.qTot_bh_cap)
    (hBhK1 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true)
      P.cnt1_cap)
    (hBhK0 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true)
      P.cnt0_cap)
    (hFitIO : AllGameQueriesFit P.nIO B_A)
    (hCaps5_init : FB3ACapsFiveOK P.n_ki
      (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap)))) :
    eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK)
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B_A).run st₀) >>= fb3aObsFinComp P S MP)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap)) := by
  let ansK := hndlKeyIndAnsBudget S bK
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
    ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
  have hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + keyIndSpec S) ansB :=
    hndlShortAnsNonemptyAt_mprim_keyInd hPt MP hP hSpqr (fun kq => by
      cases kq <;> dsimp [ansK, hndlKeyIndAnsBudget] <;> omega)
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK) q := by
    rintro (mp | kq)
    · exact le_rfl
    · exact hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S bK kq
  have hPhaseMpBound : ∀ {p_R : RAMProgram P.R₂.r} {t_act t_decl Q_R c_mp : ℕ}
      {post_R : List Bool → RAMSnapshot P.R₂.r → Prop}
      {snap : RAMSnapshot P.R₂.r} {bs : List Bool},
      t_act ≤ t_decl →
      RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R t_act Q_R S_R2
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK))
        (fun s => ∀ a ∈ s, a < S_R2) post_R snap bs →
      RAMPhaseMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R t_act c_mp
        (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK)) snap bs →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none p_R t_decl snap bs))
        (fun q => q matches .inr (.inl _)) c_mp := by
    intro p_R t_act t_decl Q_R c_mp post_R snap bs hLe ⟨c0, hL, hH⟩ hCnt
    have hH_ansB := fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ h => h) hH
    have hCnt_ansB := fb3aRamMPrimCountAt_mono_ans hAnsLe (hCnt c0 hL)
    rw [fb3aSimulateQ_evalRAMPhase_eq_ramExec hL hLe hH_ansB]
    refine (isQueryBoundP_map_iff _ _ _).2 ?_
    exact hndlIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _
      (hndlIsQueryBoundP_of_ramMPrimCountAt hNE hH_ansB hCnt_ansB)
  have hSubBind : ∀ {Pr : ℕ ⊕ KeyIndQuery S → Prop} [DecidablePred Pr] {k : ℕ}
      {A : OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
        (List Bool × RAMSnapshot P.R₂.r)}
      {B : List Bool × RAMSnapshot P.R₂.r →
        OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool},
      IsQueryBoundP (A >>= B) Pr k →
      IsQueryBoundP (A >>= fun _ => pure false) Pr k := by
    intro Pr _ k A B hAB
    induction A using OracleComp.inductionOn generalizing k with
    | pure _ => simp
    | query_bind q kA ihA =>
        rw [bind_assoc, isQueryBoundP_query_bind_iff] at hAB ⊢
        exact ⟨hAB.1, fun u => by
          by_cases hq : Pr q <;>
            (simp only [hq, ↓reduceIte]; exact ihA u (by simpa [hq] using hAB.2 u))⟩
  have hSubAll : ∀ {Pq : ℕ ⊕ KeyIndQuery S → Prop}
      {A : OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK)
        (List Bool × RAMSnapshot P.R₂.r)}
      {B : List Bool × RAMSnapshot P.R₂.r →
        OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool},
      AllQ Pq (A >>= B) → AllQ Pq (A >>= fun _ => pure false) := by
    intro Pq A B hAB
    induction A using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q kA ihA =>
        rw [bind_assoc] at hAB ⊢
        have hs0 := (allQ_query_bind_iff Pq q _).1 hAB
        exact (allQ_query_bind_iff Pq q _).2 ⟨hs0.1, fun u => ihA u (hs0.2 u)⟩
  have hLoopEq : ∀ (X : OracleComp (unifSpec + BhG S ℓ) Bool)
      {snap : RAMSnapshot P.R₂.r} {caps : SixCaps}
      {fuel_bh c0 c1 T_R_rem c_R_rem W_R_rem : ℕ},
      IsQueryBoundP X (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) fuel_bh →
      IsQueryBoundP X (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) c1 →
      IsQueryBoundP X (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) c0 →
      AllGameQueriesFit P.nIO X →
      HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
        T_R_rem c_R_rem W_R_rem snap →
      HndlKindObsLoop S ℓ MP b bK qStart P.w P.nIO P.R₂ fuel_bh c0 c1 snap →
      c_R_rem ≤ caps.1 →
      FB3ACapsFiveOK P.n_ki caps
        (simulateQ simS
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
              P.R₂.handleP (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ))
              (bhGame S ℓ) (kindWire S ℓ Pt).cAOut X fuel_bh snap >>= fun p =>
                evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
                  P.R₂.finishP P.R₂.tFin p.2 (BitCodec.encode p.1) >>= fun q =>
                pure (decodeOrDefault false q.1)))) →
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (((simulateQ (fb3aObsLiftImpl P MP) X).run (some (snap, caps, fuel_bh, c0, c1))) >>=
          fb3aObsFinComp P S MP) =
      simulateQ simS
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
            P.R₂.handleP (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ))
            (bhGame S ℓ) (kindWire S ℓ Pt).cAOut X fuel_bh snap >>= fun p =>
              evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
                P.R₂.finishP P.R₂.tFin p.2 (BitCodec.encode p.1) >>= fun q =>
              pure (decodeOrDefault false q.1))) := by
    intro X
    induction X using OracleComp.inductionOn with
    | pure b_out =>
        intro snap caps fuel_bh c0 c1 T_R_rem c_R_rem W_R_rem _ _ _ _ hLoop _ hcLe hC5
        simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind, StateT.run_pure,
          simulateQ_pure] at hC5 ⊢
        obtain ⟨tF, cF, _, htFDecl, _, hcFLe, _, hHF, _, hCntF, _⟩ :=
          hndlKindLoopWithin_finish_spec hLoop b_out
        have hMpF := hPhaseMpBound htFDecl hHF hCntF
        unfold fb3aObsFinComp
        rw [simulateQ_bind,
          fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps]
        simp only [simulateQ_bind] at hC5 ⊢
        refine Eq.trans ?_
          (hndlRunRestrictedSixCaps_bind_eq_of_bounds P.n_ki hPt MP hP hSpqr ansK false _
            (hndlIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hMpF)
            (le_trans hcFLe hcLe) hC5 fun x _ _ _ _ => rfl)
        refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
        cases o with
        | none => simp
        | some p => rcases p with ⟨⟨out_R, _⟩, _⟩; simp
    | query_bind t mx ih =>
        intro snap caps fuel_bh c0 c1 T_R_rem c_R_rem W_R_rem
          hQT hQK1 hQK0 hFit hLoop hObsLoop hcLe hC5
        rw [isQueryBoundP_query_bind_iff] at hQT hQK1 hQK0
        rcases t with u | gq
        · simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.input_query,
            OracleQuery.cont_query, id_map] at hC5 ⊢
          have hL : ∀ st : FB3AObsState P, simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              ((fb3aObsLiftImpl P MP (Sum.inl u)).run st) =
              ((liftM ((unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK).query (.inl u)) :
                OracleComp _ _) >>= fun v => pure (v, st)) := fun _ => rfl
          have hR : simulateQ simS (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (HasQuery.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                (m := OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))) (.inl u))) =
              (liftM ((unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK).query (.inl u)) :
                OracleComp _ _) := by
            rw [simulateQ_HasQuery_query]; dsimp only [restrictAnsAt]
            rw [simulateQ_HasQuery_query]
            exact hndlSimMPrimShort_inl hPt MP hP hSpqr ansK u
          rw [hR] at hC5
          obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hC5
          change IsQueryBoundP ((liftM ((unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK).query
            (.inl u)) : OracleComp _ _) >>= _) _ _ at bRo bSd bRc bOn bTt
          rw [isQueryBoundP_query_bind_iff] at bRo bSd bRc bOn bTt
          have bAllStep := (allQ_query_bind_iff
            (fun q : ℕ ⊕ KeyIndQuery S =>
              match q with | .inl _ => True | .inr kq => (BitCodec.encode kq).length ≤ P.n_ki)
            (.inl u) _).1 bAll
          rw [hL]; rw [hR]
          simp only [bind_assoc, pure_bind]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
          have hC5v : FB3ACapsFiveOK P.n_ki caps _ :=
            ⟨by simpa [liftPred] using bRo.2 v, by simpa [liftPred] using bSd.2 v,
             by simpa [liftPred] using bRc.2 v, by simpa [liftPred] using bOn.2 v,
             by simpa [liftPred] using bTt.2 v, bAllStep.2 v⟩
          have hIH := ih v
            (by have h := hQT.2 v; split_ifs at h with hc <;> first | exact h | exact absurd hc (by simp [isGameQuery]))
            (by have h := hQK1.2 v; split_ifs at h with hc <;> first | exact h | exact absurd hc (by simp [liftPred]))
            (by have h := hQK0.2 v; split_ifs at h with hc <;> first | exact h | exact absurd hc (by simp [liftPred]))
            (hFit v) hLoop hObsLoop hcLe
            (by simpa only [simulateQ_bind, runRAMHandleLoop, bind_assoc] using hC5v)
          simpa only [simulateQ_bind, runRAMHandleLoop, bind_assoc] using hIH
        · have hGqFit : (BitCodec.encode gq).length ≤ P.nIO := hFit.1
          have hFuelPos : 1 ≤ fuel_bh := by
            rcases hQT.1 with hf | hp
            · exact False.elim (hf rfl)
            · exact hp
          obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel_bh = fuel' + 1 := ⟨fuel_bh - 1, by omega⟩
          have hKindPos : if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0 := by
            by_cases hk1 : bhQueryKind gq = 1
            · simp only [hk1, ↓reduceIte]
              rcases hQK1.1 with hf | hp
              · exact False.elim (hf (by simp [liftPred, hk1]))
              · exact hp
            · simp only [hk1, ↓reduceIte]
              rcases hQK0.1 with hf | hp
              · exact False.elim (hf (by simp [liftPred, hk1]))
              · exact hp
          let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
          let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
          have hStepBh : stepBhCounts (fuel' + 1) c0 c1 gq = some (fuel', c0', c1') := by
            unfold stepBhCounts
            by_cases hk1 : bhQueryKind gq = 1
            · simp only [hk1, ↓reduceIte] at hKindPos
              have hc1Ne : c1 ≠ 0 := by omega
              simp [hk1, hc1Ne, c0', c1']
            · simp only [hk1, ↓reduceIte] at hKindPos
              have hc0Ne : c0 ≠ 0 := by omega
              simp [hk1, hc0Ne, c0', c1']
          obtain ⟨tH, cH, wH, htHDecl, _, hcHLe, _, hHH, _, hCntH, _⟩ :=
            hLoop.2 gq hGqFit hKindPos
          have hMpH := hPhaseMpBound htHDecl hHH
            (fun c0 hL => hndlRamMPrimCountAt_to_modelAdvKLink (hCntH c0 hL))
          have hEncQEq : (bhGame S ℓ).encQ gq = BitCodec.encode gq := rfl
          simp only [runRAMHandleLoop, OracleComp.construct_query_bind, hEncQEq,
            bind_assoc, simulateQ_bind] at hC5 ⊢
          simp only [simulateQ_spec_query, fb3aObsLiftImpl, QueryImpl.add_apply_inr, StateT.run_bind]
          simp only [fb3aObsHandleImpl, StateT.run_mk, hGqFit, ↓reduceIte, hStepBh, simulateQ_bind,
            bind_assoc]
          rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps]
          refine' Eq.trans ?_
            (hndlRunRestrictedSixCaps_bind_eq_of_bounds P.n_ki hPt MP hP hSpqr ansK false _
              (hndlIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hMpH)
              (le_trans hcHLe hcLe) hC5 fun hs caps' hMemH hRemCap hC5' => ?_)
          · refine OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_
            cases o with
            | none =>
                exfalso
                obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hC5
                have hNoNone :=
                  hndlRunRestrictedSixCaps_bind_eq_of_bounds P.n_ki hPt MP hP hSpqr ansK true _
                    (K_cap := fun _ _ => pure false) (K_un := fun _ => pure false)
                    (hndlIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hMpH)
                    (le_trans hcHLe hcLe)
                    ⟨hSubBind bRo, hSubBind bSd, hSubBind bRc, hSubBind bOn, hSubBind bTt, hSubAll bAll⟩
                    (fun _ _ _ _ _ => rfl)
                have key := congrArg (fun c => true ∈ support c) hNoNone
                simp only [mem_support_bind_iff] at key
                obtain ⟨_, _, hF⟩ := key.mp ⟨none, ho, by simp⟩
                simp at hF
            | some p => rcases p with ⟨x, c⟩; rfl
          · rcases hs with ⟨out_R, snap'⟩
            have hMemObs : (out_R, snap') ∈ support
                (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                  (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
                      P.R₂.handleP (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq)
                      snap (BitCodec.encode gq)))) := by
              rwa [fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK]
            obtain ⟨hNe, _, hOLe, _, hObsLoop'⟩ := hObsLoop gq hGqFit hKindPos _ hMemObs
            have hNotBad : ¬ (out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length) := by
              have hT := hTightAns gq
              have hOLe' : out_R.length ≤ hndlBhAnsBudget S ℓ b qStart gq := hOLe
              rintro (hE | hGt)
              · exact hNe hE
              · omega
            obtain ⟨c_R0, hLoadH, hHH0⟩ := hHH
            have hPostH := hndlPost_of_mem_support_evalRAMPhase hLoadH htHDecl
              (fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ h => h) hHH0)
              (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ hMemH)
            have hLoop' := (hPostH hNe).2.2.2
            simp only [hNotBad, ↓reduceIte, simulateQ_pure, pure_bind]
            have hQK1' : IsQueryBoundP (mx ((bhGame S ℓ).decR gq out_R))
                (fun q => liftPred (fun gq' => decide (bhQueryKind gq' = 1)) q = true) c1' := by
              by_cases hk1 : bhQueryKind gq = 1
              · dsimp [c1']; simp only [hk1, ↓reduceIte]
                have h := hQK1.2 ((bhGame S ℓ).decR gq out_R)
                split_ifs at h with hc <;> first | exact h | exact absurd hc (by simp [liftPred, hk1])
              · dsimp [c1']; simp only [hk1, ↓reduceIte]
                have h := hQK1.2 ((bhGame S ℓ).decR gq out_R)
                split_ifs at h with hc <;> first | exact h | exact absurd hc (by simp [liftPred, hk1])
            have hQK0' : IsQueryBoundP (mx ((bhGame S ℓ).decR gq out_R))
                (fun q => liftPred (fun gq' => decide (bhQueryKind gq' ≠ 1)) q = true) c0' := by
              by_cases hk1 : bhQueryKind gq = 1
              · dsimp [c0']; simp only [hk1, ↓reduceIte]
                have h := hQK0.2 ((bhGame S ℓ).decR gq out_R)
                split_ifs at h with hc <;> first | exact h | exact absurd hc (by simp [liftPred, hk1])
              · dsimp [c0']; simp only [hk1, ↓reduceIte]
                have h := hQK0.2 ((bhGame S ℓ).decR gq out_R)
                split_ifs at h with hc <;> first | exact h | exact absurd hc (by simp [liftPred, hk1])
            have hIH := ih ((bhGame S ℓ).decR gq out_R) (caps := caps')
              (by
                have h := hQT.2 ((bhGame S ℓ).decR gq out_R)
                split_ifs at h with hc
                · rwa [Nat.add_sub_cancel] at h
                · exact absurd (by simp [isGameQuery]) hc)
              hQK1' hQK0' (hFit.2 ((bhGame S ℓ).decR gq out_R))
              hLoop' hObsLoop' (by omega)
              (by simpa only [simulateQ_bind, runRAMHandleLoop, bind_assoc] using hC5')
            simp only [simulateQ_bind, runRAMHandleLoop] at hIH ⊢
            exact hIH
  unfold eqOnAnsAt
  rw [fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK] at hCaps5_init ⊢
  unfold OracleRAMTransducer.evalKernel at hCaps5_init ⊢
  have hCInEq : (kindWire S ℓ Pt).cIn.encode () = BitCodec.encode () := rfl
  have hGameEq : (kindWire S ℓ Pt).game = bhGame S ℓ := rfl
  simp only [hCInEq, hGameEq, simulateQ_bind] at hCaps5_init ⊢
  obtain ⟨tI, cI, _, htIDecl, _, hcILe, _, hHI, _, hCntI, _⟩ := hKindChain
  let caps₀ : SixCaps := (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
  have hMpI := hPhaseMpBound htIDecl hHI
    (fun c0 hL => hndlRamMPrimCountAt_to_modelAdvKLink (hCntI c0 hL))
  unfold fb3aObsInitComp
  rw [simulateQ_bind,
    fb3aSimulateQ_restrictAnsAt_runPhaseCapMP P.n_ki hPt MP hP hSpqr ansK _ caps₀]
  simp only [bind_assoc]
  refine' Eq.trans ?_
    (hndlRunRestrictedSixCaps_bind_eq_of_bounds P.n_ki hPt MP hP hSpqr ansK false _
      (hndlIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hMpI)
      hcILe hCaps5_init fun hs caps₁ hMemI hRemCap hC5_1 => ?_)
  · refine OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_
    cases o with
    | none =>
        exfalso
        obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := hCaps5_init
        have hNoNone :=
          hndlRunRestrictedSixCaps_bind_eq_of_bounds P.n_ki hPt MP hP hSpqr ansK true _
            (K_cap := fun _ _ => pure false) (K_un := fun _ => pure false)
            (hndlIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hMpI)
            hcILe
            ⟨hSubBind bRo, hSubBind bSd, hSubBind bRc, hSubBind bOn, hSubBind bTt, hSubAll bAll⟩
            (fun _ _ _ _ _ => rfl)
        have key := congrArg (fun c => true ∈ support c) hNoNone
        simp only [mem_support_bind_iff] at key
        obtain ⟨_, _, hF⟩ := key.mp ⟨none, ho, by simp⟩
        simp at hF
    | some p => rcases p with ⟨x, c⟩; rfl
  · rcases hs with ⟨aBits, snap₀⟩
    simp only [simulateQ_pure, pure_bind]
    have hMemObs0 : (aBits, snap₀) ∈ support
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
              P.R₂.initP P.R₂.tInit (RAMSnapshot.empty P.R₂.r) (BitCodec.encode ())))) := by
      rwa [fb3aSimulateQ_simMPrimShort hPt MP hP hSpqr ansK]
    obtain ⟨c_R_init, hLoadI, hHI0⟩ := hHI
    have hLoop0 := hndlPost_of_mem_support_evalRAMPhase hLoadI htIDecl
      (fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ h => h) hHI0)
      (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ hMemI)
    have hObsLoop0 := hObsChain (aBits, snap₀) hMemObs0
    have hE := hLoopEq B_A hBhTot hBhK1 hBhK0 hFitIO hLoop0 hObsLoop0
      (by dsimp [caps₀] at hRemCap; omega)
      (by have h := hC5_1; simp only [simulateQ_bind] at h ⊢; exact h)
    simp only [simulateQ_bind, simulateQ_pure] at hE
    exact hE

end ObsCapFreedom

/-! ## §2. Stage-1 `evalKernel` `A_ram ↔ A_real` Congruence under `hndlBhGoodAns` -/

section Stage1Bridge

private theorem hndlEvalRAMPhase_post_of_simMPrim {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) {r : ℕ} (w T Q S_mem : ℕ) (p : RAMProgram r)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hStep : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w p T Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
      memOK post snap bs) :
    ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
      (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none p T snap bs))),
      post pr.1 pr.2 := by
  intro pr hpr
  obtain ⟨c₀, hLoad, hHalts⟩ := hStep
  have hSub : ∀ {α : Type} (c : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) α) (x : α),
      x ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
        (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) c)) →
      x ∈ support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))) c) := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure a =>
        intro x hx
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx ⊢
        exact hx
    | query_bind q k ih =>
        intro x hx
        rcases q with u | (pq | bq)
        · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv,
            mem_support_bind_iff] at hx
          obtain ⟨v, _, hv⟩ := hx
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]
          exact ⟨v, by simp, ih v x hv⟩
        · have hShort := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
          simp only [simulateQ_bind, simulateQ_spec_query] at hx
          dsimp only [simMPrimAdv] at hx
          rw [mem_support_bind_iff] at hx
          obtain ⟨y, hy, hx'⟩ := hx
          have hLift : ∀ {β : Type} (pc : ProbComp β) (v : β),
              v ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ)
                (hndlBhGoodAns w S ℓ b qStart))
                (liftM pc : OracleComp (unifSpec + BhGA S ℓ) β)) →
              v ∈ support pc := by
            intro β pc
            induction pc using OracleComp.inductionOn with
            | pure a => intro v hv; simpa using hv
            | query_bind u' f ihp =>
                intro v hv
                change v ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ)
                    (hndlBhGoodAns w S ℓ b qStart))
                  ((liftM ((unifSpec + BhGA S ℓ).query (.inl u')) : OracleComp _ _) >>=
                    fun r => liftM (f r))) at hv
                rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hv
                obtain ⟨r, _, hrv⟩ := hv
                rw [mem_support_bind_iff]; exact ⟨r, by simp, ihp r v hrv⟩
          have hShY : ShortAnsAt (MPrimGA ℓ Pt + BhGA S ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
              (.inl pq) y := by
            refine (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (BhGA S ℓ)
              (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart) pq y).2 ?_
            rcases pq with p' | p'
            · exact hShort (.inl p') y (hLift _ y hy)
            · exact hShort (.inr p') y (hLift _ y hy)
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]
          refine ⟨y, ?_, ih y x hx'⟩
          rw [support_map, Set.mem_image]
          exact ⟨⟨y, hShY⟩, by simp, rfl⟩
        · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv,
            mem_support_bind_iff] at hx
          obtain ⟨y, hy, hx'⟩ := hx
          have hQHy : simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
              (query (spec := unifSpec + BhGA S ℓ) (.inr bq)) =
              Subtype.val <$> query (spec := unifSpec + specAnsPred (BhGA S ℓ)
                (hndlBhGoodAns w S ℓ b qStart)) (.inr bq) := by
            simp [restrictAnsPred, OracleSpec.query]
          rw [hQHy, support_map, Set.mem_image] at hy
          obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
          have hShA : ShortAnsAt (MPrimGA ℓ Pt + BhGA S ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (hndlBhAnsBudget S ℓ b qStart))
              (.inr bq) a :=
            (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (BhGA S ℓ)
              (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart) bq a).2 ha.1
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]
          refine ⟨a, ?_, ih a x hx'⟩
          rw [support_map, Set.mem_image]
          exact ⟨⟨a, hShA⟩, by simp, rfl⟩
  exact hndlPost_of_mem_support_evalRAMPhase hLoad le_rfl hHalts (hSub _ pr hpr)

private noncomputable def hndlHandleLoopOnAnsAt {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (w nAns0 : ℕ) (MP : ModelPrimBundle ℓ Pt) (b : QueryBudget) (qStart : ℕ)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (Z : OracleComp (unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)) Bool) :
    ℕ → RAMSnapshot R₁.r →
    OracleComp (unifSpec + specAnsPred (BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
      (Bool × RAMSnapshot R₁.r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot R₁.r →
      OracleComp (unifSpec + specAnsPred (BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
        (Bool × RAMSnapshot R₁.r))
    (fun b_out _ snap => pure (b_out, snap))
    (fun t _ ih qRem snap =>
      match t with
      | .inl u =>
          (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (BhGA S ℓ)
              (hndlBhGoodAns w S ℓ b qStart)) (.inl u)) : OracleComp _ _) >>= fun v =>
            ih v qRem snap
      | .inr gq =>
          match qRem with
          | 0 => pure (false, snap)
          | qRem' + 1 =>
              simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
                (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
                    (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (ws₁.game.encQ gq))) >>=
                fun p =>
                  @dite _ (ShortAnsAt G_in (fun _ => nAns0) gq (ws₁.game.decR gq p.1))
                    (Classical.propDecidable _)
                    (fun hSh => ih ⟨ws₁.game.decR gq p.1, hSh⟩ qRem' p.2)
                    (fun _ => pure (false, p.2)))
    Z

private theorem hndlRunRAMHandleLoop_eq_onAnsAt {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    {b : QueryBudget} {qStart w n0 nAns0 nIO qFuel1 S_R1 : ℕ} {R₁ : OracleRAMTransducer}
    {ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool}
    (S1 : HndlFB3AStage1Spec S ℓ Pt b qStart w n0 nAns0 nIO qFuel1 S_R1 ws₁ R₁)
    (X : OracleComp (unifSpec + G_in) Bool) :
    ∀ {qRem : ℕ} {rem : Fin S1.K → ℕ} {snap : RAMSnapshot R₁.r},
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) X)
        (fun t => liftPred (fun _ => true) t = true) qRem →
      (∀ k : Fin S1.K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) X)
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k)) →
      AllQ (fun q : ℕ ⊕ G_in.Domain =>
        match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n0)
        (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) X) →
      S1.Inv_loop qRem rem snap →
      simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
        (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
          (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
            (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut X qRem snap)) =
      hndlHandleLoopOnAnsAt w nAns0 MP b qStart R₁ ws₁
        (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) X) qRem snap := by
  induction X using OracleComp.inductionOn with
  | pure b_out =>
      intro qRem rem snap _ _ _ _
      simp [runRAMHandleLoop, hndlHandleLoopOnAnsAt]
  | query_bind t mx ih =>
      intro qRem rem snap hTot hKind hFit hInv
      rcases t with u | gq
      · simp only [simulateQ_query_bind, restrictAnsAt, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq] at hTot hKind hFit ⊢
        have hRunL : runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
            (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
            (liftM ((unifSpec + G_in).query (.inl u)) >>= mx) qRem snap =
            (query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inl u) : OracleComp _ _) >>=
              fun v => runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
                (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut (mx v) qRem snap := by
          simp [runRAMHandleLoop]
        change _ = hndlHandleLoopOnAnsAt w nAns0 MP b qStart R₁ ws₁
          ((query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)) (.inl u)) >>=
            fun v => simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx v)) qRem snap
        have hLoopR : hndlHandleLoopOnAnsAt w nAns0 MP b qStart R₁ ws₁
            ((query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)) (.inl u)) >>=
              fun v => simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx v))
            qRem snap =
            (query (spec := unifSpec + specAnsPred (BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart)) (.inl u) :
              OracleComp _ _) >>= fun v =>
              hndlHandleLoopOnAnsAt w nAns0 MP b qStart R₁ ws₁
                (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx v)) qRem snap := by
          simp [hndlHandleLoopOnAnsAt]
        rw [hRunL, hLoopR]
        simp only [simulateQ_bind]
        have hQ1 : simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
            (query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inl u)) =
            query (spec := unifSpec + BhGA S ℓ) (.inl u) := by
          simp [simMPrimAdv, OracleSpec.query]
        have hQ2 : simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
            (query (spec := unifSpec + BhGA S ℓ) (.inl u)) =
            query (spec := unifSpec + specAnsPred (BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart)) (.inl u) := by
          simp [restrictAnsPred, OracleSpec.query]
        rw [hQ1, hQ2]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        have hTotV : IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx v))
            (fun t => liftPred (fun _ => true) t = true) qRem := by
          have ht := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hTot).2 v
          have hF : liftPred (fun _ : G_in.Domain => true)
              (Sum.inl u : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)).Domain) = false := rfl
          rw [hF] at ht; simpa only [Bool.false_eq_true, ↓reduceIte, id_eq] using ht
        have hKindV : ∀ k, IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx v))
            (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (rem k) := fun k => by
          have hk := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKind k)).2 v
          have hF : liftPred (fun gq => decide (S1.kindOf gq = k))
              (Sum.inl u : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)).Domain) = false := rfl
          rw [hF] at hk; simpa only [Bool.false_eq_true, ↓reduceIte, id_eq] using hk
        have hFitV := (allQ_query_bind_iff _ (.inl u : ℕ ⊕ G_in.Domain) _).1 hFit
        exact ih v hTotV hKindV (hFitV.2 v) hInv
      · simp only [simulateQ_query_bind, restrictAnsAt, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq] at hTot hKind hFit ⊢
        have hTot'0 : IsQueryBoundP
            ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0))
              (.inr gq)) : OracleComp _ _) >>= fun a =>
              simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx a.1))
            (fun t => liftPred (fun _ => true) t = true) qRem := by
          simpa [bind_map_left] using hTot
        have hKind'0 : ∀ k, IsQueryBoundP
            ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0))
              (.inr gq)) : OracleComp _ _) >>= fun a =>
              simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx a.1))
            (fun t => liftPred (fun q' => decide (S1.kindOf q' = k)) t = true) (rem k) := fun k => by
          simpa [bind_map_left] using hKind k
        have hFit'0 : AllQ (fun q : ℕ ⊕ G_in.Domain =>
              match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n0)
            ((liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0))
              (.inr gq)) : OracleComp _ _) >>= fun a =>
              simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx a.1)) := by
          simpa [bind_map_left] using hFit
        have hFuelPos : 0 < qRem := by
          rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 hTot'0).1 with hF | hP0
          · exact False.elim (hF rfl)
          · exact hP0
        obtain ⟨qRem', rfl⟩ : ∃ q', qRem = q' + 1 := ⟨qRem - 1, by omega⟩
        have hKindPos : 0 < rem (S1.kindOf gq) := by
          rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKind'0 (S1.kindOf gq))).1 with hF | hP0
          · exact False.elim (hF (by simp [liftPred]))
          · exact hP0
        have hFitStep := (allQ_query_bind_iff _ (.inr gq : ℕ ⊕ G_in.Domain) _).1 hFit'0
        have hGqLen : (BitCodec.encode gq).length ≤ n0 := hFitStep.1
        have hRunR : runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
            (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
            (liftM ((unifSpec + G_in).query (.inr gq)) >>= mx) (qRem' + 1) snap =
            evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
              (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (ws₁.game.encQ gq) >>= fun p =>
              runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
                (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut
                (mx (ws₁.game.decR gq p.1)) qRem' p.2 := by
          simp [runRAMHandleLoop]
        change _ = hndlHandleLoopOnAnsAt w nAns0 MP b qStart R₁ ws₁
          ((Subtype.val <$> query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)) (.inr gq)) >>=
            fun a => simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx a)) (qRem' + 1) snap
        have hLoopR : hndlHandleLoopOnAnsAt w nAns0 MP b qStart R₁ ws₁
            ((Subtype.val <$> query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)) (.inr gq)) >>=
              fun a => simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx a)) (qRem' + 1) snap =
            simulateQ (restrictAnsPred (spec := BhGA S ℓ) (hndlBhGoodAns w S ℓ b qStart))
              (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
                  (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (ws₁.game.encQ gq))) >>= fun p =>
              @dite _ (ShortAnsAt G_in (fun _ => nAns0) gq (ws₁.game.decR gq p.1))
                (Classical.propDecidable _)
                (fun _ => hndlHandleLoopOnAnsAt w nAns0 MP b qStart R₁ ws₁
                  (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx (ws₁.game.decR gq p.1))) qRem' p.2)
                (fun _ => pure (false, p.2)) := by
          rw [bind_map_left]
          conv_lhs =>
            unfold hndlHandleLoopOnAnsAt
            rw [show (query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)) (.inr gq) :
                  OracleComp _ _) =
                liftM ((unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)).query (.inr gq)) from rfl,
              OracleComp.construct_query_bind]
          dsimp only
          refine congrArg₂ (· >>= ·) rfl (funext fun p => ?_)
          split_ifs <;> rfl
        rw [hRunR, hLoopR]
        simp only [simulateQ_bind]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_
        have hp' : p ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ)
            (hndlBhGoodAns w S ℓ b qStart))
          (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
            (evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
              (stepFuel w R₁.tStep R₁.tStepK ws₁.game gq) snap (BitCodec.encode gq)))) := by
          rw [S1.hEncQ] at hp; exact hp
        obtain ⟨hLenP, hEncP, hInv'⟩ := hndlEvalRAMPhase_post_of_simMPrim hPt MP hP hSpqr b qStart
          w _ _ S1.S_mem_card R₁.handleP (S1.hHandle qRem' rem snap gq hInv hKindPos hGqLen).1 p hp'
        have hSh : ShortAnsAt G_in (fun _ => nAns0) gq (ws₁.game.decR gq p.1) := by
          change (BitCodec.encode (⟨gq, ws₁.game.decR gq p.1⟩ : Σ q', G_in.Range q')).length ≤
            (BitCodec.encode gq).length + nAns0
          rw [← hEncP, List.length_append]; omega
        simp only [hSh, ↓reduceDIte]
        have hTot' : IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx (ws₁.game.decR gq p.1)))
            (fun t => liftPred (fun _ => true) t = true) qRem' := by
          have ht := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hTot'0).2 ⟨ws₁.game.decR gq p.1, hSh⟩
          have hT : liftPred (fun _ : G_in.Domain => true)
              (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)).Domain) = true := rfl
          rw [hT] at ht; simpa only [↓reduceIte, Nat.add_sub_cancel] using ht
        have hKind' : ∀ k, IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) (mx (ws₁.game.decR gq p.1)))
            (fun t => liftPred (fun q' => decide (S1.kindOf q' = k)) t = true)
            (Function.update rem (S1.kindOf gq) (rem (S1.kindOf gq) - 1) k) := fun k => by
          have hk := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKind'0 k)).2 ⟨ws₁.game.decR gq p.1, hSh⟩
          by_cases hEq : k = S1.kindOf gq
          · subst hEq; rw [Function.update_self]
            have hT : liftPred (fun q' => decide (S1.kindOf q' = S1.kindOf gq))
                (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)).Domain) = true := by
              simp [liftPred]
            rw [hT] at hk; simpa only [↓reduceIte] using hk
          · rw [Function.update_of_ne hEq]
            have hF : liftPred (fun q' => decide (S1.kindOf q' = k))
                (Sum.inr gq : (unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)).Domain) = false := by
              simp [liftPred, Ne.symm hEq]
            rw [hF] at hk; simpa only [Bool.false_eq_true, ↓reduceIte] using hk
        exact ih (ws₁.game.decR gq p.1) hTot' hKind' (hFitStep.2 ⟨ws₁.game.decR gq p.1, hSh⟩) hInv'

private theorem hndlEvalKernel_r1_congr_eqOnAnsPred {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    {b : QueryBudget} {qStart w n0 nAns0 nIO qFuel1 S_R1 : ℕ} {R₁ : OracleRAMTransducer}
    {ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool}
    (S1 : HndlFB3AStage1Spec S ℓ Pt b qStart w n0 nAns0 nIO qFuel1 S_R1 ws₁ R₁)
    {A₁ A₂ : OracleComp (unifSpec + G_in) Bool}
    (hEqA : eqOnAnsAt (spec := G_in) (fun _ => nAns0) A₁ A₂)
    (hTotA : IsQueryBoundP A₂ (fun t => liftPred (fun _ => true) t = true) qFuel1)
    (hKindA : ∀ k : Fin S1.K, IsQueryBoundP A₂
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hFitA : AllGameQueriesFit n0 A₂) :
    eqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)
      (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (R₁.evalKernel w RAMMacros.none ws₁ (fun _ => A₁) () qFuel1))
      (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (R₁.evalKernel w RAMMacros.none ws₁ (fun _ => A₂) () qFuel1)) := by
  have hTotZ2 : IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) A₂)
      (fun t => liftPred (fun _ => true) t = true) qFuel1 :=
    hndlIsQueryBoundP_restrictAnsAt_inr (fun _ => nAns0) (fun _ => true) A₂ hTotA
  have hKindZ2 : ∀ k : Fin S1.K,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) A₂)
        (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k) :=
    fun k => hndlIsQueryBoundP_restrictAnsAt_inr (fun _ => nAns0)
      (fun gq => decide (S1.kindOf gq = k)) A₂ (hKindA k)
  have hFitZ2 : AllQ (fun q : ℕ ⊕ G_in.Domain =>
        match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n0)
      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => nAns0)) A₂) := by
    let Pq : ℕ ⊕ G_in.Domain → Prop :=
      fun q => match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n0
    refine allQ_simulateQ Pq Pq _ (fun q hq => ?_) A₂
      (hndlAllQ_of_allGameQueriesFit Pq (fun _ => trivial) (fun _ ht => ht) A₂ hFitA)
    rcases q with u | gq
    · simpa [restrictAnsAt] using
        allQ_query (T := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)) Pq (.inl u) trivial
    · dsimp only [restrictAnsAt]
      exact allQ_map Pq
        (liftM (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0))
          (.inr gq)) : OracleComp _ _) Subtype.val
        (allQ_query (T := unifSpec + MainSecurity.specAnsAt G_in (fun _ => nAns0)) Pq (.inr gq) hq)
  unfold eqOnAnsAt at hEqA
  unfold eqOnAnsPred OracleRAMTransducer.evalKernel
  simp only [simulateQ_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
  have hp₀' : p₀ ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ)
      (hndlBhGoodAns w S ℓ b qStart))
    (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + BhGA S ℓ) w RAMMacros.none R₁.initP R₁.tInit
        (RAMSnapshot.empty R₁.r) (BitCodec.encode ())))) := by
    have hIn : ws₁.cIn.encode () = BitCodec.encode () := S1.hInEnc
    rw [hIn] at hp₀; exact hp₀
  have hInv0 := hndlEvalRAMPhase_post_of_simMPrim hPt MP hP hSpqr b qStart
    w R₁.tInit S1.qInit S1.S_mem_card R₁.initP S1.hInitHalts p₀ hp₀'
  have hLoop1 := hndlRunRAMHandleLoop_eq_onAnsAt hPt MP hP hSpqr S1 A₁
    (hEqA.symm ▸ hTotZ2) (fun k => hEqA.symm ▸ hKindZ2 k) (hEqA.symm ▸ hFitZ2) hInv0
  have hLoop2 := hndlRunRAMHandleLoop_eq_onAnsAt hPt MP hP hSpqr S1 A₂
    hTotZ2 hKindZ2 hFitZ2 hInv0
  rw [hLoop1, hEqA, ← hLoop2]

end Stage1Bridge

/-! ## §3. Abstract Flat Bank-`0..3` HNDL 2-Stage Linker (`flatBank3Abort_hndl_keyInd_link_slack`) -/

section AbstractFlatHndlLinker

set_option maxHeartbeats 800000 in
/-- Flat Bank-`0..3` HNDL 2-stage linker (`MPrimGA`-free Stage 1 + `.revealDhSecrets`-forwarding
Stage 2), outputting `BoundedAdv (KeyIndAdversary S) b_ki` with `KeyIndHndlMPrimRAMWithinWords`,
widened `KeyIndHndlMPrimRAMWithin`, and `deqOnAnsAt (hndlKeyIndAnsBudget S b_ki)`. -/
private theorem flatBank3Abort_hndl_keyInd_link_slack {ι_in : Type} {G_in : OracleSpec ι_in}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (b b_ki : QueryBudget) (qStart : ℕ)
    {ι_T₁ : Type} {T₁ : OracleSpec ι_T₁}
    (ws₁ : TransducerWireSpec G_in (MPrimGA ℓ Pt + BhGA S ℓ) T₁ Unit Unit Bool Bool)
    (S_R1 S_R2 : ℕ) (hSR1Le : S_R1 ≤ bankSz P.w) (hSR2Le : S_R2 ≤ bankSz P.w)
    (S1 : HndlFB3AStage1Spec S ℓ Pt b qStart P.w P.n0 P.nAns0 P.nIO P.qFuel1 S_R1 ws₁ P.R₁)
    (hDecEncG : ∀ gq : G_in.Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []))
    {D_A D_B : ℕ} (hpA : ramProgramBits P.p_A ≤ D_A)
    (hPCImm : 28 * (P.R₁.initP.length + P.R₁.handleP.length + P.R₁.finishP.length +
        P.R₂.initP.length + P.R₂.handleP.length + P.R₂.finishP.length) + 12 * D_A + 2000 < immCapC)
    (hDB : 512 * D_A + relocTransducer1BitsTight P.R₁ + relocTransducer1BitsTight P.R₂ + 200000 ≤ D_B)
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
    (hCapsKi : P.q_ro_cap ≤ b_ki.q_ro ∧ P.q_send_cap ≤ S.N_send_tot ∧
      P.q_recv_cap ≤ S.N_recv_tot ∧ P.q_tot_cap ≤ b_ki.q_total ∧ P.q_on_cap ≤ b_ki.q_on)
    (dOut_A : Bool) {T_A Q_A S_A T_R2_tot W_R2_tot T_exec T_ki cAdvK : ℕ}
    (hTLe : T_exec ≤ T_ki) (hcLe : P.c_R1_cap + P.c_R2_cap ≤ cAdvK)
    (hKindChain : HndlKindChainWithin (Pt := Pt) S ℓ b b_ki qStart P.w P.nIO P.qTot_bh_cap
      P.cnt0_cap P.cnt1_cap S_R2 T_R2_tot P.c_R2_cap W_R2_tot P.R₂)
    (hObsChain : HndlKindObsChain S ℓ MP b b_ki qStart P.w P.nIO P.qTot_bh_cap P.cnt0_cap
      P.cnt1_cap P.R₂)
    (A_real : OracleComp (unifSpec + G_in) Bool)
    (hHaltsA : RAMPhaseHaltsStepAt G_in P.w P.p_A T_A Q_A S_A (fun _ => P.nAns0)
      (fun s => ∀ a ∈ s, a < bankSz P.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty P.r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere G_in P.w
      (fun rawLen bs => rawLen ≤ P.n0 ∧ ∃ gq : G_in.Domain, bs = BitCodec.encode gq)
      P.p_A T_A (fun _ => P.nAns0) (RAMSnapshot.empty P.r_A) (BitCodec.encode ()))
    (hEqA : eqOnAnsAt (spec := G_in) (fun _ => P.nAns0)
      (evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) A_real)
    (hTotA : IsQueryBoundP A_real (fun t => liftPred (fun _ => true) t = true) P.qFuel1)
    (hKindA : ∀ k : Fin S1.K, IsQueryBoundP A_real
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k))
    (hFitA : AllGameQueriesFit P.n0 A_real)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hDeqBA : deqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns P.w S ℓ b qStart)
      B_A
      (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
        (P.R₁.evalKernel P.w RAMMacros.none ws₁ (fun _ => A_real) () P.qFuel1)))
    (hBhTot : IsQueryBoundP B_A (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true)
      P.qTot_bh_cap)
    (hBhK1 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true)
      P.cnt1_cap)
    (hBhK0 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true)
      P.cnt0_cap)
    (hFitIO : AllGameQueriesFit P.nIO B_A)
    (hCaps5_init : FB3ACapsFiveOK P.n_ki
      (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap))))
    (hTime : T_A + fb3aStepGlueA P.n0 P.nAns0 P.w * P.qFuel1 +
      2 * (P.R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + P.R₁.tFin) +
      fb3aStepGlueBh P.nIO P.nAns1 * P.qTot_bh_cap +
      22 * P.nIO + 2 * T_R2_tot + 12 * P.c_R2_cap + 140 * P.q_tot_cap + 450 ≤ T_exec) :
    ∃ advK_ram : BoundedAdv (KeyIndAdversary S) b_ki,
      KeyIndHndlMPrimRAMWithinWords ℓ S MP P.w P.n_ki T_exec D_B b_ki
        (P.c_R1_cap + P.c_R2_cap) W_R2_tot advK_ram.1.run ∧
      KeyIndHndlMPrimRAMWithin ℓ Pt S MP P.w P.n_ki T_ki D_B b_ki cAdvK advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap))
        advK_ram.1.run := by
  have hw11 : 11 ≤ P.w := by have := G.hw_lo; omega
  have hProgBits : ramProgramBits P.prog + (BitCodec.encode false).length ≤ D_B :=
    le_trans (P.ramProgramBits_prog_le G hpA hPCImm) hDB
  -- 1. Construct `advK_ram` with unconditional syntactic 6-cap `QueryBounded` + `AllGameQueriesFit`
  let g_exec : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
    fun x => evalOracleRAM P.w RAMMacros.none P.prog false T_exec x
  let oa_adv := simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g_exec ())
  obtain ⟨hQB_prog, hFit_prog, hQKi_exec, hQMp_exec⟩ :=
    queryBounded_and_fit_prog P MP b_ki hw11 hCapsKi T_exec
  let advK_ram : BoundedAdv (KeyIndAdversary S) b_ki := ⟨⟨oa_adv⟩, hQB_prog⟩
  -- 2. Unpack `c_A0` and transfer `hTotA`, `hKindA` from `A_real` to `ramExec P.p_A T_A c_A0`
  obtain ⟨c_A0, hLoadA0, hHaltsA0⟩ := hHaltsA
  have hCanonA0 := hCanonA c_A0 hLoadA0
  have hEqA_map : fb3aDecOptBool dOut_A <$>
      simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0) =
      simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0)) A_real := by
    unfold eqOnAnsAt at hEqA
    rw [fb3aEvalOracleRAM_eq_map_ramExec hLoadA0, simulateQ_map] at hEqA
    exact hEqA
  have hTotBnd0 : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun _ => true) t = true) P.qFuel1 := by
    refine (isQueryBoundP_map_iff _ (fb3aDecOptBool dOut_A) _).1 ?_
    rw [hEqA_map]
    exact hndlIsQueryBoundP_restrictAnsAt_inr (fun _ => P.nAns0) (fun _ => true) A_real hTotA
  have hKindBnd0 : ∀ k : Fin S1.K, IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_in) (fun _ => P.nAns0))
        (ramExec (spec := G_in) P.w P.p_A T_A c_A0))
      (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k) := fun k => by
    refine (isQueryBoundP_map_iff _ (fb3aDecOptBool dOut_A) _).1 ?_
    rw [hEqA_map]
    exact hndlIsQueryBoundP_restrictAnsAt_inr (fun _ => P.nAns0)
      (fun gq => decide (S1.kindOf gq = k)) A_real (hKindA k)
  -- 3. `KeyIndHndlMPrimRAMWithinWords` and widened `KeyIndHndlMPrimRAMWithin`
  obtain ⟨c₀, hLoad₀, _, _, _, _, _, _⟩ :=
    fb3aRamLoad_unit_empty (r := P.regs) (w := P.w) (by omega)
  let ansK_w : KeyIndQuery S → ℕ := hndlKeyIndAnsBudgetWords S b_ki P.n_ki
  have hSafeW := hndlProg_safe P G b b_ki qStart ansK_w
    (hndlKeyIndAnsBudgetWords_le_hndlKeyIndAnsChal S b_ki P.n_ki) ws₁ S_R1 S_R2
    hSR1Le hSR2Le S1 hDecEncG hLenA hLen40_R1 hLen40_R2 hnKiFit hLenFit hLen0Fit hTightAns
    hSlot0 hSlot1 hCapsFit hKindChain hLoadA0 hHaltsA0 hCanonA0 hKindBnd0 hTime hLoad₀
  obtain ⟨hHaltW, hCanW, hWdsW⟩ :=
    fb3aSafeFrom_to_phase_certs P hPt MP hP hSpqr (ansK := ansK_w)
      (fun kq => by cases kq <;> dsimp [ansK_w, hndlKeyIndAnsBudgetWords, hndlKeyIndAnsBudget] <;> omega)
      (Q := b_ki.q_total + (P.c_R1_cap + P.c_R2_cap)) hw11 (by omega) hLoad₀ hSafeW
  have hAdvK_words : KeyIndHndlMPrimRAMWithinWords ℓ S MP P.w P.n_ki T_exec D_B b_ki
      (P.c_R1_cap + P.c_R2_cap) W_R2_tot advK_ram.1.run := by
    refine ⟨⟨g_exec,
      hndlIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQKi_exec,
      hndlIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQMp_exec,
      ⟨4 * 2 ^ (P.w - 4), P.regs, P.prog, false, hProgBits, fun x _ => ?_⟩, rfl⟩, hFit_prog⟩
    cases x
    exact ⟨hHaltW, hCanW, hWdsW, rfl⟩
  have hAdvK_mprim : KeyIndHndlMPrimRAMWithin ℓ Pt S MP P.w P.n_ki T_ki D_B b_ki cAdvK
      advK_ram.1.run := by
    let ansK_0 := hndlKeyIndAnsBudget S b_ki
    have hAns2_0 : ∀ kq : KeyIndQuery S, 2 ≤ ansK_0 kq := fun kq => by
      cases kq <;> dsimp [ansK_0, hndlKeyIndAnsBudget] <;> omega
    have hSafeExec0 := hndlProg_safe P G b b_ki qStart ansK_0
      (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S b_ki) ws₁ S_R1 S_R2
      hSR1Le hSR2Le S1 hDecEncG hLenA hLen40_R1 hLen40_R2 hnKiFit hLenFit hLen0Fit hTightAns
      hSlot0 hSlot1 hCapsFit hKindChain hLoadA0 hHaltsA0 hCanonA0 hKindBnd0 hTime hLoad₀
    have hSafeKi0 := hndlProg_safe P G b b_ki qStart ansK_0
      (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S b_ki) ws₁ S_R1 S_R2
      hSR1Le hSR2Le S1 hDecEncG hLenA hLen40_R1 hLen40_R2 hnKiFit hLenFit hLen0Fit hTightAns
      hSlot0 hSlot1 hCapsFit hKindChain hLoadA0 hHaltsA0 hCanonA0 hKindBnd0
      (le_trans hTime hTLe) hLoad₀
    obtain ⟨⟨c₀_ex, hL_ex, hH_ex⟩, _, _⟩ :=
      fb3aSafeFrom_to_phase_certs P hPt MP hP hSpqr (ansK := ansK_0) hAns2_0
        (Q := b_ki.q_total + (P.c_R1_cap + P.c_R2_cap)) hw11 (by omega) hLoad₀ hSafeExec0
    obtain ⟨hHaltKi, hCanKi, _⟩ :=
      fb3aSafeFrom_to_phase_certs P hPt MP hP hSpqr (ansK := ansK_0) hAns2_0
        (Q := b_ki.q_total + cAdvK) hw11 (by omega) hLoad₀ hSafeKi0
    refine ⟨⟨g_exec,
      hndlIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQKi_exec,
      isQueryBoundP_mono_nat
        (hndlIsQueryBoundP_mono_pred (fun t h => by rcases t with _ | (_ | _) <;> exact h) _ hQMp_exec)
        hcLe,
      ⟨4 * 2 ^ (P.w - 4), P.regs, P.prog, false, hProgBits, fun x _ => ?_⟩, rfl⟩, hFit_prog⟩
    cases x
    refine ⟨hHaltKi, hCanKi, ?_⟩
    unfold eqOnAnsAt
    dsimp only [g_exec]
    rw [fb3aEvalOracleRAM_eq_map_ramExec hL_ex, fb3aEvalOracleRAM_eq_map_ramExec hL_ex,
      simulateQ_map, simulateQ_map, ← simulateQ_ramExec_eq_of_halts_le hTLe hH_ex]
  -- 4. Bridge `A_ram ↔ A_real` through `R₁.evalKernel` under `hndlBhGoodAns`
  have hSimEqR1 := hndlEvalKernel_r1_congr_eqOnAnsPred hPt MP hP hSpqr S1 hEqA hTotA hKindA hFitA
  let B₁ : OracleComp (unifSpec + BhGA S ℓ) Bool :=
    simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
      (P.R₁.evalKernel P.w RAMMacros.none ws₁
        (fun _ => evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) () P.qFuel1)
  have hDeqB1 : deqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns P.w S ℓ b qStart) B_A B₁ :=
    hDeqBA.trans (deqOnAnsPred.of_eqOnAnsPred hSimEqR1.symm)
  -- 5. Assemble the 3-step `deqOnAnsAt` chain: `R₂.evalKernel B_A` ↔ `StateT B_A` ↔ `StateT B₁` ↔ `P.prog`
  have hKernelEq := hndlObsStateT_B_A_eq_evalKernel P S_R2 hPt MP hP hSpqr b b_ki qStart
    hTightAns hLenFit hKindChain hObsChain hBhTot hBhK1 hBhK0 hFitIO hCaps5_init
  have hStateT_deq : deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B_A).run st₀) >>= fb3aObsFinComp P S MP)
      (fb3aObsInitComp P S MP >>= fun st₀ =>
        ((simulateQ (fb3aObsLiftImpl P MP) B₁).run st₀) >>= fb3aObsFinComp P S MP) := by
    unfold deqOnAnsAt
    rw [simulateQ_bind, simulateQ_bind]
    refine fb3aDeqS_bind_of_mem_support _ fun st₀ hst₀ => ?_
    have hInv₀ := hndlObsInitComp_inv P S MP b b_ki qStart hObsChain hst₀
    exact deqOnAnsAt_stateT_of_deqOnAnsPred (hndlBhGoodAns P.w S ℓ b qStart)
      (hndlKeyIndAnsBudget S b_ki) (HndlObsInv P S MP b b_ki qStart) (fb3aObsHandleImpl P S MP)
      (hndlObsHandleImpl_fit_inv P S MP b b_ki qStart) hDeqB1 st₀ hInv₀
      (fun _ _ => deqOnAnsAt.refl _ _)
  have hProgDeq := hndlProg_obs_deq P G hPt MP hP hSpqr b b_ki qStart ws₁ S_R1 S_R2 hSR1Le hSR2Le
    S1 hDecEncG hLenA hLen40_R1 hLen40_R2 hnKiFit hLenFit hLen0Fit hTightAns hSlot0 hSlot1 hCapsFit
    dOut_A hKindChain hObsChain hLoadA0 hHaltsA0 hCanonA0 hTotBnd0 hKindBnd0 hTime
  have hDeqFinal : deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (P.R₂.evalKernel P.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () P.qTot_bh_cap))
      advK_ram.1.run :=
    (deqOnAnsAt.of_eqOnAnsAt hKernelEq.symm).trans (hStateT_deq.trans hProgDeq.symm)
  exact ⟨advK_ram, hAdvK_words, hAdvK_mprim, hDeqFinal⟩

end AbstractFlatHndlLinker

/-! ## §4. Concrete Flat 2-Stage CLI HNDL Handshake Linker (`flatLink_cli_hndl_keyInd`) -/

section ConcreteCliHndlKind

private theorem ramCanonQueriesWhere_mono_pred {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {P₁ P₂ : ℕ → List Bool → Prop} (hImp : ∀ rawLen bs, P₁ rawLen bs → P₂ rawLen bs) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere spec w P₁ p maxTime ansB fuel c →
      ramCanonQueriesWhere spec w P₂ p maxTime ansB fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, h => by
      refine ⟨?_, fun st hst => ?_⟩
      · cases hp : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len outR outLen =>
                intro hT; have h1 := h.1; rw [hp] at h1; exact hImp _ _ (h1 hT)
            | _ => trivial
      · have h2 := h.2 st hst
        cases st with
        | next c' => exact ramCanonQueriesWhere_mono_pred hImp h2
        | _ => trivial

private theorem ramPhaseCanonQueriesWhere_mono_pred {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {P₁ P₂ : ℕ → List Bool → Prop} (hImp : ∀ rawLen bs, P₁ rawLen bs → P₂ rawLen bs)
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere spec w P₁ p maxTime ansB snap bs) :
    RAMPhaseCanonQueriesWhere spec w P₂ p maxTime ansB snap bs :=
  fun c₀ hL => ramCanonQueriesWhere_mono_pred hImp (h c₀ hL)

private theorem bankSz_mul_16_h {w : ℕ} (hw : 64 ≤ w) : 16 * bankSz w = 2 ^ w := by
  unfold bankSz
  have h1 : 16 = 2 ^ 4 := by decide
  rw [h1, ← Nat.pow_add, show 4 + (w - 4) = w by omega]

private theorem ramWidthOK_lt_two_pow_h {w A B : ℕ} (h : RAMWidthOK w A B) :
    (A + B + 1) * (w + 1) < 2 ^ w :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le h)

private theorem ramWidthOK_mono_h {w A₁ A₂ B : ℕ} (hLe : A₁ ≤ A₂)
    (h : RAMWidthOK w A₂ B) : RAMWidthOK w A₁ B := by
  unfold RAMWidthOK at h ⊢
  exact le_trans (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_right _ (by omega))) 1) h

private theorem ramTime_mono_c_h {c₁ c₂ q n : ℕ} (h : c₁ ≤ c₂) :
    ramTime c₁ q n ≤ ramTime c₂ q n := by
  unfold ramTime ramTimeK ramQueryIOK ramTime0
  have h1 := Nat.mul_le_mul_right ((q + 1) * (n + 1)) h
  have h2 := Nat.mul_le_mul_left 2 h1
  omega

private theorem cli_nIO_lt_bankSz_h (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w T_A n : ℕ) (hw64 : 64 ≤ w)
    (hW_model : RAMWidthOK w
      (16 * CryptoVerification.E2E.Abstract.modelAddrBudget S ℓ qep b qStart qs T_A n)
      (sessionIOBound ℓ qep n)) :
    16 * sessionIOBound ℓ qep n + 16 < bankSz w := by
  have hPow := bankSz_mul_16_h hw64
  have hWVal := ramWidthOK_lt_two_pow_h hW_model
  have h1 : 16 * (16 * sessionIOBound ℓ qep n + 16) ≤
      (16 * CryptoVerification.E2E.Abstract.modelAddrBudget S ℓ qep b qStart qs T_A n +
        sessionIOBound ℓ qep n + 1) * 65 := by
    have hM2 : 16 * sessionIOBound ℓ qep n + 16 ≤
        CryptoVerification.E2E.Abstract.modelAddrBudget S ℓ qep b qStart qs T_A n := by
      unfold CryptoVerification.E2E.Abstract.modelAddrBudget; dsimp only
      have hT : 16 * sessionIOBound ℓ qep n + 16 ≤
          ramTime (CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart
            (∑ k ∈ Finset.range qStart, qs k) (Finset.sup (Finset.range qStart) qs) qep ℓ +
            CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart
            (∑ k ∈ Finset.range qStart, qs k) (Finset.sup (Finset.range qStart) qs) qep ℓ)
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) := by
        unfold ramTime ramTimeK ramQueryIOK ramTime0
        have hQ1 : sessionIOBound ℓ qep n + 1 ≤
            (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k + 1) *
              (sessionIOBound ℓ qep n + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      omega
    omega
  have h2 := le_trans h1 (Nat.mul_le_mul_left _ (by omega : 65 ≤ w + 1))
  omega

private theorem cli_sr1_le_bankSz_h {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {n : ℕ} (hw64 : 64 ≤ w)
    (hW_adapt : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) ≤
      bankSz w := by
  have hPow := bankSz_mul_16_h hw64
  have hWVal := ramWidthOK_lt_two_pow_h hW_adapt
  have hMul : 16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) ≤
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) +
        sessionIOBound ℓ qep n + 1) * (w + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  omega

private theorem cli_sr2_le_bankSz_h {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {n S_R2 : ℕ} (hw64 : 64 ≤ w)
    (hW_kind : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hSR2 : S_R2 ≤
      2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
        sessionIOBound ℓ qep n + 2) :
    S_R2 ≤ bankSz w := by
  have hPow := bankSz_mul_16_h hw64
  have hWVal := ramWidthOK_lt_two_pow_h hW_kind
  have hPos : 2 ≤ 2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) := by
    have hM1 : 1 ≤ modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
      unfold modelRAMTime ramTime ramTimeK ramQueryIOK ramTime0; dsimp only; omega
    omega
  have hMul : 16 * S_R2 ≤ (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
      sessionIOBound ℓ qep n + 1) * 32 := by omega
  have h1 := le_trans hMul (Nat.mul_le_mul_left _ (by omega : 32 ≤ w + 1))
  omega

private theorem cli_capsFit_h (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n c2_exec : ℕ) (hw64 : 64 ≤ w)
    (hSR1Le : ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n) ≤ bankSz w)
    (hW_kind : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hc2Le : c2_exec ≤ modelStepCostMin S ℓ qep b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let b_ki := keyIndReductionBudget S qStart b
    qTot < 2 ^ w ∧ 0 < 2 ^ w ∧ c2_exec < 2 ^ w ∧
    min b_ki.q_ro b_ki.q_total < 2 ^ w ∧ min S.N_send_tot b_ki.q_total < 2 ^ w ∧
    min S.N_recv_tot b_ki.q_total < 2 ^ w ∧ min b_ki.q_on b_ki.q_total < 2 ^ w ∧
    b_ki.q_total < 2 ^ w ∧ qTot < 2 ^ w ∧
    bhKindCounts b qStart qDR 0 < 2 ^ w ∧ bhKindCounts b qStart qDR 1 < 2 ^ w := by
  intro qDR qTot b_ki
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let nIO := sessionIOBound ℓ qep n
  have hPow := bankSz_mul_16_h hw64
  have hWVal := ramWidthOK_lt_two_pow_h hW_kind
  have hQTotLt : qTot < bankSz w := by
    have h1 : qTot + 1 ≤ ramTime c1_exec qTot nIO := by
      have hMul : qTot + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_right _ (by omega)
      unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
    dsimp only [c1_exec, qTot, qDR, nIO] at h1 ⊢
    omega
  have hC2Lt : c2_exec < bankSz w := by
    have h1 : c2_exec ≤ ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO := by
      have hC : modelStepCostMin S ℓ qep b qStart qs ≤
          ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO := by
        unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
      exact le_trans hc2Le hC
    have h2 : ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO ≤
        modelRAMTime S ℓ qep b qStart qs nIO :=
      ramTime_mono_c_h (Nat.min_le_left _ _)
    have h3 : modelRAMTime S ℓ qep b qStart qs nIO < bankSz w := by
      have hM : 16 * modelRAMTime S ℓ qep b qStart qs nIO ≤
          (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
            modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) := by
        have : 16 * modelRAMTime S ℓ qep b qStart qs nIO ≤
            (modelRAMTime S ℓ qep b qStart qs nIO) * (w + 1) := by
          calc 16 * modelRAMTime S ℓ qep b qStart qs nIO
              = modelRAMTime S ℓ qep b qStart qs nIO * 16 := Nat.mul_comm _ _
            _ ≤ modelRAMTime S ℓ qep b qStart qs nIO * (w + 1) := Nat.mul_le_mul_left _ (by omega)
        exact le_trans this (Nat.mul_le_mul_right _ (by omega))
      dsimp only [nIO] at hM ⊢; omega
    omega
  have hBkiTot : b_ki.q_total ≤ 2 * qTot := by
    dsimp [b_ki, qTot]; unfold keyIndReductionBudget; dsimp only
    have := Nat.min_le_left qStart S.N_send_tot
    omega
  have hCnt0 : bhKindCounts b qStart qDR 0 ≤ qTot := by dsimp [bhKindCounts, qTot]; omega
  have hCnt1 : bhKindCounts b qStart qDR 1 ≤ qTot := by dsimp [bhKindCounts, qTot]; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

private theorem cli_ramWidthOK_adapt_h
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_A n : ℕ}
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n) := by
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  let cBoth := CryptoVerification.E2E.bhAdapterCostBudget S b qStart qDR ℓ +
    CryptoVerification.E2E.bhAdapterCostBudgetByKind S b qStart qDR ℓ
  have hRt : ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO ≤ ramTime cBoth qTot nIO :=
    ramTime_mono_c_h (le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _))
  refine ramWidthOK_mono_h ?_ hW
  dsimp only [cBoth, qTot, qDR, nIO] at hRt ⊢
  unfold cliAddrBudget CryptoVerification.E2E.Abstract.modelAddrBudget
    CryptoVerification.E2E.Abstract.cliTimeAdapted
  dsimp only; omega

private theorem model_ramWidthOK_kind_h
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_B n : ℕ}
    (hW : RAMWidthOK w
      (16 * CryptoVerification.E2E.Abstract.modelAddrBudget S ℓ qep b qStart qs T_B n)
      (sessionIOBound ℓ qep n)) :
    RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n) := by
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  let c₁ := CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let c₂ := CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  have hT₁ : modelRAMTime S ℓ qep b qStart qs nIO ≤ ramTime (c₁ + c₂) qTot nIO :=
    ramTime_mono_c_h (Nat.le_add_right _ _)
  have hT₂ : modelRAMTimeByKind S ℓ qep b qStart qs nIO ≤ ramTime (c₁ + c₂) qTot nIO :=
    ramTime_mono_c_h (Nat.le_add_left _ _)
  refine ramWidthOK_mono_h ?_ hW
  dsimp only [c₁, c₂, qTot, qDR, qInst, nIO] at hT₁ hT₂ ⊢
  unfold CryptoVerification.E2E.Abstract.modelAddrBudget; dsimp only; omega

private theorem bhTargetAdvPerInstanceBounded_to_flat_h {S : Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hBh : Computational.Proofs.E2E.Dsl.M4ReductionsIface.BhTargetAdvPerInstanceBounded S B_A b
      qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    IsQueryBoundP B_A (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) qTot ∧
    IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true)
      (bhKindCounts b qStart qDR 1) ∧
    IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true)
      (bhKindCounts b qStart qDR 0) := by
  intro qDR qTot
  have hTotG : IsQueryBoundP B_A (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true)
      qTot :=
    hndlIsQueryBoundP_or_add
      (fun q hq => by
        rcases q with u | ((kq | cq) | ⟨i, sq⟩)
        · simp [isGameQuery] at hq
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr rfl)
      B_A
      (hndlIsQueryBoundP_or_add (fun _ h => h) B_A hBh.tot hBh.start)
      hBh.dr
  have hK1 : IsQueryBoundP B_A
      (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true)
      (bhKindCounts b qStart qDR 1) := by
    refine hndlIsQueryBoundP_min
      (hndlIsQueryBoundP_mono_pred (fun q hq => ?_) B_A hBh.ro)
      (hndlIsQueryBoundP_mono_pred (fun q hq => ?_) B_A hBh.tot)
    · rcases q with u | ((kq | cq) | ⟨i, sq⟩)
      · simp [liftPred] at hq
      · cases kq <;> [simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq;
          simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq;
          simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq;
          simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq;
          simp [bhQueryKind, liftPred] at hq; rfl;
          simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq;
          simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq]
      · simp [bhQueryKind, liftPred] at hq
      · simp [bhQueryKind, liftPred] at hq
    · rcases q with u | ((kq | cq) | ⟨i, sq⟩)
      · simp [liftPred] at hq
      · rfl
      · simp [bhQueryKind, liftPred] at hq
      · simp [bhQueryKind, liftPred] at hq
  have hKiOnMin : IsQueryBoundP B_A
      (fun q => CryptoVerification.E2E.bhClassifyTarget
        (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false) q = true)
      (min b.q_on b.q_total) :=
    hndlIsQueryBoundP_min hBh.on
      (hndlIsQueryBoundP_mono_pred (fun q hq => by
        rcases q with u | ((kq | cq) | ⟨i, sq⟩)
        · cases hq
        · rfl
        · cases hq
        · cases hq) B_A hBh.tot)
  have hK0 : IsQueryBoundP B_A
      (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true)
      (bhKindCounts b qStart qDR 0) := by
    refine hndlIsQueryBoundP_or_add
      (P₂ := fun q =>
        CryptoVerification.E2E.bhClassifyTarget
          (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false) q = true ∨
        CryptoVerification.E2E.bhClassifyTarget
          (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      (fun q hq => ?_) B_A
      (hndlIsQueryBoundP_or_add (fun _ h => h) B_A hKiOnMin hBh.start)
      hBh.dr
    rcases q with u | ((kq | cq) | ⟨i, sq⟩)
    · simp [liftPred] at hq
    · left; left
      cases kq <;> [rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl;
        simp [bhQueryKind, liftPred] at hq; rfl; rfl; rfl; rfl]
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  exact ⟨hTotG, hK1, hK0⟩

private theorem allQueriesFit_cliGameAdversaryReassoc_guardPostCorrCli_h
    {S : Setup} {ℓ : ℕ} (n : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (hFit : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesFit n (cliGameAdversaryReassoc (guardPostCorrCli A)) := by
  let reassocImpl : QueryImpl (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + BhCliGA S ℓ)) := fun q =>
    match q with
    | .inl (.inl (.inl u)) => query (spec := unifSpec + BhCliGA S ℓ) (.inl u)
    | .inl (.inl (.inr kq)) => query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inl (.inl kq)))
    | .inl (.inr cq) => query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inl (.inr cq)))
    | .inr smq => query (spec := unifSpec + BhCliGA S ℓ) (.inr (.inr smq))
  have hMapFit : ∀ {α β : Type} (f : α → β) (c : OracleComp (unifSpec + BhCliGA S ℓ) α),
      AllQueriesFit n c → AllQueriesFit n (f <$> c) := by
    intro α β f c
    induction c using OracleComp.inductionOn with
    | pure _ => intro _; trivial
    | query_bind q mx ih =>
        intro hF
        rcases q with u | gq
        · simp only [map_bind, AllQueriesFit, OracleComp.construct_query_bind] at hF ⊢
          intro v; exact ih v (hF v)
        · simp only [map_bind, AllQueriesFit, OracleComp.construct_query_bind] at hF ⊢
          exact ⟨hF.1, fun a => ih a (hF.2 a)⟩
  have hAux : ∀ {α : Type} (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α)
      (corr : ℕ → Bool),
      AllQueriesFit n (simulateQ reassocImpl oa) →
      AllQueriesFit n (simulateQ reassocImpl ((simulateQ guardPostCorrCliStep oa).run corr)) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro corr _; trivial
    | query_bind q mx ih =>
        intro corr hF
        rcases q with ((u | kq) | cq) | ⟨i, sq⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, guardPostCorrCliStep, reassocImpl,
            StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] at hF ⊢
          simp only [AllQueriesFit, query, OracleComp.construct_query_bind] at hF ⊢
          intro v; exact ih v corr (hF v)
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, guardPostCorrCliStep, reassocImpl,
            StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] at hF ⊢
          simp only [AllQueriesFit, query, OracleComp.construct_query_bind] at hF ⊢
          exact ⟨hF.1, fun a => ih a corr (hF.2 a)⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, guardPostCorrCliStep, reassocImpl,
            StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] at hF ⊢
          simp only [AllQueriesFit, query, OracleComp.construct_query_bind] at hF ⊢
          exact ⟨hF.1, fun a => ih a corr (hF.2 a)⟩
        · rcases sq with sqL | P
          · have hRunEq :
                (simulateQ guardPostCorrCliStep
                  (liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inl sqL))) >>= mx)).run corr =
                  if corr i = true then
                    (simulateQ guardPostCorrCliStep (mx (CryptoVerification.E2E.bhSmDefaultWithSpqr (.inl sqL)))).run corr
                  else
                    liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inl sqL))) >>=
                      fun r => (simulateQ guardPostCorrCliStep (mx r)).run corr := by
              rw [simulateQ_bind, simulateQ_query]
              simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
                guardPostCorrCliStep, StateT.run_bind, StateT.run_get, pure_bind]
              by_cases hc : corr i = true
              · simp [hc]
              · simp [hc, StateT.run_lift]
            rw [hRunEq]
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, reassocImpl] at hF
            simp only [AllQueriesFit, query, OracleComp.construct_query_bind] at hF
            by_cases hc : corr i = true
            · simp only [hc, ↓reduceIte]
              exact ih (CryptoVerification.E2E.bhSmDefaultWithSpqr (.inl sqL)) corr
                (hF.2 (CryptoVerification.E2E.bhSmDefaultWithSpqr (.inl sqL)))
            · simp only [hc]
              simp only [reassocImpl, AllQueriesFit, query]
              exact ⟨hF.1, fun a => ih a corr (hF.2 a)⟩
          · have hRunEq :
                (simulateQ guardPostCorrCliStep
                  (liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inr P))) >>= mx)).run corr =
                  liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inr P))) >>=
                    fun r => (simulateQ guardPostCorrCliStep (mx r)).run
                      (if r.isSome then Function.update corr i true else corr) := by
              rw [simulateQ_bind, simulateQ_query]
              simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
              change ((do
                let r ← StateT.lift (liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inr P))))
                let r' ← (do
                  if r.isSome then modify (fun c => Function.update c i true)
                  return r)
                simulateQ guardPostCorrCliStep (mx r')) : StateT (ℕ → Bool) _ _).run corr = _
              rw [StateT.run_bind, StateT.run_lift, bind_assoc]
              refine bind_congr fun r => ?_
              rw [pure_bind]
              cases r <;> simp [StateT.run_bind, StateT.run_modify]
            rw [hRunEq]
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, reassocImpl, AllQueriesFit, query,
              OracleComp.construct_query_bind] at hF ⊢
            exact ⟨hF.1, fun a => ih a (if a.isSome then Function.update corr i true else corr) (hF.2 a)⟩
  have hSimEq : ∀ (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) Bool),
      cliGameAdversaryReassoc ⟨oa⟩ = simulateQ reassocImpl oa := fun oa =>
    congrArg (fun f => simulateQ f oa) (funext fun q => by
      rcases q with (((_ | _) | _) | _) <;> rfl)
  rw [hSimEq] at hFit ⊢
  change AllQueriesFit n (simulateQ reassocImpl (Prod.fst <$> (simulateQ guardPostCorrCliStep A.run).run (fun _ => false)))
  rw [simulateQ_map]
  exact hMapFit Prod.fst _ (hAux A.run (fun _ => false) hFit)

private theorem hndlHop1_canon_to_stage1 {S : Setup} {ℓ nIO : ℕ} {k : Fin 2}
    {r w maxTime : ℕ} {p : RAMProgram r} {ansB : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → ℕ}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1KindMatchQBufOK S ℓ nIO k) p maxTime ansB snap bs) :
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hndlStage1OnlyBhQBufOK S ℓ nIO) p maxTime ansB snap bs :=
  ramPhaseCanonQueriesWhere_mono_pred
    (fun _ _ ⟨bq, _, hLenB, hRaw, hBs⟩ => ⟨by omega, bq, hBs⟩) h

private theorem keyIndHndlMPrimRAMWithinWords_mono_D {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} {S : Setup}
    {MP : ModelPrimBundle ℓ Pt} {w n_ki T D₁ D₂ : ℕ} {bK : QueryBudget} {q_mprim W_mp : ℕ}
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool} (hD : D₁ ≤ D₂)
    (h : KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_ki T D₁ bK q_mprim W_mp oa) :
    KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_ki T D₂ bK q_mprim W_mp oa := by
  obtain ⟨⟨g, hQki, hQmp, ⟨Sp, r, p, dOut, hBits, hRun⟩, hEq⟩, hFit⟩ := h
  exact ⟨⟨g, hQki, hQmp, ⟨Sp, r, p, dOut, le_trans hBits hD, hRun⟩, hEq⟩, hFit⟩

private theorem keyIndHndlMPrimRAMWithin_mono_D {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} {S : Setup}
    {MP : ModelPrimBundle ℓ Pt} {w n_ki T D₁ D₂ : ℕ} {bK : QueryBudget} {q_mprim : ℕ}
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool} (hD : D₁ ≤ D₂)
    (h : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T D₁ bK q_mprim oa) :
    KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T D₂ bK q_mprim oa := by
  obtain ⟨⟨g, hQki, hQmp, ⟨Sp, r, p, dOut, hBits, hRun⟩, hEq⟩, hFit⟩ := h
  exact ⟨⟨g, hQki, hQmp, ⟨Sp, r, p, dOut, le_trans hBits hD, hRun⟩, hEq⟩, hFit⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
/-- **Flat Bank-`0..3` CLI HNDL Handshake Word-RAM Lift (Raw + `2 ^ 29` Clean Caps):**
links any `(T_A, D_A)`-bounded native Word-RAM CLI adversary `A` through `hndlHop1Transducer`
(Bank 1, `.revealDhSecrets`-enabled, `SM.corr`-stripped) and `hndlKindWrapTransducer` (Bank 2,
`.revealDhSecrets`-forwarding) into a single flat `BoundedAdv (KeyIndAdversary S) b_ki` witness
`advK_ram` satisfying:
* exact raw advice cap **`512 * D_A + 470_200_000`** bits and clean power-of-2 cap
  **`ramLinkFactor * D_A + 2 ^ 29`** (`64 MiB`, adversary exponent **1**),
* split-aware time slack `T_exec + 64 * c_exec + 12 * W_exec ≤ cliTimeKi S ℓ qep b qStart qs T_A n_h`,
* `KeyIndHndlMPrimRAMWithinWords` + `KeyIndHndlMPrimRAMWithin`,
* exact `deqOnAnsAt (hndlKeyIndAnsBudget S b_ki)` to `hndlWrapKindRed Re.kindRed B_A`,
* exact `KeyInd1KeyHndlAdvantage` equality to `bhHndlKindRedWithSessionTracked (kemFailCoreTracker ...) ... B_A`,
* `InSecKeyInd1KeyHndlMPrim` upper bounds at both caps! -/
theorem flatLink_cli_hndl_keyInd_raw
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (hFitsD : Fits w (ramLinkFactor * D_A + 2 ^ 29))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
      (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A)) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let n_h := hndlCliWireBound S b qStart n
    let b_ki := keyIndReductionBudget S qStart b
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes)
      realPEParams.C.F realPEParams.Q.K
    let B_A := cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)
    let advK_spec : KeyIndAdversary S :=
      ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
        x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
    ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧
      c_exec ≤ cAdvK ∧
      KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_h T_exec (512 * D_A + 470200000) b_ki
        c_exec W_exec advK_ram.1.run ∧
      KeyIndHndlMPrimRAMWithin ℓ X25519Pt S MP w n_h T_ki (512 * D_A + 470200000) b_ki
        cAdvK advK_ram.1.run ∧
      KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_h T_exec (ramLinkFactor * D_A + 2 ^ 29) b_ki
        c_exec W_exec advK_ram.1.run ∧
      KeyIndHndlMPrimRAMWithin ℓ X25519Pt S MP w n_h T_ki (ramLinkFactor * D_A + 2 ^ 29) b_ki
        cAdvK advK_ram.1.run ∧
      KeyInd1KeyHndlAdvantage S P advK_spec = KeyInd1KeyHndlAdvantage S P advK_ram.1 ∧
      KeyInd1KeyHndlAdvantage S P advK_spec ≤
        InSecKeyInd1KeyHndlMPrim ℓ X25519Pt S MP w n_h T_ki (512 * D_A + 470200000) b_ki cAdvK ∧
      KeyInd1KeyHndlAdvantage S P advK_spec ≤
        InSecKeyInd1KeyHndlMPrim ℓ X25519Pt S MP w n_h T_ki (ramLinkFactor * D_A + 2 ^ 29)
          b_ki cAdvK := by
  intro P MP n_h b_ki T_ki cAdvK T B_A advK_spec
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let nAns := sessionGameAnsBound ℓ qep n_h
  let nIO := sessionIOBound ℓ qep n_h
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
    x25519DecT x25519EncT b qStart qDR qInst
  have hPt : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := x25519Pt_fixed_width; intro p; rw [hEq p]; exact hk
  have ⟨hw64, hw192⟩ := hWin
  have hSpqr := modelPrims_spqrOutBounded X realPEParams
  have hSG := realSessionGroupAndKemOK hℓ
  have hW_model := cliRAMWidthOK_model_of_addrBudget S ℓ qep b qStart qs w T_A n_h hW
  have hW_adapt := cli_ramWidthOK_adapt_h hW
  have hW_kind := model_ramWidthOK_kind_h hW_model
  -- Unpack adversary `A`
  obtain ⟨⟨Sp_A, r_A, p_A, dOut_A, hProgBits, hCompA⟩, hFitA⟩ := hA_ram
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hCompA () (by simp)
  -- Stage 1: `hndlHop1Transducer` + `HndlFB3AStage1Spec` (`MPrimGA`-free, `.revealDhSecrets` + no `SM.corr`)
  let H1 := hndlHop1BaseResidual S ℓ qep b qStart qs w n_h hWin hS hℓ hW_adapt
  let R₁ := hndlHop1Transducer S ℓ qep b qStart qs w n_h hWin hS hℓ hW_adapt
  obtain ⟨hr₁, hRelocR1, hL1I, hL1H, hL1F, hTimeR1, hStepLe1, ⟨InvL1, hInit1, hHdl1, hFin1⟩,
      hAdv1⟩ :=
    hndlHop1_flatStage1_bundle S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  obtain ⟨hTotA0, hKindA0, hEqBA0⟩ := hAdv1 A hA_inst hFitA
  let S1 : HndlFB3AStage1Spec S ℓ X25519Pt b qStart w n_h nAns nIO qTot
      (ramTime c1_exec qTot nIO) (adapterWire S ℓ) R₁ :=
    { K := 2
      kindOf := bhQueryKind
      counts := bhKindCounts b qStart qDR
      stepMax := hndlHop1StepMax w S ℓ b qStart nIO
      qInit := 0
      qKind := fun _ => 1
      qFin := 0
      S_mem_card := H1.w0.S_mem
      Inv_loop := InvL1
      hEncQ := fun _ => rfl
      hInEnc := rfl
      hAOutEnc := fun _ => rfl
      hOutDec := fun _ => rfl
      hStepLe := hStepLe1
      hInitHalts := hInit1.1
      hInitCanon := hInit1.2
      hHandle := fun qRem' rem snap gq hInv hPos hLen => by
        obtain ⟨h1, h2⟩ := hHdl1 qRem' rem snap gq hInv hPos hLen
        exact ⟨h1, hndlHop1_canon_to_stage1 h2⟩
      hFin := hFin1 }
  -- Stage 2: `hndlKindWrapTransducer` + `hndlKindWrapTransducer_bundle`
  have hObl := @kindP6Obligations_spec17 X25519Pt _ _ _ _ _ S ℓ MP qep w n_h hWin b qStart qs
    lawful_x25519Pt x25519Pt_fixed_width hS hW_kind hSG.plain_bound
  let res2 := hndlKindRes17 S ℓ MP qep w n_h hWin b qStart qs lawful_x25519Pt x25519Pt_fixed_width
    hS hW_kind hObl
  let R₂ := hndlKindWrapTransducer S ℓ MP qep w n_h hWin b qStart qs lawful_x25519Pt
    x25519Pt_fixed_width res2
  have hnModelMin : CryptoVerification.E2E.RAM.modelWireMin ≤ n := by
    unfold cliWireMin at hnMin; exact hnMin
  obtain ⟨S_R2, T_R2_tot, c2_exec, W_R2_tot, hr₂, hRelocR2, hL2Tot, hSR2, hc2Le, hBudR2,
      hChain0, hObs0, hB2⟩ :=
    hndlKindWrapTransducer_bundle S ℓ lawful_x25519Pt x25519Pt_fixed_width hS P
      realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta
      hP hSpqr hSG b qStart qs w n hWin hnModelMin hW_kind hObl
  -- Geometry & numeric side conditions
  have hPow := bankSz_mul_16_h hw64
  have hNIOLt : 16 * nIO + 16 < bankSz w :=
    cli_nIO_lt_bankSz_h S ℓ qep b qStart qs w
      (CryptoVerification.E2E.Abstract.cliTimeAdapted S ℓ qep b qStart qs T_A n_h) n_h hw64 hW_model
  have hnLeAns : n_h ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
  let slotWords : ℕ := max (wordsFor w (nIO + nAns) + 1) 4
  have hSlotFit : 8 * slotWords ≤ bankSz w := by
    have hW1 : wordsFor w (nIO + nAns) ≤ nIO + nAns := wordsFor_le_self w (nIO + nAns)
    have hBank64 : 32 ≤ bankSz w := by
      have : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    dsimp only [slotWords]
    clear * - hW1 hBank64 hNIOLt hnAnsLeIO; omega
  let G_geom : FB3AGeom w slotWords :=
    { hw_lo := hw64
      hw_hi := hw192
      hSlot_lo := le_max_right _ _
      hSlot_fit := hSlotFit }
  have hSR1Le : ramTime c1_exec qTot nIO ≤ bankSz w :=
    cli_sr1_le_bankSz_h hw64 hW_adapt
  have hSR2Le : S_R2 ≤ bankSz w :=
    cli_sr2_le_bankSz_h hw64 hW_kind hSR2
  -- Instantiate `P_fb : FB3AParams` with `c_R1_cap := 0` (`hndlHop1Transducer` emits zero `MPrimGA` queries)
  let P_fb : FB3AParams :=
    { w := w
      slotWords := slotWords
      n_ki := n_h
      n0 := n_h
      nAns0 := nAns
      nIO := nIO
      nAns1 := nAns
      qFuel1 := qTot
      c_R1_cap := 0
      c_R2_cap := c2_exec
      q_ro_cap := min b_ki.q_ro b_ki.q_total
      q_send_cap := min S.N_send_tot b_ki.q_total
      q_recv_cap := min S.N_recv_tot b_ki.q_total
      q_on_cap := min b_ki.q_on b_ki.q_total
      q_tot_cap := b_ki.q_total
      qTot_bh_cap := qTot
      cnt0_cap := bhKindCounts b qStart qDR 0
      cnt1_cap := bhKindCounts b qStart qDR 1
      r_A := r_A
      p_A := p_A
      R₁ := R₁
      hr₁ := hr₁
      R₂ := R₂
      hr₂ := hr₂ }
  -- Compute exact `T_exec` and verify `T_exec + 64 * c2_exec + 12 * W_R2_tot ≤ T_ki`
  let tR1_sum := R₁.tInit + (∑ k : Fin 2, S1.counts k * S1.stepMax k) + R₁.tFin
  let T_exec := T_A + fb3aStepGlueA n_h nAns w * qTot + 2 * tR1_sum +
    fb3aStepGlueBh nIO nAns * qTot +
    22 * nIO + 2 * T_R2_tot + 12 * c2_exec + 140 * b_ki.q_total + 450
  have hT_sl : T_exec + 64 * c2_exec + 12 * W_R2_tot ≤ T_ki := by
    have hClassic := fb3aTimeSlack_le_cliTimeKi S ℓ qep b qStart qs w n_h T_A tR1_sum T_R2_tot
      c2_exec W_R2_tot hw192 hTimeR1 hBudR2
    dsimp only [T_exec, T_ki, nAns, nIO, qTot, qDR, b_ki] at hClassic ⊢
    omega
  have hTLe : T_exec ≤ T_ki := by clear * - hT_sl; omega
  have hcLe : 0 + c2_exec ≤ cAdvK := by
    have h2 : c2_exec ≤ modelAdvKMPrimCap S ℓ qep b qStart qs :=
      le_trans hc2Le (Nat.min_le_left _ _)
    unfold cAdvK cliAdvKMPrimCap; dsimp only; clear * - h2; omega
  -- Stage-2 `B_A` bounds & `oa_resamp` + `FB3ACapsFiveOK`
  have hA_strip := cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA_inst
  have hFitA_strip := allQueriesFit_cliGameAdversaryReassoc_guardPostCorrCli_h n_h A hFitA
  obtain ⟨hTgt_strip, hBh_strip⟩ := cliDslBA_hop1_perInstanceQueryBounds S ℓ (guardPostCorrCli A)
    b qStart qs hA_strip
  have hFitIOBA := (cliDslBA_hop1_allQueriesFit S ℓ qep n_h b qStart (guardPostCorrCli A) hFitA_strip).1
  have hFitKiBA := allBhKiQueriesFit_cliDslBA_hop1 S ℓ qep n_h b qStart (guardPostCorrCli A) hFitA_strip
  obtain ⟨hBhTot, hBhK1, hBhK0⟩ := bhTargetAdvPerInstanceBounded_to_flat_h hBh_strip
  have hHaltedBA : HaltedTargetAdvPerInstanceBounded B_A b qStart qs := hTgt_strip
  obtain ⟨oa_resamp, hQB_res, hFit_res, hEq_res, hDeqRe⟩ := hB2 B_A hHaltedBA hFitIOBA hFitKiBA
  have hCaps5_init := hndlCapsFiveOK_of_resamp b_ki n_h c2_exec oa_resamp
    (simulateQ (simMPrimAdv ℓ X25519Pt MP (keyIndSpec S))
      (R₂.evalKernel w RAMMacros.none (kindWire S ℓ X25519Pt) (fun _ => B_A) () qTot))
    hQB_res hFit_res hEq_res
  -- Verify remaining numeric hypotheses of `flatBank3Abort_hndl_keyInd_link_slack`
  have hDecEncG : ∀ gq : (BhCliGA S ℓ).Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []) := by
    intro gq
    refine ⟨?_, ?_⟩
    · rcases gq with a | b'
      · change 1 ≤ (false :: BitCodec.encode a).length; simp
      · change 1 ≤ (true :: BitCodec.encode b').length; simp
    · have hLaw := lawful_bhCliGA_domain S ℓ gq []
      simpa using hLaw
  have hLenA : p_A.length < 2 ^ w := by
    have hGe : ∀ xs : RAMProgram r_A, xs.length ≤ (xs.map ramInstrBits).sum := fun xs => by
      induction xs with
      | nil => simp
      | cons ins rest ih =>
          have hPos : 1 ≤ ramInstrBits ins := by
            cases ins with
            | branch cnd _ => cases cnd <;> (dsimp [ramInstrBits]; omega)
            | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | rand _ _
            | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ => dsimp [ramInstrBits]; omega
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have h1 := hGe p_A
    unfold ramProgramBits at hProgBits
    unfold Fits ramLinkFactor at hFitsD
    clear * - h1 hProgBits hFitsD; omega
  have hL1I' : R₁.initP.length ≤ 340 := hL1I
  have hL1H' : R₁.handleP.length ≤ 91390 := hL1H
  have hL1F' : R₁.finishP.length ≤ 114 := hL1F
  have hL2Tot' : R₂.initP.length + R₂.handleP.length + R₂.finishP.length ≤ 600300 := hL2Tot
  have hPCImm : 28 * (R₁.initP.length + R₁.handleP.length + R₁.finishP.length +
      R₂.initP.length + R₂.handleP.length + R₂.finishP.length) + 12 * D_A + 2000 < immCapC := by
    have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    unfold Fits ramLinkFactor at hFitsD
    unfold immCapC
    clear * - hL1I' hL1H' hL1F' hL2Tot' hFitsD hPow192; omega
  have hDB_raw : 512 * D_A + relocTransducer1BitsTight R₁ + relocTransducer1BitsTight R₂ + 200000 ≤
      512 * D_A + 470200000 := by
    have h1 : relocTransducer1BitsTight R₁ ≤ 129000000 := hRelocR1
    have h2 : relocTransducer1BitsTight R₂ ≤ 341000000 := hRelocR2
    clear * - h1 h2; omega
  have hRawLeFlat : 512 * D_A + 470200000 ≤ ramLinkFactor * D_A + 2 ^ 29 := by
    unfold ramLinkFactor; clear * -; omega
  have hCapsFit := cli_capsFit_h S ℓ qep b qStart qs w n_h c2_exec hw64 hSR1Le hW_kind hc2Le
  have hTotA : IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => liftPred (fun _ => true) t = true) qTot :=
    hndlIsQueryBoundP_mono_pred
      (fun t ht => by cases t with | inl _ => cases ht | inr _ => rfl) _ hTotA0
  have hKindA : ∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => liftPred (fun gq => decide (bhQueryKind gq = k)) t = true)
      (bhKindCounts b qStart qDR k) := fun k =>
    hndlIsQueryBoundP_mono_pred
      (fun t ht => by cases t with | inl _ => cases ht | inr _ => exact ht) _ (hKindA0 k)
  -- Invoke `flatBank3Abort_hndl_keyInd_link_slack`!
  obtain ⟨advK_ram, hAdvK_words_raw, hAdvK_mprim_raw, hDeqKernel⟩ :=
    flatBank3Abort_hndl_keyInd_link_slack (D_A := D_A) (D_B := 512 * D_A + 470200000)
      P_fb G_geom hPt MP hP hSpqr b b_ki qStart (adapterWire S ℓ) (ramTime c1_exec qTot nIO) S_R2
      hSR1Le hSR2Le S1 hDecEncG (le_trans (Nat.le_add_right _ _) hProgBits) hPCImm hDB_raw hLenA
      ⟨by dsimp only [P_fb]; clear * - hL1I'; omega,
       by dsimp only [P_fb]; clear * - hL1H'; omega,
       by dsimp only [P_fb]; clear * - hL1F'; omega⟩
      ⟨by dsimp only [P_fb]; clear * - hL2Tot'; omega,
       by dsimp only [P_fb]; clear * - hL2Tot'; omega,
       by dsimp only [P_fb]; clear * - hL2Tot'; omega⟩
      (by dsimp only [P_fb]; clear * - hPow hNIOLt hnLeAns hnAnsLeIO; omega)
      (by dsimp only [P_fb]; clear * - hPow hNIOLt hnAnsLeIO; omega)
      (by dsimp only [P_fb]; clear * - hPow hNIOLt hnLeAns hnAnsLeIO; omega)
      (fun gq => hndlBhAnsBudget_le_sessionGameAnsBound S ℓ qep b qStart n gq)
      (le_trans (Nat.add_le_add_right (wordsFor_mono w
        (by dsimp only [P_fb]; clear * - hnLeAns hnAnsLeIO; omega)) 1)
        (le_max_left _ _))
      (le_max_left _ _)
      hCapsFit
      ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, Nat.min_le_left _ _, le_rfl, Nat.min_le_left _ _⟩
      dOut_A hTLe hcLe hChain0 hObs0 (cliGameAdversaryReassoc A) hHaltsA hCanonA hEqA hTotA hKindA
      hFitA B_A (deqOnAnsPred.of_eqOnAnsPred (hEqBA0 X hP)) hBhTot hBhK1 hBhK0 hFitIOBA
      hCaps5_init le_rfl
  -- Bridge `advK_spec ↔ hndlWrapKindRed Re.kindRed B_A ↔ oa_resamp ↔ R₂.evalKernel B_A ↔ advK_ram`
  have hDeqTotal : deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
      (hndlWrapKindRed Re.kindRed B_A) advK_ram.1.run :=
    hDeqRe.trans ((deqOnAnsAt.of_eqOnAnsAt hEq_res).trans hDeqKernel)
  have hQB_wrap : QueryBounded (⟨hndlWrapKindRed Re.kindRed B_A⟩ : KeyIndAdversary S) b_ki :=
    hndlWrapKindRed_redsHalted_queryBounded S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT hP.toWellFormedPrimitivesδ b qStart qs B_A hHaltedBA
  have hAdvEqWrap : KeyInd1KeyHndlAdvantage S P ⟨hndlWrapKindRed Re.kindRed B_A⟩ =
      KeyInd1KeyHndlAdvantage S P advK_ram.1 :=
    keyInd1KeyHndl_advantage_eq_of_deqOnAnsAt hP hQB_wrap advK_ram.2 hDeqTotal
  have hAdvEqSpec : KeyInd1KeyHndlAdvantage S P ⟨hndlWrapKindRed Re.kindRed B_A⟩ =
      KeyInd1KeyHndlAdvantage S P advK_spec :=
    hndlWrapKindRed_redsHalted_adv_eq_tracked S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT hP.toWellFormedPrimitivesδ b qStart qs B_A hHaltedBA
  have hAdvEq : KeyInd1KeyHndlAdvantage S P advK_spec = KeyInd1KeyHndlAdvantage S P advK_ram.1 :=
    hAdvEqSpec.symm.trans hAdvEqWrap
  have hAdvK_words_raw' : KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_h T_exec (512 * D_A + 470200000)
      b_ki c2_exec W_R2_tot advK_ram.1.run := by
    simpa [P_fb] using hAdvK_words_raw
  have hAdvK_words_flat : KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_h T_exec
      (ramLinkFactor * D_A + 2 ^ 29) b_ki c2_exec W_R2_tot advK_ram.1.run :=
    keyIndHndlMPrimRAMWithinWords_mono_D hRawLeFlat hAdvK_words_raw'
  have hAdvK_mprim_flat : KeyIndHndlMPrimRAMWithin ℓ X25519Pt S MP w n_h T_ki
      (ramLinkFactor * D_A + 2 ^ 29) b_ki cAdvK advK_ram.1.run :=
    keyIndHndlMPrimRAMWithin_mono_D hRawLeFlat hAdvK_mprim_raw
  exact ⟨T_exec, c2_exec, W_R2_tot, advK_ram,
    hT_sl, by simpa using hcLe, hAdvK_words_raw', hAdvK_mprim_raw,
    hAdvK_words_flat, hAdvK_mprim_flat, hAdvEq,
    hAdvEq.le.trans (le_inSecKeyInd1KeyHndlMPrim (MP := MP) advK_ram hAdvK_mprim_raw),
    hAdvEq.le.trans (le_inSecKeyInd1KeyHndlMPrim (MP := MP) advK_ram hAdvK_mprim_flat)⟩

/-- **Clean Headline Corollary — Flat Bank-`0..3` CLI HNDL Handshake Bound:**
for every `(T_A, D_A)`-bounded native Word-RAM CLI adversary `A`, bounds
`KeyInd1KeyHndlAdvantage S P ⟨bhHndlKindRedWithSessionTracked ... B_A⟩` directly by
`InSecKeyInd1KeyHndlMPrim` at **`D_B = ramLinkFactor * D_A + 2 ^ 29`** (`64 MiB`, adversary
exponent **1**), `T_ki = cliTimeKi ... n_h`, and `cAdvK = cliAdvKMPrimCap ...`. -/
theorem flatLink_cli_hndl_keyInd
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (hFitsD : Fits w (ramLinkFactor * D_A + 2 ^ 29))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
      (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A)) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let n_h := hndlCliWireBound S b qStart n
    let b_ki := keyIndReductionBudget S qStart b
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes)
      realPEParams.C.F realPEParams.Q.K
    let B_A := cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)
    KeyInd1KeyHndlAdvantage S P
        ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
          x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩ ≤
      InSecKeyInd1KeyHndlMPrim ℓ X25519Pt S MP w n_h T_ki (ramLinkFactor * D_A + 2 ^ 29)
        b_ki cAdvK := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hBound⟩ :=
    flatLink_cli_hndl_keyInd_raw S ℓ hS X hP qep hℓ b qStart qs w n T_A D_A hWin hnMin hW
      hFitsD A hA_inst hA_ram
  exact hBound

end ConcreteCliHndlKind

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRam
