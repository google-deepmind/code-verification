/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted appears in exported CLI flat Session theorem
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import gameRTrackHalted, sampledSessionPqrOf appear in exported CLI flat Session theorem
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import cliDslBA_hop1 appears in exported CLI flat Session theorem
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import sessMPrimLeafPredsEqOn appears in exported CLI flat Session theorem
public import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse -- proof-setup: allow-public-import SessMixMapsInPreds appears in exported CLI flat Session theorem
public import Computational.Proofs.WordRAM.Session.DslMaps -- proof-setup: allow-public-import dslMaps appears in exported CLI flat Session theorem
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile -- proof-setup: allow-public-import hop1KindMatchQBufOK appears in exported Stage-1 CLI Session theorem
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import hop1OnlyBhQBufOK appears in exported Stage-1 CLI Session theorem
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in exported Stage-1 CLI Session theorem
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
import Computational.Proofs.WordRAM.Form1.Composition.ModelTightAdviceClosed
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologue
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.BankedSessionChain
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore
import Computational.Proofs.WordRAM.Session.SessChainGuardBridge
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.TightAdviceAll

/-!
# Concrete Flat Bank-`0..3` CLI 2-Stage → Session Leaf Instantiation (`FlatSessionPrologueCliInst`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` `sorry`, **ZERO** `CliElfLib`
imports!).

Instantiates `FlatSessionPrologueCli.flatCliSession_sessMixMapsPurePreds_on_cap` and
`flatCliSession_honest_coupling_pred` on:
* external CLI adversary `A : CliGameAdversary S ℓ (BitVec 512)` (compressed in Bank `0`),
* Hop-1 adapter `R₁ := cliHop1Transducer` (`relocTransducer1BitsTight R₁ ≤ 126,500,000`, zero
  `MPrimGA` queries, `≤ 1` kind-preserving `BhGA` query per handle step, `FlatCliModelInstBank3.cliHop1_flatStage1_bundle`),
* wrapped Hop-2 prefix reduction `Rw := wrapHaltCap2 ℓ R` (`relocTransducer2BitsTight Rw ≤ 1,500,000,000`,
  `ModelTightAdviceClosed.compiledHaltedPrefixFlatForNative_tight28_closed`),
* tight `34 / 34` Session relocation caps `TightAdviceAll.dynSessionFlatRelocCaps_tight33`
  (`maxPathReloc ≤ 5,820,000,000`),

yielding the unconditional flat-linked CLI Session leaf theorem
**`cli_sessLeafMPrimBoundFlat_tight33_closed`** at:
* **Advice:** `ramLinkFactor * D_A + 2 ^ 33` (`1 GiB`, exponent **`1`** on `ramLinkFactor = 2 ^ 10`,
  raw `ramLinkFactor * D_A + 7,577,516,000` with `> 1.01B` bits headroom!),
* **Time:** existing unchanged **`cliTimeSess S ℓ qep b qStart qs T_A n`**,
* **MPrim cap:** existing unchanged **`cliSessMPrimCap S ℓ qep b qStart qs`**.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliInst

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames.LibsignalSession (IdentityKey)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoVerification.LibsignalSpqrV1 (spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  SessAdv UnreachedPqxdhPrimitives bhKindCounts bhQueryKind cliGameAdversaryReassoc
  configRefuseEarlyBobCorr modelPrims paramsIdsWithSpqr sessionSchemeFixedSpk
  stageOneAsProbComp v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle SessGA
  cliAdapterStepCostMin cliAddrBudget cliAdvKMPrimCap cliGameAnsBudget cliModelPrimsA
  cliSessMPrimCap cliTimeAdapted cliTimeKi cliTimeSess cliWireMin modelAdvKMPrimCap
  modelSessMPrimCap modelStepCostMin modelTimeKi modelTimeSess mprimAnsBudget sessionGameAnsBound
  sessionIOBound sessionPrimCap sessionTimeH simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG adapterWire
  modelRAMTime modelRAMTimeByKind prefixStage1 prefixStage2 prefixWire sessionRAMTimeMax
  sessionWireMin)
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinBudget
  LawfulBitCodec OracleRAMTransducer RAMCfg RAMInstr RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt
  TwoStageRAMTransducer ansBudgetSum eqOnAnsAt evalOracleRAM evalRAMPhase linkOverhead
  ramCanonQueriesWhere ramLinkFactor ramLoad ramProgramBits ramQueryPreOK ramRunHaltsAt
  ramStepWithin restrictAnsAt runRAMHandleLoop stepFuel unpackWords wordsFor)
open _root_.MainSecurity.RAMBound (ramTime)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded
  mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (cliRAMWidthOK_comp_of_addrBudget
  cliRAMWidthOK_model_of_addrBudget cliRAMWidthOK_sess_of_addrBudget lawful_x25519Pt
  realSessionGroupAndKemOK x25519Pt_encode_le_512 x25519Pt_fixed_width)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
  (cliGameAnsBudget_le_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (hop1OnlyBhQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (cliAddrBudget_lt_bank_and_ramWidthOK
  isQueryBoundP_cliGameAdversaryReassoc_counts lawful_bhCliGA_domain)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1
  cliDslBA_hop1_allQueriesFit cliDslBA_hop1_perInstanceQueryBounds)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight
  deqOnAnsPred eqOnAnsPred restrictAnsPred sessMPrimLeafPredsEqOn specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (sessionTracked_bias_le_redsHalted targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
  (shortAnsNonemptyAt_mprim)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  isQueryBoundP_eval2_reSampR2_iff support_stageOne_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  SessHonestAns deq_bind_of_joint modelSessChalPreds reSampR2_joint_prefixRed)
open Computational.Proofs.WordRAM.Form1.Composition.ModelTightAdviceClosed
  (compiledHaltedPrefixFlatForNative_tight28_closed)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
  (bhAnsBudgetTight_le_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
  (gameRTrackHalted_deq_of_honestBound prefixStage_runTrack_deq_of_deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase (oracleComp_bind_congr_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3 (cliHop1_flatStage1_bundle)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap
  (advGameBounded_of_bhTargetAdvPerInstanceBounded isQueryBoundP_restrictAnsPred_of_deqOnAnsPred
  mkBCap mkBCap_spec)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap (wrapHaltCap2
  wrapHaltCap2_static_bounds)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli
  (flatCliSessGlue flatCliSession_honest_coupling_pred flatCliSession_sessMixMapsPurePreds_on_cap)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (flatCliProlLen
  flatCliStage1Raw)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A (flatCliStage2Comp
  flatCliSubLen flatCliSubQRetOff)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx
  FlatCliR1WireOK FlatCliSpec RemDecN flatCliAdvQCost flatCliDispR1 flatCliPrimStepCost1
  flatCliPrimStepCost2 flatCliR1G1StepCost flatCliRemTime flatCliResumeOverhead
  flatCliSessStepCost flatCliStage1Fixed flatCliTotalTime flatR1QBufOK)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  flatRShift ramRunHaltsFlat relocCallUnit2ALen relocCallUnit2ALen_le_linear)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (RAMKindBudgetAt
  advUnitLenF_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
  (advQuerySitesAux_length_le bhGA_encode_pos fin2_update_sub1_sum
  flatModelDispR_wrapHaltCap2_le flatModelWireOK_prefixWire flatPrefixWrap_close_sessMix
  flatPrefixWrap_spec_parts flatWrapInvDone flatWrapInvFin flatWrapInvPaused flatWrapInvPost
  flatWrapInvPre isQueryBoundP_restrictAnsAt_of_qb lawful_bhGA_domain mprimFit_of_wExec_and_widthOK
  mprim_honestBoth_of_sim post_of_stepAt_evalRAMPhase pow_eq_sixteen_mul_bankSz
  ramKindBudgetAt_of_evalOracleRAM_qb ramPhaseCanonQueriesWhere_mono ramProgramBits_ge_six_mul_len
  ramWidthOK_lt_two_pow ramWidthOK_mono sessHonestAns_imp_short sessMixMapsPurePreds_mono_D
  shortAnsNonemptyAt_bh wordsFor_512_le_8)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem
  (eqOnAnsPred_of_eqOnAnsAt flatAbortLongQueries)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz immCapC)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispFuel_le_of_lt_pow
  advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessMixMapsInPreds)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (sessionChainGeom_of_widthOK
  sessionChainSlotWords)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
  (dynSessionRAMRedsTight_phaseSpecs_closed_ans)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (hybImpl)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (compressAdvProg_spec
  compressRAMProgram compressedRegs compressedRegs_le_four_mul
  sessionRedsPhaseSpecs_to_allCapBudget)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (shortAnsNonemptyAt_sessGA)
open Computational.Proofs.WordRAM.Session.TightAdviceAll (dynSessionFlatRelocCaps_tight33
  dynSessionFlatRelocCaps_tight33_maxPathReloc_le)

/-! ## §1. Stage-1 `RAMPhaseHaltsStepAt` → `RAMPhaseHaltsFlat` & `R₁.evalKernel` Coupling -/

section Stage1FlatHelpers

private theorem bhCliGA_encode_pos (S : Setup) (ℓ : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    0 < (BitCodec.encode gq).length := by
  rcases gq with a | b
  · change 0 < (false :: BitCodec.encode a).length; simp
  · change 0 < (true :: BitCodec.encode b).length; simp

private theorem flatCliR1WireOK_adapterWire (S : Setup) (ℓ : ℕ) :
    FlatCliR1WireOK (adapterWire S ℓ) where
  hInEnc := rfl
  hAInDec _ := rfl
  hAOutEnc _ := rfl
  hAOutDef := rfl
  hOutDec _ := rfl
  hGameEnc _ := rfl

private theorem ramCanonQueriesWhere_of_zeroQ {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} {w T S_mem : ℕ} {p : RAMProgram r}
    {ansW : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    (qBufOK : ℕ → List Bool → Prop) :
    ∀ fuel c,
      ramRunHaltsAt W w p T 0 S_mem ansW memOK post fuel c →
      ramCanonQueriesWhere W w qBufOK p T ansW fuel c
  | 0, _, h => False.elim h
  | fuel + 1, c, ⟨_, _, _, _, hPre, hNext⟩ => by
      refine ⟨?_, fun st hst => ?_⟩
      · cases hpc : p[c.pc]? with
        | none => trivial
        | some instr =>
            cases instr with
            | query ptr len outR outLen =>
                unfold ramQueryPreOK at hPre
                rw [hpc] at hPre
                omega
            | _ => trivial
      · have hN := hNext st hst
        cases st with
        | fault => exact False.elim hN
        | halt _ _ => trivial
        | next c' => exact ramCanonQueriesWhere_of_zeroQ qBufOK fuel c' hN

private theorem ramPhaseCanonQueriesWhere_of_zeroQ {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} {w T S_mem : ℕ} {p : RAMProgram r}
    {ansW : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    (qBufOK : ℕ → List Bool → Prop)
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt W w p T 0 S_mem ansW memOK post snap bs) :
    RAMPhaseCanonQueriesWhere W w qBufOK p T ansW snap bs := by
  intro c₀ hLoad
  obtain ⟨c₀', hLoad', hRun⟩ := h
  rw [hLoad] at hLoad'
  cases Option.some.inj hLoad'
  exact ramCanonQueriesWhere_of_zeroQ qBufOK T c₀ hRun

private theorem ramStepWithin_next_queries {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ} {c c' : RAMCfg r}
    (hst : _root_.MainSecurity.RAMStep.next c' ∈ _root_.MainSecurity.supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T p c)) :
    ∃ instr, p[c.pc]? = some instr ∧
      c.time + _root_.MainSecurity.ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T ∧
      (match instr with
        | .query _ _ _ _ => c'.queries = c.queries + 1
        | _ => c'.queries = c.queries) := by
  unfold ramStepWithin _root_.MainSecurity.ramStep _root_.MainSecurity.supportAnsAt at hst
  cases hpc : p[c.pc]? with
  | none => rw [hpc] at hst; simp at hst
  | some instr =>
      rw [hpc] at hst; dsimp only at hst
      by_cases hTimeOK : c.time + _root_.MainSecurity.ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
      · simp only [hTimeOK, ↓reduceIte] at hst
        refine ⟨instr, rfl, hTimeOK, ?_⟩
        rw [simulateQ_bind, mem_support_bind_iff] at hst
        obtain ⟨s0, hs0, hs1⟩ := hst
        cases s0 with
        | fault => simp at hs1
        | halt _ _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
        | next c0 =>
            dsimp only at hs1; split_ifs at hs1
            · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs1; cases hs1
              cases instr with
              | const _ _ | copy _ _ | jump _ | load _ _ | store _ _ | halt _ _ | bin _ _ _ _ =>
                  dsimp only at hs0; try split_ifs at hs0
                  all_goals (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs0; try cases hs0; try rfl)
              | branch cnd _ =>
                  cases cnd <;>
                    (dsimp only at hs0; split_ifs at hs0 <;>
                      (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs0; cases hs0; rfl))
              | rand _ _ =>
                  rw [simulateQ_bind, mem_support_bind_iff] at hs0
                  obtain ⟨_, _, hy⟩ := hs0
                  split_ifs at hy <;> (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hy; try cases hy; try rfl)
              | «macro» _ _ _ _ _ =>
                  unfold RAMMacros.none at hs0; dsimp only at hs0
                  split_ifs at hs0 <;> simp at hs0
              | query ptr len outR outLen =>
                  by_cases hFitsQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
                  · simp only [hFitsQ, ↓reduceIte] at hs0
                    cases hDec : BitCodec.decode (α := W.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                    | none => rw [hDec] at hs0; simp at hs0
                    | some qpair =>
                        rw [hDec, simulateQ_bind, mem_support_bind_iff] at hs0
                        obtain ⟨_, _, hy⟩ := hs0
                        split_ifs at hy <;> (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hy; try cases hy; try rfl)
                  · simp only [hFitsQ, ↓reduceIte] at hs0; simp at hs0
            · simp at hs1
      · simp only [hTimeOK, ↓reduceIte] at hst; simp at hst

private theorem ramRunHaltsFlat_of_stepAt_inrOnly {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r w T Q S_mem : ℕ}
    {p : RAMProgram r} {ansW : (MPrimGA ℓ Pt + G₁).Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {postFlat : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hQLeT : Q ≤ T)
    (hMem : ∀ s, memOK s → ∀ a ∈ s, a < bankSz w)
    (hInrOnly : ∀ rawLen qbs, qBufOK rawLen qbs →
      ∃ g1q : G₁.Domain, qbs = BitCodec.encode (.inr g1q : (MPrimGA ℓ Pt + G₁).Domain))
    (hPost : ∀ out snap' tU qG, tU ≤ T → qG ≤ Q → post out snap' →
      postFlat out snap' tU 0 qG 0) :
    ∀ fuel qG c,
      qG = c.queries →
      ramRunHaltsAt (MPrimGA ℓ Pt + G₁) w p T Q S_mem ansW memOK post fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w qBufOK p T ansW fuel c →
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p T T (bankSz w) ansW
        (fun s => ∀ a ∈ s, a < bankSz w) postFlat fuel 0 qG 0 c
  | 0, _, _, _, hStep, _ => False.elim hStep
  | fuel + 1, qG, c, hqG, ⟨hT, hQ, _, hM, hPre, hNext⟩, ⟨hCanPre, hCanNext⟩ => by
      have hCard : ∀ s : Finset ℕ, memOK s → s.card ≤ bankSz w := fun s hs =>
        (Finset.card_le_card (fun a ha => Finset.mem_range.mpr (hMem s hs a ha))).trans (by simp)
      refine ⟨hT, hQ.trans hQLeT, hCard _ hM, hMem _ hM, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK at hPre ⊢
        cases hpc : p[c.pc]? with
        | none => trivial
        | some instr =>
            rw [hpc] at hPre
            cases instr with
            | query _ _ _ _ => exact ⟨hPre.1.trans hQLeT, hCard _ hPre.2.2, hMem _ hPre.2.2⟩
            | _ => trivial
      · have hN := hNext st hst
        have hCN := hCanNext st hst
        cases st with
        | fault => exact False.elim hN
        | halt out c' =>
            exact ⟨hN.1, hN.2.1.trans hQLeT, hCard _ hN.2.2.2.1, hMem _ hN.2.2.2.1,
              hPost out ⟨c'.data, c'.touched⟩ c'.time qG hN.1 (hqG ▸ hQ) hN.2.2.2.2⟩
        | next c' =>
            obtain ⟨instr, hpc, hPreT, hQStep⟩ := ramStepWithin_next_queries hst
            rw [hpc] at hCanPre ⊢
            cases instr with
            | query ptr len outR outLen =>
                have hT1 : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by
                  unfold _root_.MainSecurity.ramInstrPreCost at hPreT; dsimp only at hPreT; omega
                obtain ⟨g1q, hQbs⟩ := hInrOnly _ _ (hCanPre hT1)
                have hIsP : ((unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? == some false) = false := by
                  rw [hQbs]; rfl
                dsimp only; simp only [hIsP, Bool.not_false, Bool.and_true, ↓reduceIte]
                exact ramRunHaltsFlat_of_stepAt_inrOnly hQLeT hMem hInrOnly hPost fuel (qG + 1) c' (by omega) hN hCN
            | _ =>
                dsimp only; simp only [Bool.false_and]
                exact ramRunHaltsFlat_of_stepAt_inrOnly hQLeT hMem hInrOnly hPost fuel qG c' (by omega) hN hCN

private theorem ramPhaseHaltsFlat_of_stepAt_inrOnly {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r w T Q S_mem : ℕ}
    {p : RAMProgram r} {ansW : (MPrimGA ℓ Pt + G₁).Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {postFlat : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hQLeT : Q ≤ T)
    (hMem : ∀ s, memOK s → ∀ a ∈ s, a < bankSz w)
    (hInrOnly : ∀ rawLen qbs, qBufOK rawLen qbs →
      ∃ g1q : G₁.Domain, qbs = BitCodec.encode (.inr g1q : (MPrimGA ℓ Pt + G₁).Domain))
    (hPost : ∀ out snap' tU qG, tU ≤ T → qG ≤ Q → post out snap' →
      postFlat out snap' tU 0 qG 0)
    (hStep : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G₁) w p T Q S_mem ansW memOK post snap bs)
    (hCan : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w qBufOK p T ansW snap bs) :
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + G₁) w p T T (bankSz w) ansW
      (fun s => ∀ a ∈ s, a < bankSz w) postFlat snap bs := by
  obtain ⟨c₀, hLoad, hRun⟩ := hStep
  have hQ0 : c₀.queries = 0 := by
    unfold ramLoad at hLoad
    dsimp only at hLoad
    by_cases hF : Fits w bs.length ∧ Fits w ((MainSecurity.packBits w bs).length + 1)
    · simp only [hF.1, hF.2, and_self, ↓reduceIte, Option.some.injEq] at hLoad
      rw [← hLoad]
    · simp only [hF, ↓reduceIte] at hLoad
      cases hLoad
  exact ⟨c₀, hLoad, ramRunHaltsFlat_of_stepAt_inrOnly hQLeT hMem hInrOnly hPost
    T 0 c₀ hQ0.symm hRun (hCan c₀ hLoad)⟩

private theorem remDecN_zero_eq {K : ℕ} {P : Fin K → Prop} {r r' : Fin K → ℕ}
    (h : RemDecN P 0 r r') : r' = r := by
  cases h; rfl

private theorem remDecN_one_eq {K : ℕ} {P : Fin K → Prop} {k₀ : Fin K}
    (hP : ∀ k, P k → k = k₀) {r r' : Fin K → ℕ} (h : RemDecN P 1 r r') :
    r' = Function.update r k₀ (r k₀ - 1) := by
  cases h with
  | succ k hk _ h0 =>
      cases remDecN_zero_eq h0
      cases hP k hk
      rfl

/-- Restricted-answer `R₁` handle-loop evaluator (factors `runRAMHandleLoop` through
`simulateQ (restrictAnsAt ans_A) oa`). -/
private noncomputable def runR1HandleRes (S : Setup) (ℓ w : ℕ)
    (ans_A : (BhCliGA S ℓ).Domain → ℕ)
    (MP : ModelPrimBundle ℓ X25519Pt) (R₁ : OracleRAMTransducer)
    (P_bh : (q : (BhGA S ℓ).Domain) → (BhGA S ℓ).Range q → Prop)
    (oa_res : OracleComp (unifSpec + _root_.MainSecurity.specAnsAt (BhCliGA S ℓ) ans_A) Bool)
    (fuel : ℕ) (snap : RAMSnapshot R₁.r) :
    OracleComp (unifSpec + specAnsPred (BhGA S ℓ) P_bh) (Bool × RAMSnapshot R₁.r) :=
  OracleComp.construct (fun b _ s => pure (b, s))
    (fun q _ r f s =>
      match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + specAnsPred (BhGA S ℓ) P_bh) (.inl u) :
            OracleComp (unifSpec + specAnsPred (BhGA S ℓ) P_bh) _) >>= fun v => r v f s
      | .inr gq =>
          match f with
          | 0 => pure (false, s)
          | f' + 1 =>
              simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
                (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none
                    R₁.handleP (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq) s
                    (BitCodec.encode gq))) >>= fun pr =>
                let ans := (adapterWire S ℓ).game.decR gq pr.1
                @dite _ (ShortAnsAt (BhCliGA S ℓ) ans_A gq ans)
                  (Classical.propDecidable _)
                  (fun hSh => r ⟨ans, hSh⟩ f' pr.2)
                  (fun _ => pure (false, pr.2)))
    oa_res fuel snap

/-- `AdvCliBoundedRes`: bounded-query + bounded-length + kind-count invariant on
`simulateQ (restrictAnsAt ans_A) oa` (identical for `evalOracleRAM p_A` and
`cliGameAdversaryReassoc A` via `hEqA'`!). -/
private def AdvCliBoundedRes (S : Setup) (ℓ n : ℕ) (ans_A : (BhCliGA S ℓ).Domain → ℕ)
    (oa_res : OracleComp (unifSpec + _root_.MainSecurity.specAnsAt (BhCliGA S ℓ) ans_A) Bool)
    (fuel : ℕ) (rem : Fin 2 → ℕ) : Prop :=
  OracleComp.construct (fun _ _ _ => True)
    (fun q _ r f rm =>
      match q with
      | .inl _ => ∀ u, r u f rm
      | .inr gq =>
          0 < f ∧ (BitCodec.encode gq).length ≤ n ∧ 0 < rm (bhQueryKind gq) ∧
          ∀ a, r a (f - 1) (Function.update rm (bhQueryKind gq) (rm (bhQueryKind gq) - 1)))
    oa_res fuel rem

private theorem advCliBoundedRes_of_counts (S : Setup) (ℓ n : ℕ)
    (ans_A : (BhCliGA S ℓ).Domain → ℕ)
    (oa : OracleComp (unifSpec + BhCliGA S ℓ) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ)
    (hTot : IsQueryBoundP oa (fun q => (match q with | .inl _ => false | .inr _ => true) = true) fuel)
    (hKind : ∀ k : Fin 2, IsQueryBoundP oa
      (fun q => (match q with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
      (rem k))
    (hFit : AllQueriesFit n oa) :
    AdvCliBoundedRes S ℓ n ans_A (simulateQ (restrictAnsAt (spec := BhCliGA S ℓ) ans_A) oa)
      fuel rem := by
  induction oa using OracleComp.inductionOn generalizing fuel rem with
  | pure b => simp [AdvCliBoundedRes]
  | query_bind q mx ih =>
      rcases q with u | gq
      · simp only [AdvCliBoundedRes, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        intro v
        have hT' : IsQueryBoundP (mx v)
            (fun q => (match q with | .inl _ => false | .inr _ => true) = true) fuel := by
          rw [isQueryBoundP_query_bind_iff] at hTot
          simp only [Bool.false_eq_true, ↓reduceIte] at hTot
          exact hTot.2 v
        have hK' : ∀ k : Fin 2, IsQueryBoundP (mx v)
            (fun q => (match q with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
            (rem k) := fun k => by
          have hk := hKind k
          rw [isQueryBoundP_query_bind_iff] at hk
          simp only [Bool.false_eq_true, ↓reduceIte] at hk
          exact hk.2 v
        exact ih v fuel rem hT' hK' (hFit v)
      · rw [isQueryBoundP_query_bind_iff] at hTot
        have hPosF : 0 < fuel := by
          have h1 := hTot.1; simp only [not_true_eq_false, false_or] at h1; exact h1
        have hK0 := hKind (bhQueryKind gq)
        rw [isQueryBoundP_query_bind_iff] at hK0
        have hPosK : 0 < rem (bhQueryKind gq) := by
          have h1 := hK0.1; simp only [decide_true, not_true_eq_false, false_or] at h1; exact h1
        simp only [AdvCliBoundedRes, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        refine ⟨hPosF, hFit.1, hPosK, fun a => ?_⟩
        have hT' : IsQueryBoundP (mx a.1)
            (fun q => (match q with | .inl _ => false | .inr _ => true) = true) (fuel - 1) := by
          have h2 := hTot.2 a.1; simp only [↓reduceIte] at h2; exact h2
        have hK' : ∀ k : Fin 2, IsQueryBoundP (mx a.1)
            (fun q => (match q with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
            (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) k) := fun k => by
          have hk := hKind k
          rw [isQueryBoundP_query_bind_iff] at hk
          by_cases heq : bhQueryKind gq = k
          · subst heq
            rw [Function.update_self]
            have h2 := hk.2 a.1; simp only [decide_true, ↓reduceIte] at h2; exact h2
          · rw [Function.update_of_ne (Ne.symm heq)]
            have h2 := hk.2 a.1
            simp only [decide_eq_true_eq, heq, ↓reduceIte] at h2
            exact h2
        exact ih a.1 (fuel - 1) _ hT' hK' (hFit.2 a.1)

private theorem runRAMHandleLoop_r1_factor (S : Setup) (ℓ w n : ℕ)
    (ans_A : (BhCliGA S ℓ).Domain → ℕ)
    (MP : ModelPrimBundle ℓ X25519Pt) (R₁ : OracleRAMTransducer)
    (P_bh : (q : (BhGA S ℓ).Domain) → (BhGA S ℓ).Range q → Prop)
    (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop)
    (hHandle : ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
      InvL (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n →
      ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
            (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq) snap (BitCodec.encode gq)))),
        ShortAnsAt (BhCliGA S ℓ) ans_A gq ((adapterWire S ℓ).game.decR gq pr.1) ∧
        InvL m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) pr.2)
    (oa : OracleComp (unifSpec + BhCliGA S ℓ) Bool) :
    ∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r),
      InvL fuel rem snap →
      AdvCliBoundedRes S ℓ n ans_A
        (simulateQ (restrictAnsAt (spec := BhCliGA S ℓ) ans_A) oa) fuel rem →
      simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (runRAMHandleLoop (W_chal := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none
            R₁.handleP (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game)
            (adapterWire S ℓ).game (adapterWire S ℓ).cAOut oa fuel snap)) =
      runR1HandleRes S ℓ w ans_A MP R₁ P_bh
        (simulateQ (restrictAnsAt (spec := BhCliGA S ℓ) ans_A) oa) fuel snap := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro fuel rem snap _ _
      simp [runRAMHandleLoop, runR1HandleRes]
  | query_bind q mx ih =>
      intro fuel rem snap hInv hAdv
      rcases q with u | gq
      · simp only [AdvCliBoundedRes, simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hAdv
        simp only [runRAMHandleLoop, runR1HandleRes, simulateQ_bind, simulateQ_spec_query,
          restrictAnsAt, OracleComp.construct_query_bind]
        congr 1; funext v
        exact ih v fuel rem snap hInv (hAdv v)
      · simp only [AdvCliBoundedRes, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hAdv
        obtain ⟨hFPos, hLen, hRemPos, hNextAdv⟩ := hAdv
        cases fuel with
        | zero => omega
        | succ f' =>
            simp only [runRAMHandleLoop, runR1HandleRes, simulateQ_bind, simulateQ_spec_query,
              restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
              OracleComp.construct_query_bind]
            have hSub : ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
                (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none
                    R₁.handleP (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq) snap
                    (BitCodec.encode gq)))),
                simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
                  (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
                    (runRAMHandleLoop (W_chal := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none
                      R₁.handleP (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game)
                      (adapterWire S ℓ).game (adapterWire S ℓ).cAOut
                      (mx ((adapterWire S ℓ).game.decR gq pr.1)) f' pr.2)) =
                @dite _ (ShortAnsAt (BhCliGA S ℓ) ans_A gq ((adapterWire S ℓ).game.decR gq pr.1))
                  (Classical.propDecidable _)
                  (fun hSh => runR1HandleRes S ℓ w ans_A MP R₁ P_bh
                    (simulateQ (restrictAnsAt (spec := BhCliGA S ℓ) ans_A)
                      (mx ((adapterWire S ℓ).game.decR gq pr.1))) f' pr.2)
                  (fun _ => pure (false, pr.2)) := by
              intro pr hpr
              obtain ⟨hSh, hInv'⟩ := hHandle f' rem snap gq hInv hRemPos hLen pr hpr
              simp only [hSh, ↓reduceDIte]
              exact ih ((adapterWire S ℓ).game.decR gq pr.1) f'
                (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) pr.2
                hInv' (hNextAdv ⟨(adapterWire S ℓ).game.decR gq pr.1, hSh⟩)
            exact oracleComp_bind_congr_support _ _ _ hSub

private theorem r1_evalKernel_post_of_stepAt (S : Setup) (ℓ : ℕ) {r : ℕ} (w T Q S_mem : ℕ)
    (MP : ModelPrimBundle ℓ X25519Pt) (p : RAMProgram r)
    (P_bh : (q : (BhGA S ℓ).Domain) → (BhGA S ℓ).Range q → Prop)
    (hP_short : ∀ q a, P_bh q a → ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) q a)
    (hPtLe : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hStep : RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w p T Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) memOK post snap bs) :
    ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none p T snap bs))),
      post pr.1 pr.2 := by
  intro pr hpr
  refine (post_of_stepAt_evalRAMPhase hStep ?_).2
  -- Every query inside `simMPrimAdv` + `restrictAnsPred P_bh` produces `ansBudgetSum` answers!
  have hSimSub : ∀ {α : Type} (c : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α)
      (x : α),
      x ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) c)) →
      x ∈ _root_.MainSecurity.supportAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) c := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure a =>
        intro x hx
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
        simp [_root_.MainSecurity.supportAnsAt, hx]
    | query_bind q k ih =>
        intro x hx
        rcases q with u | (pq | bq)
        · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, mem_support_bind_iff] at hx
          obtain ⟨v, _, hv⟩ := hx
          unfold _root_.MainSecurity.supportAnsAt
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]
          exact ⟨v, by simp, ih v x hv⟩
        · simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hx
          obtain ⟨y, hy, hx'⟩ := hx
          have hShY : ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) (.inl pq) y :=
            (Computational.Proofs.WordRAM.Link.TransducerCompose.shortAnsAt_sum_inl_iff
              (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ)
              (bhAnsBudgetTight S ℓ) pq y).2
              (mprim_honestBoth_of_sim MP hPtLe hP hSpqr
                (restrictAnsPred (spec := BhGA S ℓ) P_bh) (fun _ => rfl) pq y hy).2
          unfold _root_.MainSecurity.supportAnsAt
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
            bind_assoc, Function.comp, pure_bind, mem_support_bind_iff]
          exact ⟨⟨y, hShY⟩, by simp, ih y x hx'⟩
        · simp only [simulateQ_bind, simulateQ_spec_query] at hx
          dsimp only [simMPrimAdv] at hx
          rw [mem_support_bind_iff] at hx
          obtain ⟨y0, hy0, hx'⟩ := hx
          have hQ : simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
              (OracleSpec.query (spec := unifSpec + BhGA S ℓ) (.inr bq)) =
              restrictAnsPred (spec := BhGA S ℓ) P_bh (.inr bq) := by
            simp [OracleSpec.query]
          change y0 ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
            (OracleSpec.query (spec := unifSpec + BhGA S ℓ) (.inr bq))) at hy0
          rw [hQ] at hy0
          simp only [restrictAnsPred, map_eq_bind_pure_comp, mem_support_bind_iff] at hy0
          obtain ⟨y, _, hyEq⟩ := hy0
          simp only [Function.comp, support_pure, Set.mem_singleton_iff] at hyEq
          subst hyEq
          have hShY : ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) (.inr bq) y.1 :=
            (Computational.Proofs.WordRAM.Link.TransducerCompose.shortAnsAt_sum_inr_iff
              (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ)
              (bhAnsBudgetTight S ℓ) bq y.1).2 (hP_short bq y.1 y.2)
          unfold _root_.MainSecurity.supportAnsAt
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
            bind_assoc, Function.comp, pure_bind, mem_support_bind_iff]
          exact ⟨⟨y.1, hShY⟩, by simp, ih y.1 x hx'⟩
  exact hSimSub _ pr hpr

end Stage1FlatHelpers

/-! ## §2. Deliverable — Unconditional Flat CLI 2-Stage → Session Leaf Theorem (`2 ^ 33 = 1 GiB`) -/

section FlatCliInst

set_option maxHeartbeats 800000 in
/-- **Parametric Stage-1 Flat Bank-`0..3` CLI 2-Stage → Session Leaf Bound
(`cli_sessLeafMPrimBoundFlat_tight33_of_stage1`):**
links external CLI adversary `A` with any Stage-1 adapter `(B_A, R₁)` matching the public
`cliHop1_flatStage1_bundle` phase contract at relaxed caps (`relocTransducer1BitsTight R₁ ≤ 206,000,000`,
`R₁.initP.length ≤ 500`, `R₁.handleP.length ≤ 200,000`, `R₁.finishP.length ≤ 200`, giving
`flatCliDispR1 R₁ ≤ 18` via `< 2 ^ 18` and `2 * 206M = 412M` inside the `1,012M`-bit headroom below
`2 ^ 33`), yielding `SessMixMapsInPreds` at unchanged `(T_sess, ramLinkFactor * D_A + 2 ^ 33, cSess)`. -/
theorem cli_sessLeafMPrimBoundFlat_tight33_of_stage1
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ)
    (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w (ramLinkFactor * D_A))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A))
    (k : ℕ) (hk : k < qStart) (flip : Bool)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hFitIO : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (R₁ : OracleRAMTransducer) (hrR1 : R₁.r ≤ 256)
    (hRelocR1 : relocTransducer1BitsTight R₁ ≤ 206000000)
    (hL1I : R₁.initP.length ≤ 500)
    (hL1H : R₁.handleP.length ≤ 200000)
    (hL1F : R₁.finishP.length ≤ 200)
    (S_mem : ℕ) (stepMax : Fin 2 → ℕ)
    (hTimeR1 :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n
      let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR
      R₁.tInit + (∑ ki : Fin 2, counts ki * stepMax ki) + R₁.tFin ≤ ramTime c1_exec qTot nIO)
    (hStepFuel1 : ∀ gq : (BhCliGA S ℓ).Domain,
      (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq))
    (hPhases :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n
      let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR
      let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let ws := adapterWire S ℓ
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
      ∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop),
        (RAMPhaseHaltsStepAt W w R₁.initP R₁.tInit 0 S_mem ansW memOK
          (fun _ snap₀ => InvL qTot counts snap₀)
          (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) ∧
         RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit ansW
          (RAMSnapshot.empty R₁.r) (BitCodec.encode ())) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
          InvL (m + 1) rem snap →
          0 < rem (bhQueryKind gq) →
          (BitCodec.encode gq).length ≤ n →
          let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
          let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
          RAMPhaseHaltsStepAt W w R₁.handleP tH 1 S_mem ansW memOK
            (fun out snap' =>
              out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
              BitCodec.encode gq ++ out =
                BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
              InvL m rem' snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
            R₁.handleP tH ansW snap (BitCodec.encode gq)) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
          InvL m rem snap →
          RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 S_mem ansW memOK
            (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
            snap (BitCodec.encode bOut) ∧
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW
            snap (BitCodec.encode bOut)))
    (hDeqHop1 :
      let P := modelPrims X realPEParams
      let MP := cliModelPrimsA ℓ P
      let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      deqOnAnsPred (spec := BhG S ℓ)
        (fun q a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧ BhAnsWordWFSat w S ℓ q a)
        B_A
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ)
            (fun _ => cliGameAdversaryReassoc A) () qTot))) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n
    let D_sessH := ramLinkFactor * D_A + 2 ^ 33
    let cSess := cliSessMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
    let A_sm_dsl := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ =>
      (Re.prefixRed k).eval2 o.2 flip qTot false
    ∃ (St : Type) (oa_ram : ProbComp ((IdentityKey × IdentityKey × BitVec 256) × St))
      (A_sm_ram : (IdentityKey × IdentityKey × BitVec 256) × St → SessAdv ℓ),
      𝒟[oa_dsl >>= fun o =>
          Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr realPEParams.C
                (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                o.1.1 o.1.2.1) ℓ o.1.2.2)
            3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT) (A_sm_dsl o)].boolBias ≤
        𝒟[oa_ram >>= fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr realPEParams.C
                  (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                  o.1.1 o.1.2.1) ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT) (A_sm_ram o)].boolBias ∧
      (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
      SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k) (fun o => o.1.2.2)
        (sessMPrimLeafPredsEqOn ℓ X25519Pt MP w T_sess D_sessH (qs k) cSess)
        (fun y => dslMaps (qs k)
          (v1SessionRedsHaltedClamped ℓ realPEParams.C realPEParams.Q.K y.1.1 y.1.2.1
            x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep (qs k)))
        A_sm_ram := by
  intro P MP qDR qInst qTot T_sess D_sessH cSess Re oa_dsl A_sm_dsl
  have hLaw := lawful_x25519Pt
  have hPtF := x25519Pt_fixed_width
  have ⟨kPt, hkPt512, hPtEq⟩ := hPtF
  have hPtLe : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512 := x25519Pt_encode_le_512
  have hSpqr := modelPrims_spqrOutBounded X realPEParams
  have hSG := realSessionGroupAndKemOK hℓ
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  let counts := bhKindCounts b qStart qDR
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let c_min := modelStepCostMin S ℓ qep b qStart qs
  let c := CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let T_adapt := cliTimeAdapted S ℓ qep b qStart qs T_A n
  let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
  let dfltCtx : PrefixCtx :=
    (CryptoVerification.E2E.bhIdKeyOf [], CryptoVerification.E2E.bhIdKeyOf [], 0)
  have hqk_le_qInst : qs k ≤ qInst := Finset.le_sup (f := qs) (Finset.mem_range.mpr hk)
  have hqk_le_qDR : qs k ≤ qDR :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have hqk_le_qTot : qs k ≤ qTot := by dsimp only [qTot]; omega
  have hnSessMin : sessionWireMin ≤ n := hnMin
  have hnLeAns : n ≤ nAns := by dsimp only [nAns]; unfold sessionGameAnsBound; omega
  have hnAnsLeIO : nAns ≤ nIO := by dsimp only [nAns, nIO]; unfold sessionIOBound; omega
  have hnLeIO : n ≤ nIO := le_trans hnLeAns hnAnsLeIO
  have hnIO_ge_28 : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound
      CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  have hChMaxLeAns : 18 * ℓ + 2 ^ 26 ≤ nAns := by
    dsimp only [nAns]; unfold sessionGameAnsBound
      CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  -- 1. Extract & register-compress external CLI adversary `p_A` (Bank `0`)!
  obtain ⟨⟨Sp_A, r_A0, p_A0, dOut, hBitsA0, hRunA0⟩, hAllFitA⟩ := hA_ram
  obtain ⟨hHaltsA0, hCanonA0, hEqA0⟩ := hRunA0 () (by simp [BitCodec.encode])
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hDA_lt192 : D_A < 2 ^ 192 := by unfold Fits ramLinkFactor at hFitsDA; omega
  obtain ⟨_, hBitsA', hHaltsA', hCanonA', hEvalEqA'⟩ :=
    compressAdvProg_spec p_A0 dOut () hDA_lt192 hBitsA0 hHaltsA0 hCanonA0
  let p_A := compressRAMProgram p_A0
  let r_A := compressedRegs p_A0
  have hBitsA_le : ramProgramBits p_A ≤ D_A := by dsimp only [p_A]; omega
  have hLenA_le : 6 * p_A.length ≤ D_A := (ramProgramBits_ge_six_mul_len p_A).trans hBitsA_le
  have hrA_le : r_A ≤ D_A := by
    have h4 := compressedRegs_le_four_mul p_A0
    have h6 := ramProgramBits_ge_six_mul_len p_A0
    dsimp only [r_A]; omega
  have hrA_imm : flatRShift + r_A + 4096 < immCapC := by unfold flatRShift immCapC; omega
  have hEqA' : eqOnAnsAt (spec := BhCliGA S ℓ) (cliGameAnsBudget S ℓ qep)
      (evalOracleRAM (spec := BhCliGA S ℓ) w RAMMacros.none p_A dOut T_A ())
      (cliGameAdversaryReassoc A) := by
    unfold eqOnAnsAt; rw [hEvalEqA']; exact hEqA0
  -- 2. Unpack parametric Stage-1 adapter `(B_A, R₁)`!
  have hAddrB := cliAddrBudget_lt_bank_and_ramWidthOK S ℓ qep b qStart qs w n T_A hWin hW
  obtain ⟨InvL, ⟨hR1I_s, hR1I_c⟩, hR1H_sc, hR1F_sc⟩ := hPhases
  obtain ⟨hQTotA0, hKindA0⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA_inst
  have hQTotA : IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr _ => true) = true) qTot :=
    isQueryBoundP_mono_pred hQTotA0 (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl
  have hKindA : ∀ ki : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = ki)) = true)
      (counts ki) := fun ki =>
    isQueryBoundP_mono_pred (hKindA0 ki) (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl
  have hAdvKind : ∀ c_A0, ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0 →
      RAMKindBudgetAt (BhCliGA S ℓ) w p_A T_A (cliGameAnsBudget S ℓ qep) bhQueryKind T_A counts c_A0 := by
    refine ramKindBudgetAt_of_evalOracleRAM_qb (dOut := dOut) fun ki => ?_
    have hRes := isQueryBoundP_restrictAnsAt_of_qb (ansG := cliGameAnsBudget S ℓ qep)
      (P' := fun q => (match q with | .inl _ => false | .inr gq => decide (bhQueryKind gq = ki)) = true)
      (fun q => by rcases q with u | gq <;> rfl) (cliGameAdversaryReassoc A) (hKindA ki)
    unfold eqOnAnsAt at hEqA'
    rw [hEqA']
    exact isQueryBoundP_mono_pred hRes (fun q hq => by rcases q with u | gq <;> exact hq) le_rfl
  -- 3. Instantiate Hop-2 compiled `#67 prefixRedG` & wrap with `wrapHaltCap2 ℓ R`!
  have hW_model := cliRAMWidthOK_model_of_addrBudget S ℓ qep b qStart qs w T_A n hW
  have hW_comp := cliRAMWidthOK_comp_of_addrBudget S ℓ qep b qStart qs w T_A n hW
  have hW_sessIO := cliRAMWidthOK_sess_of_addrBudget S ℓ qep b qStart qs w T_A n hW hk
  obtain ⟨R, c_R1, c_R2, W_R_exec, hRDesc, hRLin, hRr252, hcR1, hcR2, _, _,
      ⟨S_R, T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
        hSR_le, _, _, _, hSplitSlack, _, _, _, hKB, _, ⟨pack⟩⟩,
      hHonestR, hPauseOK, hQueryCapsR, hReSampCoup⟩ :=
    compiledHaltedPrefixFlatForNative_tight28_closed (Pt := X25519Pt) S ℓ
      hLaw hPtF hS P realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT x25519Dh
      x25519EncPt x25519Delta hP hSpqr hSG b qStart qs hq32 w n hWin hnMin hW_comp k hk
  let Rw := wrapHaltCap2 ℓ R
  obtain ⟨hRwr, hRwReloc, hRwLenSum, _, _, _, _, _, _⟩ :=
    wrapHaltCap2_static_bounds ℓ hℓ R hRr252 hRDesc hRLin
  have hDispRw : FlatSessionPrologueModel.flatModelDispR Rw ≤ 22 :=
    flatModelDispR_wrapHaltCap2_le R hRwLenSum
  -- 4. Geometry & `RAMWidthOK` bounds
  have hW_chain : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO := by
    have hTki := Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.modelTimeKi_le_comp_part
      S ℓ qep b qStart qs T_adapt n
    refine ramWidthOK_mono ?_ le_rfl hW_model
    unfold CryptoVerification.E2E.Abstract.modelAddrBudget sessionTimeH
    dsimp only [T_ki, T_adapt, cliTimeKi, qDR, qInst, qTot, nIO] at hTki ⊢
    clear * - hTki; omega
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK hWin hℓ hqk_le_qInst hW_chain
  have hPowEq : 2 ^ w = 16 * bankSz w := pow_eq_sixteen_mul_bankSz (le_trans (by decide) hWin.1)
  have hR1_mem_bank : ramTime c1_exec qTot nIO ≤ bankSz w := by
    have h1 := hAddrB.1
    have h2 := hAddrB.2.2.1
    unfold bankSz
    dsimp only [c1_exec, qTot, qDR, nIO] at h1 h2 ⊢
    clear * - h1 h2; omega
  have hSR_bank : S_R ≤ bankSz w := by
    have h1 := ramWidthOK_lt_two_pow hW_comp
    have h4 : (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * 65 < 2 ^ w :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by have := hWin.1; clear * - this; omega)) h1
    dsimp only [nIO] at h4
    clear * - h4 hSR_le hPowEq; omega
  have hSlot768 : wordsFor w 768 ≤ sessionChainSlotWords w ℓ (qs k) nIO :=
    (hBuf 768 (by clear * - hnIO_ge_28; omega)).1
  have hSlotQA := hBuf (n + nAns + 1) (by clear * - hnLeIO hnAnsLeIO hnIO_ge_28; omega)
  have hBankQA : 1 + wordsFor w n ≤ bankSz w :=
    le_trans (Nat.add_le_add_left (wordsFor_mono w (by omega)) 1)
      (hBuf n (by clear * - hnLeIO hnIO_ge_28; omega)).2.2
  have hSlotG1 := hBuf (nIO + nAns + 2) (by clear * - hnAnsLeIO hnIO_ge_28; omega)
  have hBankG1 : 1 + wordsFor w nIO ≤ bankSz w :=
    le_trans (Nat.add_le_add_left (wordsFor_mono w (by omega)) 1)
      (hBuf nIO (by clear * - hnIO_ge_28; omega)).2.2
  have hSlotCh := hBuf (18 * ℓ + 2 ^ 26) (by clear * - hChMaxLeAns hnAnsLeIO hnIO_ge_28; omega)
  have hSlotSess := hBuf (nIO + nAns + 1) (by clear * - hnAnsLeIO hnIO_ge_28; omega)
  have hQTot_lt_w : qTot < 2 ^ w := by
    have h1 := ramWidthOK_lt_two_pow hW_comp
    have hQ : qTot ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
      unfold modelRAMTime ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      have hMul : qTot * 1 ≤ (qTot + 1) * (nIO + 1) :=
        Nat.mul_le_mul (Nat.le_succ qTot) (Nat.succ_pos nIO)
      dsimp only [qTot, qDR] at hMul ⊢
      clear * - hMul; omega
    have hM : qTot ≤ (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) :=
      le_trans (by clear * - hQ; omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
    exact lt_of_le_of_lt hM h1
  have hQTot_imm : qTot < immCapC := by
    unfold immCapC; exact lt_of_lt_of_le hQTot_lt_w (le_trans hPow192 (by decide))
  have hQK_lt_w : qs k < 2 ^ w := lt_of_le_of_lt hqk_le_qTot hQTot_lt_w
  have hQK_imm : qs k < immCapC := lt_of_le_of_lt hqk_le_qTot hQTot_imm
  have hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w := by
    have hDA_lt_w : D_A < 2 ^ w := by unfold Fits ramLinkFactor at hFitsDA; clear * - hFitsDA; omega
    exact lt_of_le_of_lt ((advQuerySitesAux_length_le 0 p_A).trans (by clear * - hLenA_le; omega)) hDA_lt_w
  have hPhaseSitesFit : ∀ {r0 : ℕ} (p0 : RAMProgram r0), p0.length ≤ 2510000 →
      (advQuerySitesAux 0 p0).length < 2 ^ w := fun p0 hp0 =>
    lt_of_le_of_lt ((advQuerySitesAux_length_le 0 p0).trans hp0) (lt_of_lt_of_le (by decide) hPow64)
  have hMPrimFit_raw := mprimFit_of_wExec_and_widthOK (Pt := X25519Pt) (ℓ := ℓ) (w := w) (nIO := nIO)
    (M := cliAddrBudget S ℓ qep b qStart qs T_A n) (W_exec := W_R_exec) hWin hW
    (by
      have h1 : 12 * W_R_exec ≤ T_ki := by
        dsimp only [T_ki]; unfold cliTimeKi modelTimeKi
        dsimp only [c_min, qTot, qDR, nIO] at hSplitSlack ⊢; clear * - hSplitSlack; omega
      have h2 := Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.modelTimeKi_le_comp_part
        S ℓ qep b qStart qs T_adapt n
      have hModMono : CryptoVerification.E2E.Abstract.modelAddrBudget S ℓ qep b qStart qs T_adapt n ≤
          cliAddrBudget S ℓ qep b qStart qs T_A n := le_rfl
      unfold CryptoVerification.E2E.Abstract.modelAddrBudget at hModMono
      dsimp only [T_ki, T_adapt, cliTimeKi, qDR, qInst, qTot, nIO] at h1 h2 hModMono ⊢
      clear * - h1 h2 hModMono; omega)
    (by
      dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound
        CryptoVerification.E2E.Abstract.sessionAnsSlack; omega)
  -- 5. Build `InvR1` & instantiate `FlatCliSpec` on `(p_A, R₁, Rw)`!
  let T_R1_tot := ramTime c1_exec qTot nIO
  let T_R2_tot := T_split + 16 * (counts 0 + counts 1 + 1)
  let InvR1 : ℕ → (Fin 2 → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop :=
    fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ =>
      InvL fuelA rem₀ snap₁ ∧
      (∀ ki : Fin 2, rem₀ ki ≤ rem₁ ki) ∧
      qP1 = 0 ∧ wP1 = 0 ∧
      fuelA ≤ qG1 ∧
      rem₀ 0 * stepMax 0 + rem₀ 1 * stepMax 1 + R₁.tFin ≤ tR1
  have hParts := flatPrefixWrap_spec_parts S ℓ w nIO nAns qTot S_R (2 * c_min) W_R_exec T_split
    counts R flip hWin hℓ hSR_bank hKB pack
  have hR1Mem : ∀ s : Finset ℕ, (∀ a ∈ s, a < T_R1_tot) → ∀ a ∈ s, a < bankSz w :=
    fun s hs a ha => lt_of_lt_of_le (hs a ha) hR1_mem_bank
  have hCountsSum : counts 0 + counts 1 ≤ 2 * qTot := by
    dsimp only [counts, qTot]; unfold bhKindCounts; dsimp only; omega
  have hSumStep : counts 0 * stepMax 0 + counts 1 * stepMax 1 =
      ∑ ki : Fin 2, counts ki * stepMax ki := by
    simp [Fin.sum_univ_two]
  have hSpec : FlatCliSpec G_geom p_A dOut T_A qTot Sp_A n nAns (cliGameAnsBudget S ℓ qep)
      bhQueryKind counts R₁ hrR1
      (adapterWire S ℓ) qTot T_R1_tot 0 qTot 0 nIO nAns (bhAnsBudgetTight S ℓ) bhQueryKind counts
      0 (fun _ => False) (fun _ => 1) (fun g0q k₁ => k₁ = bhQueryKind g0q) 0 (fun _ => False)
      Rw hRwr (prefixWire S ℓ X25519Pt) dfltCtx flip qTot qTot T_R2_tot (2 * c_min) (qs k) W_R_exec
      (18 * ℓ + 2 ^ 26) nIO nAns (fun _ => nAns) (fun _ => True)
      InvR1 (flatWrapInvPre pack) (flatWrapInvPaused pack) (flatWrapInvDone pack)
      (flatWrapInvPost pack) (flatWrapInvFin pack) :=
    { hWire1 := flatCliR1WireOK_adapterWire S ℓ
      hWire2 := flatModelWireOK_prefixWire S ℓ dfltCtx rfl
      hLawG0 := lawful_bhCliGA_domain S ℓ
      hLawG1 := lawful_bhGA_domain S ℓ
      hGameQ0Pos := bhCliGA_encode_pos S ℓ
      hGameQ1Pos := bhGA_encode_pos S ℓ
      hLawMPrim := lawful_mPrimG_domain ℓ X25519Pt hLaw
      hLawSess := lawful_sessG_domain ℓ
      hShortNEMPrim := shortAnsNonemptyAt_mprim hPtLe MP hP hSpqr
      hShortNEG1 := shortAnsNonemptyAt_bh (S := S) (ℓ := ℓ) (fun _ => le_rfl)
      hShortNESess := shortAnsNonemptyAt_sessGA ℓ (by
        dsimp only [nAns]; unfold sessionGameAnsBound
          CryptoVerification.E2E.Abstract.sessionAnsSlack; omega)
      hAdvHalts := hHaltsA'
      hAdvCanon := hCanonA'
      hAdvKind := hAdvKind
      hAnsALe := cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n
      hSlot768 := hSlot768
      hSlotQA := hSlotQA.1
      hFitQA := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotQA.2.1)
      hBankQA := hBankQA
      hSlotG1 := hSlotG1.1
      hFitG1 := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotG1.2.1)
      hBankG1 := hBankG1
      hAnsG1Le := fun g1q _ => bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n g1q
      hSlotCh := hSlotCh.1
      hFitCh := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotCh.2.1)
      hSlotSess := le_trans (wordsFor_mono w (by omega)) hSlotSess.1
      hFitSess := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotSess.2.1)
      hAnsSessLe := fun _ _ _ => le_rfl
      hFitFuelA := hQTot_lt_w
      hFitFuel1 := hQTot_lt_w
      hFitFuel2 := hQTot_lt_w
      hFitQGSess := hQK_lt_w
      hFuelASmall := hQTot_imm
      hFuel1Small := hQTot_imm
      hFuel2Small := hQTot_imm
      hQGSessSmall := hQK_imm
      hASitesFit := hASitesFit
      hR1InitSitesFit := hPhaseSitesFit R₁.initP (by clear * - hL1I; omega)
      hR1HandleSitesFit := hPhaseSitesFit R₁.handleP (by clear * - hL1H; omega)
      hR1FinSitesFit := hPhaseSitesFit R₁.finishP (by clear * - hL1F; omega)
      hR2InitSitesFit := hPhaseSitesFit Rw.initP (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hR2PreSitesFit := hPhaseSitesFit Rw.handlePreP (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hR2CDSitesFit := hPhaseSitesFit Rw.chDoneP (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hR2ResSitesFit := hPhaseSitesFit Rw.resumeP (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hR2PostSitesFit := hPhaseSitesFit Rw.handlePostP (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hR2FinSitesFit := hPhaseSitesFit Rw.finishP (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hMPrimFit := fun pq hOr => hMPrimFit_raw pq (hOr.resolve_right (by omega))
      hInvW := ⟨fun _ _ _ _ _ _ _ _ h => h.2.2.1.le,
        fun _ _ _ _ _ _ h => h.2.2.2.2, fun _ _ _ _ _ _ h => h.2.2.2.2,
        fun _ _ _ _ h => h.2.2.2.2, fun _ _ _ _ _ _ h => h.2.2.2.2,
        fun _ _ _ _ h => h.2.2.2.2⟩
      hR1InitKindBound := fun _ hF => False.elim hF
      hR1Init := by
        have hCanI : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
            (flatR1QBufOK (BhGA S ℓ) X25519Pt ℓ nIO bhQueryKind (fun _ => False))
            R₁.initP R₁.tInit (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
            (RAMSnapshot.empty R₁.r) [] :=
          ramPhaseCanonQueriesWhere_of_zeroQ _ hR1I_s
        refine ⟨ramPhaseHaltsFlat_of_stepAt_inrOnly (Nat.zero_le _) hR1Mem
            (fun rawLen qbs hq => by
              rcases hq with ⟨_, bq, hEq⟩
              exact ⟨bq, hEq⟩)
            (fun _ snap₁ tU qG htU hqG hI => by
              have hqG0 : qG = 0 := by omega
              subst hqG0
              refine ⟨by dsimp only [T_R1_tot, c1_exec, qTot, qDR, nIO] at htU hTimeR1 ⊢
                         clear * - htU hTimeR1; omega,
                le_rfl, Nat.zero_le _, le_rfl, le_rfl,
                fun rem₁' hDec => ?_⟩
              rw [remDecN_zero_eq hDec]
              refine ⟨hI, fun _ => le_rfl, rfl, rfl, le_rfl,
                by dsimp only [T_R1_tot, c1_exec, qTot, qDR, nIO, counts] at htU hTimeR1 hSumStep ⊢
                   clear * - htU hTimeR1 hSumStep; omega⟩)
            hR1I_s hR1I_c, hCanI⟩
      hR1HandleKindBound := fun _ rem₀ _ _ _ _ rem₁ _ g0q hInv hPos _ k₁ hk₁ => by
        subst hk₁
        have h1 := hInv.2.1 (bhQueryKind g0q)
        omega
      hR1Handle := fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hInv hPos hLen => by
        obtain ⟨hInvL, hRemLe, rfl, rfl, hQG1, hTR1⟩ := hInv
        obtain ⟨hSH, hCH⟩ := hR1H_sc fuelA rem₀ snap₁ g0q hInvL hPos hLen
        have hFuelLe := hStepFuel1 g0q hLen
        have hFuelPos : 1 ≤ stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game g0q := by
          by_contra h0
          have ht0 : stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game g0q = 0 := by omega
          rw [ht0] at hSH
          obtain ⟨_, _, hf⟩ := hSH
          exact hf
        have hCanH : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
            (flatR1QBufOK (BhGA S ℓ) X25519Pt ℓ nIO bhQueryKind (fun k₁ => k₁ = bhQueryKind g0q))
            R₁.handleP (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game g0q)
            (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
            snap₁ (BitCodec.encode g0q) :=
          ramPhaseCanonQueriesWhere_mono (fun rawLen qbs hq => by
            rcases hq with ⟨bq, hK, hL, hRL, hEq⟩
            exact Or.inr ⟨bq, hK, hL, hRL, hEq⟩) hCH
        refine ⟨ramPhaseHaltsFlat_of_stepAt_inrOnly hFuelPos hR1Mem
            (fun rawLen qbs hq => by
              rcases hq with ⟨bq, _, _, _, hEq⟩
              exact ⟨bq, hEq⟩)
            (fun out snap₁' tU qG htU hqG ⟨hOutLen, hEnc, hInvL'⟩ => by
              have hStepLe : tU ≤ stepMax (bhQueryKind g0q) := htU.trans hFuelLe
              have hUpdT := fin2_update_sub1_sum rem₀ stepMax (bhQueryKind g0q) hPos
              refine ⟨by clear * - hStepLe hUpdT hTR1; omega, le_rfl,
                by clear * - hqG hQG1; omega, hqG, le_rfl, hOutLen, hEnc.symm,
                fun rem₁' hDec => ?_⟩
              have hRemLe' : ∀ ki : Fin 2,
                  Function.update rem₀ (bhQueryKind g0q) (rem₀ (bhQueryKind g0q) - 1) ki ≤ rem₁' ki := by
                have hqCases : qG = 0 ∨ qG = 1 := by omega
                rcases hqCases with rfl | rfl
                · rw [remDecN_zero_eq hDec]
                  intro ki
                  by_cases heq : ki = bhQueryKind g0q
                  · subst heq; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hRemLe _)
                  · rw [Function.update_of_ne heq]; exact hRemLe ki
                · rw [remDecN_one_eq (fun _ h => h) hDec]
                  intro ki
                  by_cases heq : ki = bhQueryKind g0q
                  · subst heq; simp only [Function.update_self]; exact Nat.sub_le_sub_right (hRemLe _) 1
                  · simp only [Function.update_of_ne heq]; exact hRemLe ki
              exact ⟨hInvL', hRemLe', rfl, rfl,
                by clear * - hqG hQG1; omega,
                by clear * - hStepLe hUpdT hTR1; omega⟩)
            hSH hCH, hCanH⟩
      hR1FinKindBound := fun _ _ _ _ _ _ _ _ _ _ hF => False.elim hF
      hR1Fin := fun fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hInv => by
        obtain ⟨hInvL, _, rfl, rfl, _, hTR1⟩ := hInv
        obtain ⟨hSF, hCF⟩ := hR1F_sc fuelA rem₀ snap₁ b₁ hInvL
        have hCanF : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
            (flatR1QBufOK (BhGA S ℓ) X25519Pt ℓ nIO bhQueryKind (fun _ => False))
            R₁.finishP R₁.tFin (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
            snap₁ [b₁] :=
          ramPhaseCanonQueriesWhere_of_zeroQ _ hSF
        refine ⟨ramPhaseHaltsFlat_of_stepAt_inrOnly (Nat.zero_le _) hR1Mem
            (fun rawLen qbs hq => by rcases hq with ⟨_, bq, hEq⟩; exact ⟨bq, hEq⟩)
            (fun out _ tU qG htU hqG hDec =>
              ⟨by clear * - htU hTR1; omega, le_rfl, by omega, hqG, le_rfl, hDec⟩)
            hSF hCF, hCanF⟩
      hR2Init := hParts.1
      hR2Pre := hParts.2.1
      hR2CD := hParts.2.2.1
      hR2Res := hParts.2.2.2.1
      hR2Post := hParts.2.2.2.2.1
      hR2DoneToFin := fun _ _ _ _ h => ⟨⟨qTot, h.1⟩, h.2⟩
      hR2PostToFin := fun fuel _ _ _ _ _ h =>
        ⟨⟨fuel, h.1⟩,
          by have := h.2.1; clear * - this; omega,
          by rcases h.2.2.1 with hU | hK
             · clear * - hU; omega
             · clear * - hK; omega,
          by have := h.2.2.2.1; clear * - this; omega,
          h.2.2.2.2⟩
      hR2Fin := hParts.2.2.2.2.2 }
  -- 6. Code length & time budget verification
  have hCodeLen : flatCliProlLen true p_A R₁ Rw + flatCliSubLen p_A R₁ Rw < 3 * 2 ^ 193 := by
    unfold flatCliProlLen flatCliSubLen flatCliSubQRetOff
    have hL : ∀ {r0 : ℕ} (p0 : RAMProgram r0), relocCallUnit2ALen p0 ≤ 24 * p0.length + 2 :=
      fun p0 => relocCallUnit2ALen_le_linear p0
    have hA1 := advUnitLenF_le p_A
    have hQ0 := hL R₁.initP; have hQ1 := hL R₁.handleP; have hQ2 := hL R₁.finishP
    have hP0 := hL Rw.initP; have hP1 := hL Rw.handlePreP; have hP2 := hL Rw.chDoneP
    have hP3 := hL Rw.resumeP; have hP4 := hL Rw.handlePostP; have hP5 := hL Rw.finishP
    have hPow192' : D_A < 2 ^ 192 := hDA_lt192
    dsimp only [Rw] at hP0 hP1 hP2 hP3 hP4 hP5 ⊢
    simp only [↓reduceIte]
    clear * - hA1 hQ0 hQ1 hQ2 hP0 hP1 hP2 hP3 hP4 hP5 hLenA_le hL1I hL1H hL1F hRwLenSum hPow192'
    omega
  have hQP_cPref : 0 + 2 * c_min ≤
      cliAdapterStepCostMin S ℓ b qStart qDR +
        2 * modelAdvKMPrimCap S ℓ qep b qStart qs := by
    have h1 : c_min ≤ modelAdvKMPrimCap S ℓ qep b qStart qs := Nat.min_le_left _ _
    clear * - h1; omega
  have hQP_Tki : 0 + 2 * c_min ≤ T_ki := by
    dsimp only [T_ki]; unfold cliTimeKi modelTimeKi; dsimp only [c_min]; omega
  have hTimeBudget :
      flatCliTotalTime w 58 512 T_A qTot T_R1_tot 0 qTot 0
          T_R2_tot (2 * c_min) (qs k) W_R_exec n nAns nIO nAns
          (18 * ℓ + 2 ^ 26) nIO nAns true p_A R₁ Rw +
        18 * (0 + 2 * c_min) + 16 ≤
      T_ki + qs k * (84 * (nIO + 1) + 1600) + 1000 := by
    have hDispA : advDispFuel (advQuerySitesAux 0 p_A).length ≤ 192 :=
      advDispFuel_le_of_lt_pow (by decide) (lt_of_lt_of_le hASitesFit hPow192)
    have hDispR1 : flatCliDispR1 R₁ ≤ 18 := by
      unfold flatCliDispR1
      have h0 : advDispFuel (advQuerySitesAux 0 R₁.initP).length ≤ 18 :=
        advDispFuel_le_of_lt_pow (by decide)
          (lt_of_le_of_lt ((advQuerySitesAux_length_le 0 R₁.initP).trans hL1I) (by decide))
      have h1 : advDispFuel (advQuerySitesAux 0 R₁.handleP).length ≤ 18 :=
        advDispFuel_le_of_lt_pow (by decide)
          (lt_of_le_of_lt ((advQuerySitesAux_length_le 0 R₁.handleP).trans hL1H) (by decide))
      have h2 : advDispFuel (advQuerySitesAux 0 R₁.finishP).length ≤ 18 :=
        advDispFuel_le_of_lt_pow (by decide)
          (lt_of_le_of_lt ((advQuerySitesAux_length_le 0 R₁.finishP).trans hL1F) (by decide))
      clear * - h0 h1 h2; omega
    have hTR2_le : T_R2_tot ≤ T_split + 32 * qTot + 16 := by
      dsimp only [T_R2_tot]; clear * - hCountsSum; omega
    have hWords512 : wordsFor w 512 ≤ 8 := wordsFor_512_le_8 hWin
    have hDivIO : nIO / w ≤ nIO := Nat.div_le_self _ _
    have hDivAns : nAns / w ≤ nIO := le_trans (Nat.div_le_self _ _) hnAnsLeIO
    have hDivCh : (18 * ℓ + 2 ^ 26) / w ≤ nIO :=
      le_trans (Nat.div_le_self _ _) (hChMaxLeAns.trans hnAnsLeIO)
    have hDispRw2 : FlatSessionPrologueCliSpec.flatCliDispR2 Rw ≤ 22 := hDispRw
    have hPrim2 : flatCliPrimStepCost2 58 Rw ≤ 275 := by
      unfold flatCliPrimStepCost2; clear * - hDispRw2; omega
    have hSessStep : flatCliSessStepCost nIO nAns Rw ≤ 84 * (nIO + 1) + 1600 := by
      unfold flatCliSessStepCost; clear * - hDispRw2 hnAnsLeIO; omega
    have hG1Step : flatCliR1G1StepCost w nIO nAns R₁ ≤ 106 * nIO + 196 := by
      unfold flatCliR1G1StepCost; clear * - hDispR1 hDivIO hDivAns hnAnsLeIO; omega
    have hAdvStep : flatCliAdvQCost n nAns p_A ≤ 84 * nIO + 484 := by
      unfold flatCliAdvQCost; clear * - hDispA hnLeIO hnAnsLeIO; omega
    have hResOv : flatCliResumeOverhead nIO nAns R₁ ≤ 42 * nIO + 336 := by
      unfold flatCliResumeOverhead; clear * - hDispR1 hnAnsLeIO; omega
    have hSt1Fix : flatCliStage1Fixed w 512 n nIO (18 * ℓ + 2 ^ 26) true ≤ 106 * nIO + 17108 := by
      unfold flatCliStage1Fixed; simp only [↓reduceIte]
      clear * - hWords512 hnLeIO hDivIO hDivCh; omega
    have hGlueSum :
        flatCliStage1Fixed w 512 n nIO (18 * ℓ + 2 ^ 26) true +
          flatCliR1G1StepCost w nIO nAns R₁ * qTot +
          flatCliAdvQCost n nAns p_A * qTot +
          64 * qTot + 32 + flatCliResumeOverhead nIO nAns R₁ + 200 + 16 ≤
        linkOverhead qTot nIO := by
      have h1 : flatCliR1G1StepCost w nIO nAns R₁ * qTot ≤ (106 * nIO + 196) * qTot :=
        Nat.mul_le_mul_right qTot hG1Step
      have h2 : flatCliAdvQCost n nAns p_A * qTot ≤ (84 * nIO + 484) * qTot :=
        Nat.mul_le_mul_right qTot hAdvStep
      have h3 : (106 * nIO + 196) * qTot + (84 * nIO + 484) * qTot + 64 * qTot =
          (190 * nIO + 744) * qTot := by ring
      have h4 : (190 * nIO + 744) * qTot ≤ (1024 * (nIO + 1)) * qTot :=
        Nat.mul_le_mul_right qTot (by omega)
      have h5 : flatCliStage1Fixed w 512 n nIO (18 * ℓ + 2 ^ 26) true +
          32 + flatCliResumeOverhead nIO nAns R₁ + 200 + 16 ≤ 1024 * (nIO + 1) := by
        clear * - hSt1Fix hResOv hnIO_ge_28; omega
      have h6 : 1024 * (nIO + 1) * qTot + 1024 * (nIO + 1) = linkOverhead qTot nIO := by
        unfold linkOverhead; ring
      clear * - h1 h2 h3 h4 h5 h6; omega
    have hPrimMul : flatCliPrimStepCost2 58 Rw * (2 * c_min) + 18 * (2 * c_min) ≤
        600 * (2 * c_min + 2 * c_min) := by
      have h1 := Nat.mul_le_mul_right (2 * c_min) hPrim2
      clear * - h1; omega
    have hSessMul : flatCliSessStepCost nIO nAns Rw * qs k ≤
        qs k * (84 * (nIO + 1) + 1600) := by
      rw [Nat.mul_comm (qs k)]; exact Nat.mul_le_mul_right (qs k) hSessStep
    unfold flatCliTotalTime flatCliRemTime
    dsimp only [T_ki]; unfold cliTimeKi modelTimeKi cliTimeAdapted
    dsimp only [T_R1_tot, c1_exec, c_min, qTot, qDR, nIO] at hSplitSlack hGlueSum hPrimMul hSessMul hTR2_le ⊢
    clear * - hSplitSlack hGlueSum hPrimMul hSessMul hTR2_le
    omega
  -- 7. Invoke `flatCliSession_sessMixMapsPurePreds_on_cap` at `2 ^ 33`!
  let R_sess := dynSessionRAMRedsTight ℓ X25519Pt realPEParams.C realPEParams.Q.K x25519Dh
    x25519EncPt x25519EncT x25519DecT 0 w hw0 nIO qep (qs k)
  let C_caps := dynSessionFlatRelocCaps_tight33 (Pt := X25519Pt) hℓ hPtF
    realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT hWin hW_sessIO
  have hCMax := dynSessionFlatRelocCaps_tight33_maxPathReloc_le (Pt := X25519Pt) hℓ hPtF
    realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT hWin hW_sessIO
  have hSpecsAll := sessionRedsPhaseSpecs_to_allCapBudget (Pt := X25519Pt)
    (dynSessionRAMRedsTight_phaseSpecs_closed_ans (nAns_sess := nAns) hWin hLaw hPtF
      (le_trans hnSessMin hnLeIO) hℓ (hq32 k hk) hW_sessIO
      (by dsimp only [nAns]; unfold sessionGameAnsBound; omega)
      realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT)
  obtain ⟨hMQ_ram, hFit_ram, hPure_raw⟩ :=
    flatCliSession_sessMixMapsPurePreds_on_cap MP hLaw kPt hkPt512 hPtEq hP hSpqr hWin hℓ
      hqk_le_qInst (hq32 k hk) hnSessMin hW_chain G_geom p_A dOut bhQueryKind counts R₁ hrR1
      (adapterWire S ℓ) bhQueryKind counts (fun _ => False) (fun _ => 1)
      (fun g0q k₁ => k₁ = bhQueryKind g0q) (fun _ => False) Rw hRwr (prefixWire S ℓ X25519Pt)
      dfltCtx flip hSpec hrA_imm hCodeLen hBitsA_le hRelocR1 hRwReloc
      hQP_cPref hQP_Tki hTimeBudget C_caps hSpecsAll
  have hDLe : ramLinkFactor * D_A + 2 * 206000000 + 1500000000 + C_caps.maxPathReloc +
      flatCliSessGlue ≤ D_sessH := by
    have hG : flatCliSessGlue ≤ 7000000 := by decide
    dsimp only [C_caps, D_sessH]
    clear * - hCMax hG; omega
  have hcSessEq : (cliAdapterStepCostMin S ℓ b qStart qDR +
        2 * modelAdvKMPrimCap S ℓ qep b qStart qs) + sessionPrimCap ℓ qep qInst = cSess := by
    dsimp only [cSess, qDR, qInst]; unfold cliSessMPrimCap modelSessMPrimCap; dsimp only; omega
  have hPure_ram := sessMixMapsPurePreds_mono_D hDLe (by rwa [hcSessEq] at hPure_raw)
  -- 8. Couple `(oa_ram, A_sm_ram)` to `(Re.prefixRed k)` on `B_A`!
  let P_bh : (q : (BhGA S ℓ).Domain) → (BhGA S ℓ).Range q → Prop :=
    fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
  let B_raw : OracleComp (unifSpec + BhGA S ℓ) Bool :=
    simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
      (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ)
        (fun _ => evalOracleRAM (spec := BhCliGA S ℓ) w RAMMacros.none p_A dOut T_A ()) () qTot)
  have hBh' : BhTargetAdvPerInstanceBounded S B_A b qStart qs :=
    ⟨hBh.1, hBh.2.1, hBh.2.2.1, hBh.2.2.2.1, hBh.2.2.2.2.1,
     hBh.2.2.2.2.2.1, hBh.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.2⟩
  have hAdvA := advGameBounded_of_bhTargetAdvPerInstanceBounded (Pt := X25519Pt)
    S ℓ b qStart qs nIO hBh' hFitIO
  have hEqKernelR1 : eqOnAnsPred (spec := BhGA S ℓ) P_bh
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ)
          (fun _ => cliGameAdversaryReassoc A) () qTot))
      B_raw := by
    have hHandlePost : ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r)
        (gq : (BhCliGA S ℓ).Domain),
        InvL (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n →
        ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (evalRAMPhase (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none R₁.handleP
              (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq) snap (BitCodec.encode gq)))),
          ShortAnsAt (BhCliGA S ℓ) (cliGameAnsBudget S ℓ qep) gq ((adapterWire S ℓ).game.decR gq pr.1) ∧
          InvL m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) pr.2 := by
      intro m rem snap gq hI hP0 hL pr hpr
      obtain ⟨hLenOut, hEnc, hI'⟩ := r1_evalKernel_post_of_stepAt S ℓ w _ 1 S_mem MP R₁.handleP
        P_bh (fun _ _ h => h.1) hPtLe hP hSpqr (hR1H_sc m rem snap gq hI hP0 hL).1 pr hpr
      refine ⟨?_, hI'⟩
      unfold ShortAnsAt
      rw [← hEnc, List.length_append]
      exact Nat.add_le_add_left hLenOut _
    have hAdvCliA : AdvCliBoundedRes S ℓ n (cliGameAnsBudget S ℓ qep)
        (simulateQ (restrictAnsAt (spec := BhCliGA S ℓ) (cliGameAnsBudget S ℓ qep))
          (cliGameAdversaryReassoc A))
        qTot counts :=
      advCliBoundedRes_of_counts S ℓ n (cliGameAnsBudget S ℓ qep)
        (cliGameAdversaryReassoc A) qTot counts
        hQTotA hKindA hAllFitA
    have hAdvCliP : AdvCliBoundedRes S ℓ n (cliGameAnsBudget S ℓ qep)
        (simulateQ (restrictAnsAt (spec := BhCliGA S ℓ) (cliGameAnsBudget S ℓ qep))
          (evalOracleRAM (spec := BhCliGA S ℓ) w RAMMacros.none p_A dOut T_A ()))
        qTot counts := by
      unfold eqOnAnsAt at hEqA'; rw [hEqA']; exact hAdvCliA
    unfold eqOnAnsPred
    dsimp only [B_raw, OracleRAMTransducer.evalKernel]
    simp only [simulateQ_bind]
    refine oracleComp_bind_congr_support _ _ _ fun pr0 hpr0 => ?_
    have hInv0 : InvL qTot counts pr0.2 :=
      r1_evalKernel_post_of_stepAt S ℓ w R₁.tInit 0 S_mem MP R₁.initP
        P_bh (fun _ _ h => h.1) hPtLe hP hSpqr hR1I_s pr0 hpr0
    have hLoopEq :
        simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (runRAMHandleLoop (W_chal := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none
              R₁.handleP (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game)
              (adapterWire S ℓ).game (adapterWire S ℓ).cAOut
              (cliGameAdversaryReassoc A) qTot pr0.2)) =
        simulateQ (restrictAnsPred (spec := BhGA S ℓ) P_bh)
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (runRAMHandleLoop (W_chal := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none
              R₁.handleP (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game)
              (adapterWire S ℓ).game (adapterWire S ℓ).cAOut
              (evalOracleRAM (spec := BhCliGA S ℓ) w RAMMacros.none p_A dOut T_A ()) qTot pr0.2)) := by
      rw [runRAMHandleLoop_r1_factor S ℓ w n (cliGameAnsBudget S ℓ qep) MP R₁ P_bh
            InvL hHandlePost _ qTot counts pr0.2 hInv0 hAdvCliA,
          runRAMHandleLoop_r1_factor S ℓ w n (cliGameAnsBudget S ℓ qep) MP R₁ P_bh
            InvL hHandlePost _ qTot counts pr0.2 hInv0 hAdvCliP]
      unfold eqOnAnsAt at hEqA'; rw [hEqA']
    rw [hLoopEq]
  have hDeqARaw : deqOnAnsPred (spec := BhG S ℓ) P_bh B_A B_raw :=
    hDeqHop1.trans
      (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsPred.of_eqOnAnsPred
        hEqKernelR1)
  let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ X25519Pt MP (SessGA ℓ))
    (flatCliStage1Raw w T_A qTot qTot p_A R₁ (adapterWire S ℓ) Rw (prefixWire S ℓ X25519Pt) dfltCtx))
  let A_sm_ram : FlatCliCtx (BhCliGA S ℓ) (BhGA S ℓ) r_A R₁.r Rw.r → SessAdv ℓ := fun o =>
    flatAbortLongQueries nIO false
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
        (flatCliStage2Comp w T_A qTot Sp_A n (cliGameAnsBudget S ℓ qep) p_A bhQueryKind counts R₁ (adapterWire S ℓ)
          qTot T_R1_tot 0 qTot 0 nIO (bhAnsBudgetTight S ℓ) bhQueryKind counts 0 (fun _ => False)
          (fun _ => 1) (fun g0q k₁ => k₁ = bhQueryKind g0q) 0 (fun _ => False)
          Rw (prefixWire S ℓ X25519Pt) flip (2 * c_min) (qs k) qTot
          InvR1 (flatWrapInvPaused pack) (flatWrapInvDone pack) o))
  exact ⟨_, oa_ram, A_sm_ram,
    flatPrefixWrap_close_sessMix S ℓ hLaw hPtF P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta hP hSpqr hSG b qStart qs k hk (hq32 k hk)
      w n T_ki D_sessH cSess S_R W_R_exec T_split c_R1 c_R2 hWin hnSessMin hW_sessIO hSR_bank R flip
      hKB pack hHonestR hPauseOK hQueryCapsR B_A B_raw hBh' hFitIO hDeqARaw (hReSampCoup B_A hBh' hFitIO flip)
      oa_ram A_sm_ram hMQ_ram hFit_ram hPure_ram
      (fun hNoAb hSessQB => flatCliSession_honest_coupling_pred MP hPtLe hP hSpqr hSpec
        (SessHonestAns ℓ) (sessHonestAns_imp_short S) hNoAb hSessQB)⟩

/-- **Concrete Flat Bank-`0..3` CLI 2-Stage → Session Leaf Bound
(`cli_sessLeafMPrimBoundFlat_tight33_closed`):**
instantiates `cli_sessLeafMPrimBoundFlat_tight33_of_stage1` with the concrete Hop-1 CLI adapter
`cliHop1Transducer` (`cliHop1_flatStage1_bundle`), yielding the unconditional flat-linked CLI
Session leaf bound at `D_sessH = ramLinkFactor * D_A + 2 ^ 33`, `T_sess = cliTimeSess`, and
`cSess = cliSessMPrimCap`. -/
theorem cli_sessLeafMPrimBoundFlat_tight33_closed
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ)
    (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w (ramLinkFactor * D_A))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A))
    (k : ℕ) (hk : k < qStart) (flip : Bool) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n
    let D_sessH := ramLinkFactor * D_A + 2 ^ 33
    let cSess := cliSessMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    let B_A := cliDslBA_hop1 S ℓ b qStart A
    let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
    let A_sm_dsl := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ =>
      (Re.prefixRed k).eval2 o.2 flip qTot false
    ∃ (St : Type) (oa_ram : ProbComp ((IdentityKey × IdentityKey × BitVec 256) × St))
      (A_sm_ram : (IdentityKey × IdentityKey × BitVec 256) × St → SessAdv ℓ),
      𝒟[oa_dsl >>= fun o =>
          Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr realPEParams.C
                (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                o.1.1 o.1.2.1) ℓ o.1.2.2)
            3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT) (A_sm_dsl o)].boolBias ≤
        𝒟[oa_ram >>= fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr realPEParams.C
                  (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                  o.1.1 o.1.2.1) ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT) (A_sm_ram o)].boolBias ∧
      (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
      SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k) (fun o => o.1.2.2)
        (sessMPrimLeafPredsEqOn ℓ X25519Pt MP w T_sess D_sessH (qs k) cSess)
        (fun y => dslMaps (qs k)
          (v1SessionRedsHaltedClamped ℓ realPEParams.C realPEParams.Q.K y.1.1 y.1.2.1
            x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep (qs k)))
        A_sm_ram := by
  have hAddrB := cliAddrBudget_lt_bank_and_ramWidthOK S ℓ qep b qStart qs w n T_A hWin hW
  have hW_adapt : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ i ∈ Finset.range qStart, qs i))
        (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n) :=
    ramWidthOK_mono (Nat.mul_le_mul_left 16 hAddrB.2.2.1) le_rfl hW
  let H₁ := Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile.cliHop1PhaseResidual_of_ramWidthOK
    S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  let R₁ := Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.cliHop1Transducer
    S ℓ qep b qStart qs w n hWin
    (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.cliHop1QueryCodecSpecTotal S ℓ w hWin hℓ) H₁
  obtain ⟨hrR1, hRelocR1, hL1I, hL1H, hL1F, hTimeR1, hStepFuel1, hPhases, hBundleA⟩ :=
    cliHop1_flatStage1_bundle S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  obtain ⟨_, _, hDeqHop1⟩ := hBundleA A hA_inst hA_ram.2
  exact cli_sessLeafMPrimBoundFlat_tight33_of_stage1 S ℓ hS X hP qep hℓ b qStart qs hq32
    w n T_A D_A hWin hnMin hW hFitsDA A hA_inst hA_ram k hk flip
    (cliDslBA_hop1 S ℓ b qStart A)
    (cliDslBA_hop1_perInstanceQueryBounds S ℓ A b qStart qs hA_inst).1
    (cliDslBA_hop1_allQueriesFit S ℓ qep n b qStart A hA_ram.2).1
    R₁ hrR1 (le_trans hRelocR1 (by decide))
    (le_trans hL1I (by decide)) (le_trans hL1H (by decide)) (le_trans hL1F (by decide))
    H₁.w0.S_mem (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.hop1StepMax w S ℓ b qStart
      (sessionIOBound ℓ qep n))
    hTimeR1 hStepFuel1 hPhases (hDeqHop1 X hP)

end FlatCliInst

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliInst
