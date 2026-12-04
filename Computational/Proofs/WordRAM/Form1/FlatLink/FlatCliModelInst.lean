/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Specifications.LibsignalCli.CliBudgets
-- proof-setup: allow-public-import redsHalted appears in exported flat-linked Clause-2 advantage bounds
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
-- proof-setup: allow-public-import cliDslBA_hop1 appears in exported flat-linked CLI Clause-2 advantage bound
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
-- proof-setup: allow-public-import kiGameQueryGlue appears in exported df=9/8 pqxdhTimeH slack lemmas
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore
-- proof-setup: allow-public-import ki1TimeReq4 appears in exported df=9 pqxdhTimeH slack lemma
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1Exec
-- proof-setup: allow-public-import ki2Stage1TimeReq4 and ki2Stage2TimeReq4 appear in exported df=8 slack lemmas
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Link
-- proof-setup: allow-public-import keyIndNIO appears in exported df=9/8 pqxdhTimeH slack lemmas
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimLink
import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKind
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore
import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Mathlib.Tactic.Ring

/-!
# Concrete Flat-Linked Clause-2 Handshake Bounds (`FlatCliModelInst`, Deliverables 2 & 3)

**Untrusted, proofs only** (`0B` diff in `Computational/Specifications/**` or
`Computational/Theorems/**`, `0` `sorry`, `std3` axioms only).

Instantiates the flat multi-stage KeyInd closers (`FlatKeyIndClose1Exec` + `FlatKeyIndClose2Link`)
with the concrete banked coroutines for Composition `#66 kindRed` (`FlatCliModelInstKind`) and
CLI Hop-1 `adapter` (`FlatCliModelInstAdapt`) and the concrete PQXDH `KeyInd` reductions
(`CanonKiHeadlineClosed` + `FlatCliModelInstStats`), completely eliminating the nested
`ramLinkFactor ^ 2` / `ramLinkFactor ^ 3` (`2^30 · D_A + 2^72` = `4 PB`) description blowup!

## Achieved Concrete Bounds (`ramLinkFactor = 1024`, exponent **1** on `D_A`!)

1. **Deliverable 2 — Flat 2-Stage Model Clause-2 (`A → kindRed → {GapSig, GapDh, KemShCr}`):**
   * Individual `GapSig` (`≤ 512 * D_A + 762,533,014` bits) and `GapDh`
     (`≤ 512 * D_A + 778,215,550` bits): **`≤ ramLinkFactor * D_A + 2 ^ 30`** (**`128 MiB`**)!
   * Individual `KemShCr` (`≤ 1024 * D_A + 1,204,900,780` bits) and combined
     `pqxdhKeyIndMPrimInSecBoundδ`: **`≤ ramLinkFactor * D_A + 2 ^ 31`** (**`256 MiB`**)!
   * Exported theorems: `flatLink_model_clause2_keyInd_raw`, `flatLink_model_clause2_keyInd`.

2. **Deliverable 3 — Flat 3-Stage CLI Clause-2 (`A → adapter → kindRed → {GapSig, GapDh, KemShCr}`):**
   * Individual `GapSig` (`≤ 512 * D_A + 1,116,982,558` bits), `GapDh`
     (`≤ 512 * D_A + 1,132,665,094` bits), `KemShCr` (`≤ 1024 * D_A + 1,913,799,868` bits), and
     combined `pqxdhKeyIndMPrimInSecBoundδ`: **`≤ ramLinkFactor * D_A + 2 ^ 31`** (**`256 MiB`**)!
   * Exported theorems: `flatLink_cli_clause2_keyInd_raw`, `flatLink_cli_clause2_keyInd`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinAt
  GameAdvRAMWithinBudget LawfulBitCodec OracleRAMTransducer RAMCfg RAMMacros RAMProgram RAMSnapshot
  RAMStep RAMTransducerMid RAMTwoStageTotalTime RAMWidthOK RAMWordWindow ShortAnsAt TargetRAMWithin
  TargetRAMWithin2 TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum capQ₀
  eqOnAnsAt evalOracleRAM evalRAMPhase linkOverhead natFieldBits ramInstrBits ramKindIO
  ramLinkFactor ramLoad ramProgramBits ramQueryIOK ramRunPhase ramRunWithin ramStepWithin ramTime
  ramTime0 ramTimeK ramWireMax restrictAnsAt routeUnifAssoc specAnsAt stepFuel supportAnsAt wordsFor)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv
  GapSigEufCma GapSigEufCmaAdv KemDeltaCorrect KemShCr KemShCrAdv KeyInd1KeyRoAdvantage
  KeyIndAdversary KeyIndQuery Primitives QueryBounded QueryBudget Setup gapDhOracleSpec
  gapDhWithSignExp gapSigEufCmaExp gdhPrimQueryBudget gdhQueryBudget isDdhChalQuery isPrimQuery
  isPrimQuery₀ isSigChalQuery keyIndSpec primBaseImpl primImpl primQueryBudget primSpec
  sampleRandom64 sigAndDdhSpec sigOracleSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit
  shcrAdvOf shcrWire sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded pqxdhAddrBudget pqxdhTimeH
  primAnsBudget ramWireMin sigAndDdhAnsBudget)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  ModelAdversaryPerInstanceBounded UnreachedPqxdhPrimitives cliGameAdversaryReassoc composedSpec
  keyIndReductionBudget modelAdvRun modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA GapDhMPrimRAMWithin GapSigMPrimRAMWithin
  KemShCrMPrimRAMWithin MPrimGA ModelPrimBundle SessionGroupAndKemOK cliAdapterStepCostMin
  cliAddrBudget cliAdvKMPrimCap cliGameAnsBudget cliModelPrimsA cliTimeAdapted cliTimeKi cliWireMin
  modelAddrBudget modelAdvKMPrimCap modelGameAnsBudget modelStepCostMin modelTimeKi modelWireMin
  mprimAnsBudget pqxdhKeyIndMPrimInSecBoundδ sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded
  bhTargetAdvPerInstanceBounded_modelAdvRun)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
  (pqxdhKeyInd1KeyKindCostedSims_securityδ)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (answersFitAt_sum encode_bool_len
  encode_bytes_len modelPrims_spqrOutBounded primImpl_shortAnsAt shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff sigAndDdh_stateless_shortAnsAt sigSign_byte_len)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (cliRAMWidthOK_model_of_addrBudget
  lawful_x25519Pt realSessionGroupAndKemOK x25519Pt_fixed_width)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (lawful_bhGADomain)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (allBhKiQueriesFit_cliDslBA_hop1
  bhAnsBudgetTight_le_sessionGameAnsBound bhGoodAns)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1
  cliDslBA_hop1_allQueriesFit cliDslBA_hop1_perInstanceQueryBounds)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  allBhKiQueriesFit_of_allGameQueriesFit allGameQueriesFit_mono allGameQueriesFit_of_gameAdvRAMWithinAt
  bhAnsBudgetTight bhAnsBudgetTight_le_modelGameAnsBudget deqOnAnsPred le_inSecGapDhMPrim
  le_inSecGapSigMPrim le_inSecKemShCrMPrim modelGameAnsBudget_le_sessionGameAnsBound
  n_le_sessionIOBound pqxdhKeyIndAdvantageBoundActiveδ_mono ramWidthOK_pqxdh_of_modelAddrBudget
  restrictAnsPred specAnsPred unboundedSide_of_pqxdhAddrBudget)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimLink
  (isQueryBoundP_evalKernel_exec_le isQueryBoundP_evalKernel_exec_le_split)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (eqOnAnsAt_mono
  evalHonestProb shcrEncaps_honest_and_fit shcrKeyPair_honest_and_fit
  simulateQ_evalHonestProb_restrictHonest support_simulateQ_subset)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflIsQueryBoundP_bind_add
  aflIsQueryBoundP_min)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt (kiInner_cliHop1_adapt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKind (kiInner_haltedKind)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore (kiGameQueryGlue)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats (advQH_sum_le_length
  keyInd_gdh_relocBitsTight_le keyInd_shcr_relocBitsTight_le keyInd_sig_relocBitsTight_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1Exec (flatLink_gapDh_mprim
  flatLink_gapSig_mprim ki1PerK4 ki1PerUnif4 ki1TimeReq4)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Link (flatLink_kemShCr_mprim
  ki2PerPostK4 ki2PerPostUnif4 ki2PerPreK4 ki2PerPreUnif4 ki2Stage1TimeReq4 ki2Stage2TimeReq4)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (KiInnerSub KiPrimEnv kiFold
  kiInner_of_advAt kiPrimEnv_shcr kiPrimEnv_sigDdh)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight
  relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst
  (keyIndAdvLinkSpqr_of_canonKernelSimHT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed (keyIndCanonExecHypsT_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (clampBoundedAdvKeyIndT
  clampKeyIndFamilyT_securityδ keyIndPqMFRedsTOf keyIndPqMFRedsTOf_gdh_desc_le_35
  keyIndPqMFRedsTOf_r_le keyIndPqMFRedsTOf_shcr_desc_le_35 keyIndPqMFRedsTOf_sig_desc_le_35)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (clampBudget clampBudget_idem
  gdhPrimQueryBudget_clampBudget gdhQueryBudget_clampBudget keyIndAdvOK_clampBudget
  keyIndBudgetClamped_clampBudget keyIndKindCounts_clampBudget pqxdhRAMTimeSplit_clampBudget_ki
  res1ForAbstract_of_canonArm1 res2ForAbstract_of_canonArm2 two_pow_18_le_keyIndNIO
  unboundedSide_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  KeyIndAdvLinkSpqr KeyIndAdvOK RAMPhaseHaltsAt RAMRed2ForAbstract RAMRedForAbstract
  RAMStage1ChainHaltsByKind RAMStage1LoopHaltsByKind RAMStage2DoneHaltsByKind
  RAMStage2PostLoopHaltsByKind Res1ForAbstract Res2ForAbstract ShcrIn₁Honest ShcrIn₂Honest
  SigDdhAnsHonest SigInHonest UnboundedSide gdhChalPreds isGameKind isQueryBoundP_mono_pred
  keyIndBoundedAdv_advGameBounded keyIndNIO pqChalAnsBudget pqPrimAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz immCapC liftGameToPrim rChain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (targetRAMWithin_mono)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere stageUnitLen2
  stageUnitLen2_le_len)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedMemBelow)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt fA
  isQueryBoundP_map_iff queryDispatchLen regALen regAOut regAPtr regRetIdx regSrcB regTmp1
  wordsFor_le_self wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom capQ_simulateQ_routeUnifAssoc
  pqChalAnsBudget_eq_sigAndDdh primBaseImpl_liftTarget_inl_run primBaseImpl_liftTarget_inr_mem
  shortAnsNonemptyAt_primSpec sigPkGen_honest_and_fit simulateQ_routeUnifAssoc_split
  simulateQ_stateful_capQ_eq_of_restrictAnsAt simulateQ_unifBridge_toQueryImpl
  unifAssocBridge_toQueryImpl x25519Base_pair_honest_and_fit)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (isQueryBoundP_of_bind_left
  isQueryBoundP_of_bind_right_mem_support kemShCr_eq_of_primBaseImpl_coup
  pqPrimAnsBudget_eq_primAnsBudget simulateQ_capQ_eq_of_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advQuerySitesAux compileAdvUnit
  compileAdvUnit_length_le)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (ramTime_mono ramWidthOK_mono)

/-! ## Public Concrete Power-of-2 Additive Description Caps -/

/-- Achieved flat 2-stage Model additive cap for individual `GapSig` and `GapDh` (`2 ^ 30 = 128 MiB`). -/
@[expose] def D_model_prim_flat_sigGdh : ℕ := 2 ^ 30

/-- Achieved flat 2-stage Model Clause-2 additive cap (`2 ^ 31 = 256 MiB`). -/
@[expose] def D_model_prim_flat : ℕ := 2 ^ 31

/-- Achieved flat 3-stage CLI Clause-2 additive cap (`2 ^ 31 = 256 MiB`, down from `2 ^ 72` = `4 PB`!). -/
@[expose] def D_cli_prim_flat : ℕ := 2 ^ 31

/-! ## §1. Generic Helpers: Monotonicity, `kiInner_weaken_ans_in`, `BankGeom`, & Cap Clamping -/

section Helpers

private theorem gapSigMPrimRAMWithin_mono_D {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {sP : CryptoVerification.E2E.Abstract.SessPrimBundle ℓ Pt} {w T D₁ D₂ q_sess : ℕ}
    {A : GapSigEufCmaAdv} (hD : D₁ ≤ D₂)
    (h : GapSigMPrimRAMWithin ℓ Pt sP w T D₁ q_sess A) :
    GapSigMPrimRAMWithin ℓ Pt sP w T D₂ q_sess A := by
  obtain ⟨g, hQ, hT, hEq⟩ := h
  exact ⟨g, hQ, targetRAMWithin_mono hT le_rfl le_rfl hD, hEq⟩

private theorem gapDhMPrimRAMWithin_mono_D {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {sP : CryptoVerification.E2E.Abstract.SessPrimBundle ℓ Pt} {w T D₁ D₂ q_sess : ℕ}
    {A : GapDhWithSignAdv} (hD : D₁ ≤ D₂)
    (h : GapDhMPrimRAMWithin ℓ Pt sP w T D₁ q_sess A) :
    GapDhMPrimRAMWithin ℓ Pt sP w T D₂ q_sess A := by
  obtain ⟨g, hQ, hT, hEq⟩ := h
  exact ⟨g, hQ, targetRAMWithin_mono hT le_rfl le_rfl hD, hEq⟩

private theorem kemShCrMPrimRAMWithin_mono_D {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {sP : CryptoVerification.E2E.Abstract.SessPrimBundle ℓ Pt} {w T D₁ D₂ q_sess : ℕ}
    {A : KemShCrAdv} (hD : D₁ ≤ D₂)
    (h : KemShCrMPrimRAMWithin ℓ Pt sP w T D₁ q_sess A) :
    KemShCrMPrimRAMWithin ℓ Pt sP w T D₂ q_sess A := by
  obtain ⟨chooseW, findW, hQ1, hQ2, ⟨r, p₁, p₂, dCh, dOut, enc, T₁, T₂, Sp, hT, hDesc, hRest⟩,
    hEq1, hEq2⟩ := h
  exact ⟨chooseW, findW, hQ1, hQ2,
    ⟨r, p₁, p₂, dCh, dOut, enc, T₁, T₂, Sp, hT, le_trans hDesc hD, hRest⟩, hEq1, hEq2⟩

private theorem shortAnsAt_mono {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ans₁ ans₂ : G.Domain → ℕ} (hLe : ∀ q, ans₂ q ≤ ans₁ q)
    {q : G.Domain} {a : G.Range q} (h : ShortAnsAt G ans₂ q a) :
    ShortAnsAt G ans₁ q a := by
  dsimp only [ShortAnsAt] at h ⊢
  have := hLe q
  omega

private theorem allGameQueriesShortWhere_weaken {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansP : Prim.Domain → ℕ} {ans₁ ans₂ : G.Domain → ℕ} {n₁ n₂ : ℕ} {qPred : G.Domain → Prop}
    (hAns : ∀ q, ans₂ q ≤ ans₁ q) (hN : n₁ ≤ n₂) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + (Prim + G)) α),
      AllGameQueriesShortWhere Prim G ansP ans₁ n₁ qPred oa →
      AllGameQueriesShortWhere Prim G ansP ans₂ n₂ qPred oa := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; trivial
  | query_bind q cont ih =>
      intro h
      rcases q with u | (pq | gq)
      · exact fun v => ih v (h v)
      · exact fun a ha => ih a (h a ha)
      · exact ⟨h.1, le_trans h.2.1 hN, fun a ha => ih a (h.2.2 a (shortAnsAt_mono hAns ha))⟩

/-- Shrink answer allowance `ansG₂ ≤ ansG₁` and widen query bound `n₁ ≤ n₂` on any `KiInnerSub`
without modifying `mkCode`, `codeLen`, `instrBitsBound`, `timeBudget`, or `comp`. -/
private def kiInner_weaken_ans_in {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {ans₁ ans₂ : G.Domain → ℕ} {n₁ n₂ : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn] {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (hAns : ∀ q, ans₂ q ≤ ans₁ q) (hN : n₁ ≤ n₂)
    (sub : KiInnerSub PE ans₁ n₁ qPred aIn r_A w slotWords initP0 depth) :
    KiInnerSub PE ans₂ n₂ qPred aIn r_A w slotWords initP0 depth where
  aInLen := sub.aInLen
  comp := sub.comp
  hShort := fun a => allGameQueriesShortWhere_weaken hAns hN (sub.comp a) (sub.hShort a)
  numCallers := sub.numCallers
  mkRetTargets := sub.mkRetTargets
  hRetLen := sub.hRetLen
  codeLen := sub.codeLen
  entryOff := sub.entryOff
  qRetOff := sub.qRetOff
  hEntryOff := sub.hEntryOff
  hQRetOff := sub.hQRetOff
  mkCode := sub.mkCode
  hCodeLen := sub.hCodeLen
  hRetBounds := sub.hRetBounds
  hProgAllowed := sub.hProgAllowed
  instrBitsBound := sub.instrBitsBound
  hInstrBits := sub.hInstrBits
  timeBudget := sub.timeBudget
  PausedCtx := sub.PausedCtx
  pausedInv := sub.pausedInv
  pausedInv_ext := sub.pausedInv_ext
  pausedBRem_le := sub.pausedBRem_le
  pausedContShort := fun hP a ha =>
    allGameQueriesShortWhere_weaken hAns hN _ (sub.pausedContShort hP a (shortAnsAt_mono hAns ha))
  execStart := fun hMode H hCallerFit hProg Rel_final parentReserve parentInv hParentPres
      stepGame K_halt hStepGame hExit a st₀ caps c_in hG hInit hP hCaps hpc hUnp hTime =>
    sub.execStart hMode H hCallerFit hProg Rel_final parentReserve parentInv hParentPres
      (fun gq cont st K₁ => stepGame gq cont st (fun x st' => K₁ ⟨x.1, shortAnsAt_mono hAns x.2⟩ st')) K_halt
      (fun gq cont st caps' bRem ctx c_up K_after hQP hLen hGU hPU hPau hCU hpcU hOPU hOLU hUnpU hTU hCont =>
        hStepGame gq cont st caps' bRem ctx c_up
          (fun x st' => K_after ⟨x.1, shortAnsAt_mono hAns x.2⟩ st')
          hQP (le_trans hLen hN) hGU hPU hPau hCU hpcU hOPU hOLU hUnpU hTU
          (fun ans ansBits st' caps'' cRet hEnc hBitsLe =>
            hCont ⟨ans.1, shortAnsAt_mono hAns ans.2⟩ ansBits st' caps'' cRet hEnc (le_trans hBitsLe (hAns gq))))
      hExit a st₀ caps c_in hG hInit hP hCaps hpc hUnp hTime
  execResume := fun hMode H hCallerFit hProg Rel_final parentReserve parentInv hParentPres
      stepGame K_halt hStepGame hExit gq cont bRem ctx ans ansBits st₀ caps cRet hEnc hBitsLe
      hGR hPR hPau hCR hpcR hAL hUnpR hAP hLoc hTR =>
    sub.execResume hMode H hCallerFit hProg Rel_final parentReserve parentInv hParentPres
      (fun gq' cont' st K₁ => stepGame gq' cont' st (fun x st' => K₁ ⟨x.1, shortAnsAt_mono hAns x.2⟩ st')) K_halt
      (fun gq' cont' st caps' bRem' ctx' c_up K_after hQP hLen hGU hPU hPau' hCU hpcU hOPU hOLU hUnpU hTU hCont =>
        hStepGame gq' cont' st caps' bRem' ctx' c_up
          (fun x st' => K_after ⟨x.1, shortAnsAt_mono hAns x.2⟩ st')
          hQP (le_trans hLen hN) hGU hPU hPau' hCU hpcU hOPU hOLU hUnpU hTU
          (fun ans' ansBits' st' caps'' cRet' hEnc' hBitsLe' =>
            hCont ⟨ans'.1, shortAnsAt_mono hAns ans'.2⟩ ansBits' st' caps'' cRet' hEnc' (le_trans hBitsLe' (hAns gq'))))
      hExit gq cont bRem ctx ⟨ans.1, shortAnsAt_mono hAns ans.2⟩ ansBits st₀ caps cRet hEnc
      (le_trans hBitsLe (hAns gq)) hGR hPR hPau hCR hpcR hAL hUnpR hAP hLoc hTR

private theorem simulateQ_simMPrimAdv_liftGameToPrim {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} {G : OracleSpec ιG} (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    simulateQ (simMPrimAdv ℓ Pt MP G) (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) oa) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q cont ih =>
      rw [simulateQ_bind, simulateQ_bind]
      rcases q with u | gq
      · simp only [liftGameToPrim, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, simMPrimAdv]
        exact bind_congr fun v => ih v
      · simp only [liftGameToPrim, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, simMPrimAdv]
        exact bind_congr fun v => ih v

private theorem isQueryBoundP_zero_liftGameToPrim {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + G) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG))
        (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) oa))
      (fun q => q matches .inr (.inl _)) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q cont ih =>
      rw [simulateQ_bind, simulateQ_bind]
      rcases q with u | gq
      · simp only [liftGameToPrim, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, restrictAnsAt]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + G)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG)).query (.inl u)) >>= _) _ 0
        rw [isQueryBoundP_query_bind_iff]
        simp only [Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun v => ih v
      · rw [simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, liftGameToPrim]
        rw [simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + G)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG)).query (.inr (.inr gq))) >>= _) _ 0
        rw [isQueryBoundP_query_bind_iff]
        simp only [Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun v => ih v.1

private theorem deqOnAnsPred_of_eqOnAnsAt_and {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansB : spec.Domain → ℕ} {Q : (q : spec.Domain) → spec.Range q → Prop}
    {α : Type} {X Y : OracleComp (unifSpec + spec) α}
    (hEq : eqOnAnsAt (spec := spec) ansB X Y) :
    deqOnAnsPred (spec := spec) (fun q a => ShortAnsAt spec ansB q a ∧ Q q a) X Y := by
  let P_pred : (q : spec.Domain) → spec.Range q → Prop :=
    fun q a => ShortAnsAt spec ansB q a ∧ Q q a
  let f : QueryImpl (unifSpec + specAnsAt spec ansB)
      (OracleComp (unifSpec + specAnsPred spec P_pred))
    | .inl u => (OracleSpec.query (spec := unifSpec + specAnsPred spec P_pred) (.inl u) :
        OracleComp (unifSpec + specAnsPred spec P_pred) (unifSpec.Range u))
    | .inr q =>
        (fun x : { a : spec.Range q // P_pred q a } =>
          (⟨x.1, x.2.1⟩ : { a : spec.Range q // ShortAnsAt spec ansB q a })) <$>
          (OracleSpec.query (spec := unifSpec + specAnsPred spec P_pred) (.inr q) :
            OracleComp (unifSpec + specAnsPred spec P_pred)
              { a : spec.Range q // P_pred q a })
  have hComp : ∀ Z : OracleComp (unifSpec + spec) α,
      simulateQ (restrictAnsPred (spec := spec) P_pred) Z =
        simulateQ f (simulateQ (restrictAnsAt (spec := spec) ansB) Z) := by
    intro Z
    induction Z using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q cont ih =>
        rcases q with u | t
        · dsimp only [restrictAnsPred, restrictAnsAt, f]
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map]
          exact bind_congr fun v => ih v
        · rw [simulateQ_bind, simulateQ_bind, simulateQ_bind, simulateQ_query, simulateQ_query]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsPred,
            restrictAnsAt]
          rw [simulateQ_map, show simulateQ f (query (spec := unifSpec + specAnsAt spec ansB) (.inr t)) =
            f (.inr t) from simulateQ_spec_query f (.inr t)]
          simp only [f, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
          exact bind_congr fun x => ih x.1
  exact deqOnAnsPred.of_eqOnAnsPred (by
    unfold Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.eqOnAnsPred
    rw [hComp X, hComp Y, hEq])

private theorem ramWidthOK_lt_two_pow {w M nIO : ℕ} (hW : RAMWidthOK w M nIO) :
    (M + nIO + 1) * (w + 1) < 2 ^ w :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)

private theorem bankGeom_of_nIO_ramWidthOK {w M ℓ qep n : ℕ}
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (16 * M) (sessionIOBound ℓ qep n)) :
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let slotWords := max (wordsFor w (2 * nIO + 1)) (1 + wordsFor w ramWireMin)
    BankGeom w slotWords ∧
    wordsFor w nIO ≤ slotWords ∧
    wordsFor w (n + nAns + 1) ≤ slotWords ∧
    1 + wordsFor w ramWireMin ≤ slotWords ∧
    wordsFor w n ≤ slotWords := by
  intro nAns nIO slotWords
  have ⟨hw64, hw192⟩ := hWin
  have hPow64 : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by omega)
  have hPowEq : 16 * bankSz w = 2 ^ w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hWVal := ramWidthOK_lt_two_pow hW
  have hSlotLo : 4 ≤ slotWords := by
    have hRW : 4 ≤ wordsFor w ramWireMin := by
      unfold wordsFor ramWireMin
      simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.le_div_iff_mul_le (by omega) |>.2 (by omega)
    dsimp only [slotWords]; omega
  have hWords2nIO : 32 * wordsFor w (2 * nIO + 1) ≤ nIO + 32 := by
    have hw0 : 0 < w := by omega
    have h1 : wordsFor w (2 * nIO + 1) ≤ (2 * nIO + w) / w := by
      unfold wordsFor
      simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.div_le_div_right (by omega)
    have h2 : (2 * nIO + w) / w = (2 * nIO) / w + 1 := Nat.add_div_right (2 * nIO) hw0
    have h3 : (2 * nIO) / w ≤ (2 * nIO) / 64 := Nat.div_le_div_left hw64 (by decide)
    omega
  have h32Slot : 32 * slotWords ≤ bankSz w := by
    dsimp only [slotWords]
    have hA : 32 * wordsFor w (2 * nIO + 1) ≤ bankSz w := by
      have hB : 65 * (nIO + 1) < 16 * bankSz w := by
        rw [hPowEq]
        calc 65 * (nIO + 1) ≤ (w + 1) * (16 * M + nIO + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
          _ = (16 * M + nIO + 1) * (w + 1) := Nat.mul_comm _ _
          _ < 2 ^ w := hWVal
      omega
    have hB : 32 * (1 + wordsFor w ramWireMin) ≤ bankSz w := by
      have h1 := wordsFor_le_self w ramWireMin
      have h2 : ramWireMin = 65536 := rfl
      omega
    rcases le_total (wordsFor w (2 * nIO + 1)) (1 + wordsFor w ramWireMin) with hLe | hLe
    · rw [max_eq_right hLe]; exact hB
    · rw [max_eq_left hLe]; exact hA
  have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
  refine ⟨⟨hw64, hw192, hSlotLo, h32Slot⟩,
    le_trans (wordsFor_mono w (by omega)) (le_max_left _ _),
    le_trans (wordsFor_mono w (by omega)) (le_max_left _ _),
    le_max_right _ _,
    le_trans (wordsFor_mono w (by omega)) (le_max_left _ _)⟩

/-! ### Clamping `RAMRedForAbstract` & `RAMRed2ForAbstract` query caps to `≤ Q_exec` (`Fits w` at `w = 64`!) -/

/-- Clamp all 3 challenger caps of `RAMRedForAbstract` (`sig` or `gdh`) to `min cap Q_exec`, where
`Q_exec = min Q_unif Q_split` satisfies
`16 * Q_exec + 64 ≤ min (pqxdhRAMTime S b (keyIndNIO n)) (pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n))`
(hence `Fits w` for all `64 ≤ w ≤ 192` under split-aware `pqxdhAddrBudget`!). -/
private theorem ramRedForAbstract_clamp_caps {In Out : Type} {ιT : Type} {T : OracleSpec ιT}
    {D_ki : ℕ} {S : Setup} {b : QueryBudget} {w n q₀ q₁ q₂ : ℕ}
    {honestIn : In → Prop} {ps : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool}
    {wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) T In Unit Bool Out}
    {R : OracleRAMTransducer}
    (hGameEq : wire.game = keyIndGame S)
    (hAOutEnc : wire.cAOut.encode = BitCodec.encode)
    (hn1 : 1 ≤ n)
    (hRed : RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget honestIn SigDdhAnsHonest ps ![q₀, q₁, q₂] wire R (KeyIndAdvOK S b)) :
    ∃ Q_exec : ℕ,
      16 * Q_exec + 64 ≤
        min (pqxdhRAMTime S b (keyIndNIO n)) (pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n)) ∧
      RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
        pqChalAnsBudget honestIn SigDdhAnsHonest ps
        ![min q₀ Q_exec, min q₁ Q_exec, min q₂ Q_exec] wire R (KeyIndAdvOK S b) := by
  obtain ⟨T_u, T_s, qInit, qFin, qKind, hTu, hTs, _, _, _, hChainH⟩ := hRed.res.budgetAndChain
  let Q_unif := qInit + b.q_total * max (qKind 0) (qKind 1) + qFin
  let Q_split := qInit + keyIndKindCounts b 0 * qKind 0 + keyIndKindCounts b 1 * qKind 1 + qFin
  let Q_exec := min Q_unif Q_split
  refine ⟨Q_exec, le_min
    (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.min_le_left _ _)) 64)
      (le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 64) hTu))
    (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.min_le_right _ _)) 64)
      (le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 64) hTs)), hRed.lawful_dom, hRed.canon_sig,
    { desc := hRed.res.desc
      r_le := hRed.res.r_le
      budgetAndChain := hRed.res.budgetAndChain
      honestResp := hRed.res.honestResp
      queryCaps := fun x hHx hx oa hAdvBnd hAdvOK cls => by
        have hOrig := hRed.res.queryCaps x hHx hx oa hAdvBnd hAdvOK cls
        have hExec := aflIsQueryBoundP_min
          (isQueryBoundP_evalKernel_exec_le wire R hGameEq hAOutEnc hn1 hChainH hx hAdvBnd)
          (isQueryBoundP_evalKernel_exec_le_split wire R hGameEq hAOutEnc hn1 hChainH hx hAdvBnd)
        have hExecCls : IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
              (R.evalKernel w RAMMacros.none wire (fun _ => oa) x b.q_total))
            (fun q => Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.liftChalPred
              (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget) (ps cls) q = true)
            Q_exec :=
          isQueryBoundP_mono_pred _
            (fun q hq => by
              rcases q with _ | _
              · simp [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.liftChalPred] at hq
              · rfl)
            hExec
        fin_cases cls <;>
          exact aflIsQueryBoundP_min hOrig hExecCls }⟩

private theorem support_nonempty_of_shortAnsNonempty {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansW : spec.Domain → ℕ} (hNE : ShortAnsNonemptyAt spec ansW) {α : Type}
    (t : OracleComp (unifSpec + specAnsAt spec ansW) α) :
    ∃ a, a ∈ support t := by
  induction t using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind q cont ih =>
      rcases q with u | sq
      · obtain ⟨a, ha⟩ := ih ⟨0, Nat.succ_pos u⟩
        exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨⟨0, Nat.succ_pos u⟩, by simp, ha⟩⟩
      · obtain ⟨ans, hAns⟩ := hNE sq
        obtain ⟨a, ha⟩ := ih ⟨ans, hAns⟩
        exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨⟨ans, hAns⟩, by simp, ha⟩⟩

private theorem ramStepWithin_classify {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} (c : RAMCfg r) :
    (∃ s : RAMStep r,
      ramStepWithin (spec := spec) w RAMMacros.none T p c = pure s ∧
      (∀ c', s = .next c' → c'.queries = c.queries) ∧
      (∀ o' c', s = .halt o' c' → c'.queries = c.queries)) ∨
    (∃ (m : ℕ) (f : Fin (m + 1) → RAMStep r),
      ramStepWithin (spec := spec) w RAMMacros.none T p c =
        ((OracleSpec.query (spec := unifSpec + spec) (.inl m) :
          OracleComp (unifSpec + spec) (Fin (m + 1))) >>= fun v => pure (f v)) ∧
      (∀ v c', f v = .next c' → c'.queries = c.queries) ∧
      (∀ v o' c', f v = .halt o' c' → False)) ∨
    (∃ (q : spec.Domain) (f : spec.Range q → RAMStep r),
      ramStepWithin (spec := spec) w RAMMacros.none T p c =
        ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
          OracleComp (unifSpec + spec) (spec.Range q)) >>= fun a => pure (f a)) ∧
      (∀ a c', f a = .next c' → c'.queries = c.queries + 1) ∧
      (∀ a o' c', f a = .halt o' c' → False)) := by
  unfold ramStepWithin
  cases hp : p[c.pc]? with
  | none =>
      exact Or.inl ⟨.fault, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | some instr =>
      by_cases hPre : c.time + MainSecurity.ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
      · simp only [hPre, ↓reduceIte]
        unfold MainSecurity.ramStep
        simp only [hp]
        cases instr with
        | const _ _ | bin _ _ _ _ | halt _ _ | copy _ _ | load _ _ | store _ _ | jump _ =>
            dsimp only
            repeat (first | split_ifs | simp only [pure_bind])
            all_goals exact Or.inl ⟨_, rfl, (fun _ h => by cases h <;> rfl), (fun _ _ h => by cases h <;> rfl)⟩
        | branch cnd _ =>
            cases cnd <;> (dsimp only; split_ifs <;> simp only [pure_bind] <;> split_ifs)
            all_goals (refine Or.inl ⟨_, rfl, ?_, ?_⟩ <;> [ (intro _ h; cases h <;> rfl); (intro _ _ h; cases h) ])
        | «macro» _ _ _ _ _ =>
            refine Or.inl ⟨.fault, ?_, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
            dsimp only; split_ifs <;> simp [RAMMacros.none]
        | rand d s =>
            refine Or.inr (Or.inl ⟨c.data.regs s, fun v =>
              if Fits w v.val then
                if c.time + 1 ≤ T then
                  .next { c with pc := c.pc + 1, data := c.data.set d v.val, time := c.time + 1 }
                else .fault
              else .fault, ?_, ?_, ?_⟩)
            · simp only [bind_assoc]
              refine bind_congr fun v => ?_
              by_cases h1 : Fits w v.val <;> by_cases h2 : c.time + 1 ≤ T <;>
                simp only [h1, h2, ↓reduceIte, pure_bind]
            · intro v c' h
              by_cases h1 : Fits w v.val <;> by_cases h2 : c.time + 1 ≤ T <;>
                simp only [h1, h2, ↓reduceIte] at h <;> cases h; rfl
            · intro v o' c' h
              by_cases h1 : Fits w v.val <;> by_cases h2 : c.time + 1 ≤ T <;>
                simp only [h1, h2, ↓reduceIte] at h <;> cases h
        | query ptr len out outLen =>
            dsimp only
            by_cases hFitIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
            · simp only [hFitIn, ↓reduceIte]
              cases hDec : BitCodec.decode (α := spec.Domain)
                  (MainSecurity.unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
              | none =>
                  exact Or.inl ⟨.fault, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
              | some qrem =>
                  refine Or.inr (Or.inr ⟨qrem.1, fun ans =>
                    let bits := BitCodec.encode (⟨qrem.1, ans⟩ : Σ q' : spec.Domain, spec.Range q')
                    let ws := MainSecurity.packBits w bits
                    let o := c.data.regs out
                    let nw := wordsFor w (c.data.regs len)
                    if Fits w bits.length ∧ Fits w (o + ws.length) then
                      if c.time + 1 + nw + ws.length ≤ T then
                        .next
                          { pc := c.pc + 1
                            data := ⟨Function.update c.data.regs outLen bits.length,
                              MainSecurity.writeWords c.data.mem o ws⟩
                            time := c.time + 1 + nw + ws.length
                            queries := c.queries + 1
                            touched := c.touched ∪
                              Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
                              Finset.Ico o (o + ws.length) }
                      else .fault
                    else .fault, ?_, ?_, ?_⟩)
                  · simp only [bind_assoc]
                    refine bind_congr fun ans => ?_
                    let bits := BitCodec.encode (⟨qrem.1, ans⟩ : Σ q' : spec.Domain, spec.Range q')
                    let ws := MainSecurity.packBits w bits
                    let o := c.data.regs out
                    let nw := wordsFor w (c.data.regs len)
                    by_cases h1 : Fits w bits.length ∧ Fits w (o + ws.length) <;>
                      by_cases h2 : c.time + 1 + nw + ws.length ≤ T <;>
                      simp only [bits, ws, o, nw, h1, h2, and_self, ↓reduceIte, pure_bind]
                  · intro ans c' h; dsimp only at h
                    split_ifs at h
                    cases h; rfl
                  · intro ans o' c' h; dsimp only at h
                    split_ifs at h
            · simp only [hFitIn, ↓reduceIte]
              exact Or.inl ⟨.fault, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      · simp only [hPre, ↓reduceIte]
        exact Or.inl ⟨.fault, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩

private theorem ramRunWithin_queries_ge {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ} :
    ∀ (fuel : ℕ) (c : RAMCfg r) (out : List Bool) (c_end : RAMCfg r),
      some (out, c_end) ∈ supportAnsAt (spec := spec) ansW
        (ramRunWithin w RAMMacros.none p T fuel c) →
      c.queries ≤ c_end.queries
  | 0, _, _, _, h => by simp [supportAnsAt, ramRunWithin] at h
  | fuel + 1, c, out, c_end, h => by
      dsimp only [supportAnsAt, ramRunWithin] at h
      rw [simulateQ_bind, mem_support_bind_iff] at h
      obtain ⟨st, hSt, hCont⟩ := h
      have hStepGe : (∀ c', st = .next c' → c.queries ≤ c'.queries) ∧
          (∀ o' c', st = .halt o' c' → c.queries ≤ c'.queries) := by
        rcases ramStepWithin_classify (spec := spec) (w := w) (T := T) (p := p) c with
          ⟨s, hEq, hN, hH⟩ | ⟨m, f, hEq, hN, hH⟩ | ⟨q, f, hEq, hN, hH⟩
        · rw [hEq, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hSt
          subst hSt
          exact ⟨fun c' h' => le_of_eq (hN c' h').symm, fun o' c' h' => le_of_eq (hH o' c' h').symm⟩
        · rw [hEq, simulateQ_bind, mem_support_bind_iff] at hSt
          obtain ⟨v, _, hv⟩ := hSt
          rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
          subst hv
          exact ⟨fun c' h' => le_of_eq (hN v c' h').symm, fun o' c' h' => False.elim (hH v o' c' h')⟩
        · rw [hEq, simulateQ_bind, mem_support_bind_iff] at hSt
          obtain ⟨a, _, ha⟩ := hSt
          rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ha
          subst ha
          exact ⟨fun c' h' => by have := hN a c' h'; omega,
            fun o' c' h' => False.elim (hH a o' c' h')⟩
      cases st with
      | fault => simp at hCont
      | halt o' c' =>
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq,
            Prod.mk.injEq] at hCont
          rcases hCont with ⟨_, rfl⟩
          exact hStepGe.2 o' c_end rfl
      | next c' =>
          exact le_trans (hStepGe.1 c' rfl) (ramRunWithin_queries_ge fuel c' out c_end hCont)

private theorem isQueryBoundP_ramRunWithin_of_support {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    (hNE : ShortAnsNonemptyAt spec ansW) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      (∀ o ∈ supportAnsAt (spec := spec) ansW (ramRunWithin w RAMMacros.none p T fuel c),
        ∃ out c', o = some (out, c') ∧ c'.queries ≤ Q) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := spec) ansW) (ramRunWithin w RAMMacros.none p T fuel c))
        (fun q => q.isRight = true) (Q - c.queries)
  | 0, c, hSup => by
      exfalso
      obtain ⟨_, _, hEq, _⟩ := hSup none (by simp [supportAnsAt, ramRunWithin])
      cases hEq
  | fuel + 1, c, hSup => by
      dsimp only [ramRunWithin] at hSup ⊢
      have hStepSup : ∀ st ∈ supportAnsAt (spec := spec) ansW
          (ramStepWithin w RAMMacros.none T p c),
          match st with
          | .fault => False
          | .halt _ c' => c'.queries ≤ Q
          | .next c' =>
              ∀ o ∈ supportAnsAt (spec := spec) ansW (ramRunWithin w RAMMacros.none p T fuel c'),
                ∃ out c_end, o = some (out, c_end) ∧ c_end.queries ≤ Q := by
        intro st hSt
        cases st with
        | fault =>
            have hMem : none ∈ supportAnsAt (spec := spec) ansW
                (ramStepWithin w RAMMacros.none T p c >>= fun s => match s with
                  | .next c' => ramRunWithin w RAMMacros.none p T fuel c'
                  | .halt out c' => pure (some (out, c'))
                  | .fault => pure none) := by
              dsimp only [supportAnsAt]; rw [simulateQ_bind, mem_support_bind_iff]
              exact ⟨.fault, hSt, by simp⟩
            obtain ⟨_, _, hEq, _⟩ := hSup none hMem; cases hEq
        | halt o' c' =>
            have hMem : some (o', c') ∈ supportAnsAt (spec := spec) ansW
                (ramStepWithin w RAMMacros.none T p c >>= fun s => match s with
                  | .next c' => ramRunWithin w RAMMacros.none p T fuel c'
                  | .halt out c' => pure (some (out, c'))
                  | .fault => pure none) := by
              dsimp only [supportAnsAt]; rw [simulateQ_bind, mem_support_bind_iff]
              exact ⟨.halt o' c', hSt, by simp⟩
            obtain ⟨_, _, hEq, hQ⟩ := hSup _ hMem
            injection hEq with hEq'; injection hEq' with _ hC; subst hC; exact hQ
        | next c' =>
            intro o ho
            refine hSup o ?_
            dsimp only [supportAnsAt]; rw [simulateQ_bind, mem_support_bind_iff]
            exact ⟨.next c', hSt, ho⟩
      rcases ramStepWithin_classify (spec := spec) (w := w) (T := T) (p := p) c with
        ⟨s, hEq, hN, _⟩ | ⟨m, f, hEq, hN, hH⟩ | ⟨q, f, hEq, hN, hH⟩
      · have hMemS : s ∈ supportAnsAt (spec := spec) ansW (ramStepWithin w RAMMacros.none T p c) := by
          rw [hEq]; simp [supportAnsAt]
        rw [hEq, pure_bind]
        cases s with
        | fault => exact False.elim (hStepSup .fault hMemS)
        | halt _ _ => simp
        | next c' =>
            rw [← hN c' rfl]
            exact isQueryBoundP_ramRunWithin_of_support hNE fuel c' (hStepSup (.next c') hMemS)
      · rw [hEq, bind_assoc, simulateQ_bind, simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsAt, pure_bind]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt spec ansW).query (.inl m)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
        intro v
        have hMemF : f v ∈ supportAnsAt (spec := spec) ansW (ramStepWithin w RAMMacros.none T p c) := by
          rw [hEq]
          dsimp only [supportAnsAt]
          rw [simulateQ_bind, mem_support_bind_iff]
          exact ⟨v, by simp [restrictAnsAt], by simp⟩
        cases hf : f v with
        | fault => rw [hf] at hMemF; exact False.elim (hStepSup .fault hMemF)
        | halt o' c' => exact False.elim (hH v o' c' hf)
        | next c' =>
            rw [hf] at hMemF
            rw [← hN v c' hf]
            exact isQueryBoundP_ramRunWithin_of_support hNE fuel c' (hStepSup (.next c') hMemF)
      · rw [hEq, bind_assoc, simulateQ_bind, simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, pure_bind]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt spec ansW).query (.inr q)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte]
        have hMemF : ∀ a : { a : spec.Range q // ShortAnsAt spec ansW q a },
            f a.1 ∈ supportAnsAt (spec := spec) ansW (ramStepWithin w RAMMacros.none T p c) := fun a => by
          rw [hEq]
          dsimp only [supportAnsAt]
          rw [simulateQ_bind, mem_support_bind_iff]
          refine ⟨a.1, ?_, by simp⟩
          simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            restrictAnsAt, support_map, Set.mem_image]
          exact ⟨a, by simp, rfl⟩
        refine ⟨?_, fun a => ?_⟩
        · obtain ⟨a₀, ha₀⟩ := hNE q
          have hMF := hMemF ⟨a₀, ha₀⟩
          cases hf : f a₀ with
          | fault => rw [hf] at hMF; exact False.elim (hStepSup .fault hMF)
          | halt o' c' => exact False.elim (hH a₀ o' c' hf)
          | next c' =>
              rw [hf] at hMF
              have hSub := hStepSup (.next c') hMF
              obtain ⟨o, ho⟩ := support_nonempty_of_shortAnsNonempty hNE
                (simulateQ (restrictAnsAt (spec := spec) ansW) (ramRunWithin w RAMMacros.none p T fuel c'))
              obtain ⟨out, c_end, rfl, hQEnd⟩ := hSub o ho
              have hGe := ramRunWithin_queries_ge fuel c' out c_end ho
              have hQ1 := hN a₀ c' hf
              omega
        · have hMF := hMemF a
          simp only [Function.comp_apply, pure_bind, id_eq]
          cases hf : f a.1 with
          | fault => rw [hf] at hMF; exact False.elim (hStepSup .fault hMF)
          | halt o' c' => exact False.elim (hH a.1 o' c' hf)
          | next c' =>
              rw [hf] at hMF
              dsimp only
              have hIH := isQueryBoundP_ramRunWithin_of_support hNE fuel c' (hStepSup (.next c') hMF)
              rw [hN a.1 c' hf] at hIH
              simpa [Nat.sub_sub] using hIH

private theorem isQueryBoundP_evalRAMPhase_prim_of_haltsAt {r w T Q S_R : ℕ}
    {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r}
    {bs : List Bool}
    (hPhase : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S_R pqPrimAnsBudget post snap bs) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs))
      (fun q => q.isRight = true) Q := by
  have hNE : ShortAnsNonemptyAt primSpec pqPrimAnsBudget := by
    have hEq : pqPrimAnsBudget = primAnsBudget := by funext q; cases q <;> rfl
    rw [hEq]; exact shortAnsNonemptyAt_primSpec
  rcases hLoad : ramLoad w snap bs with _ | c₀
  · unfold evalRAMPhase ramRunPhase; rw [hLoad]; simp
  · have hq0 : c₀.queries = 0 := by
      unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
    have hSup : ∀ o ∈ supportAnsAt (spec := primSpec) pqPrimAnsBudget
        (ramRunWithin w RAMMacros.none p T T c₀),
        ∃ out c', o = some (out, c') ∧ c'.queries ≤ Q := by
      intro o ho
      have hMem : o ∈ supportAnsAt (spec := primSpec) pqPrimAnsBudget
          (ramRunPhase w RAMMacros.none p T snap bs) := by
        unfold ramRunPhase; rw [hLoad]; exact ho
      obtain ⟨out, c', rfl, _, hQ, _, _⟩ := hPhase o hMem
      exact ⟨out, c', rfl, hQ⟩
    have hQB := isQueryBoundP_ramRunWithin_of_support hNE T c₀ hSup
    rw [hq0, Nat.sub_zero] at hQB
    have hMapEq : evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs =
        (fun o : Option (List Bool × RAMCfg r) =>
          match o with
          | some (out, c) => (out, (⟨c.data, c.touched⟩ : RAMSnapshot r))
          | none => ([], RAMSnapshot.empty r)) <$>
        ramRunWithin (spec := primSpec) w RAMMacros.none p T T c₀ := by
      unfold evalRAMPhase ramRunPhase
      rw [hLoad, map_eq_bind_pure_comp]
      dsimp only
      refine bind_congr fun o => ?_
      cases o <;> rfl
    rw [hMapEq, simulateQ_map]
    exact (isQueryBoundP_map_iff _ _ _ _).2 hQB

private theorem evalRAMPhase_mem_supportAnsAt_prim {r w T Q S_R : ℕ}
    {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r}
    {bs : List Bool}
    (hPhase : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S_R pqPrimAnsBudget post snap bs)
    {res : List Bool × RAMSnapshot r}
    (hMem : res ∈ support
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs))) :
    post res.1 res.2 := by
  unfold evalRAMPhase at hMem
  rw [simulateQ_bind, mem_support_bind_iff] at hMem
  obtain ⟨o, ho, hRes⟩ := hMem
  obtain ⟨out, c, rfl, _, _, _, hp⟩ := hPhase o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRes
  subst hRes; exact hp

private theorem isQueryBoundP_finishP_decodeOut {S : Setup} (R : TwoStageRAMTransducer)
    {w qFin S_R : ℕ} {snap : RAMSnapshot R.r} {bOut : Bool}
    {x₂ : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes}
    {post : List Bool → RAMSnapshot R.r → Prop}
    (hFin : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin S_R pqPrimAnsBudget post snap
      ((shcrWire (keyIndGame S)).cAOut.encode bOut ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂)) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
          ((shcrWire (keyIndGame S)).cAOut.encode bOut ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>=
          fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)))
      (fun t => t.isRight = true) qFin := by
  have hMapEq :
      (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
          ((shcrWire (keyIndGame S)).cAOut.encode bOut ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>=
        fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
      (fun q : List Bool × RAMSnapshot R.r => (shcrWire (keyIndGame S)).cOut.decodeOut q.1) <$>
      evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
        ((shcrWire (keyIndGame S)).cAOut.encode bOut ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hMapEq, simulateQ_map]
  exact (isQueryBoundP_map_iff _ _ _ _).2 (isQueryBoundP_evalRAMPhase_prim_of_haltsAt hFin)

private theorem isQueryBoundP_kiKind_step {S : Setup} {α : Type} {kq : KeyIndQuery S}
    {k_oa : (keyIndSpec S).Range kq → OracleComp (unifSpec + keyIndSpec S) α} {rem : Fin 2 → ℕ}
    (hRem : ∀ k : Fin 2,
      IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
        (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) :
    0 < rem (keyIndQueryKind kq) ∧
    ∀ r (k' : Fin 2),
      IsQueryBoundP (k_oa r) (fun q => isGameKind (keyIndGame S) k'.val q = true)
        (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1) k') := by
  let k := keyIndQueryKind kq
  have hkRem := hRem k
  rw [isQueryBoundP_query_bind_iff] at hkRem
  have hIsK : isGameKind (keyIndGame S) k.val (.inr kq) = true := by
    simp [isGameKind, keyIndGame, MainSecurity.nativeGameCodec, k]
  simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
  refine ⟨hkRem.1, fun r k' => ?_⟩
  by_cases hkk : k' = k
  · subst hkk; simpa only [k, Function.update_self] using hkRem.2 r
  · rw [Function.update_of_ne hkk]
    have hk' := hRem k'; rw [isQueryBoundP_query_bind_iff] at hk'
    have hNotK : isGameKind (keyIndGame S) k'.val (.inr kq) = false := by
      simp only [isGameKind, decide_eq_false_iff_not]
      intro heq; exact hkk (Fin.ext heq.symm)
    simpa only [hNotK, Bool.false_eq_true, ↓reduceIte] using hk'.2 r

private theorem stage2PostLoop_execQ_le {S : Setup} (R : TwoStageRAMTransducer)
    {w n S_R qFin : ℕ} {qPostK : Fin 2 → ℕ} (hn1 : 1 ≤ n)
    {x₂ : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes} :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage2PostLoopHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none 2 qPostK qFin n
        S_R pqPrimAnsBudget x₂ fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
              (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut oa fuel snap >>=
            fun (bOut, snap₁) =>
              evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap₁
                ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                  (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
                pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)))
        (fun t => t.isRight = true)
        (fuel * max (qPostK 0) (qPostK 1) + qFin) := by
  have hcAOut : ∀ bOut : Bool, ((shcrWire (keyIndGame S)).cAOut.encode bOut).length ≤ n := fun bOut => by
    cases bOut <;> (change [_].length ≤ n; omega)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro fuel _ snap _ _ hLoop
      have hFin := match fuel, hLoop with | 0, h => h bOut (hcAOut bOut) | _ + 1, h => h.1 bOut (hcAOut bOut)
      dsimp only [MainSecurity.runRAMHandleLoop]; simp only [OracleComp.construct_pure, pure_bind]
      exact isQueryBoundP_mono_nat (isQueryBoundP_finishP_decodeOut R hFin) (Nat.le_add_left _ _)
  | query_bind q k_oa ih =>
      intro fuel rem snap hRem hFit hLoop
      rcases q with u | kq
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
            (((liftM (OracleSpec.query (spec := unifSpec + primSpec) (.inl u)) : OracleComp _ _) >>= fun v =>
              MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut (k_oa v) fuel snap) >>= _)) _ _
        rw [bind_assoc, simulateQ_bind, simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsAt]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt primSpec pqPrimAnsBudget).query (.inl u)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun v => ih v fuel rem snap (fun k => by have hk := hRem k; rw [isQueryBoundP_query_bind_iff] at hk; simpa [isGameKind] using hk.2 v) (hFit v) hLoop
      · cases fuel with
        | zero =>
            have hDef : (shcrWire (keyIndGame S)).cAOut.defaultVal = false := rfl
            dsimp only [MainSecurity.runRAMHandleLoop]; simp only [OracleComp.construct_query_bind, pure_bind, hDef]
            exact isQueryBoundP_mono_nat (isQueryBoundP_finishP_decodeOut R (hLoop false (hcAOut false))) (by omega)
        | succ fuel' =>
            let k := keyIndQueryKind kq
            obtain ⟨hKPos, hRemUpd⟩ := isQueryBoundP_kiKind_step hRem
            change (BitCodec.encode kq).length ≤ n ∧ ∀ r, AllGameQueriesFit n (k_oa r) at hFit
            have hPost := hLoop.2 kq k rfl hKPos hFit.1
            change IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
                ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePostP
                    (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game kq) snap
                    ((shcrWire (keyIndGame S)).game.encQ kq) >>= fun p =>
                  MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
                    (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                    (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                    (k_oa ((shcrWire (keyIndGame S)).game.decR kq p.1)) fuel' p.2) >>= _)) _ _
            rw [bind_assoc, simulateQ_bind]
            have hkMax : qPostK k ≤ max (qPostK 0) (qPostK 1) := by
              match k with | ⟨0, _⟩ => exact Nat.le_max_left _ _ | ⟨1, _⟩ => exact Nat.le_max_right _ _
            exact isQueryBoundP_mono_nat
              (aflIsQueryBoundP_bind_add (isQueryBoundP_evalRAMPhase_prim_of_haltsAt hPost) fun p hp =>
                ih ((shcrWire (keyIndGame S)).game.decR kq p.1) fuel'
                  (Function.update rem k (rem k - 1)) p.2 (hRemUpd _) (hFit.2 _)
                  (evalRAMPhase_mem_supportAnsAt_prim hPost hp).2.2)
              (by rw [Nat.succ_mul]; omega)

private theorem stage1Loop_eval2_execQ_le {S : Setup} (R : TwoStageRAMTransducer)
    {w n nIO S_R qFuel₂ qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (hn1 : 1 ≤ n) {x₂ : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes}
    (hx₂ : ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage1LoopHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none 2 qFuel₂
        qCD qRes qFin qPreK qPostK n nIO S_R pqPrimAnsBudget pqPrimAnsBudget (fun _ => True)
        fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (do
            let (_, mid) ← MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none
              R.handlePreP (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
              R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
              (shcrWire (keyIndGame S)).cAOut oa fuel snap
            R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ qFuel₂))
        (fun t => t.isRight = true)
        (fuel * max (qPreK 0) (qPreK 1) + qCD + qRes + qFuel₂ * max (qPostK 0) (qPostK 1) + qFin) := by
  have hcAOut : ∀ bOut : Bool, ((shcrWire (keyIndGame S)).cAOut.encode bOut).length ≤ n := fun bOut => by
    cases bOut <;> (change [_].length ≤ n; omega)
  have hCDDone : ∀ {P : List Bool → RAMSnapshot R.r → Prop} (bOut : Bool) (snap : RAMSnapshot R.r) (M : ℕ),
      qCD + qFin ≤ M →
      RAMPhaseHaltsAt primSpec w RAMMacros.none R.chDoneP R.tCD qCD S_R pqPrimAnsBudget
        P snap ((shcrWire (keyIndGame S)).cAOut.encode bOut) →
      (∀ chBits snap₁, P chBits snap₁ →
        RAMStage2DoneHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none
          qFin nIO S_R pqPrimAnsBudget bOut snap₁) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap
              ((shcrWire (keyIndGame S)).cAOut.encode bOut) >>= fun p =>
            pure ((shcrWire (keyIndGame S)).cCh.decodeOut p.1,
              MainSecurity.RAMTransducerMid.done bOut p.2)) >>= fun (_, mid) =>
            R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ qFuel₂))
        (fun t => t.isRight = true) M := fun {_} bOut snap M hLe hCD hImp => by
    rw [bind_assoc, simulateQ_bind]
    refine isQueryBoundP_mono_nat
      (aflIsQueryBoundP_bind_add (isQueryBoundP_evalRAMPhase_prim_of_haltsAt hCD) fun p hp => ?_) hLe
    simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel]
    exact isQueryBoundP_finishP_decodeOut R (hImp p.1 p.2 (evalRAMPhase_mem_supportAnsAt_prim hCD hp) x₂ hx₂)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro fuel _ snap _ _ hLoop
      have hCD := match fuel, hLoop with | 0, h => h bOut (hcAOut bOut) | _ + 1, h => h.1 bOut (hcAOut bOut)
      exact hCDDone bOut snap _ (by omega) hCD (fun _ _ h => h.2.2)
  | query_bind q k_oa ih =>
      intro fuel rem snap hRem hFit hLoop
      rcases q with u | kq
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
            (((liftM (OracleSpec.query (spec := unifSpec + primSpec) (.inl u)) : OracleComp _ _) >>= fun v =>
              MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                (shcrWire (keyIndGame S)).cAOut (k_oa v) fuel snap) >>= _)) _ _
        rw [bind_assoc, simulateQ_bind, simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsAt]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt primSpec pqPrimAnsBudget).query (.inl u)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun v => ih v fuel rem snap (fun k => by have hk := hRem k; rw [isQueryBoundP_query_bind_iff] at hk; simpa [isGameKind] using hk.2 v) (hFit v) hLoop
      · cases fuel with
        | zero => exact hCDDone false snap _ (by omega) (hLoop false (hcAOut false)) (fun _ _ h => h.2.2)
        | succ fuel' =>
            let k := keyIndQueryKind kq
            obtain ⟨hKPos, hRemUpd⟩ := isQueryBoundP_kiKind_step hRem
            change (BitCodec.encode kq).length ≤ n ∧ ∀ r, AllGameQueriesFit n (k_oa r) at hFit
            have hPre := hLoop.2 kq k rfl hKPos hFit.1
            change IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
                ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePreP
                    (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game kq) snap
                    ((shcrWire (keyIndGame S)).game.encQ kq) >>= fun p =>
                  match p.1 with
                  | true :: chBits => pure ((shcrWire (keyIndGame S)).cCh.decodeOut chBits,
                      MainSecurity.RAMTransducerMid.paused kq p.2 k_oa)
                  | false :: respBits => MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                      (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game) R.chDoneP R.tCD
                      (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                      (k_oa ((shcrWire (keyIndGame S)).game.decR kq respBits)) fuel' p.2
                  | [] => MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                      (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game) R.chDoneP R.tCD
                      (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                      (k_oa ((shcrWire (keyIndGame S)).game.decR kq [])) fuel' p.2) >>= _)) _ _
            rw [bind_assoc, simulateQ_bind]
            have hkMax : qPreK k ≤ max (qPreK 0) (qPreK 1) := by
              match k with | ⟨0, _⟩ => exact Nat.le_max_left _ _ | ⟨1, _⟩ => exact Nat.le_max_right _ _
            refine isQueryBoundP_mono_nat
              (aflIsQueryBoundP_bind_add
                (n₂ := fuel' * max (qPreK 0) (qPreK 1) + qCD + qRes + qFuel₂ * max (qPostK 0) (qPostK 1) + qFin)
                (isQueryBoundP_evalRAMPhase_prim_of_haltsAt hPre) fun p hp => ?_)
              (by rw [Nat.succ_mul]; omega)
            have hpPost := evalRAMPhase_mem_supportAnsAt_prim hPre hp
            rcases hOut : p.1 with _ | ⟨hd, tl⟩
            · rw [hOut] at hpPost; exact False.elim hpPost.2
            · cases hd
              · rw [hOut] at hpPost; dsimp only
                exact ih ((shcrWire (keyIndGame S)).game.decR kq tl) fuel'
                  (Function.update rem k (rem k - 1)) p.2 (hRemUpd _) (hFit.2 _) hpPost.2.2
              · rw [hOut] at hpPost; simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel]
                have hRes := hpPost.2.2 x₂ hx₂
                rw [simulateQ_bind]
                refine isQueryBoundP_mono_nat
                  (aflIsQueryBoundP_bind_add (isQueryBoundP_evalRAMPhase_prim_of_haltsAt hRes) fun pr hpr =>
                    stage2PostLoop_execQ_le R hn1 (k_oa ((shcrWire (keyIndGame S)).game.decR kq pr.1)) qFuel₂
                      (Function.update rem k (rem k - 1)) pr.2 (hRemUpd _) (hFit.2 _)
                      (evalRAMPhase_mem_supportAnsAt_prim hRes hpr).2.2)
                  (show qRes + (qFuel₂ * max (qPostK 0) (qPostK 1) + qFin) ≤ _ by omega)

private theorem stage2PostLoop_execQ_le_split {S : Setup} (R : TwoStageRAMTransducer)
    {w n S_R qFin : ℕ} {qPostK : Fin 2 → ℕ} (hn1 : 1 ≤ n)
    {x₂ : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes} :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage2PostLoopHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none 2 qPostK qFin n
        S_R pqPrimAnsBudget x₂ fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
              (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut oa fuel snap >>=
            fun (bOut, snap₁) =>
              evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap₁
                ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                  (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
                pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)))
        (fun t => t.isRight = true)
        (rem 0 * qPostK 0 + rem 1 * qPostK 1 + qFin) := by
  have hcAOut : ∀ bOut : Bool, ((shcrWire (keyIndGame S)).cAOut.encode bOut).length ≤ n := fun bOut => by
    cases bOut <;> (change [_].length ≤ n; omega)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro fuel _ snap _ _ hLoop
      have hFin := match fuel, hLoop with | 0, h => h bOut (hcAOut bOut) | _ + 1, h => h.1 bOut (hcAOut bOut)
      dsimp only [MainSecurity.runRAMHandleLoop]
      simp only [OracleComp.construct_pure, pure_bind]
      have hMapEq :
          (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
              ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
            pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
          (fun q : List Bool × RAMSnapshot R.r => (shcrWire (keyIndGame S)).cOut.decodeOut q.1) <$>
          evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
            ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
              (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by rw [map_eq_bind_pure_comp]; rfl
      rw [hMapEq, simulateQ_map]
      exact isQueryBoundP_mono_nat
        ((isQueryBoundP_map_iff _ _ _ _).2 (isQueryBoundP_evalRAMPhase_prim_of_haltsAt hFin))
        (Nat.le_add_left _ _)
  | query_bind q k_oa ih =>
      intro fuel rem snap hRem hFit hLoop
      rcases q with u | kq
      · have hStep :
            MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
              (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= k_oa)
              fuel snap =
            (OracleSpec.query (spec := unifSpec + primSpec) (.inl u) :
                OracleComp (unifSpec + primSpec) (unifSpec.Range u)) >>= fun v =>
              MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut (k_oa v) fuel snap := rfl
        rw [hStep, bind_assoc, simulateQ_bind, simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsAt]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt primSpec pqPrimAnsBudget).query (.inl u)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and]
        intro v
        exact ih v fuel rem snap
          (fun k => by
            have hk := hRem k; rw [isQueryBoundP_query_bind_iff] at hk
            simpa [isGameKind] using hk.2 v)
          (hFit v) hLoop
      · cases fuel with
        | zero =>
            have hDef : (shcrWire (keyIndGame S)).cAOut.defaultVal = false := rfl
            have hFin := hLoop false (hcAOut false)
            dsimp only [MainSecurity.runRAMHandleLoop]
            simp only [OracleComp.construct_query_bind, pure_bind, hDef]
            have hMapEq :
                (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
                    ((shcrWire (keyIndGame S)).cAOut.encode false ++
                      (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
                  pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
                (fun q : List Bool × RAMSnapshot R.r => (shcrWire (keyIndGame S)).cOut.decodeOut q.1) <$>
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
                  ((shcrWire (keyIndGame S)).cAOut.encode false ++
                    (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by rw [map_eq_bind_pure_comp]; rfl
            rw [hMapEq, simulateQ_map]
            exact isQueryBoundP_mono_nat
              ((isQueryBoundP_map_iff _ _ _ _).2 (isQueryBoundP_evalRAMPhase_prim_of_haltsAt hFin))
              (by omega)
        | succ fuel' =>
            let k := keyIndQueryKind kq
            have hkRem := hRem k
            rw [isQueryBoundP_query_bind_iff] at hkRem
            have hIsK : isGameKind (keyIndGame S) k.val (.inr kq) = true := by
              simp [isGameKind, keyIndGame, MainSecurity.nativeGameCodec, k]
            simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
            change (BitCodec.encode kq).length ≤ n ∧ ∀ r, AllGameQueriesFit n (k_oa r) at hFit
            have hPost := hLoop.2 kq k rfl hkRem.1 hFit.1
            have hPostQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt hPost
            have hRemUpd : ∀ r, ∀ k' : Fin 2,
                IsQueryBoundP (k_oa r) (fun q => isGameKind (keyIndGame S) k'.val q = true)
                  (Function.update rem k (rem k - 1) k') := fun r k' => by
              by_cases hkk : k' = k
              · subst hkk; simpa using hkRem.2 r
              · rw [Function.update_of_ne hkk]
                have hk' := hRem k'; rw [isQueryBoundP_query_bind_iff] at hk'
                have hNotK : isGameKind (keyIndGame S) k'.val (.inr kq) = false := by
                  simp only [isGameKind, decide_eq_false_iff_not]
                  intro heq; exact hkk (Fin.ext heq.symm)
                simpa only [hNotK, Bool.false_eq_true, ↓reduceIte] using hk'.2 r
            have hStepP :
                MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                  (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
                  (fuel' + 1) snap =
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game kq) snap
                  ((shcrWire (keyIndGame S)).game.encQ kq) >>= fun p =>
                  MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
                    (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                    (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                    (k_oa ((shcrWire (keyIndGame S)).game.decR kq p.1)) fuel' p.2 := rfl
            rw [hStepP, bind_assoc, simulateQ_bind]
            have hRemEq :
                qPostK k + (Function.update rem k (rem k - 1) 0 * qPostK 0 +
                  Function.update rem k (rem k - 1) 1 * qPostK 1 + qFin) =
                rem 0 * qPostK 0 + rem 1 * qPostK 1 + qFin := by
              have hPos : 0 < rem k := hkRem.1
              rcases k with ⟨_ | ⟨_ | _⟩, hkLt⟩
              · have h0 : (⟨0, hkLt⟩ : Fin 2) = 0 := rfl
                rw [h0] at hPos ⊢
                simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
                cases hr0 : rem 0 with
                | zero => omega
                | succ r0 => simp [Nat.succ_mul]; omega
              · have h1 : (⟨0 + 1, hkLt⟩ : Fin 2) = 1 := rfl
                rw [h1] at hPos ⊢
                simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
                cases hr1 : rem 1 with
                | zero => omega
                | succ r1 => simp [Nat.succ_mul]; omega
              · omega
            refine isQueryBoundP_mono_nat
              (aflIsQueryBoundP_bind_add hPostQ fun p hp => ?_)
              hRemEq.le
            exact ih ((shcrWire (keyIndGame S)).game.decR kq p.1) fuel'
              (Function.update rem k (rem k - 1)) p.2 (hRemUpd _) (hFit.2 _)
              (evalRAMPhase_mem_supportAnsAt_prim hPost hp).2.2

private theorem stage1Loop_eval2_execQ_le_split {S : Setup} (R : TwoStageRAMTransducer)
    {w n nIO S_R qFuel₂ qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (hn1 : 1 ≤ n) {x₂ : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes}
    (hx₂ : ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage1LoopHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none 2 qFuel₂
        qCD qRes qFin qPreK qPostK n nIO S_R pqPrimAnsBudget pqPrimAnsBudget (fun _ => True)
        fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (do
            let (_, mid) ← MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none
              R.handlePreP (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
              R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
              (shcrWire (keyIndGame S)).cAOut oa fuel snap
            R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ qFuel₂))
        (fun t => t.isRight = true)
        (rem 0 * max (qPreK 0) (qPostK 0) + rem 1 * max (qPreK 1) (qPostK 1) +
          qCD + qRes + qFin) := by
  have hcAOut : ∀ bOut : Bool, ((shcrWire (keyIndGame S)).cAOut.encode bOut).length ≤ n := fun bOut => by
    cases bOut <;> (change [_].length ≤ n; omega)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro fuel _ snap _ _ hLoop
      have hCD := match fuel, hLoop with | 0, h => h bOut (hcAOut bOut) | _ + 1, h => h.1 bOut (hcAOut bOut)
      have hCDQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt hCD
      dsimp only [MainSecurity.runRAMStage1Loop]
      simp only [OracleComp.construct_pure, bind_assoc, pure_bind, simulateQ_bind]
      refine isQueryBoundP_mono_nat
        (aflIsQueryBoundP_bind_add hCDQ fun p hp => ?_)
        (show qCD + qFin ≤ _ by omega)
      have hDone := (evalRAMPhase_mem_supportAnsAt_prim hCD hp).2.2 x₂ hx₂
      unfold TwoStageRAMTransducer.eval2Kernel; dsimp only
      have hMapEq :
          (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
              ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
            pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
          (fun q : List Bool × RAMSnapshot R.r => (shcrWire (keyIndGame S)).cOut.decodeOut q.1) <$>
          evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
            ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
              (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by rw [map_eq_bind_pure_comp]; rfl
      rw [hMapEq, simulateQ_map]
      exact (isQueryBoundP_map_iff _ _ _ _).2 (isQueryBoundP_evalRAMPhase_prim_of_haltsAt hDone)
  | query_bind q k_oa ih =>
      intro fuel rem snap hRem hFit hLoop
      rcases q with u | kq
      · have hStep :
            MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
              R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
              (shcrWire (keyIndGame S)).cAOut
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= k_oa)
              fuel snap =
            (OracleSpec.query (spec := unifSpec + primSpec) (.inl u) :
                OracleComp (unifSpec + primSpec) (unifSpec.Range u)) >>= fun v =>
              MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                (shcrWire (keyIndGame S)).cAOut (k_oa v) fuel snap := rfl
        rw [hStep, bind_assoc, simulateQ_bind, simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsAt]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt primSpec pqPrimAnsBudget).query (.inl u)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and]
        intro v
        exact ih v fuel rem snap
          (fun k => by
            have hk := hRem k; rw [isQueryBoundP_query_bind_iff] at hk
            simpa [isGameKind] using hk.2 v)
          (hFit v) hLoop
      · cases fuel with
        | zero =>
            have hCD := hLoop false (hcAOut false)
            have hCDQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt hCD
            have hStep0 :
                MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
                  (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                  R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                  (shcrWire (keyIndGame S)).cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
                  0 snap =
                (evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap
                  ((shcrWire (keyIndGame S)).cAOut.encode false) >>= fun p =>
                  pure ((shcrWire (keyIndGame S)).cCh.decodeOut p.1,
                    MainSecurity.RAMTransducerMid.done false p.2)) := rfl
            rw [hStep0, bind_assoc, simulateQ_bind]
            refine isQueryBoundP_mono_nat
              (aflIsQueryBoundP_bind_add hCDQ fun p hp => ?_)
              (show qCD + qFin ≤ _ by omega)
            simp only [pure_bind]
            have hDone := (evalRAMPhase_mem_supportAnsAt_prim hCD hp).2.2 x₂ hx₂
            unfold TwoStageRAMTransducer.eval2Kernel; dsimp only
            have hMapEq :
                (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
                    ((shcrWire (keyIndGame S)).cAOut.encode false ++
                      (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
                  pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
                (fun q : List Bool × RAMSnapshot R.r => (shcrWire (keyIndGame S)).cOut.decodeOut q.1) <$>
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
                  ((shcrWire (keyIndGame S)).cAOut.encode false ++
                    (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by rw [map_eq_bind_pure_comp]; rfl
            rw [hMapEq, simulateQ_map]
            exact (isQueryBoundP_map_iff _ _ _ _).2 (isQueryBoundP_evalRAMPhase_prim_of_haltsAt hDone)
        | succ fuel' =>
            let k := keyIndQueryKind kq
            have hkRem := hRem k
            rw [isQueryBoundP_query_bind_iff] at hkRem
            have hIsK : isGameKind (keyIndGame S) k.val (.inr kq) = true := by
              simp [isGameKind, keyIndGame, MainSecurity.nativeGameCodec, k]
            simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
            change (BitCodec.encode kq).length ≤ n ∧ ∀ r, AllGameQueriesFit n (k_oa r) at hFit
            have hPre := hLoop.2 kq k rfl hkRem.1 hFit.1
            have hPreQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt hPre
            have hRemUpd : ∀ r, ∀ k' : Fin 2,
                IsQueryBoundP (k_oa r) (fun q => isGameKind (keyIndGame S) k'.val q = true)
                  (Function.update rem k (rem k - 1) k') := fun r k' => by
              by_cases hkk : k' = k
              · subst hkk; simpa using hkRem.2 r
              · rw [Function.update_of_ne hkk]
                have hk' := hRem k'; rw [isQueryBoundP_query_bind_iff] at hk'
                have hNotK : isGameKind (keyIndGame S) k'.val (.inr kq) = false := by
                  simp only [isGameKind, decide_eq_false_iff_not]
                  intro heq; exact hkk (Fin.ext heq.symm)
                simpa only [hNotK, Bool.false_eq_true, ↓reduceIte] using hk'.2 r
            have hStepPre :
                MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
                  (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                  R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                  (shcrWire (keyIndGame S)).cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
                  (fuel' + 1) snap =
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePreP
                  (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game kq) snap
                  ((shcrWire (keyIndGame S)).game.encQ kq) >>= fun p =>
                  match p.1 with
                  | true :: chBits =>
                      pure ((shcrWire (keyIndGame S)).cCh.decodeOut chBits,
                        MainSecurity.RAMTransducerMid.paused kq p.2 k_oa)
                  | false :: respBits =>
                      MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                        (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                        R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                        (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                        (k_oa ((shcrWire (keyIndGame S)).game.decR kq respBits)) fuel' p.2
                  | [] =>
                      MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                        (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                        R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                        (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                        (k_oa ((shcrWire (keyIndGame S)).game.decR kq [])) fuel' p.2 := rfl
            rw [hStepPre, bind_assoc, simulateQ_bind]
            have hRemLe :
                qPreK k + (Function.update rem k (rem k - 1) 0 * max (qPreK 0) (qPostK 0) +
                  Function.update rem k (rem k - 1) 1 * max (qPreK 1) (qPostK 1) +
                  qCD + qRes + qFin) ≤
                rem 0 * max (qPreK 0) (qPostK 0) + rem 1 * max (qPreK 1) (qPostK 1) +
                  qCD + qRes + qFin := by
              have hPos : 0 < rem k := hkRem.1
              rcases k with ⟨_ | ⟨_ | _⟩, hkLt⟩
              · have h0 : (⟨0, hkLt⟩ : Fin 2) = 0 := rfl
                rw [h0] at hPos ⊢
                simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
                have hle : qPreK 0 ≤ max (qPreK 0) (qPostK 0) := Nat.le_max_left _ _
                cases hr0 : rem 0 with
                | zero => omega
                | succ r0 => simp [Nat.succ_mul]; omega
              · have h1 : (⟨0 + 1, hkLt⟩ : Fin 2) = 1 := rfl
                rw [h1] at hPos ⊢
                simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
                have hle : qPreK 1 ≤ max (qPreK 1) (qPostK 1) := Nat.le_max_left _ _
                cases hr1 : rem 1 with
                | zero => omega
                | succ r1 => simp [Nat.succ_mul]; omega
              · omega
            refine isQueryBoundP_mono_nat
              (aflIsQueryBoundP_bind_add hPreQ fun p hp => ?_)
              hRemLe
            have hpPost := evalRAMPhase_mem_supportAnsAt_prim hPre hp
            rcases hOut : p.1 with _ | ⟨hd, tl⟩
            · rw [hOut] at hpPost; exact False.elim hpPost.2
            · cases hd
              · rw [hOut] at hpPost; dsimp only
                exact ih ((shcrWire (keyIndGame S)).game.decR kq tl) fuel'
                  (Function.update rem k (rem k - 1)) p.2 (hRemUpd _) (hFit.2 _) hpPost.2.2
              · rw [hOut] at hpPost; simp only [pure_bind]
                have hRes := hpPost.2.2 x₂ hx₂
                have hResQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt hRes
                unfold TwoStageRAMTransducer.eval2Kernel; dsimp only
                rw [simulateQ_bind]
                have hPost0 : Function.update rem k (rem k - 1) 0 * qPostK 0 ≤
                    Function.update rem k (rem k - 1) 0 * max (qPreK 0) (qPostK 0) :=
                  Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
                have hPost1 : Function.update rem k (rem k - 1) 1 * qPostK 1 ≤
                    Function.update rem k (rem k - 1) 1 * max (qPreK 1) (qPostK 1) :=
                  Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
                exact isQueryBoundP_mono_nat
                  (aflIsQueryBoundP_bind_add hResQ fun pr hpr =>
                    stage2PostLoop_execQ_le_split R hn1
                      (k_oa ((shcrWire (keyIndGame S)).game.decR kq pr.1)) qFuel₂
                      (Function.update rem k (rem k - 1)) pr.2 (hRemUpd _) (hFit.2 _)
                      (evalRAMPhase_mem_supportAnsAt_prim hRes hpr).2.2)
                  (by omega)

/-- Clamp `q_prim` of 2-stage `RAMRed2ForAbstract` (`shcr`) to `min q_prim Q_exec`, where
`Q_exec = min Q_unif Q_split` satisfies
`16 * Q_exec + 64 ≤ min (pqxdhRAMTime S b (keyIndNIO n)) (pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n))`
(hence `Fits w` for all `64 ≤ w ≤ 192` under split-aware `pqxdhAddrBudget`!). -/
private theorem ramRed2ForAbstract_clamp_cap {D_ki : ℕ} {S : Setup} {b : QueryBudget}
    {w n q_prim : ℕ} {R : TwoStageRAMTransducer} (hn1 : 1 ≤ n)
    (hRed : RAMRed2ForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      ShcrIn₁Honest ShcrIn₂Honest q_prim (shcrWire (keyIndGame S)) R (fun _ => True)
      (KeyIndAdvOK S b)) :
    ∃ Q_exec : ℕ,
      16 * Q_exec + 64 ≤
        min (pqxdhRAMTime S b (keyIndNIO n)) (pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n)) ∧
      RAMRed2ForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
        ShcrIn₁Honest ShcrIn₂Honest (min q_prim Q_exec) (shcrWire (keyIndGame S)) R
        (fun _ => True) (KeyIndAdvOK S b) := by
  obtain ⟨T_u, T_s, qInit, qCD, qRes, qFin, qPreK, qPostK, hTu, hTs, _, _, _, _, hChainH⟩ :=
    hRed.res.budgetAndChain
  let Q_unif := qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
    qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin
  let Q_split := qInit + keyIndKindCounts b 0 * max (qPreK 0) (qPostK 0) +
    keyIndKindCounts b 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin
  let Q_exec := min Q_unif Q_split
  refine ⟨Q_exec, le_min
    (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.min_le_left _ _)) 64)
      (le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 64) hTu))
    (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.min_le_right _ _)) 64)
      (le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 64) hTs)), hRed.lawful_dom, hRed.canon_sig,
    { desc := hRed.res.desc
      r_le := hRed.res.r_le
      budgetAndChain := hRed.res.budgetAndChain
      honestResp := hRed.res.honestResp
      queryCaps := fun x₁ x₂ hx₁ hx₂ oa hAdvBnd hAdvOK => by
        have hOrig := hRed.res.queryCaps x₁ x₂ hx₁ hx₂ oa hAdvBnd hAdvOK
        have hInit := hChainH x₁ hx₁
        have hInitQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt hInit
        have hExecU : IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
              let (_, mid) ← R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S))
                (fun _ => oa) x₁ b.q_total
              R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total)
            (fun q => q.isRight = true) Q_unif := by
          unfold TwoStageRAMTransducer.eval1Kernel
          rw [bind_assoc, simulateQ_bind]
          exact isQueryBoundP_mono_nat
            (aflIsQueryBoundP_bind_add hInitQ fun p₀ hp₀ =>
              stage1Loop_eval2_execQ_le R hn1 hx₂ oa b.q_total (keyIndKindCounts b) p₀.2
                hAdvBnd.2.1 hAdvBnd.2.2 (evalRAMPhase_mem_supportAnsAt_prim hInit hp₀).2.2)
            (by dsimp only [Q_unif]; omega)
        have hExecS : IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
              let (_, mid) ← R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S))
                (fun _ => oa) x₁ b.q_total
              R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total)
            (fun q => q.isRight = true) Q_split := by
          unfold TwoStageRAMTransducer.eval1Kernel
          rw [bind_assoc, simulateQ_bind]
          exact isQueryBoundP_mono_nat
            (aflIsQueryBoundP_bind_add hInitQ fun p₀ hp₀ =>
              stage1Loop_eval2_execQ_le_split R hn1 hx₂ oa b.q_total (keyIndKindCounts b) p₀.2
                hAdvBnd.2.1 hAdvBnd.2.2 (evalRAMPhase_mem_supportAnsAt_prim hInit hp₀).2.2)
            (by dsimp only [Q_split]; omega)
        exact aflIsQueryBoundP_min hOrig (aflIsQueryBoundP_min hExecU hExecS) }⟩

private theorem res1ForAbstract_unclamp_ki_local {ι ιW ιT In Out : Type} {G : OracleSpec ι}
    {W : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO : ℕ}
    {ansW : W.Domain → ℕ} {honestIn : In → Prop}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {ps : Fin numClasses → W.Domain → Bool}
    {caps : Fin numClasses → ℕ} {wire : TransducerWireSpec G W T In Unit Bool Out}
    {R : OracleRAMTransducer}
    {advOK : QueryBudget → OracleComp (unifSpec + G) Bool → Prop}
    (hAdv : ∀ oa, advOK b oa → advOK (clampBudget b) oa)
    (h : Res1ForAbstract D_red S (clampBudget b) w n nIO (clampBudget b).q_ro
      (keyIndKindCounts (clampBudget b)) ansW honestIn honestW ps caps wire R
      (advOK (clampBudget b))) :
    Res1ForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) ansW honestIn honestW ps caps
      wire R (advOK b) := by
  rw [keyIndKindCounts_clampBudget] at h
  obtain ⟨hD, hR, ⟨Tu, Ts, qI, qF, qK, hU, hSp, h1, h2, h3, h4⟩, hHR, hQC⟩ := h
  rw [pqxdhRAMTimeSplit_clampBudget_ki] at hSp
  exact ⟨hD, hR, ⟨Tu, Ts, qI, qF, qK, hU, hSp, h1, h2, h3, h4⟩, hHR,
    fun x hHx hx oa hB hOK => hQC x hHx hx oa hB (hAdv oa hOK)⟩

private theorem res2ForAbstract_unclamp_ki_local {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO : ℕ}
    {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop}
    {q_prim : ℕ} {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {chOK : Ch → Prop}
    {advOK : QueryBudget → OracleComp (unifSpec + G) Bool → Prop}
    (hAdv : ∀ oa, advOK b oa → advOK (clampBudget b) oa)
    (h : Res2ForAbstract D_red S (clampBudget b) w n nIO (clampBudget b).q_ro
      (keyIndKindCounts (clampBudget b)) honestIn₁ honestIn₂ q_prim wire R chOK
      (advOK (clampBudget b))) :
    Res2ForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) honestIn₁ honestIn₂ q_prim wire R
      chOK (advOK b) := by
  rw [keyIndKindCounts_clampBudget] at h
  obtain ⟨hD, hR, ⟨Tu, Ts, qI, qCD, qRes, qF, qPre, qPost, hU, hSp, h1, h2, h3, h4, h5⟩, hHR, hQC⟩ := h
  rw [pqxdhRAMTimeSplit_clampBudget_ki] at hSp
  exact ⟨hD, hR, ⟨Tu, Ts, qI, qCD, qRes, qF, qPre, qPost, hU, hSp, h1, h2, h3, h4, h5⟩, hHR,
    fun x₁ x₂ hx₁ hx₂ oa hB hOK => hQC x₁ x₂ hx₁ hx₂ oa hB (hAdv oa hOK)⟩

private theorem sigAdvOf_gapSig_eq_uncapped {D_ki : ℕ} {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n q_sig q_ddh q_prim : ℕ}
    (B : BoundedAdv (KeyIndAdversary S) b) (hFitB : AllQueriesFit n B.1.run)
    {R_sig : OracleRAMTransducer}
    (hRed : RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds ![q_sig, q_ddh, q_prim]
      (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b)) :
    GapSigEufCma P P.isValidDhTriple
        (sigAdvOf w R_sig (keyIndGame S) B.1.run b.q_total q_sig q_ddh q_prim) =
      GapSigEufCma P P.isValidDhTriple
        { run := fun pk =>
            R_sig.eval w RAMMacros.none (sigWire (keyIndGame S)) (fun _ => B.1.run) pk b.q_total
          q_sig := 0, q_ddh := 0, q_prim := 0 } := by
  have hAdvBnd := keyIndBoundedAdv_advGameBounded B hFitB
  unfold GapSigEufCma gapSigEufCmaExp
  congr 1; congr 1
  refine bind_congr_of_forall_mem_support _ fun sk _ => ?_
  set pk := P.sigPkGen sk
  obtain ⟨hHonPk, hFitPk⟩ := sigPkGen_honest_and_fit hP sk
  set sigImpl : QueryImpl sigOracleSpec (StateT (List _root_.SignalPqxdh.Bytes) ProbComp) :=
    fun (.sign m) => do
      let r ← liftM sampleRandom64
      let sig := P.sigSign sk m r
      modify (m :: ·)
      return sig
  set ddhImpl : QueryImpl gapDhOracleSpec (StateT (List _root_.SignalPqxdh.Bytes) ProbComp) :=
    fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  let chalS : QueryImpl sigAndDdhSpec (StateT (List _root_.SignalPqxdh.Bytes) ProbComp) :=
    sigImpl + ddhImpl
  let chalOrig : QueryImpl (primSpec + sigAndDdhSpec)
      (StateT (List _root_.SignalPqxdh.Bytes) ProbComp) :=
    (fun q₁ => ((primBaseImpl P).liftTarget (StateT (List _root_.SignalPqxdh.Bytes) ProbComp)) (.inr q₁)) +
      chalS
  have hHonOrig : ∀ s : List _root_.SignalPqxdh.Bytes, True →
      ∀ (q : (primSpec + sigAndDdhSpec).Domain) out,
        out ∈ support ((chalOrig q).run s) →
        ShortAnsAt (primSpec + sigAndDdhSpec)
          (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q out.1 ∧ True := by
    intro s _ q out hout
    refine ⟨?_, trivial⟩
    rcases q with q₁ | (sq | ⟨X, Y, Z⟩)
    · obtain ⟨ha, -⟩ := primBaseImpl_liftTarget_inr_mem hout
      exact (shortAnsAt_sum_inl_iff primSpec sigAndDdhSpec _ _ q₁ out.1).2
        (primImpl_shortAnsAt hP hSpqr q₁ out.1 ha)
    · cases sq with | sign m =>
      change out ∈ support ((sigImpl (.sign m)).run s) at hout
      dsimp only [sigImpl] at hout
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨⟨r, _⟩, -, rfl, -⟩ := hout
      have hSL : (P.sigSign sk m r).length = 64 := sigSign_byte_len hP sk m r
      rw [shortAnsAt_sum_inr_iff]
      have hB : sigAndDdhAnsBudget =
          ansBudgetSum (W₁ := sigOracleSpec) (W₂ := gapDhOracleSpec)
            (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) := by funext x; rcases x with _ | _ <;> rfl
      rw [hB, shortAnsAt_sum_inl_iff]
      unfold ShortAnsAt
      change (BitCodec.encode (_root_.SignalPqxdh.SigQuery.sign m) ++
        BitCodec.encode (P.sigSign sk m r)).length ≤
        (BitCodec.encode (_root_.SignalPqxdh.SigQuery.sign m)).length + 2 ^ 17
      rw [List.length_append, encode_bytes_len, hSL]
      exact Nat.add_le_add_left (by decide) _
    · change out ∈ support ((ddhImpl (X, Y, Z)).run s) at hout
      dsimp only [ddhImpl] at hout
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      rw [shortAnsAt_sum_inr_iff]
      have hB : sigAndDdhAnsBudget =
          ansBudgetSum (W₁ := sigOracleSpec) (W₂ := gapDhOracleSpec)
            (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) := by funext x; rcases x with _ | _ <;> rfl
      rw [hB, shortAnsAt_sum_inr_iff]
      unfold ShortAnsAt
      change (BitCodec.encode (X, Y, Z) ++ BitCodec.encode (P.isValidDhTriple X Y Z)).length ≤
        (BitCodec.encode (X, Y, Z)).length + 2 ^ 17
      rw [List.length_append, encode_bool_len]
      exact Nat.add_le_add_left (by decide) _
  have hRunEq :
      (simulateQ (((primBaseImpl P).liftTarget (StateT (List _root_.SignalPqxdh.Bytes) ProbComp)) + chalS)
        ((sigAdvOf w R_sig (keyIndGame S) B.1.run b.q_total q_sig q_ddh q_prim).run pk)).run [] =
      (simulateQ (((primBaseImpl P).liftTarget (StateT (List _root_.SignalPqxdh.Bytes) ProbComp)) + chalS)
        (R_sig.eval w RAMMacros.none (sigWire (keyIndGame S)) (fun _ => B.1.run) pk b.q_total)).run [] := by
    dsimp only [sigAdvOf, OracleRAMTransducer.eval]
    have hBr : (sigWire (keyIndGame S)).bridge.toQueryImpl = routeUnifAssoc primSpec sigAndDdhSpec :=
      unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec
    rw [hBr]
    unfold capQ₀
    rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split]
    rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _
      (primBaseImpl_liftTarget_inl_run P) hHonOrig _
      (fun j => by
        have hQ0 := hRed.res.queryCaps pk hHonPk
          (by dsimp [sigWire, keyIndNIO]; exact le_trans hFitPk (by unfold ramWireMin; omega))
          B.1.run hAdvBnd B.2 j
        rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
        refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
        fin_cases j <;>
          (rcases t with _ | (_ | (_ | _)) <;>
            simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery,
              Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.liftChalPred,
              sigChalPreds] at ht ⊢)) [] trivial]
    rw [← simulateQ_routeUnifAssoc_split]
  dsimp only
  rw [hRunEq]

private theorem gdhAdvOf_gapDh_eq_uncapped {D_ki : ℕ} {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n q_ddh q_sig q_prim : ℕ}
    (B : BoundedAdv (KeyIndAdversary S) b) (hFitB : AllQueriesFit n B.1.run)
    {R_gdh : OracleRAMTransducer}
    (hRed : RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds ![q_ddh, q_sig, q_prim]
      (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b)) :
    GapDhWithSign P P.isValidDhTriple P.pow8
        (gdhAdvOf w R_gdh (keyIndGame S) B.1.run b.q_total q_ddh q_sig q_prim) =
      GapDhWithSign P P.isValidDhTriple P.pow8
        { run := fun U V =>
            R_gdh.eval w RAMMacros.none (gdhWire (keyIndGame S)) (fun _ => B.1.run) (U, V) b.q_total
          q_ddh := 0, q_sig := 0, q_prim := 0 } := by
  have hAdvBnd := keyIndBoundedAdv_advGameBounded B hFitB
  unfold GapDhWithSign gapDhWithSignExp
  congr 1; congr 1
  refine bind_congr_of_forall_mem_support _ fun u _ =>
    bind_congr_of_forall_mem_support _ fun v _ => ?_
  set U := P.x25519Base u
  set V := P.x25519Base v
  obtain ⟨hHonUV, hFitUV⟩ := x25519Base_pair_honest_and_fit hP u v
  set sigImpl : QueryImpl sigOracleSpec ProbComp := fun (.sign m) => do
    let r ← sampleRandom64
    return P.sigSign u m r
  set ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) =>
    pure (P.isValidDhTriple X Y Z)
  let chalImpl : QueryImpl sigAndDdhSpec ProbComp := sigImpl + ddhImpl
  have hHonOrig : ∀ q a, a ∈ support ((primImpl P + chalImpl) q) →
      ShortAnsAt (primSpec + sigAndDdhSpec)
        (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q a :=
    answersFitAt_sum (primImpl_shortAnsAt hP hSpqr)
      (sigAndDdh_stateless_shortAnsAt hP u P.isValidDhTriple)
  have hSplitEq :
      ((fun u0 => primBaseImpl P (.inl u0)) +
        ((fun q₁ => primBaseImpl P (.inr q₁)) + chalImpl)) =
      (QueryImpl.ofLift unifSpec ProbComp + (primImpl P + chalImpl)) := rfl
  have hRunEq :
      simulateQ (primBaseImpl P + chalImpl)
        ((gdhAdvOf w R_gdh (keyIndGame S) B.1.run b.q_total q_ddh q_sig q_prim).run U V) =
      simulateQ (primBaseImpl P + chalImpl)
        (R_gdh.eval w RAMMacros.none (gdhWire (keyIndGame S)) (fun _ => B.1.run) (U, V) b.q_total) := by
    dsimp only [gdhAdvOf, OracleRAMTransducer.eval]
    have hBr : (gdhWire (keyIndGame S)).bridge.toQueryImpl = routeUnifAssoc primSpec sigAndDdhSpec :=
      unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec
    rw [hBr]
    unfold capQ₀
    rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, hSplitEq]
    rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _ hHonOrig _ fun j => by
      have hQ0 := hRed.res.queryCaps (U, V) hHonUV
        (by dsimp [gdhWire, keyIndNIO]; exact le_trans hFitUV (by unfold ramWireMin; omega))
        B.1.run hAdvBnd B.2 j
      rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
      refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
      fin_cases j <;>
        (rcases t with _ | (_ | (_ | _)) <;>
          simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery,
            Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.liftChalPred,
            gdhChalPreds] at ht ⊢)]
    rw [← hSplitEq, ← simulateQ_routeUnifAssoc_split]
  dsimp only
  rw [hRunEq]

private theorem shcrAdvOf_kemShCr_eq_uncapped {D_ki : ℕ} {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n q_prim : ℕ}
    (B : BoundedAdv (KeyIndAdversary S) b) (hFitB : AllQueriesFit n B.1.run)
    {R_shcr : TwoStageRAMTransducer}
    (hRed : RAMRed2ForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      ShcrIn₁Honest ShcrIn₂Honest q_prim (shcrWire (keyIndGame S)) R_shcr
      (fun _ => True) (KeyIndAdvOK S b)) :
    KemShCr P (shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total q_prim) =
      KemShCr P
        { State := RAMTransducerMid (keyIndSpec S) Bool R_shcr.r
          choosePk := fun pk sk =>
            R_shcr.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => B.1.run)
              (pk, sk) b.q_total
          findCollision := fun mid ss ct =>
            R_shcr.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid (ss, ct) b.q_total
          q_prim := 0 } := by
  have hAdvBnd := keyIndBoundedAdv_advGameBounded B hFitB
  let shcr0 := shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total q_prim
  let shcrUncap : KemShCrAdv :=
    { State := RAMTransducerMid (keyIndSpec S) Bool R_shcr.r
      choosePk := fun pk sk =>
        R_shcr.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => B.1.run)
          (pk, sk) b.q_total
      findCollision := fun mid ss ct =>
        R_shcr.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid (ss, ct) b.q_total
      q_prim := 0 }
  refine kemShCr_eq_of_primBaseImpl_coup P shcr0 shcrUncap (fun _ m₁ m₂ => m₁ = m₂) ?_ ?_
  · intro pk sk hks
    obtain ⟨_, hFitPS⟩ := shcrKeyPair_honest_and_fit hP hks
    have hDummy2 : (BitCodec.encode (([] : _root_.SignalPqxdh.Bytes),
        ([] : _root_.SignalPqxdh.Bytes))).length ≤ keyIndNIO n := by
      have hE : (BitCodec.encode (([] : _root_.SignalPqxdh.Bytes),
          ([] : _root_.SignalPqxdh.Bytes))).length = 2 := by decide
      rw [hE]; dsimp [keyIndNIO]; omega
    have hQAll := hRed.res.queryCaps (pk, sk)
      (([] : _root_.SignalPqxdh.Bytes), ([] : _root_.SignalPqxdh.Bytes))
      (by dsimp [shcrWire, keyIndNIO]; exact le_trans hFitPS (by unfold ramWireMin; omega))
      hDummy2 B.1.run hAdvBnd B.2
    rw [pqPrimAnsBudget_eq_primAnsBudget, simulateQ_bind] at hQAll
    have hQ1 := isQueryBoundP_of_bind_left _ _ _ hQAll
    dsimp only [shcr0, shcrAdvOf, TwoStageRAMTransducer.eval1]
    have hBr : (shcrWire (keyIndGame S)).bridge₁ = MainSecurity.unifBridge primSpec := rfl
    rw [hBr, simulateQ_unifBridge_toQueryImpl]
    unfold capQ₀
    have hBaseEq : primBaseImpl P = QueryImpl.ofLift unifSpec ProbComp + primImpl P := rfl
    rw [hBaseEq, simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (primImpl_shortAnsAt hP hSpqr) _
      fun j => by
        fin_cases j
        refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ1
        cases t <;> simp [isPrimQuery₀] at ht ⊢]
    dsimp only [shcrUncap]
    let M := simulateQ (QueryImpl.ofLift unifSpec ProbComp + primImpl P)
      (R_shcr.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => B.1.run)
        (pk, sk) b.q_total)
    exact ⟨(fun a => (a, a)) <$> M, by simp [Functor.map_map, M], by simp [Functor.map_map, M],
      by intro p hp; rw [support_map, Set.mem_image] at hp; obtain ⟨a, -, rfl⟩ := hp; exact ⟨rfl, rfl⟩⟩
  · intro pk sk pk' st₁ st₂ r ss ct hks hMem₂ hStEq _ hEnc
    subst hStEq
    obtain ⟨_, hFitPS⟩ := shcrKeyPair_honest_and_fit hP hks
    obtain ⟨_, hFitSC⟩ := shcrEncaps_honest_and_fit hP hEnc
    have hQAll := hRed.res.queryCaps (pk, sk) (ss, ct)
      (by dsimp [shcrWire, keyIndNIO]; exact le_trans hFitPS (by unfold ramWireMin; omega))
      (by dsimp [shcrWire, keyIndNIO]; exact le_trans hFitSC (by unfold ramWireMin; omega))
      B.1.run hAdvBnd B.2
    rw [pqPrimAnsBudget_eq_primAnsBudget, simulateQ_bind] at hQAll
    have hMemAns : (pk', st₁) ∈ supportAnsAt (spec := primSpec) primAnsBudget
        (R_shcr.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => B.1.run)
          (pk, sk) b.q_total) := by
      have hBaseEq : primBaseImpl P = QueryImpl.ofLift unifSpec ProbComp + primImpl P := rfl
      rw [hBaseEq, ← simulateQ_evalHonestProb_restrictHonest (primImpl P)
        (primImpl_shortAnsAt hP hSpqr)] at hMem₂
      have hSub := support_simulateQ_subset
        (evalHonestProb (primImpl P) (primImpl_shortAnsAt hP hSpqr)) _ hMem₂
      have hRestEq : Computational.Proofs.WordRAM.Link.TransducerLink1.restrictHonest
            (ShortAnsAt primSpec primAnsBudget) =
          restrictAnsAt (spec := primSpec) primAnsBudget := by
        funext t; cases t <;> rfl
      rwa [hRestEq] at hSub
    have hQ2 := isQueryBoundP_of_bind_right_mem_support _ _ _ hMemAns hQAll
    dsimp only [shcr0, shcrAdvOf, TwoStageRAMTransducer.eval2]
    have hBr : (shcrWire (keyIndGame S)).bridge₂ = MainSecurity.unifBridge primSpec := rfl
    rw [hBr, simulateQ_unifBridge_toQueryImpl]
    unfold capQ₀
    have hBaseEq : primBaseImpl P = QueryImpl.ofLift unifSpec ProbComp + primImpl P := rfl
    rw [hBaseEq, simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (primImpl_shortAnsAt hP hSpqr) _
      fun j => by
        fin_cases j
        refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ2
        cases t <;> simp [isPrimQuery₀] at ht ⊢]

end Helpers

/-! ## §2. `df ≤ 9` / `df ≤ 8` + `kiGameQueryGlue` Time-Slack Lemmas -/

section TimeSlack

private theorem kiGlue_bounds (b : QueryBudget) (w n : ℕ) (hw : RAMWordWindow w) :
    n + 21 * w + 60 ≤ keyIndNIO n + 1 ∧
    b.q_total * (n + 21 * w + 60) ≤ (b.q_total + 1) * (keyIndNIO n + 1) ∧
    (keyIndKindCounts b 0 + keyIndKindCounts b 1) * (n + 21 * w + 60) ≤
      2 * ((b.q_total + 1) * (keyIndNIO n + 1)) ∧
    b.q_total * kiGameQueryGlue w 7 n ≤ 26 * ((b.q_total + 1) * (keyIndNIO n + 1)) := by
  have ⟨hw64, hw192⟩ := hw
  have hIO : n + 2 ^ 18 = keyIndNIO n := rfl
  have hQ0Le : keyIndKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have hQ1Le : keyIndKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  have hGlue1 : n + 21 * w + 60 ≤ keyIndNIO n + 1 := by omega
  have hKiGlue : kiGameQueryGlue w 7 n ≤ 26 * (keyIndNIO n + 1) := by unfold kiGameQueryGlue; omega
  refine ⟨hGlue1,
    le_trans (Nat.mul_le_mul_left _ hGlue1) (Nat.mul_le_mul_right _ (Nat.le_succ _)),
    le_trans (Nat.mul_le_mul (show keyIndKindCounts b 0 + keyIndKindCounts b 1 ≤ 2 * b.q_total by omega) hGlue1) (by
      rw [show 2 * b.q_total * (keyIndNIO n + 1) = 2 * (b.q_total * (keyIndNIO n + 1)) by ring]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_succ _))),
    le_trans (Nat.mul_le_mul_left _ hKiGlue) (by
      rw [show b.q_total * (26 * (keyIndNIO n + 1)) = 26 * (b.q_total * (keyIndNIO n + 1)) by ring]
      exact Nat.mul_le_mul_left 26 (Nat.mul_le_mul_right _ (Nat.le_succ _)))⟩

private theorem kiTimeReq_of_unif_split (S : Setup) (b : QueryBudget) (n T_ki req A B C : ℕ)
    (hU : 8 * req ≤ 96 * T_ki + A * pqxdhRAMTime S b (keyIndNIO n) +
      B * ((b.q_total + 1) * (keyIndNIO n + 1)) + C)
    (hS : 8 * req ≤ 96 * T_ki + A * pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) +
      B * ((b.q_total + 1) * (keyIndNIO n + 1)) + C)
    (hA : A ≤ 171) (hBC : B ≤ 912 ∧ C ≤ 352 * ramWireMin + 13000) :
    req ≤ 4 * (3 * pqxdhTimeH S b b.q_ro T_ki (keyIndNIO n)) := by
  have hIO : n + 2 ^ 18 = keyIndNIO n := rfl
  set c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro)
  have hMinRT : 8 * req ≤ 96 * T_ki + A * ramTime c b.q_total (keyIndNIO n) +
      B * ((b.q_total + 1) * (keyIndNIO n + 1)) + C := by
    by_cases hC : stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro
    · rw [show c = stepCostBudgetRAM S b from Nat.min_eq_left hC]; exact hU
    · rw [show c = stepCostBudgetSplitRAM S b b.q_ro from Nat.min_eq_right (le_of_not_ge hC)]; exact hS
  have hAM := Nat.mul_le_mul_right (ramTime c b.q_total (keyIndNIO n)) hA
  have hBM := Nat.mul_le_mul_right ((b.q_total + 1) * (keyIndNIO n + 1)) hBC.1
  have hMulNIO : 2 ^ 18 + 1 ≤ (b.q_total + 1) * (keyIndNIO n + 1) := by
    calc 2 ^ 18 + 1 ≤ keyIndNIO n + 1 := by omega
      _ = 1 * (keyIndNIO n + 1) := by ring
      _ ≤ (b.q_total + 1) * (keyIndNIO n + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
  unfold pqxdhTimeH linkOverhead
  rw [show min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro) = c from rfl]
  have hRW : ramWireMin = 2 ^ 16 := rfl
  dsimp only at hMinRT hAM hBM ⊢; omega

private theorem kiTimeReq_of_phase (S : Setup) (b : QueryBudget) (w n df T_ki subTimeBudget : ℕ)
    (T_u T_s qA qB tA tB tStep tK0 tK1 : ℕ) (qK : Fin 2 → ℕ) (gMul dfCap c0 : ℕ)
    (hw : RAMWordWindow w) (hdf : 270 + 8 * df ≤ dfCap) (hgMul : gMul ≤ 5) (hDfCap : dfCap ≤ 342)
    (hc0 : c0 ≤ 1110000) (hSubT : subTimeBudget ≤ 3 * T_ki + b.q_total * kiGameQueryGlue w 7 n + 300)
    (hTu : 2 * T_u + 16 * (qA + b.q_total * max (qK 0) (qK 1) + qB) + 64 ≤
      pqxdhRAMTime S b (keyIndNIO n))
    (hTs : 2 * T_s + 16 * (qA + keyIndKindCounts b 0 * qK 0 + keyIndKindCounts b 1 * qK 1 + qB) + 64 ≤
      pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n))
    (hUnif : tA + b.q_total * tStep + tB ≤ T_u)
    (hSplit : tA + (keyIndKindCounts b 0 * tK0 + keyIndKindCounts b 1 * tK1) + tB ≤ T_s) :
    4 * subTimeBudget + 39 * tA + (270 + 8 * df) * qA + 39 * tB + (270 + 8 * df) * qB +
      min (b.q_total * (gMul * (n + 21 * w + 60) + 39 * tStep + (270 + 8 * df) * max (qK 0) (qK 1)))
        (keyIndKindCounts b 0 * (gMul * (n + 21 * w + 60) + 39 * tK0 + (270 + 8 * df) * qK 0) +
         keyIndKindCounts b 1 * (gMul * (n + 21 * w + 60) + 39 * tK1 + (270 + 8 * df) * qK 1)) +
      c0 ≤ 4 * (3 * pqxdhTimeH S b b.q_ro T_ki (keyIndNIO n)) := by
  obtain ⟨_, hGlueQ, hGlueK, hSubGlue⟩ := kiGlue_bounds b w n hw
  refine kiTimeReq_of_unif_split S b n T_ki _ 171 912 (352 * ramWireMin + 13000) ?_ ?_ le_rfl ⟨le_rfl, le_rfl⟩
  · have hMin := Nat.min_le_left
      (b.q_total * (gMul * (n + 21 * w + 60) + 39 * tStep + (270 + 8 * df) * max (qK 0) (qK 1)))
      (keyIndKindCounts b 0 * (gMul * (n + 21 * w + 60) + 39 * tK0 + (270 + 8 * df) * qK 0) +
       keyIndKindCounts b 1 * (gMul * (n + 21 * w + 60) + 39 * tK1 + (270 + 8 * df) * qK 1))
    have hExp : b.q_total * (gMul * (n + 21 * w + 60) + 39 * tStep + (270 + 8 * df) * max (qK 0) (qK 1)) =
        gMul * (b.q_total * (n + 21 * w + 60)) + 39 * (b.q_total * tStep) +
        (270 + 8 * df) * (b.q_total * max (qK 0) (qK 1)) := by ring
    have hGM := Nat.mul_le_mul_right (b.q_total * (n + 21 * w + 60)) hgMul
    have hDfMul := Nat.mul_le_mul_right (qA + b.q_total * max (qK 0) (qK 1) + qB) (show 270 + 8 * df ≤ 342 by omega)
    have hQDist : (270 + 8 * df) * qA + (270 + 8 * df) * (b.q_total * max (qK 0) (qK 1)) +
        (270 + 8 * df) * qB = (270 + 8 * df) * (qA + b.q_total * max (qK 0) (qK 1) + qB) := by ring
    have hRW : ramWireMin = 65536 := rfl
    omega
  · have hMin := Nat.min_le_right
      (b.q_total * (gMul * (n + 21 * w + 60) + 39 * tStep + (270 + 8 * df) * max (qK 0) (qK 1)))
      (keyIndKindCounts b 0 * (gMul * (n + 21 * w + 60) + 39 * tK0 + (270 + 8 * df) * qK 0) +
       keyIndKindCounts b 1 * (gMul * (n + 21 * w + 60) + 39 * tK1 + (270 + 8 * df) * qK 1))
    have hExp : keyIndKindCounts b 0 * (gMul * (n + 21 * w + 60) + 39 * tK0 + (270 + 8 * df) * qK 0) +
        keyIndKindCounts b 1 * (gMul * (n + 21 * w + 60) + 39 * tK1 + (270 + 8 * df) * qK 1) =
        gMul * ((keyIndKindCounts b 0 + keyIndKindCounts b 1) * (n + 21 * w + 60)) +
        39 * (keyIndKindCounts b 0 * tK0 + keyIndKindCounts b 1 * tK1) +
        (270 + 8 * df) * (keyIndKindCounts b 0 * qK 0 + keyIndKindCounts b 1 * qK 1) := by ring
    have hGM := Nat.mul_le_mul_right ((keyIndKindCounts b 0 + keyIndKindCounts b 1) * (n + 21 * w + 60)) hgMul
    have hDfMul := Nat.mul_le_mul_right (qA + keyIndKindCounts b 0 * qK 0 +
        keyIndKindCounts b 1 * qK 1 + qB) (show 270 + 8 * df ≤ 342 by omega)
    have hQDist : (270 + 8 * df) * qA +
        (270 + 8 * df) * (keyIndKindCounts b 0 * qK 0 + keyIndKindCounts b 1 * qK 1) +
        (270 + 8 * df) * qB = (270 + 8 * df) * (qA + keyIndKindCounts b 0 * qK 0 +
          keyIndKindCounts b 1 * qK 1 + qB) := by ring
    have hRW : ramWireMin = 65536 := rfl
    omega

/-- Arithmetic time-fit lemma: for `df ≤ 9` (up to `512` static `.query` sites per phase, covering
`KeyInd.sig` `≤ 268` and `KeyInd.gdh` `≤ 280`) and
`subTimeBudget ≤ 3 * T_ki + b.q_total * kiGameQueryGlue w 7 n + 300`, `ki1TimeReq4` fits cleanly
inside `4 * (3 * pqxdhTimeH S b b.q_ro T_ki (keyIndNIO n))`! -/
theorem ki1TimeReq4_le_pqxdhTimeH_df9_glue (S : Setup) (b : QueryBudget) (w n df T_ki subTimeBudget : ℕ)
    (R : OracleRAMTransducer) (T_u T_s qInit qFin : ℕ) (qKind : Fin 2 → ℕ)
    (hw : RAMWordWindow w) (hdf : df ≤ 9)
    (hSubT : subTimeBudget ≤ 3 * T_ki + b.q_total * kiGameQueryGlue w 7 n + 300)
    (hTu : 2 * T_u + 16 * (qInit + b.q_total * max (qKind 0) (qKind 1) + qFin) + 64 ≤
      pqxdhRAMTime S b (keyIndNIO n))
    (hTs : 2 * T_s + 16 * (qInit + keyIndKindCounts b 0 * qKind 0 +
        keyIndKindCounts b 1 * qKind 1 + qFin) + 64 ≤
      pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n))
    (hTUnif : R.tInit + b.q_total * R.tStep + R.tFin ≤ T_u)
    (hKindB : MainSecurity.RAMKindBudget R w n 2 (keyIndKindCounts b) T_s) :
    ki1TimeReq4 w n df b.q_total (keyIndKindCounts b) R qInit qFin qKind subTimeBudget ≤
      4 * (3 * pqxdhTimeH S b b.q_ro T_ki (keyIndNIO n)) := by
  have ⟨hw64, _⟩ := hw
  have hWMin : wordsFor w ramWireMin ≤ 1025 := by
    unfold wordsFor ramWireMin; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_le_of_le_mul (by omega)
  have hKindSum : R.tInit + (keyIndKindCounts b 0 * (R.tStepK.getD 0 0 + ramKindIO w n) +
      keyIndKindCounts b 1 * (R.tStepK.getD 1 0 + ramKindIO w n)) + R.tFin ≤ T_s := by
    have h := hKindB.2; simp only [Fin.sum_univ_two] at h; exact h
  have hPh := kiTimeReq_of_phase S b w n df T_ki subTimeBudget T_u T_s qInit qFin R.tInit R.tFin
    R.tStep (R.tStepK.getD 0 0 + ramKindIO w n) (R.tStepK.getD 1 0 + ramKindIO w n) qKind 4 342 50000
    hw (by omega) (by decide) le_rfl (by decide) hSubT hTu hTs hTUnif hKindSum
  refine le_trans ?_ hPh
  unfold ki1TimeReq4 ki1PerUnif4 ki1PerK4; dsimp only [Fin.val_zero, Fin.val_one]; omega

/-- Stage-1 `df ≤ 8` + `kiGameQueryGlue` time-fit lemma for 2-stage `KeyInd.shcr` (`≤ 172` query
sites/phase). -/
theorem ki2Stage1TimeReq4_le_pqxdhTimeH_df8_glue (S : Setup) (b : QueryBudget)
    (w n df T_ki subTimeBudget : ℕ)
    (R : TwoStageRAMTransducer) (T_u T_s qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (hw : RAMWordWindow w) (hdf : df ≤ 8)
    (hSubT : subTimeBudget ≤ 3 * T_ki + b.q_total * kiGameQueryGlue w 7 n + 300)
    (hTu : 2 * T_u + 16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
      pqxdhRAMTime S b (keyIndNIO n))
    (hTs : 2 * T_s + 16 * (qInit + keyIndKindCounts b 0 * max (qPreK 0) (qPostK 0) +
        keyIndKindCounts b 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
      pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n))
    (hTUnif : RAMTwoStageTotalTime R b.q_total T_u)
    (hKindB : MainSecurity.RAMKindBudget2 R w n 2 (keyIndKindCounts b) T_s) :
    ki2Stage1TimeReq4 w n df b.q_total (keyIndKindCounts b) R qInit qCD qPreK subTimeBudget ≤
      4 * (3 * pqxdhTimeH S b b.q_ro T_ki (keyIndNIO n)) := by
  have ⟨hw64, _⟩ := hw
  have hWMin : wordsFor w ramWireMin ≤ 1025 := by
    unfold wordsFor ramWireMin; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_le_of_le_mul (by omega)
  have hUnifPre : R.tInit + b.q_total * R.tPre + R.tCD ≤ T_u := by
    unfold RAMTwoStageTotalTime at hTUnif
    have := Nat.mul_le_mul_left b.q_total (le_max_left R.tPre R.tPost); omega
  have hSplitPre : R.tInit + (keyIndKindCounts b 0 * (R.tPreK.getD 0 0 + ramKindIO w n) +
      keyIndKindCounts b 1 * (R.tPreK.getD 1 0 + ramKindIO w n)) + R.tCD ≤ T_s := by
    have h := hKindB.2.2; simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at h
    have := Nat.mul_le_mul_left (keyIndKindCounts b 0) (Nat.add_le_add_right (le_max_left (R.tPreK.getD 0 0) (R.tPostK.getD 0 0)) (ramKindIO w n))
    have := Nat.mul_le_mul_left (keyIndKindCounts b 1) (Nat.add_le_add_right (le_max_left (R.tPreK.getD 1 0) (R.tPostK.getD 1 0)) (ramKindIO w n))
    omega
  have hQ0M := Nat.mul_le_mul_left (keyIndKindCounts b 0) (le_max_left (qPreK 0) (qPostK 0))
  have hQ1M := Nat.mul_le_mul_left (keyIndKindCounts b 1) (le_max_left (qPreK 1) (qPostK 1))
  have hPh := kiTimeReq_of_phase S b w n df T_ki subTimeBudget T_u T_s qInit qCD R.tInit R.tCD
    R.tPre (R.tPreK.getD 0 0 + ramKindIO w n) (R.tPreK.getD 1 0 + ramKindIO w n) qPreK 5 334 90000
    hw (by omega) le_rfl (by decide) (by decide) hSubT (by omega) (by omega) hUnifPre hSplitPre
  refine le_trans ?_ hPh
  unfold ki2Stage1TimeReq4 ki2PerPreUnif4 ki2PerPreK4; dsimp only [Fin.val_zero, Fin.val_one]; omega

/-- Stage-2 `df ≤ 8` + `kiGameQueryGlue` time-fit lemma for 2-stage `KeyInd.shcr` (`≤ 168` query
sites/phase). -/
theorem ki2Stage2TimeReq4_le_pqxdhTimeH_df8_glue (S : Setup) (b : QueryBudget)
    (w n df T_ki subTimeBudget : ℕ)
    (R : TwoStageRAMTransducer) (T_u T_s qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (hw : RAMWordWindow w) (hdf : df ≤ 8)
    (hSubT : subTimeBudget ≤ 3 * T_ki + b.q_total * kiGameQueryGlue w 7 n + 300)
    (hTu : 2 * T_u + 16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
      pqxdhRAMTime S b (keyIndNIO n))
    (hTs : 2 * T_s + 16 * (qInit + keyIndKindCounts b 0 * max (qPreK 0) (qPostK 0) +
        keyIndKindCounts b 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
      pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n))
    (hTUnif : RAMTwoStageTotalTime R b.q_total T_u)
    (hKindB : MainSecurity.RAMKindBudget2 R w n 2 (keyIndKindCounts b) T_s) :
    ki2Stage2TimeReq4 w n df b.q_total (keyIndKindCounts b) R qRes qFin qPostK subTimeBudget ≤
      4 * (3 * pqxdhTimeH S b b.q_ro T_ki (keyIndNIO n)) := by
  have ⟨hw64, _⟩ := hw
  have hWMin : wordsFor w ramWireMin ≤ 1025 := by
    unfold wordsFor ramWireMin; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_le_of_le_mul (by omega)
  have hUnifPost : R.tRes + b.q_total * R.tPost + R.tFin ≤ T_u := by
    unfold RAMTwoStageTotalTime at hTUnif
    have := Nat.mul_le_mul_left b.q_total (le_max_right R.tPre R.tPost); omega
  have hSplitPost : R.tRes + (keyIndKindCounts b 0 * (R.tPostK.getD 0 0 + ramKindIO w n) +
      keyIndKindCounts b 1 * (R.tPostK.getD 1 0 + ramKindIO w n)) + R.tFin ≤ T_s := by
    have h := hKindB.2.2; simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at h
    have := Nat.mul_le_mul_left (keyIndKindCounts b 0) (Nat.add_le_add_right (le_max_right (R.tPreK.getD 0 0) (R.tPostK.getD 0 0)) (ramKindIO w n))
    have := Nat.mul_le_mul_left (keyIndKindCounts b 1) (Nat.add_le_add_right (le_max_right (R.tPreK.getD 1 0) (R.tPostK.getD 1 0)) (ramKindIO w n))
    omega
  have hQ0M := Nat.mul_le_mul_left (keyIndKindCounts b 0) (le_max_right (qPreK 0) (qPostK 0))
  have hQ1M := Nat.mul_le_mul_left (keyIndKindCounts b 1) (le_max_right (qPreK 1) (qPostK 1))
  have hPh := kiTimeReq_of_phase S b w n df T_ki subTimeBudget T_u T_s qRes qFin R.tRes R.tFin
    R.tPost (R.tPostK.getD 0 0 + ramKindIO w n) (R.tPostK.getD 1 0 + ramKindIO w n) qPostK 4 334 140000
    hw (by omega) (by decide) (by decide) (by decide) hSubT (by omega) (by omega) hUnifPost hSplitPost
  refine le_trans ?_ hPh
  unfold ki2Stage2TimeReq4 ki2PerPostUnif4 ki2PerPostK4; dsimp only [Fin.val_zero, Fin.val_one]; omega

end TimeSlack

/-! ## §3. Shared Depth-Parametric Clause-2 Flat-Link Closer (`flatLink_clause2_of_kiInner`) -/

section SharedCloser

private theorem min_le_addr_of_bud_flat {Tu Ts Qu Qs RtU RtS Addr : ℕ}
    (hTu : 2 * Tu + 16 * Qu + 64 ≤ RtU)
    (hTs : 2 * Ts + 16 * Qs + 64 ≤ RtS)
    (hRt : min RtU RtS ≤ Addr) :
    min Tu Ts ≤ Addr := by
  have h2 : 2 * min Tu Ts ≤ Addr :=
    le_trans (le_min
      (le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _))
        (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ 64) hTu)))
      (le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _))
        (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ 64) hTs)))) hRt
  omega

private theorem fits_of_q_le_min_addr_flat {w Q RtU RtS Addr : ℕ}
    (hQ : 16 * Q + 64 ≤ min RtU RtS) (hRt : min RtU RtS ≤ Addr)
    (hAddr : Addr ≤ bankSz w) (hPow : 16 * bankSz w = 2 ^ w) :
    Fits w Q := by
  have h1 : 16 * Q + 64 ≤ bankSz w := le_trans (le_trans hQ hRt) hAddr
  unfold Fits; omega

private theorem fits_min_add_of_q_cExec_flat {w A Q cExec RtU RtS Addr : ℕ}
    (hQ : 16 * Q + 64 ≤ min RtU RtS) (hRt : min RtU RtS ≤ Addr)
    (hAddr : Addr ≤ bankSz w) (hCExec : cExec ≤ bankSz w) (hPow : 16 * bankSz w = 2 ^ w) :
    Fits w (min A Q + cExec) := by
  have h1 : 16 * Q + 64 ≤ bankSz w := le_trans (le_trans hQ hRt) hAddr
  have h2 : min A Q ≤ Q := Nat.min_le_right _ _
  unfold Fits; omega

private theorem step1_le_min_flat {R : OracleRAMTransducer} {w n Tu Ts : ℕ}
    {counts : Fin 2 → ℕ}
    (hTStep : R.tStep ≤ Tu)
    (hKind : MainSecurity.RAMKindBudget R w n 2 counts Ts)
    (k : Fin 2) (hk : 0 < counts k) :
    min R.tStep (R.tStepK.getD k.val 0 + ramKindIO w n) ≤ min Tu Ts := by
  refine le_min (le_trans (Nat.min_le_left _ _) hTStep) (le_trans (Nat.min_le_right _ _) ?_)
  have hSum := hKind.2
  rw [Fin.sum_univ_two] at hSum
  simp only [Fin.val_zero, Fin.val_one] at hSum
  have h1 : R.tStepK.getD k.val 0 + ramKindIO w n ≤
      counts k * (R.tStepK.getD k.val 0 + ramKindIO w n) :=
    Nat.le_mul_of_pos_left _ hk
  rcases k with ⟨_ | ⟨_ | _⟩, hkLt⟩
  · have h0 : (⟨0, hkLt⟩ : Fin 2) = 0 := rfl; rw [h0] at h1 ⊢; dsimp only [Fin.val_zero] at h1 ⊢; omega
  · have h1' : (⟨0 + 1, hkLt⟩ : Fin 2) = 1 := rfl; rw [h1'] at h1 ⊢; dsimp only [Fin.val_one] at h1 ⊢; omega
  · omega

private theorem step2Pre_le_min_flat {R : TwoStageRAMTransducer} {w n Tu Ts : ℕ}
    {counts : Fin 2 → ℕ}
    (hTPre : R.tPre ≤ Tu)
    (hKind : MainSecurity.RAMKindBudget2 R w n 2 counts Ts)
    (k : Fin 2) (hk : 0 < counts k) :
    min R.tPre (R.tPreK.getD k.val 0 + ramKindIO w n) ≤ min Tu Ts := by
  refine le_min (le_trans (Nat.min_le_left _ _) hTPre) (le_trans (Nat.min_le_right _ _) ?_)
  have hSum := hKind.2.2
  rw [Fin.sum_univ_two] at hSum
  simp only [Fin.val_zero, Fin.val_one] at hSum
  have h1 : R.tPreK.getD k.val 0 + ramKindIO w n ≤
      counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w n) :=
    le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) _) (Nat.le_mul_of_pos_left _ hk)
  rcases k with ⟨_ | ⟨_ | _⟩, hkLt⟩
  · have h0 : (⟨0, hkLt⟩ : Fin 2) = 0 := rfl; rw [h0] at h1 ⊢; dsimp only [Fin.val_zero] at h1 ⊢; omega
  · have h1' : (⟨0 + 1, hkLt⟩ : Fin 2) = 1 := rfl; rw [h1'] at h1 ⊢; dsimp only [Fin.val_one] at h1 ⊢; omega
  · omega

private theorem step2Post_le_min_flat {R : TwoStageRAMTransducer} {w n Tu Ts : ℕ}
    {counts : Fin 2 → ℕ}
    (hTPost : R.tPost ≤ Tu)
    (hKind : MainSecurity.RAMKindBudget2 R w n 2 counts Ts)
    (k : Fin 2) (hk : 0 < counts k) :
    min R.tPost (R.tPostK.getD k.val 0 + ramKindIO w n) ≤ min Tu Ts := by
  refine le_min (le_trans (Nat.min_le_left _ _) hTPost) (le_trans (Nat.min_le_right _ _) ?_)
  have hSum := hKind.2.2
  rw [Fin.sum_univ_two] at hSum
  simp only [Fin.val_zero, Fin.val_one] at hSum
  have h1 : R.tPostK.getD k.val 0 + ramKindIO w n ≤
      counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w n) :=
    le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) _) (Nat.le_mul_of_pos_left _ hk)
  rcases k with ⟨_ | ⟨_ | _⟩, hkLt⟩
  · have h0 : (⟨0, hkLt⟩ : Fin 2) = 0 := rfl; rw [h0] at h1 ⊢; dsimp only [Fin.val_zero] at h1 ⊢; omega
  · have h1' : (⟨0 + 1, hkLt⟩ : Fin 2) = 1 := rfl; rw [h1'] at h1 ⊢; dsimp only [Fin.val_one] at h1 ⊢; omega
  · omega

set_option maxHeartbeats 600000 in
/-- Shared flat-link Clause-2 closer (used at `j = 1` for Model 2-stage and `j = 2` for CLI
3-stage!): given a `PE`-polymorphic `KiInnerSub` pair `(sub_sigDdh, sub_shcr)` sharing the same
computation `g_kind`, instantiates the 3 concrete PQXDH `KeyInd` reductions (`CanonKiHeadlineClosed`)
with `Q_exec`-clamped caps, `df ≤ 9` / `df ≤ 8` time slack, and `RelocTight` description bounds,
returning both the 3 individual primitive witnesses and the combined `pqxdhKeyIndMPrimInSecBoundδ`! -/
private theorem flatLink_clause2_of_kiInner {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hS : SetupFits32 S)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect MP.P δ_kem)
    {b_ki : QueryBudget} {w n T_ki_addr T_sub cAdvK cExec : ℕ}
    (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hWPq : RAMWidthOK w (16 * pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n)) (keyIndNIO n))
    (hcExec : cExec ≤ cAdvK) (hCExecBank : cExec ≤ bankSz w)
    {r_A slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7) (G_geom : BankGeom w slotWords)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords)
    (hSlotN : wordsFor w n ≤ slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    (g_kind : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (codeB bitsB callB : ℕ) (hCallBLe6 : callB ≤ 6)
    (hCodeSmall : codeB + 25000000 < immCapC)
    (hQB : QueryBounded (⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩ :
      KeyIndAdversary S) b_ki)
    (hFit : AllQueriesFit n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind))
    (hMPrimQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n))) g_kind)
      (fun q => q matches .inr (.inl _)) cExec)
    (sub_sigDdh : KiInnerSub (kiPrimEnv_sigDdh ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hCompSD : sub_sigDdh.comp () = g_kind) (hAInSD : sub_sigDdh.aInLen = 0)
    (hCallSD : sub_sigDdh.numCallers = callB) (hCodeSD : sub_sigDdh.codeLen ≤ codeB)
    (hBitsSD : natFieldBits r_A + sub_sigDdh.instrBitsBound ≤ bitsB)
    (hTimeSD : sub_sigDdh.timeBudget ≤ 3 * T_sub + b_ki.q_total * kiGameQueryGlue w 7 n + 300)
    (sub_shcr : KiInnerSub (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hCompSC : sub_shcr.comp () = g_kind) (hAInSC : sub_shcr.aInLen = 0)
    (hCallSC : sub_shcr.numCallers = callB) (hCodeSC : sub_shcr.codeLen ≤ codeB)
    (hBitsSC : natFieldBits r_A + sub_shcr.instrBitsBound ≤ bitsB)
    (hTimeSC : sub_shcr.timeBudget ≤ 3 * T_sub + b_ki.q_total * kiGameQueryGlue w 7 n + 300)
    (oa_target : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hAdvEq : KeyInd1KeyRoAdvantage S MP.P
        ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩ =
      KeyInd1KeyRoAdvantage S MP.P ⟨oa_target⟩) :
    let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_sub (keyIndNIO n)
    let D_sig := bitsB + 431046558 + 1000 * callB + 430000
    let D_gdh := bitsB + 446729094 + 1000 * callB + 430000
    let D_shcr := 2 * bitsB + 541887868 + 2000 * callB + 900000
    (∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
        sigNat.q_ddh ≤ gdhQueryBudget S b_ki ∧
        sigNat.q_prim ≤ gdhPrimQueryBudget S b_ki + cAdvK) ∧
      GapSigMPrimRAMWithin ℓ Pt MP.sP w T_prim D_sig cAdvK sigNat) ∧
    (∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ gdhQueryBudget S b_ki ∧
        gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
        gdhNat.q_prim ≤ gdhPrimQueryBudget S b_ki + cAdvK) ∧
      GapDhMPrimRAMWithin ℓ Pt MP.sP w T_prim D_gdh cAdvK gdhNat) ∧
    (∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b_ki + cAdvK) ∧
      KemShCrMPrimRAMWithin ℓ Pt MP.sP w (2 * T_prim) D_shcr cAdvK shcrNat) ∧
    ∀ D_prim : ℕ, D_sig ≤ D_prim → D_gdh ≤ D_prim → D_shcr ≤ D_prim →
      KeyInd1KeyRoAdvantage S MP.P ⟨oa_target⟩ ≤
        pqxdhKeyIndMPrimInSecBoundδ ℓ Pt S MP b_ki δ_kem w T_prim D_prim cAdvK := by
  intro T_prim D_sig D_gdh D_shcr
  have ⟨hw64, hw192⟩ := hWin
  have hPow := G_geom.pow_eq
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hBank60 : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by omega)
  have hSide : UnboundedSide S b_ki w n :=
    unboundedSide_of_pqxdhAddrBudget hS hWin hnMin hnMax hWPq
  have hSideC := unboundedSide_clampBudget hSide
  have hbC := keyIndBudgetClamped_clampBudget b_ki
  let H := (keyIndCanonExecHypsT_closed S).toPhaseHyps
  let reds := keyIndPqMFRedsTOf S (clampBudget b_ki) hSideC.1.1 n (H.fuels (clampBudget b_ki) w n)
  let R_sig := reds.sig
  let R_gdh := reds.gdh
  let R_shcr := reds.shcr
  have hSigStats := keyInd_sig_relocBitsTight_le hSideC (H.fuels (clampBudget b_ki) w n)
  have hGdhStats := keyInd_gdh_relocBitsTight_le hSideC (H.fuels (clampBudget b_ki) w n)
  have hShcrStats := keyInd_shcr_relocBitsTight_le hSideC (H.fuels (clampBudget b_ki) w n)
  -- Width arithmetic from `hWPq`
  have hWVal := ramWidthOK_lt_two_pow hWPq
  have hAddrBank : pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) ≤ bankSz w := by
    have : 16 * pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) <
        (16 * pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) + keyIndNIO n + 1) * (w + 1) :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hWAddr : w * pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) + 1 < 2 ^ w := by
    have h1 : w * pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) + 1 ≤
        (16 * pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) + keyIndNIO n + 1) * (w + 1) := by
      have : pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) * w + 1 ≤
          (16 * pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) + keyIndNIO n + 1) * (w + 1) := by
        calc pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) * w + 1
            ≤ pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) * (w + 1) + (w + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
          _ = (pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) + 1) * (w + 1) := by ring
          _ ≤ (16 * pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) + keyIndNIO n + 1) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm] at this; exact this
    omega
  have hRtLeAddr :
      min (pqxdhRAMTime S b_ki (keyIndNIO n)) (pqxdhRAMTimeSplit S b_ki b_ki.q_ro (keyIndNIO n)) ≤
      pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhRAMTimeMin_le_addrBudget
      S b_ki (Nat.le_add_right b_ki.q_ro b_ki.q_roRoot) T_ki_addr (keyIndNIO n)
  have hSpBank : ∀ T_u T_s,
      2 * T_u + 64 ≤ pqxdhRAMTime S b_ki (keyIndNIO n) →
      2 * T_s + 64 ≤ pqxdhRAMTimeSplit S b_ki b_ki.q_ro (keyIndNIO n) →
      min T_u T_s + keyIndNIO n + 2 ≤ bankSz w := by
    intro T_u T_s hTu hTs
    have hMin2 : 2 * min T_u T_s ≤ bankSz w :=
      le_trans (le_min
        (le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)) (le_trans (Nat.le_add_right _ 64) hTu))
        (le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)) (le_trans (Nat.le_add_right _ 64) hTs)))
        (le_trans hRtLeAddr hAddrBank)
    have hN2 : 2 * (keyIndNIO n + 2) ≤ bankSz w := by
      have h260 : 2 * (2 ^ 20 + 2 ^ 18 + 2) ≤ 2 ^ 60 := by decide
      have hNMax' : n ≤ 2 ^ 20 := hnMax
      have hIOEq : keyIndNIO n = n + 2 ^ 18 := rfl
      clear * - hBank60 h260 hNMax' hIOEq
      omega
    clear * - hMin2 hN2
    omega
  have hInBank2 : 2 + wordsFor w ramWireMin ≤ bankSz w := by
    have hW1 := wordsFor_le_self w ramWireMin
    have hRW : ramWireMin = 65536 := rfl
    have h260 : 2 + 65536 ≤ 2 ^ 60 := by decide
    clear * - hBank60 hW1 hRW h260; omega
  have hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w := by omega
  have hFitN : Fits w n := by
    have hNMax' : n ≤ 2 ^ 20 := hnMax
    have h264 : 2 ^ 20 < 2 ^ 64 := by decide
    unfold Fits; clear * - hPow64 hNMax' h264; omega
  have hFitQF : Fits w b_ki.q_total := by
    have h1 : b_ki.q_total + 1 ≤ (b_ki.q_total + 1) * (keyIndNIO n + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (b_ki.q_total + 1) * (keyIndNIO n + 1) ≤ pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) := by
      unfold pqxdhAddrBudget pqxdhTimeH linkOverhead; dsimp only; omega
    unfold Fits; clear * - h1 h2 hAddrBank hPow; omega
  have hFitC0 : Fits w (keyIndKindCounts b_ki 0) :=
    lt_of_le_of_lt (Nat.min_le_right _ _) hFitQF
  have hFitC1 : Fits w (keyIndKindCounts b_ki 1) :=
    lt_of_le_of_lt (Nat.min_le_right _ _) hFitQF
  have hFitCap1 : Fits w cExec := by
    have hPos : 0 < bankSz w := by
      have h60 : 0 < 2 ^ 60 := by decide
      clear * - hBank60 h60; omega
    unfold Fits; clear * - hCExecBank hPow hPos; omega
  have hSubCallFitSD : Fits w sub_sigDdh.numCallers := by
    have h264 : 8 < 2 ^ 64 := by decide
    unfold Fits; clear * - hCallSD hCallBLe6 hPow64 h264; omega
  have hSubCallFitSC : Fits w sub_shcr.numCallers := by
    have h264 : 8 < 2 ^ 64 := by decide
    unfold Fits; clear * - hCallSC hCallBLe6 hPow64 h264; omega
  have hn1 : 1 ≤ n := by have hRW : ramWireMin = 65536 := rfl; clear * - hnMin hRW; omega
  -- Construct the single shared `B : BoundedAdv (KeyIndAdversary S) b_ki`
  let B : BoundedAdv (KeyIndAdversary S) b_ki :=
    ⟨⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩, hQB⟩
  -- (1) GapSig
  have hRedSig0 : RAMRedForAbstract (2 ^ 35) S b_ki w n (keyIndNIO n) b_ki.q_ro
      (keyIndKindCounts b_ki) pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b_ki, gdhPrimQueryBudget S b_ki]
      (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b_ki) := by
    refine (res1ForAbstract_unclamp_ki_local (fun _ h => keyIndAdvOK_clampBudget h) ?_).ok_sig
    have hArm := H.sig_phase (clampBudget b_ki) w n hSideC hbC
    rw [gdhQueryBudget_clampBudget S b_ki, gdhPrimQueryBudget_clampBudget S b_ki,
      clampBudget_idem b_ki] at hArm
    exact res1ForAbstract_of_canonArm1
      (keyIndPqMFRedsTOf_sig_desc_le_35 hSideC (H.fuels (clampBudget b_ki) w n)).2
      (keyIndPqMFRedsTOf_r_le S (clampBudget b_ki) hSideC.1.1 n (H.fuels (clampBudget b_ki) w n)).1
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  obtain ⟨Q_sig, hQSigLe, hRedSig⟩ :=
    ramRedForAbstract_clamp_caps (wire := sigWire (keyIndGame S)) rfl rfl hn1 hRedSig0
  obtain ⟨TuS, TsS, _, _, _, hTuS, hTsS, hTStepS, hTTotS, hKindS, _⟩ := hRedSig.res.budgetAndChain
  have hMinTSig : min TuS TsS ≤ pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) :=
    min_le_addr_of_bud_flat hTuS hTsS hRtLeAddr
  have hSigInitLe : R_sig.tInit ≤ min TuS TsS :=
    le_min (by clear * - hTTotS; omega)
      (by have hK := hKindS.2; clear * - hK; omega)
  have hSigFinLe : R_sig.tFin ≤ min TuS TsS :=
    le_min (by clear * - hTTotS; omega)
      (by have hK := hKindS.2; clear * - hK; omega)
  have hSigStepLe := step1_le_min_flat hTStepS hKindS
  have hQSigFits : Fits w Q_sig := fits_of_q_le_min_addr_flat hQSigLe hRtLeAddr hAddrBank hPow
  have hSigEndSmall : 8 + queryDispatchLen .fourSum2 + (448 + 2 * sub_sigDdh.numCallers) + 94 +
      queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + sub_sigDdh.codeLen +
      stageUnitLen2 r_A j hRedSig.res.r_le R_sig.initP + 55 +
      stageUnitLen2 r_A j hRedSig.res.r_le R_sig.handleP + 16 +
      stageUnitLen2 r_A j hRedSig.res.r_le R_sig.finishP + 20 < immCapC := by
    have hU1 := stageUnitLen2_le_len r_A j hRedSig.res.r_le R_sig.initP
    have hU2 := stageUnitLen2_le_len r_A j hRedSig.res.r_le R_sig.handleP
    have hU3 := stageUnitLen2_le_len r_A j hRedSig.res.r_le R_sig.finishP
    have hD4 : queryDispatchLen .fourSum2 = 27 := rfl
    have hL := hSigStats.2.1
    dsimp only [R_sig, reds] at hU1 hU2 hU3 hL ⊢
    clear * - hU1 hU2 hU3 hD4 hL hCodeSD hCallSD hCallBLe6 hCodeSmall
    omega
  obtain ⟨sigNat, ⟨hSigBnd, hSigQ1, hSigQ2, hSigQ3⟩, hSigRAM, hSigAdvLe⟩ :=
    flatLink_gapSig_mprim hPt hP hSpqr j hj7 G_geom hInitP0 hcExec R_sig hRedSig B hFit rfl
      sub_sigDdh hAInSD (by rw [hCompSD]; rfl)
      (by
        rw [hCompSD]
        exact isQueryBoundP_mono_pred _
          (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hMPrimQB)
      hInBank hSlotN hnMin hFitN hFitQF hFitC0 hFitC1
      (lt_of_le_of_lt (Nat.min_le_right _ _) hQSigFits)
      (lt_of_le_of_lt (Nat.min_le_right _ _) hQSigFits)
      (lt_of_le_of_lt (Nat.min_le_right _ _) hQSigFits)
      (fits_min_add_of_q_cExec_flat hQSigLe hRtLeAddr hAddrBank hCExecBank hPow)
      hFitCap1 hSubCallFitSD (by clear * - hCallSD hCallBLe6; omega)
      (le_trans hSigInitLe (le_trans hMinTSig hAddrBank))
      (fun k hk => le_trans (hSigStepLe k hk) (le_trans hMinTSig hAddrBank))
      (le_trans hSigFinLe (le_trans hMinTSig hAddrBank))
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans hSigInitLe hMinTSig)) 1) hWAddr)
      (fun k hk => lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans (hSigStepLe k hk) hMinTSig)) 1) hWAddr)
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans hSigFinLe hMinTSig)) 1) hWAddr)
      (lt_of_le_of_lt hSigStats.2.2.1 (by clear * - hPow64; omega))
      (lt_of_le_of_lt hSigStats.2.2.2.1 (by clear * - hPow64; omega))
      (lt_of_le_of_lt hSigStats.2.2.2.2.1 (by clear * - hPow64; omega))
      hSigEndSmall hSpBank (T_H := T_prim) (df := 9)
      hSigStats.2.2.2.2.2.1 hSigStats.2.2.2.2.2.2.1 hSigStats.2.2.2.2.2.2.2
      (fun T_u T_s qInit qFin qKind hTu hTs hTUnif hKindB =>
        ki1TimeReq4_le_pqxdhTimeH_df9_glue S b_ki w n 9 T_sub sub_sigDdh.timeBudget R_sig
          T_u T_s qInit qFin qKind hWin le_rfl hTimeSD hTu hTs hTUnif hKindB)
  have hSigQ : sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
      sigNat.q_ddh ≤ gdhQueryBudget S b_ki ∧ sigNat.q_prim ≤ gdhPrimQueryBudget S b_ki + cAdvK :=
    ⟨hSigBnd, le_trans hSigQ1 (Nat.min_le_left _ _), le_trans hSigQ2 (Nat.min_le_left _ _),
      le_trans hSigQ3 (Nat.add_le_add_right (Nat.min_le_left _ _) cAdvK)⟩
  have hSigRAM' : GapSigMPrimRAMWithin ℓ Pt MP.sP w T_prim D_sig cAdvK sigNat :=
    gapSigMPrimRAMWithin_mono_D
      (by have hR := hSigStats.1; dsimp only [D_sig, R_sig, reds] at hR ⊢; omega) hSigRAM
  -- (2) GapDh
  have hRedGdh0 : RAMRedForAbstract (2 ^ 35) S b_ki w n (keyIndNIO n) b_ki.q_ro
      (keyIndKindCounts b_ki) pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![gdhQueryBudget S b_ki, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b_ki]
      (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b_ki) := by
    refine (res1ForAbstract_unclamp_ki_local (fun _ h => keyIndAdvOK_clampBudget h) ?_).ok_gdh
    have hArm := H.gdh_phase (clampBudget b_ki) w n hSideC hbC
    rw [gdhQueryBudget_clampBudget S b_ki, gdhPrimQueryBudget_clampBudget S b_ki,
      clampBudget_idem b_ki] at hArm
    exact res1ForAbstract_of_canonArm1
      (keyIndPqMFRedsTOf_gdh_desc_le_35 hSideC (H.fuels (clampBudget b_ki) w n)).2
      (keyIndPqMFRedsTOf_r_le S (clampBudget b_ki) hSideC.1.1 n (H.fuels (clampBudget b_ki) w n)).2.2
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  obtain ⟨Q_gdh, hQGdhLe, hRedGdh⟩ :=
    ramRedForAbstract_clamp_caps (wire := gdhWire (keyIndGame S)) rfl rfl hn1 hRedGdh0
  obtain ⟨TuG, TsG, _, _, _, hTuG, hTsG, hTStepG, hTTotG, hKindG, _⟩ := hRedGdh.res.budgetAndChain
  have hMinTGdh : min TuG TsG ≤ pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) :=
    min_le_addr_of_bud_flat hTuG hTsG hRtLeAddr
  have hGdhInitLe : R_gdh.tInit ≤ min TuG TsG :=
    le_min (by clear * - hTTotG; omega)
      (by have hK := hKindG.2; clear * - hK; omega)
  have hGdhFinLe : R_gdh.tFin ≤ min TuG TsG :=
    le_min (by clear * - hTTotG; omega)
      (by have hK := hKindG.2; clear * - hK; omega)
  have hGdhStepLe := step1_le_min_flat hTStepG hKindG
  have hQGdhFits : Fits w Q_gdh := fits_of_q_le_min_addr_flat hQGdhLe hRtLeAddr hAddrBank hPow
  have hGdhEndSmall : 8 + queryDispatchLen .fourSum2 + (448 + 2 * sub_sigDdh.numCallers) + 94 +
      queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + sub_sigDdh.codeLen +
      stageUnitLen2 r_A j hRedGdh.res.r_le R_gdh.initP + 55 +
      stageUnitLen2 r_A j hRedGdh.res.r_le R_gdh.handleP + 16 +
      stageUnitLen2 r_A j hRedGdh.res.r_le R_gdh.finishP + 20 < immCapC := by
    have hU1 := stageUnitLen2_le_len r_A j hRedGdh.res.r_le R_gdh.initP
    have hU2 := stageUnitLen2_le_len r_A j hRedGdh.res.r_le R_gdh.handleP
    have hU3 := stageUnitLen2_le_len r_A j hRedGdh.res.r_le R_gdh.finishP
    have hD4 : queryDispatchLen .fourSum2 = 27 := rfl
    have hL := hGdhStats.2.1
    dsimp only [R_gdh, reds] at hU1 hU2 hU3 hL ⊢
    clear * - hU1 hU2 hU3 hD4 hL hCodeSD hCallSD hCallBLe6 hCodeSmall
    omega
  obtain ⟨gdhNat, ⟨hGdhBnd, hGdhQ1, hGdhQ2, hGdhQ3⟩, hGdhRAM, hGdhAdvLe⟩ :=
    flatLink_gapDh_mprim hPt hP hSpqr j hj7 G_geom hInitP0 hcExec R_gdh hRedGdh B hFit rfl
      sub_sigDdh hAInSD (by rw [hCompSD]; rfl)
      (by
        rw [hCompSD]
        exact isQueryBoundP_mono_pred _
          (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hMPrimQB)
      hInBank hSlotN hnMin hFitN hFitQF hFitC0 hFitC1
      (lt_of_le_of_lt (Nat.min_le_right _ _) hQGdhFits)
      (lt_of_le_of_lt (Nat.min_le_right _ _) hQGdhFits)
      (lt_of_le_of_lt (Nat.min_le_right _ _) hQGdhFits)
      (fits_min_add_of_q_cExec_flat hQGdhLe hRtLeAddr hAddrBank hCExecBank hPow)
      hFitCap1 hSubCallFitSD (by clear * - hCallSD hCallBLe6; omega)
      (le_trans hGdhInitLe (le_trans hMinTGdh hAddrBank))
      (fun k hk => le_trans (hGdhStepLe k hk) (le_trans hMinTGdh hAddrBank))
      (le_trans hGdhFinLe (le_trans hMinTGdh hAddrBank))
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans hGdhInitLe hMinTGdh)) 1) hWAddr)
      (fun k hk => lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans (hGdhStepLe k hk) hMinTGdh)) 1) hWAddr)
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans hGdhFinLe hMinTGdh)) 1) hWAddr)
      (lt_of_le_of_lt hGdhStats.2.2.1 (by clear * - hPow64; omega))
      (lt_of_le_of_lt hGdhStats.2.2.2.1 (by clear * - hPow64; omega))
      (lt_of_le_of_lt hGdhStats.2.2.2.2.1 (by clear * - hPow64; omega))
      hGdhEndSmall hSpBank (T_H := T_prim) (df := 9)
      hGdhStats.2.2.2.2.2.1 hGdhStats.2.2.2.2.2.2.1 hGdhStats.2.2.2.2.2.2.2
      (fun T_u T_s qInit qFin qKind hTu hTs hTUnif hKindB =>
        ki1TimeReq4_le_pqxdhTimeH_df9_glue S b_ki w n 9 T_sub sub_sigDdh.timeBudget R_gdh
          T_u T_s qInit qFin qKind hWin le_rfl hTimeSD hTu hTs hTUnif hKindB)
  have hGdhQ : gdhNat.Bounded ∧ gdhNat.q_ddh ≤ gdhQueryBudget S b_ki ∧
      gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
      gdhNat.q_prim ≤ gdhPrimQueryBudget S b_ki + cAdvK :=
    ⟨hGdhBnd, le_trans hGdhQ1 (Nat.min_le_left _ _), le_trans hGdhQ2 (Nat.min_le_left _ _),
      le_trans hGdhQ3 (Nat.add_le_add_right (Nat.min_le_left _ _) cAdvK)⟩
  have hGdhRAM' : GapDhMPrimRAMWithin ℓ Pt MP.sP w T_prim D_gdh cAdvK gdhNat :=
    gapDhMPrimRAMWithin_mono_D
      (by have hR := hGdhStats.1; dsimp only [D_gdh, R_gdh, reds] at hR ⊢; omega) hGdhRAM
  -- (3) KemShCr (2-stage)
  have hRedShcr0 : RAMRed2ForAbstract (2 ^ 35) S b_ki w n (keyIndNIO n) b_ki.q_ro
      (keyIndKindCounts b_ki) ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b_ki)
      (shcrWire (keyIndGame S)) R_shcr (fun _ => True) (KeyIndAdvOK S b_ki) := by
    refine (res2ForAbstract_unclamp_ki_local (fun _ h => keyIndAdvOK_clampBudget h) ?_).ok
    have hArm := H.shcr_phase (clampBudget b_ki) w n hSideC hbC
    rw [clampBudget_idem b_ki] at hArm
    exact res2ForAbstract_of_canonArm2
      (keyIndPqMFRedsTOf_shcr_desc_le_35 hSideC (H.fuels (clampBudget b_ki) w n)).2
      (keyIndPqMFRedsTOf_r_le S (clampBudget b_ki) hSideC.1.1 n (H.fuels (clampBudget b_ki) w n)).2.1
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  obtain ⟨Q_shcr, hQShcrLe, hRedShcr⟩ := ramRed2ForAbstract_clamp_cap hn1 hRedShcr0
  obtain ⟨TuC, TsC, _, _, _, _, _, _, hTuC, hTsC, hTPreC, hTPostC, hTTotC, hKindC, _⟩ :=
    hRedShcr.res.budgetAndChain
  have hMinTShcr : min TuC TsC ≤ pqxdhAddrBudget S b_ki T_ki_addr (keyIndNIO n) :=
    min_le_addr_of_bud_flat hTuC hTsC hRtLeAddr
  have hQShcrFits : Fits w Q_shcr := fits_of_q_le_min_addr_flat hQShcrLe hRtLeAddr hAddrBank hPow
  have hShcrEnd1 : 8 + queryDispatchLen .twoSum + (448 + 2 * sub_shcr.numCallers) + 82 +
      queryDispatchLen .twoSum + 113 + sub_shcr.codeLen +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.initP + 55 +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.handlePreP + 127 +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.chDoneP + 20 < immCapC := by
    have hU1 := stageUnitLen2_le_len r_A j hRedShcr.res.r_le R_shcr.initP
    have hU2 := stageUnitLen2_le_len r_A j hRedShcr.res.r_le R_shcr.handlePreP
    have hU3 := stageUnitLen2_le_len r_A j hRedShcr.res.r_le R_shcr.chDoneP
    have hD2 : queryDispatchLen .twoSum = 13 := rfl
    have hL := hShcrStats.2.1
    dsimp only [R_shcr, reds] at hU1 hU2 hU3 hL ⊢
    clear * - hU1 hU2 hU3 hD2 hL hCodeSC hCallSC hCallBLe6 hCodeSmall
    omega
  have hShcrEnd2 : 8 + queryDispatchLen .twoSum + (448 + 2 * sub_shcr.numCallers) + 82 +
      queryDispatchLen .twoSum + 130 +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.resumeP + 3 + sub_shcr.codeLen + 54 +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.handlePostP + 98 +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.finishP + 20 < immCapC := by
    have hU1 := stageUnitLen2_le_len r_A j hRedShcr.res.r_le R_shcr.resumeP
    have hU2 := stageUnitLen2_le_len r_A j hRedShcr.res.r_le R_shcr.handlePostP
    have hU3 := stageUnitLen2_le_len r_A j hRedShcr.res.r_le R_shcr.finishP
    have hD2 : queryDispatchLen .twoSum = 13 := rfl
    have hL := hShcrStats.2.2.1
    dsimp only [R_shcr, reds] at hU1 hU2 hU3 hL ⊢
    clear * - hU1 hU2 hU3 hD2 hL hCodeSC hCallSC hCallBLe6 hCodeSmall
    omega
  have hTTotC' : R_shcr.tInit + R_shcr.tCD + R_shcr.tRes + R_shcr.tFin ≤ min TuC TsC :=
    le_min (by clear * - hTTotC; unfold RAMTwoStageTotalTime at hTTotC; omega)
      (by have hK := hKindC.2.2; clear * - hK; omega)
  have hShcrInitLe : R_shcr.tInit ≤ min TuC TsC := le_trans (by omega) hTTotC'
  have hShcrCDLe : R_shcr.tCD ≤ min TuC TsC := le_trans (by omega) hTTotC'
  have hShcrResLe : R_shcr.tRes ≤ min TuC TsC := le_trans (by omega) hTTotC'
  have hShcrFinLe : R_shcr.tFin ≤ min TuC TsC := le_trans (by omega) hTTotC'
  have hShcrPreLe := step2Pre_le_min_flat hTPreC hKindC
  have hShcrPostLe := step2Post_le_min_flat hTPostC hKindC
  obtain ⟨shcrNat, ⟨hShcrBnd, hShcrQ1⟩, hShcrRAM, hShcrAdvLe⟩ :=
    flatLink_kemShCr_mprim hPt hP hSpqr j hj7 G_geom hInitP0 hcExec R_shcr hRedShcr B hFit rfl
      sub_shcr hAInSC (by rw [hCompSC]; rfl)
      (by
        rw [hCompSC]
        exact isQueryBoundP_mono_pred _
          (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hMPrimQB)
      hInBank2 hSlotIn hSlotN hnMin hFitN hFitQF hFitC0 hFitC1
      (lt_of_le_of_lt (Nat.min_le_right _ _) hQShcrFits)
      (fits_min_add_of_q_cExec_flat hQShcrLe hRtLeAddr hAddrBank hCExecBank hPow)
      hFitCap1 hSubCallFitSC (by clear * - hCallSC hCallBLe6; omega)
      (le_trans hShcrInitLe (le_trans hMinTShcr hAddrBank))
      (fun k hk => le_trans (hShcrPreLe k hk) (le_trans hMinTShcr hAddrBank))
      (le_trans hShcrCDLe (le_trans hMinTShcr hAddrBank))
      (le_trans hShcrResLe (le_trans hMinTShcr hAddrBank))
      (fun k hk => le_trans (hShcrPostLe k hk) (le_trans hMinTShcr hAddrBank))
      (le_trans hShcrFinLe (le_trans hMinTShcr hAddrBank))
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans hShcrInitLe hMinTShcr)) 1) hWAddr)
      (fun k hk => lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans (hShcrPreLe k hk) hMinTShcr)) 1) hWAddr)
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans hShcrCDLe hMinTShcr)) 1) hWAddr)
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans hShcrResLe hMinTShcr)) 1) hWAddr)
      (fun k hk => lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans (hShcrPostLe k hk) hMinTShcr)) 1) hWAddr)
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans hShcrFinLe hMinTShcr)) 1) hWAddr)
      (lt_of_le_of_lt hShcrStats.2.2.2.1.1 (by clear * - hPow64; omega))
      (lt_of_le_of_lt hShcrStats.2.2.2.1.2.1 (by clear * - hPow64; omega))
      (lt_of_le_of_lt hShcrStats.2.2.2.1.2.2.1 (by clear * - hPow64; omega))
      (lt_of_le_of_lt hShcrStats.2.2.2.1.2.2.2.1 (by clear * - hPow64; omega))
      (lt_of_le_of_lt hShcrStats.2.2.2.1.2.2.2.2.1 (by clear * - hPow64; omega))
      (lt_of_le_of_lt hShcrStats.2.2.2.1.2.2.2.2.2 (by clear * - hPow64; omega))
      hShcrEnd1 hShcrEnd2 hSpBank (T₁ := T_prim) (T₂ := T_prim) (df := 8)
      hShcrStats.2.2.2.2.1 hShcrStats.2.2.2.2.2.1 hShcrStats.2.2.2.2.2.2.1
      hShcrStats.2.2.2.2.2.2.2.1 hShcrStats.2.2.2.2.2.2.2.2.1 hShcrStats.2.2.2.2.2.2.2.2.2
      (fun T_u T_s qInit qCD qRes qFin qPreK qPostK hTu hTs hTUnif hKindB =>
        ⟨ki2Stage1TimeReq4_le_pqxdhTimeH_df8_glue S b_ki w n 8 T_sub sub_shcr.timeBudget R_shcr
            T_u T_s qInit qCD qRes qFin qPreK qPostK hWin le_rfl hTimeSC hTu hTs hTUnif hKindB,
         ki2Stage2TimeReq4_le_pqxdhTimeH_df8_glue S b_ki w n 8 T_sub sub_shcr.timeBudget R_shcr
            T_u T_s qInit qCD qRes qFin qPreK qPostK hWin le_rfl hTimeSC hTu hTs hTUnif hKindB⟩)
  have hShcrQ : shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b_ki + cAdvK :=
    ⟨hShcrBnd, le_trans hShcrQ1 (Nat.add_le_add_right (Nat.min_le_left _ _) cAdvK)⟩
  have hShcrRAM' : KemShCrMPrimRAMWithin ℓ Pt MP.sP w (2 * T_prim) D_shcr cAdvK shcrNat := by
    have h2T : T_prim + T_prim = 2 * T_prim := (Nat.two_mul T_prim).symm
    rw [h2T] at hShcrRAM
    exact kemShCrMPrimRAMWithin_mono_D
      (by have hR := hShcrStats.1; dsimp only [D_shcr, R_shcr, reds] at hR ⊢; omega) hShcrRAM
  -- (4) Combine via `keyIndAdvLinkSpqr_of_canonKernelSimHT` + `clampKeyIndFamilyT_securityδ`
  refine ⟨⟨sigNat, hSigQ, hSigRAM'⟩, ⟨gdhNat, hGdhQ, hGdhRAM'⟩, ⟨shcrNat, hShcrQ, hShcrRAM'⟩, ?_⟩
  intro D_prim hDSig hDGdh hDShcr
  have hLink := keyIndAdvLinkSpqr_of_canonKernelSimHT hSideC.1
    (H.kernel_sim (clampBudget b_ki) w n hSideC hbC (clampBoundedAdvKeyIndT B) hFit) MP.P hP hSpqr
  dsimp only [KeyIndAdvLinkSpqr, KeyIndReds.sigAdv, KeyIndReds.gdhAdv, KeyIndReds.shcrAdv] at hLink
  rw [gdhQueryBudget_clampBudget S b_ki, gdhPrimQueryBudget_clampBudget S b_ki] at hLink
  obtain ⟨hL1, hL2, hL3⟩ := hLink
  have hSec := clampKeyIndFamilyT_securityδ (pqxdhKeyInd1KeyKindCostedSims_securityδ S)
    MP.P hP δ_kem hKem b_ki B
  rw [← hAdvEq]
  refine hSec.trans ?_
  dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT.clampKeyIndFamilyT]
  rw [← hL1, ← hL2, ← hL3]
  unfold pqxdhKeyIndMPrimInSecBoundδ
  -- `sigAdvOf`/`gdhAdvOf`/`shcrAdvOf` advantages are invariant under clamping query caps above `Q_exec`!
  have hSigEq : GapSigEufCma MP.P MP.P.isValidDhTriple
        (sigAdvOf w R_sig (keyIndGame S) B.1.run b_ki.q_total
          (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b_ki) (gdhPrimQueryBudget S b_ki)) =
      GapSigEufCma MP.P MP.P.isValidDhTriple
        (sigAdvOf w R_sig (keyIndGame S) B.1.run b_ki.q_total
          (min (2 * min S.N_spk_tot S.N_recv) Q_sig) (min (gdhQueryBudget S b_ki) Q_sig)
          (min (gdhPrimQueryBudget S b_ki) Q_sig)) :=
    (sigAdvOf_gapSig_eq_uncapped hP hSpqr B hFit hRedSig0).trans
      (sigAdvOf_gapSig_eq_uncapped hP hSpqr B hFit hRedSig).symm
  have hGdhEq : GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8
        (gdhAdvOf w R_gdh (keyIndGame S) B.1.run b_ki.q_total
          (gdhQueryBudget S b_ki) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b_ki)) =
      GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8
        (gdhAdvOf w R_gdh (keyIndGame S) B.1.run b_ki.q_total
          (min (gdhQueryBudget S b_ki) Q_gdh) (min (2 * min S.N_spk_tot S.N_recv) Q_gdh)
          (min (gdhPrimQueryBudget S b_ki) Q_gdh)) :=
    (gdhAdvOf_gapDh_eq_uncapped hP hSpqr B hFit hRedGdh0).trans
      (gdhAdvOf_gapDh_eq_uncapped hP hSpqr B hFit hRedGdh).symm
  have hShcrEq : KemShCr MP.P
        (shcrAdvOf w R_shcr (keyIndGame S) B.1.run b_ki.q_total (primQueryBudget S b_ki)) =
      KemShCr MP.P
        (shcrAdvOf w R_shcr (keyIndGame S) B.1.run b_ki.q_total
          (min (primQueryBudget S b_ki) Q_shcr)) :=
    (shcrAdvOf_kemShCr_eq_uncapped hP hSpqr B hFit hRedShcr0).trans
      (shcrAdvOf_kemShCr_eq_uncapped hP hSpqr B hFit hRedShcr).symm
  exact pqxdhKeyIndAdvantageBoundActiveδ_mono
    ((hSigEq.le.trans hSigAdvLe).trans
      (le_inSecGapSigMPrim hSigQ (gapSigMPrimRAMWithin_mono_D hDSig hSigRAM')))
    ((hShcrEq.le.trans hShcrAdvLe).trans
      (le_inSecKemShCrMPrim hShcrQ (kemShCrMPrimRAMWithin_mono_D hDShcr hShcrRAM')))
    ((hGdhEq.le.trans hGdhAdvLe).trans
      (le_inSecGapDhMPrim hGdhQ (gapDhMPrimRAMWithin_mono_D hDGdh hGdhRAM')))

end SharedCloser

/-! ## §4. Deliverable 2 — Concrete Flat 2-Stage Model Clause-2 (`A → kindRed → {GapSig, GapDh, KemShCr}`) -/

section Deliverable2Model

private theorem model_ramWidthOK_kind_of_addrBudget
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_A n : ℕ}
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    RAMWidthOK w
      (16 * (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) +
        nIO + 2 + (keyIndReductionBudget S qStart b).q_total)) nIO := by
  intro nIO
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let c₁ := CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let c₂ := CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  let b_ki := keyIndReductionBudget S qStart b
  have hT₁ : modelRAMTime S ℓ qep b qStart qs nIO ≤ ramTime (c₁ + c₂) qTot nIO :=
    ramTime_mono (by dsimp only [c₁, c₂, qDR, qInst]; omega) le_rfl le_rfl
  have hT₂ : modelRAMTimeByKind S ℓ qep b qStart qs nIO ≤ ramTime (c₁ + c₂) qTot nIO :=
    ramTime_mono (by dsimp only [c₁, c₂, qDR, qInst]; omega) le_rfl le_rfl
  have hNIO_lo : nIO + 2 ≤ linkOverhead qTot nIO := by
    unfold linkOverhead
    have : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := by
      calc nIO + 1 = 1 * (nIO + 1) := (Nat.one_mul _).symm
        _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hKiQ : b_ki.q_total ≤ pqxdhAddrBudget S b_ki 0 (n + 2 ^ 18) := by
    have h1 : b_ki.q_total + 1 ≤ (b_ki.q_total + 1) * (n + 2 ^ 18 + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    unfold pqxdhAddrBudget pqxdhTimeH ramTime ramTimeK ramQueryIOK ramTime0; dsimp only; omega
  refine ramWidthOK_mono ?_ le_rfl hW
  dsimp only [c₁, c₂, qTot, qDR, qInst, nIO, b_ki] at hT₁ hT₂ hNIO_lo hKiQ ⊢
  unfold modelAddrBudget; dsimp only; omega

/-- **Deliverable 2 (Clean Headline Form) — Flat 2-Stage Model Clause-2 Handshake Bound:**
for every `(T_A, D_A)`-bounded native word-RAM multi-session model adversary `A` (`n ≤ ramWireMax`),
bounds `KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => modelAdvRun A) ()⟩` by
`pqxdhKeyIndMPrimInSecBoundδ` at **`D_prim = ramLinkFactor * D_A + 2 ^ 31`** (**`256 MiB`**,
exponent **1** on `ramLinkFactor`, down from `ramLinkFactor ^ 2 * D_A + 2 ^ 68`)! -/
theorem flatLink_model_clause2_keyInd {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ)
    (hLaw : LawfulBitCodec Pt)
    (hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_kem δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P)
    (hKem : KemDeltaCorrect P δ_kem)
    (hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitDA : Fits w (ramLinkFactor * D_A))
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hA_inst : ModelAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinAt (BhGA S ℓ) (2 * 2 ^ (w - 4)) w n (modelGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A (modelAdvRun A)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b
    let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro (modelTimeKi S ℓ qep b qStart qs T_A n) (n + 2 ^ 18)
    let cAdvK := modelAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => modelAdvRun A) ()⟩ ≤
      pqxdhKeyIndMPrimInSecBoundδ ℓ Pt S MP b_ki δ_kem w T_prim
        (ramLinkFactor * D_A + D_model_prim_flat) cAdvK := by
  intro qDR qInst MP b_ki T_prim cAdvK Re
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  let qTot := b.q_total + qStart + qDR
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := hPtWidth; intro p; rw [hEq p]; exact hk
  have ⟨hw64, hw192⟩ := hWin
  let slotWords := max (wordsFor w (2 * nIO + 1)) (1 + wordsFor w ramWireMin)
  obtain ⟨G_geom, hSlotIO, hSlotA, hSlotIn, hSlotN⟩ := bankGeom_of_nIO_ramWidthOK hWin hW
  have hPow := G_geom.pow_eq
  -- Unpack `hA_ram : GameAdvRAMWithinAt (BhGA S ℓ) (2 * 2 ^ (w - 4)) ...`
  obtain ⟨⟨Sp_A, r_A, p_A, dOut, hProgBits, hCompA⟩, hFitA⟩ := hA_ram
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hCompA () (by simp)
  have hLenA : p_A.length ≤ (p_A.map ramInstrBits).sum := by
    have go : ∀ xs : RAMProgram r_A, xs.length ≤ (xs.map ramInstrBits).sum := fun xs => by
      induction xs with
      | nil => simp
      | cons ins rest ih =>
          have hPos : 1 ≤ ramInstrBits ins := by
            cases ins with
            | branch cnd _ => cases cnd <;> (dsimp [ramInstrBits]; omega)
            | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | rand _ _
            | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ => dsimp [ramInstrBits]; omega
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact go p_A
  have hSumA : natFieldBits r_A + (p_A.map ramInstrBits).sum ≤ D_A := by
    unfold ramProgramBits at hProgBits; omega
  have hSitesA : (advQuerySitesAux 0 p_A).length < 2 ^ w := by
    have hQH := advQH_sum_le_length 0 p_A; unfold Fits ramLinkFactor at hFitDA; omega
  have hFitTotA : Fits w (n + nAns + 1) := by
    have hWVal := ramWidthOK_lt_two_pow hW
    have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
    have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
    have hNIOLt : 2 * nIO + 1 < 2 ^ w := by
      have : 65 * (nIO + 1) ≤ (16 * modelAddrBudget S ℓ qep b qStart qs T_A n + nIO + 1) * (w + 1) := by
        calc 65 * (nIO + 1) ≤ (w + 1) * (16 * modelAddrBudget S ℓ qep b qStart qs T_A n + nIO + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
          _ = _ := Nat.mul_comm _ _
      dsimp only [nIO] at this ⊢
      omega
    unfold Fits; omega
  let initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop :=
    fun mem regs => (∀ a < 2 * bankSz w, mem a = 0) ∧ ∀ k : Fin r_A, regs k = 0
  have hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r :=
    fun m r hm hr => ⟨fun a ha => hm a (by omega), hr⟩
  have hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) → (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂ := by
    intro m₁ m₂ r₁ r₂ ⟨hm, hr⟩ hMem hReg
    exact ⟨fun a ha => (hMem a (Or.inl (by omega))).trans (hm a ha),
           fun k => (hReg k).trans (hr k)⟩
  let g_sub : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool :=
    simulateQ (liftGameToPrim (MPrimGA ℓ Pt) (BhGA S ℓ))
      (evalOracleRAM w RAMMacros.none p_A dOut T_A ())
  have hUnitALen : (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut
      regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length ≤ 15 * D_A + 2 := by
    have h1 := compileAdvUnit_length_le (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen
      regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A
    have hQH := advQH_sum_le_length 0 p_A
    clear * - h1 hQH hLenA hSumA; omega
  have hSub0Of : ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP),
      ∃ sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) nIO (fun _ => True)
          Unit r_A w slotWords initP0 0,
        sub.comp () = g_sub ∧ sub.aInLen = 0 ∧ sub.numCallers = 0 ∧
        sub.codeLen ≤ 15 * D_A + 200 ∧
        sub.instrBitsBound ≤ 512 * D_A + 53456 - natFieldBits r_A ∧
        sub.timeBudget ≤ T_A + qTot * (63 * n + 21 * nAns + 2 * w + 40) + 10 := by
    intro ιOut spec_out _ _ ansOut mode clsP PE
    let raw₀ := kiInner_of_advAt (G := BhGA S ℓ) PE (lawful_bhGADomain S ℓ)
      (modelGameAnsBudget S ℓ qep) (modelGameAnsBudget_le_sessionGameAnsBound S ℓ qep n)
      p_A dOut G_geom
      (addrBound := 2 * bankSz w) (by omega) hSlotA hFitTotA hSitesA hHaltsA hCanonA
    refine ⟨kiInner_weaken_ans_in (bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep)
        (n_le_sessionIOBound ℓ qep n) raw₀, rfl, rfl, rfl, ?_, ?_, le_rfl⟩
    · change (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut
        regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length + 106 ≤ 15 * D_A + 200
      clear * - hUnitALen; omega
    · change 512 * (p_A.map ramInstrBits).sum + 53456 ≤ 512 * D_A + 53456 - natFieldBits r_A
      clear * - hSumA; omega
  have hDeqBA : deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
      (modelAdvRun A) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) g_sub) := by
    rw [simulateQ_simMPrimAdv_liftGameToPrim]
    exact deqOnAnsPred_of_eqOnAnsAt_and
      (eqOnAnsAt_mono (bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep) hEqA.symm)
  -- Stage 1 (`j = 0 → 1`): `kiInner_haltedKind`!
  obtain ⟨c_R_exec, g_kind, hcExecMin, hQB_k, hFit_k, hMP_k, hAdvEq_k, hSubKindOf⟩ :=
    kiInner_haltedKind S ℓ hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh
      hP hSpqr hSess b qStart qs hqs w n hWin hnMin hnMax
      (model_ramWidthOK_kind_of_addrBudget hW) ⟨0, by decide⟩ G_geom hInitP0Pres
      g_sub (15 * D_A + 200) (512 * D_A + 53456 - natFieldBits r_A)
      (T_A + qTot * (63 * n + 21 * nAns + 2 * w + 40) + 10) 0 (by decide) hSub0Of
      (isQueryBoundP_mono_pred _
        (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢)
        (isQueryBoundP_zero_liftGameToPrim (bhAnsBudgetTight S ℓ) _)) hSlotIO
      (modelAdvRun A) (bhTargetAdvPerInstanceBounded_modelAdvRun hA_inst)
      (allGameQueriesFit_mono (n_le_sessionIOBound ℓ qep n) _ hFitA)
      (allBhKiQueriesFit_of_allGameQueriesFit S ℓ n _ hFitA) hDeqBA
  obtain ⟨sub_sd, hCompSD, hAInSD, hCallSD, hCodeSD, hBitsSD, hTimeSD⟩ :=
    hSubKindOf (kiPrimEnv_sigDdh ℓ Pt)
  obtain ⟨sub_sc, hCompSC, hAInSC, hCallSC, hCodeSC, hBitsSC, hTimeSC⟩ :=
    hSubKindOf (kiPrimEnv_shcr ℓ Pt)
  have hSubTimeLe :
      T_A + qTot * (63 * n + 21 * nAns + 2 * w + 40) + 10 +
        3 * (4 * ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO +
          2 ^ 17 * modelStepCostMin S ℓ qep b qStart qs) +
        qTot * (nIO + 21 * w + 160) + b_ki.q_total * kiGameQueryGlue w 7 n + 300 ≤
      3 * modelTimeKi S ℓ qep b qStart qs T_A n + b_ki.q_total * kiGameQueryGlue w 7 n + 300 := by
    have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
    have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
    have hGlueSum : qTot * (63 * n + 21 * nAns + 2 * w + 40) + 10 + qTot * (nIO + 21 * w + 160) ≤
        linkOverhead qTot nIO := by
      have h1 : 63 * n + 21 * nAns + 2 * w + 40 + (nIO + 21 * w + 160) ≤ 1024 * (nIO + 1) := by
        have hRW : modelWireMin = 65536 := rfl
        omega
      have h2 : qTot * (63 * n + 21 * nAns + 2 * w + 40) + qTot * (nIO + 21 * w + 160) =
          qTot * (63 * n + 21 * nAns + 2 * w + 40 + (nIO + 21 * w + 160)) := by ring
      have h3 : qTot * (1024 * (nIO + 1)) + 1024 * (nIO + 1) = linkOverhead qTot nIO := by
        unfold linkOverhead; ring
      have h4 : qTot * (63 * n + 21 * nAns + 2 * w + 40 + (nIO + 21 * w + 160)) ≤
          qTot * (1024 * (nIO + 1)) := Nat.mul_le_mul_left qTot h1
      omega
    unfold modelTimeKi
    dsimp only [qTot, qDR, nIO] at hGlueSum ⊢
    omega
  have hcExecAdv : c_R_exec ≤ cAdvK :=
    le_trans hcExecMin (Nat.min_le_left _ _)
  have hcExecBank : c_R_exec ≤ bankSz w := by
    have h1 : c_R_exec ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
      have hMin : ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO ≤
          modelRAMTime S ℓ qep b qStart qs nIO :=
        ramTime_mono (Nat.min_le_left _ _) le_rfl le_rfl
      have hC : modelStepCostMin S ℓ qep b qStart qs ≤
          ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO := by
        unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
      exact le_trans hcExecMin (le_trans hC hMin)
    have h2 : modelRAMTime S ℓ qep b qStart qs nIO ≤ modelAddrBudget S ℓ qep b qStart qs T_A n := by
      have hM : modelRAMTime S ℓ qep b qStart qs nIO ≤
          ramTime (CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
            CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) qTot nIO :=
        ramTime_mono (Nat.le_add_right _ _) le_rfl le_rfl
      unfold modelAddrBudget; dsimp only [qTot, qDR, qInst, nIO] at hM ⊢; omega
    have hWVal := ramWidthOK_lt_two_pow hW
    have hLt : 16 * modelAddrBudget S ℓ qep b qStart qs T_A n <
        (16 * modelAddrBudget S ℓ qep b qStart qs T_A n + sessionIOBound ℓ qep n + 1) * (w + 1) :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    clear * - h1 h2 hWVal hLt hPow; omega
  have hCodeSmall : (15 * D_A + 200) + 14500000 + 25000000 < immCapC := by
    have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    unfold Fits ramLinkFactor at hFitDA
    unfold immCapC; omega
  -- Stage 2 (`j = 1 → 2`): Close all 3 PQXDH primitives!
  set oa_t : OracleComp (unifSpec + keyIndSpec S) Bool := Re.kindRed.eval (fun _ => modelAdvRun A) ()
  exact (flatLink_clause2_of_kiInner (MP := MP) hPt hS hP hSpqr δ_kem hKem hWin
      (by unfold modelWireMin at hnMin; exact hnMin) hnMax
      (ramWidthOK_pqxdh_of_modelAddrBudget hW) hcExecAdv hcExecBank
      ⟨1, by decide⟩ (by decide) G_geom hSlotIn hSlotN hInitP0 g_kind
      ((15 * D_A + 200) + 14500000) (512 * D_A + 331053456) 3 (by decide) hCodeSmall
      hQB_k hFit_k hMP_k
      sub_sd hCompSD hAInSD hCallSD hCodeSD (by omega) (le_trans hTimeSD hSubTimeLe)
      sub_sc hCompSC hAInSC hCallSC hCodeSC (by omega) (le_trans hTimeSC hSubTimeLe)
      oa_t hAdvEq_k).2.2.2 (ramLinkFactor * D_A + D_model_prim_flat)
    (by unfold ramLinkFactor D_model_prim_flat; omega)
    (by unfold ramLinkFactor D_model_prim_flat; omega)
    (by unfold ramLinkFactor D_model_prim_flat; omega)

end Deliverable2Model

/-! ## §5. Deliverable 3 — Concrete Flat 3-Stage CLI Clause-2 (`A → adapter → kindRed → {GapSig, GapDh, KemShCr}`) -/

section Deliverable3Cli

private theorem cli_ramWidthOK_adapt_of_addrBudget
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_A n : ℕ}
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n) := by
  refine ramWidthOK_mono ?_ le_rfl hW
  unfold cliAddrBudget cliTimeAdapted modelAddrBudget; dsimp only; omega

/-- **Parametric Stage-1 Flat 3-Stage CLI Clause-2 Handshake Closer (`flatLink_cli_clause2_of_stage1`):**
links any Stage-1 depth-1 `KiInnerSub` bundle `(B_A, hStage1)` (with `codeLen ≤ 15 * D_A + 4,100,000`,
`natFieldBits r_A + instrBitsBound ≤ 512 * D_A + 354,500,000`, `timeBudget ≤ cliTimeAdapted`) through
Composition `#66 kindRed` (`kiInner_haltedKind`) and all 3 PQXDH primitives (`GapSig`, `GapDh`,
`KemShCr`), yielding the exact same raw + `ramLinkFactor * D_A + 2 ^ 31` Clause-2 bounds. -/
theorem flatLink_cli_clause2_of_stage1
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitDA : Fits w (ramLinkFactor * D_A))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hFitIOBA : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (hFitKiBA : AllBhKiQueriesFit S ℓ n B_A)
    (hStage1 :
      ∀ {slotWords : ℕ}, BankGeom w slotWords →
        wordsFor w (sessionIOBound ℓ qep n) ≤ slotWords →
        wordsFor w (n + sessionGameAnsBound ℓ qep n + 1) ≤ slotWords →
        ∃ (r_A : ℕ) (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
          (g_ad : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) Bool),
          natFieldBits r_A ≤ D_A ∧
          (∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r) ∧
          (∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
            (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
            (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂) ∧
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) g_ad)
            (fun q => q matches .inr (.inl _)) 0 ∧
          (∀ (X' : UnreachedPqxdhPrimitives),
            CryptoWellFormedPrimitivesδ (modelPrims X' realPEParams) →
            let MP' := cliModelPrimsA ℓ (modelPrims X' realPEParams)
            deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) B_A
              (simulateQ (simMPrimAdv ℓ X25519Pt MP' (BhGA S ℓ)) g_ad)) ∧
          ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
            [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
            {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
            (PE : KiPrimEnv ℓ X25519Pt spec_out ansOut mode clsP),
            ∃ sub_ad : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) (sessionIOBound ℓ qep n)
                (fun _ => True) Unit r_A w slotWords initP0 1,
              sub_ad.comp () = g_ad ∧
              sub_ad.aInLen = 0 ∧
              sub_ad.numCallers = 3 ∧
              sub_ad.codeLen ≤ 15 * D_A + 4100000 ∧
              natFieldBits r_A + sub_ad.instrBitsBound ≤ 512 * D_A + 354500000 ∧
              sub_ad.timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let b_ki := keyIndReductionBudget S qStart b
    let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro (cliTimeKi S ℓ qep b qStart qs T_A n) (n + 2 ^ 18)
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    (∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
        sigNat.q_ddh ≤ gdhQueryBudget S b_ki ∧
        sigNat.q_prim ≤ gdhPrimQueryBudget S b_ki + cAdvK) ∧
      GapSigMPrimRAMWithin ℓ X25519Pt MP.sP w T_prim (512 * D_A + 1116982558) cAdvK sigNat ∧
      GapSigMPrimRAMWithin ℓ X25519Pt MP.sP w T_prim (ramLinkFactor * D_A + D_cli_prim_flat)
        cAdvK sigNat) ∧
    (∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ gdhQueryBudget S b_ki ∧
        gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
        gdhNat.q_prim ≤ gdhPrimQueryBudget S b_ki + cAdvK) ∧
      GapDhMPrimRAMWithin ℓ X25519Pt MP.sP w T_prim (512 * D_A + 1132665094) cAdvK gdhNat ∧
      GapDhMPrimRAMWithin ℓ X25519Pt MP.sP w T_prim (ramLinkFactor * D_A + D_cli_prim_flat)
        cAdvK gdhNat) ∧
    (∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b_ki + cAdvK) ∧
      KemShCrMPrimRAMWithin ℓ X25519Pt MP.sP w (2 * T_prim) (1024 * D_A + 1913799868) cAdvK shcrNat ∧
      KemShCrMPrimRAMWithin ℓ X25519Pt MP.sP w (2 * T_prim) (ramLinkFactor * D_A + D_cli_prim_flat)
        cAdvK shcrNat) ∧
    KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
      pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim
        (ramLinkFactor * D_A + D_cli_prim_flat) cAdvK := by
  intro P MP qDR qInst b_ki T_prim cAdvK Re
  let nIO := sessionIOBound ℓ qep n
  let qTot := b.q_total + qStart + qDR
  have hPt : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := x25519Pt_fixed_width; intro p; rw [hEq p]; exact hk
  have ⟨hw64, hw192⟩ := hWin
  have hW_model := cliRAMWidthOK_model_of_addrBudget S ℓ qep b qStart qs w T_A n hW
  let slotWords := max (wordsFor w (2 * nIO + 1)) (1 + wordsFor w ramWireMin)
  obtain ⟨G_geom, hSlotIO, hSlotA, hSlotIn, hSlotN⟩ := bankGeom_of_nIO_ramWidthOK hWin hW_model
  have hPow := G_geom.pow_eq
  -- Stage 1 (`j = 0 → 1`): Parametric Hop-1 Adapter (`hStage1`)
  obtain ⟨r_A, initP0, g_ad, hRA_le, hInitP0, hInitP0Pres, hZeroAd, hDeqAd, hSubAdOf⟩ :=
    hStage1 G_geom hSlotIO hSlotA
  -- Stage 2 (`j = 1 → 2`): Composition `#66 kindRed` (`kiInner_haltedKind`)
  have hSubAdOf' : ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      (PE : KiPrimEnv ℓ X25519Pt spec_out ansOut mode clsP),
      ∃ sub_ad : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) nIO (fun _ => True)
          Unit r_A w slotWords initP0 1,
        sub_ad.comp () = g_ad ∧ sub_ad.aInLen = 0 ∧ sub_ad.numCallers = 3 ∧
        sub_ad.codeLen ≤ 15 * D_A + 4100000 ∧
        sub_ad.instrBitsBound ≤ 512 * D_A + 354500000 - natFieldBits r_A ∧
        sub_ad.timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n := by
    intro ιOut spec_out _ _ ansOut mode clsP PE
    obtain ⟨sub_ad, h1, h2, h3, h4, h5, h6⟩ := hSubAdOf PE
    exact ⟨sub_ad, h1, h2, h3, h4, by omega, h6⟩
  have hBh' : BhTargetAdvPerInstanceBounded S B_A b qStart qs :=
    ⟨hBh.1, hBh.2.1, hBh.2.2.1, hBh.2.2.2.1, hBh.2.2.2.2.1,
     hBh.2.2.2.2.2.1, hBh.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.2⟩
  obtain ⟨c_R_exec, g_kind, hcExecMin, hQB_k, hFit_k, hMP_k, hAdvEq_k, hSubKindOf⟩ :=
    kiInner_haltedKind S ℓ lawful_x25519Pt x25519Pt_fixed_width hS P realPEParams.C
      realPEParams.Q.K qep x25519DecT x25519EncT CryptoGames.RFC7748.x25519Dh
      CryptoGames.RFC7748.x25519EncPt CryptoGames.RFC7748.x25519Delta
      hP (modelPrims_spqrOutBounded X realPEParams) (realSessionGroupAndKemOK hℓ)
      b qStart qs hqs w n hWin (by unfold cliWireMin at hnMin; exact hnMin) hnMax
      (model_ramWidthOK_kind_of_addrBudget hW_model) ⟨1, by decide⟩ G_geom hInitP0Pres
      g_ad (15 * D_A + 4100000) (512 * D_A + 354500000 - natFieldBits r_A)
      (cliTimeAdapted S ℓ qep b qStart qs T_A n) 3 le_rfl hSubAdOf'
      (isQueryBoundP_mono_pred _
        (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hZeroAd)
      hSlotIO B_A hBh' hFitIOBA hFitKiBA (hDeqAd X hP)
  obtain ⟨sub_sd, hCompSD, hAInSD, hCallSD, hCodeSD, hBitsSD, hTimeSD⟩ :=
    hSubKindOf (kiPrimEnv_sigDdh ℓ X25519Pt)
  obtain ⟨sub_sc, hCompSC, hAInSC, hCallSC, hCodeSC, hBitsSC, hTimeSC⟩ :=
    hSubKindOf (kiPrimEnv_shcr ℓ X25519Pt)
  have hSubTimeLe :
      cliTimeAdapted S ℓ qep b qStart qs T_A n +
        3 * (4 * ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO +
          2 ^ 17 * modelStepCostMin S ℓ qep b qStart qs) +
        qTot * (nIO + 21 * w + 160) + b_ki.q_total * kiGameQueryGlue w 7 n + 300 ≤
      3 * cliTimeKi S ℓ qep b qStart qs T_A n + b_ki.q_total * kiGameQueryGlue w 7 n + 300 := by
    have hGlueSum : qTot * (nIO + 21 * w + 160) ≤ linkOverhead qTot nIO := by
      have h1 : nIO + 21 * w + 160 ≤ 1024 * (nIO + 1) := by
        have hRW : cliWireMin = 65536 := rfl
        have hNLeIO : n ≤ nIO := n_le_sessionIOBound ℓ qep n
        omega
      have h2 : qTot * (nIO + 21 * w + 160) ≤ qTot * (1024 * (nIO + 1)) := Nat.mul_le_mul_left qTot h1
      have h3 : qTot * (1024 * (nIO + 1)) ≤ linkOverhead qTot nIO := by
        unfold linkOverhead; have : qTot * (1024 * (nIO + 1)) + 1024 * (nIO + 1) =
          1024 * ((qTot + 1) * (nIO + 1)) := by ring
        omega
      omega
    unfold cliTimeKi modelTimeKi
    dsimp only [qTot, qDR, nIO] at hGlueSum ⊢
    omega
  have hcExecAdv : c_R_exec ≤ cAdvK := by
    have h1 : c_R_exec ≤ modelAdvKMPrimCap S ℓ qep b qStart qs :=
      le_trans hcExecMin (Nat.min_le_left _ _)
    unfold cAdvK cliAdvKMPrimCap; dsimp only; omega
  have hcExecBank : c_R_exec ≤ bankSz w := by
    have h1 : c_R_exec ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
      have hMin : ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO ≤
          modelRAMTime S ℓ qep b qStart qs nIO :=
        ramTime_mono (Nat.min_le_left _ _) le_rfl le_rfl
      have hC : modelStepCostMin S ℓ qep b qStart qs ≤
          ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO := by
        unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
      exact le_trans hcExecMin (le_trans hC hMin)
    have h2 : modelRAMTime S ℓ qep b qStart qs nIO ≤
        modelAddrBudget S ℓ qep b qStart qs (cliTimeAdapted S ℓ qep b qStart qs T_A n) n := by
      have hM : modelRAMTime S ℓ qep b qStart qs nIO ≤
          ramTime (CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
            CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) qTot nIO :=
        ramTime_mono (Nat.le_add_right _ _) le_rfl le_rfl
      unfold modelAddrBudget; dsimp only [qTot, qDR, qInst, nIO] at hM ⊢; omega
    have hWVal := ramWidthOK_lt_two_pow hW_model
    have hLt : 16 * modelAddrBudget S ℓ qep b qStart qs (cliTimeAdapted S ℓ qep b qStart qs T_A n) n <
        (16 * modelAddrBudget S ℓ qep b qStart qs (cliTimeAdapted S ℓ qep b qStart qs T_A n) n +
          sessionIOBound ℓ qep n + 1) * (w + 1) :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    clear * - h1 h2 hWVal hLt hPow; omega
  have hCodeSmall : (15 * D_A + 4100000) + 14500000 + 25000000 < immCapC := by
    have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    unfold Fits ramLinkFactor at hFitDA
    unfold immCapC; omega
  -- Stage 3 (`j = 2 → 3`): Close all 3 PQXDH primitives!
  set oa_t : OracleComp (unifSpec + keyIndSpec S) Bool :=
    Re.kindRed.eval (fun _ => B_A) ()
  obtain ⟨⟨sigNat, hSigQ, hSigRAM⟩, ⟨gdhNat, hGdhQ, hGdhRAM⟩, ⟨shcrNat, hShcrQ, hShcrRAM⟩, hComb⟩ :=
    flatLink_clause2_of_kiInner (MP := MP) hPt hS hP (modelPrims_spqrOutBounded X realPEParams) δ_kem hKem
      hWin (by unfold cliWireMin at hnMin; exact hnMin) hnMax
      (ramWidthOK_pqxdh_of_modelAddrBudget hW_model) hcExecAdv hcExecBank
      ⟨2, by decide⟩ (by decide) G_geom hSlotIn hSlotN hInitP0 g_kind
      ((15 * D_A + 4100000) + 14500000) (512 * D_A + 685500000) 6 le_rfl hCodeSmall
      hQB_k hFit_k hMP_k
      sub_sd hCompSD hAInSD hCallSD hCodeSD (by omega) (le_trans hTimeSD hSubTimeLe)
      sub_sc hCompSC hAInSC hCallSC hCodeSC (by omega) (le_trans hTimeSC hSubTimeLe)
      oa_t hAdvEq_k
  refine ⟨⟨sigNat, hSigQ,
      gapSigMPrimRAMWithin_mono_D (by omega) hSigRAM,
      gapSigMPrimRAMWithin_mono_D (by unfold ramLinkFactor D_cli_prim_flat; omega) hSigRAM⟩,
    ⟨gdhNat, hGdhQ,
      gapDhMPrimRAMWithin_mono_D (by omega) hGdhRAM,
      gapDhMPrimRAMWithin_mono_D (by unfold ramLinkFactor D_cli_prim_flat; omega) hGdhRAM⟩,
    ⟨shcrNat, hShcrQ,
      kemShCrMPrimRAMWithin_mono_D (by omega) hShcrRAM,
      kemShCrMPrimRAMWithin_mono_D (by unfold ramLinkFactor D_cli_prim_flat; omega) hShcrRAM⟩,
    hComb (ramLinkFactor * D_A + D_cli_prim_flat)
      (by unfold ramLinkFactor D_cli_prim_flat; omega)
      (by unfold ramLinkFactor D_cli_prim_flat; omega)
      (by unfold ramLinkFactor D_cli_prim_flat; omega)⟩

/-- **Deliverable 3 (Clean Headline Form) — Flat 3-Stage CLI Clause-2 Handshake Bound:**
for every `(T_A, D_A)`-bounded native word-RAM CLI adversary `A` (`n ≤ ramWireMax`), bounds
`KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()⟩` by
`pqxdhKeyIndMPrimInSecBoundδ` at **`D_prim = ramLinkFactor * D_A + 2 ^ 31`** (**`256 MiB`**,
exponent **1** on `ramLinkFactor`, eliminating the entire `2 ^ 30 · D_A + 2 ^ 72` = `4 PB`
nested blowup)! -/
theorem flatLink_cli_clause2_keyInd
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitDA : Fits w (ramLinkFactor * D_A))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A)) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let b_ki := keyIndReductionBudget S qStart b
    let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro (cliTimeKi S ℓ qep b qStart qs T_A n) (n + 2 ^ 18)
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()⟩ ≤
      pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim
        (ramLinkFactor * D_A + D_cli_prim_flat) cAdvK := by
  have hW_adapt := cli_ramWidthOK_adapt_of_addrBudget hW
  exact (flatLink_cli_clause2_of_stage1 S ℓ hS X hP δ_kem hKem qep hℓ b qStart qs hqs
    w n T_A D_A hWin hnMin hnMax hW hFitDA
    (cliDslBA_hop1 S ℓ b qStart A)
    (cliDslBA_hop1_perInstanceQueryBounds S ℓ A b qStart qs hA_inst).1
    (cliDslBA_hop1_allQueriesFit S ℓ qep n b qStart A hA_ram.2).1
    (allBhKiQueriesFit_cliDslBA_hop1 S ℓ qep n b qStart A hA_ram.2)
    (fun G_geom hSlotIO hSlotA => by
      obtain ⟨r_A, initP0, g_ad, hRA_le, hInitP0, hInitP0Pres, hZeroAd, hDeqAd, hSubAdOf⟩ :=
        kiInner_cliHop1_adapt S hS ℓ qep hℓ b qStart qs w n T_A D_A hWin hW_adapt
          (by unfold Fits ramLinkFactor at hFitDA; unfold Fits; omega)
          G_geom hSlotIO hSlotA A hA_inst hA_ram
      exact ⟨r_A, initP0, g_ad, hRA_le, hInitP0, hInitP0Pres, hZeroAd, hDeqAd, fun PE => by
        obtain ⟨sub_ad, h1, h2, h3, h4, h5, h6⟩ := hSubAdOf PE
        exact ⟨sub_ad, h1, h2, h3, by omega, h5, h6⟩⟩)).2.2.2

end Deliverable3Cli

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst
