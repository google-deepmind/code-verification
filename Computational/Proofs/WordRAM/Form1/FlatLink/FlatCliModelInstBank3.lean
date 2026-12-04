/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted appears in exported flat-linked CLI Clause-1 theorems
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Tight27 -- proof-setup: allow-public-import cliHop1Transducer, cliHop1PhaseResidual_of_ramWidthOK, cliHop1QueryCodecSpecTotal appear in exported tight relocation bound
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import cliDslBA_hop1 appears in exported flat-linked CLI Clause-1 theorems
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import KeyIndMPrimRAMWithinWords, KeyIndMPrimSharedRoWitness, deqOnAnsAt appear in exported flat-linked CLI Clause-1 raw theorem
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in exported tight CLI adapter relocation bound
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkTwoKind
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3Abort
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Ring

/-!
# Deliverable 1 — Concrete Flat 2-Stage CLI Clause-1 Bound (`D_cli_flat = 2 ^ 29 = 64 MiB`)

Untrusted, proofs only (`0` edits to `Specifications/`, `Theorems/`, `comparator/`, `scripts/`,
`Computational.lean`, `FlatBank3.lean`; `0` `sorry`, `std3` axioms only).

Instantiates `FlatBank3Abort.flatBank3Abort_keyInd_link_slack` + `fb3aCapsFiveOK_of_resamp` +
`fb3aTimeSlack_le_cliTimeKi` with the concrete Hop-1 CLI adapter `cliHop1Transducer`
(`CliHop1Tight27`) and Composition `#66 kindRed` `haltedKindWideTransducer` (`CompLinearReloc`),
proving:

1. **Tight `cliHop1Transducer` relocation bound (`cliHop1Transducer_relocBitsTight_le_tight`):**
   counts all 7 active query templates of `cliHop1QueryCodeTotal` at their exact `1` query /
   `1` halt / `0` macro counts, dropping `relocTransducer1BitsTight R_c` from `354M` to
   **`≤ 126,500,000`** bits (`15.08 MiB`).
2. **Deliverable 1 — Flat 2-Stage CLI Clause-1 (`flatLink_cli_clause1_keyInd_raw` &
   `flatLink_cli_clause1_keyInd`):**
   links `A → adapter → kindRed` in a single Bank-`0..3` flat program (`4 * 2 ^ (w - 4)` address
   ceiling), achieving:
   * exact raw description cap **`512 * D_A + 457,152,040`** bits (`≈ 54.50 MiB`),
   * clean power-of-2 cap **`ramLinkFactor * D_A + 2 ^ 29`** (**`64 MiB`**, adversary exponent
     **1**, down from `ramLinkFactor ^ 2 * D_A + 2 ^ 62`),
   * split-aware time slack `T_exec + 64 * c_exec + 12 * W_exec ≤ cliTimeKi S ℓ qep b qStart qs T_A n`,
   * `KeyIndMPrimRAMWithinWords`, `KeyIndMPrimRAMWithin`, `deqOnAnsAt`, exact
     `KeyInd1KeyRealAdvantage` equality, and `InSecKeyInd1KeyRealMPrim` bound!
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinBudget
  GameWireCodec LawfulBitCodec OracleRAMTransducer RAMCfg RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt TransducerWireSpec WireCodec ansBudgetSum eqOnAnsAt evalOracleRAM evalRAMPhase
  linkOverhead natFieldBits ramCanonQueriesWhere ramInstrBits ramLinkFactor ramProgramBits
  ramQueryIOK ramRunHaltsAt ramRunPhase ramTime ramTime0 ramTimeK ramWireMax restrictAnsAt
  runRAMHandleLoop stepFuel supportAnsAt wordsFor)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KeyIndAdversary
  KeyInd1KeyRealAdvantage KeyIndQuery Primitives QueryBounded QueryBudget Setup isGameQuery
  keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget ramWireMin)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (BHDRCtlQuery CliGameAdversary CliGameAdversaryPerInstanceBounded
  UnreachedPqxdhPrimitives bhCtlUnStart bhKindCounts bhQueryKind cliGameAdversaryReassoc
  keyIndReductionBudget modelPrims)
open CryptoVerification.E2E.RAM (BhCliG BhG adapterWire modelRAMTime modelRAMTimeByKind)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA InSecKeyInd1KeyRealMPrim KeyIndMPrimRAMWithin
  MPrimGA ModelPrimBundle cliAdapterStepCostMin cliAddrBudget cliAdvKMPrimCap cliGameAnsBudget
  cliModelPrimsA cliTimeAdapted cliTimeKi cliWireMin modelAddrBudget modelAdvKMPrimCap
  modelStepCostMin modelWireMin mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops PB PU32 Sig Ty
  atomicPureOps atomicSig bundleT hdrT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compileComp)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInOpt PhaseOKG
  answersInOpt_liftImpl compileRedB phaseOKG_coup phaseOKG_of_genOKC
  transducer_eval_eq_opt_of_kernel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  runRAMHandleLoop_inl runRAMHandleLoop_inr runRAMHandleLoop_pure simulateQ_liftImpl
  wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (cliRAMWidthOK_model_of_addrBudget
  keyIndMPrimRAMWithinWords_mono_D keyIndMPrimRAMWithin_mono_D lawful_x25519Pt
  realSessionGroupAndKemOK x25519Pt_fixed_width)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
  (cliGameAnsBudget_le_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (cliHop1PhaseResidual_of_ramWidthOK
  cliHop1PhaseResidual_of_ramWidthOK_rc_caps27 cliHop1_handle_halts_canon_flat
  cliHop1_resp_bits_le_cliBudget encode_bhCli_sigma_eq hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (Hop1StepRelCanon NoSamples
  adapterBridgeCompatJR adapterCompileIfaceR adapterSampCodeR adapterWireIsoR
  cliAdapterHop1PureSat cliAdapterHop1PureSat_queriesIn_active cliAdapterHop1PureSat_static_bounds
  cliHop1Transducer e2eBhAdapterCodecSat hop1ActiveTag hop1EMF hop1EMF_extOKOn hop1ExtraTbl
  hop1KFuel0 hop1KFuel1 hop1OnlyBhQBufOK hop1StepMax hop1_stepMax_and_time_bounds
  isQueryBoundP_evalKernel_of_hop1Phases pureAdapterRedOf qStart_and_width_bounds
  simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (allBhKiQueriesFit_cliDslBA_hop1
  bhAnsBudgetTight_le_sessionGameAnsBound bhGoodAns eqOnAnsPred_simMPrimAdv_of_restrictHonest
  hop1HonestW isQueryBoundP_cliGameAdversaryReassoc_counts lawful_bhCliGA_domain
  shortAnsNonemptyAt_hop1)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodeTotal
  cliHop1QueryCodecSpecTotal ctlClampDesCode_length rrClampDesCode_length)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Tight27
  (cliHop1Transducer_raw_len_and_descBits_le)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc (cliAdapterHop1Prog_tight_bounds
  cliAdapterHop1PureSat_tight_eq cliHop1QueryCodeTotal_lQ_eq compLen_hop1_le hop1E2ETagLen
  hop1OpLen hop1TagLen)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliAdapterHop1Handle
  cliAdapterHop1Prog cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch cliDslBA_hop1
  cliDslBA_hop1_allQueriesFit cliDslBA_hop1_perInstanceQueryBounds)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  KeyIndMPrimRAMWithinWords KeyIndMPrimSharedRoWitness bhAnsBudgetTight deqOnAnsAt deqOnAnsPred
  keyInd1KeyReal_advantage_eq_of_deqOnAnsAt keyIndMPrimSharedRoWitness_mono_D
  le_inSecKeyInd1KeyRealMPrim restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (PlainExt PlainGen QueryCountsOK
  compileComp_concreteExtCodeC_counts plainExt_compFullEMFInst plainExt_loopBase
  plainGen_atomicSampCodeR queryCountsOK_compKindQueryCode17)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (codeQueryNS codeQueryNS_length
  keyIndChalSer keyIndRespDesCode keyIndRespDesCode_length nwSerCodeS
  nwSerCodeS_length optBaseTailDesCode_length qSeg1S sLayKDesCode_length zeroLenGuardBlk
  zeroLenGuardBlk_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg isPlainInstr
  plainProg_append plainProg_cons plainProg_counts_zero progHaltCount progHaltCount_append
  progHaltCount_le_length progMacroCount progMacroCount_append progMacroCount_le_length
  progQueryCount progQueryCount_append progQueryCount_le_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (compQW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (concreteCompileComp_okAtOn_on
  gen_of_concreteOn_ops)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (answersIn_restrictHonest_comp mpArgsOfBundle phaseOKG_mono_rel phaseOKG_support_of_answersIn
  phaseOK_support_of_answersIn ramPhaseHaltsAt_of_stepAt ramPhaseHaltsStepAt_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst
  compTwoOpsInst haltedKindWideBaseTransducer haltedKindWideTransducer
  haltedKindWideTransducer_bundle haltedKindWideTransducer_noHkdf mprimMinBudget
  mprimMinBudget_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
  (haltedKindResidualWide17_of_obligations haltedKindResidualWide17_of_obligations_rc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed (kindP6Obligations_spec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCode17
  compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose
  (kindChainWithin_to_modelAdvKLink kindObsChain_to_modelAdvKLink)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos zeroStepAtZero)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compFullTbl compUnInl)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3Abort (fb3aCapsFiveOK_of_resamp
  fb3aTimeSlack_le_cliTimeKi flatBank3Abort_keyInd_link_slack
  flatBank3Abort_keyInd_link_slack_sharedRo)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom FB3AParams)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv (FB3AStage1Spec
  fb3aStepGlueA)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1 (fb3aHonestW
  fb3aStage1QBufOK fb3aStepGlueBh fb3aStepGlueR1Mp)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats (advHaltSitesAux_length_eq_progHaltCount
  advQH_sum_le_length advQuerySitesAux_length_eq_progQueryCount
  haltedKindWideTransducer_relocBitsTight_le relocTransducer1BitsTight_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono withKindFuels)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz immCapC)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt clsPredTwoSum
  wordsFor_le_self wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.WireTransport (eval_transport)

/-! ## §1. Tight `cliHop1Transducer` `relocTransducer1BitsTight` Bound (`≤ 126,500,000` bits) -/

section TightHop1Reloc

/-- Flat 2-stage CLI Clause-1 additive description-bit cap: **`2 ^ 29` = `64 MiB`**
(`536,870,912` bits, down from `2 ^ 62` — with `> 79,700,000` bits headroom above the exact raw
bound `457,152,040` bits!). -/
abbrev D_cli_flat : ℕ := 2 ^ 29

/-- **Tight `relocTransducer1BitsTight` bound for `cliHop1Transducer` (`≤ 126,500,000` bits):**
delegates to `FlatCliModelInstStats.cliHop1Transducer_relocBitsTight_le_tight`. -/
theorem cliHop1Transducer_relocBitsTight_le_tight (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    relocTransducer1BitsTight R ≤ 126500000 ∧
    R.initP.length ≤ 340 ∧
    R.handleP.length ≤ 91267 ∧
    R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 :=
  Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats.cliHop1Transducer_relocBitsTight_le_tight
    S ℓ qep b qStart qs w n hwWin hS hℓ hW

end TightHop1Reloc

/-! ## §2. Concrete `FB3AStage1Spec` & Helpers for `cliHop1Transducer` -/

section Stage1Builder

private theorem ramCanonQueriesWhere_onlyBh_to_fb3a {r : ℕ} (S : Setup) (ℓ w nIO T : ℕ)
    (p : RAMProgram r) (ansW : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → ℕ) :
    ∀ (fuel : ℕ) {c : RAMCfg r},
      ramCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (hop1OnlyBhQBufOK S ℓ nIO) p T ansW fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (fb3aStage1QBufOK (Pt := X25519Pt) S ℓ nIO) p T ansW fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, h => by
      dsimp only [ramCanonQueriesWhere] at h ⊢
      refine ⟨?_, fun st hst => ?_⟩
      · cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len out outLen =>
                intro hPre
                rw [hpc] at h
                obtain ⟨hLen, bq, hBs⟩ := h.1 hPre
                rw [hBs]
                exact ⟨hLen, bq, rfl⟩
            | _ => trivial
      · have hst' := h.2 st hst
        cases st with
        | next c' => exact ramCanonQueriesWhere_onlyBh_to_fb3a S ℓ w nIO T p ansW fuel hst'
        | fault => trivial
        | halt _ _ => trivial

private theorem ramPhaseCanonQueriesWhere_onlyBh_to_fb3a {r : ℕ} (S : Setup) (ℓ w nIO T : ℕ)
    (p : RAMProgram r) (ansW : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → ℕ)
    (snap : RAMSnapshot r) (inp : List Bool)
    (h : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1OnlyBhQBufOK S ℓ nIO) p T ansW snap inp) :
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (fb3aStage1QBufOK (Pt := X25519Pt) S ℓ nIO) p T ansW snap inp :=
  fun c₀ hL => ramCanonQueriesWhere_onlyBh_to_fb3a S ℓ w nIO T p ansW T (h c₀ hL)

private theorem ramCanonQueriesWhere_onlyBh_to_noFalse {r : ℕ} (S : Setup) (ℓ w nIO T : ℕ)
    (p : RAMProgram r) (ansW : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → ℕ) :
    ∀ (fuel : ℕ) {c : RAMCfg r},
      ramCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (hop1OnlyBhQBufOK S ℓ nIO) p T ansW fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (fun _ bs => match bs with | false :: _ => False | _ => True) p T ansW fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, h => by
      dsimp only [ramCanonQueriesWhere] at h ⊢
      refine ⟨?_, fun st hst => ?_⟩
      · cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len out outLen =>
                intro hPre
                rw [hpc] at h
                obtain ⟨_, _, hBs⟩ := h.1 hPre
                rw [hBs]; trivial
            | _ => trivial
      · have hst' := h.2 st hst
        cases st with
        | next c' => exact ramCanonQueriesWhere_onlyBh_to_noFalse S ℓ w nIO T p ansW fuel hst'
        | fault => trivial
        | halt _ _ => trivial

private theorem ramPhaseCanonQueriesWhere_onlyBh_to_noFalse {r : ℕ} (S : Setup) (ℓ w nIO T : ℕ)
    (p : RAMProgram r) (ansW : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → ℕ)
    (snap : RAMSnapshot r) (inp : List Bool)
    (h : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1OnlyBhQBufOK S ℓ nIO) p T ansW snap inp) :
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (fun _ bs => match bs with | false :: _ => False | _ => True) p T ansW snap inp :=
  fun c₀ hL => ramCanonQueriesWhere_onlyBh_to_noFalse S ℓ w nIO T p ansW T (h c₀ hL)

private theorem ramPhaseHaltsStepAt_mono_mem_b3 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S_mem : ℕ} {ansB : W.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {Post₁ Post₂ : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {inp : List Bool}
    (hImp : ∀ out sn, memOK sn.touched → Post₁ out sn → Post₂ out sn)
    (h : RAMPhaseHaltsStepAt W w p T Q S_mem ansB memOK Post₁ snap inp) :
    RAMPhaseHaltsStepAt W w p T Q S_mem ansB memOK Post₂ snap inp := by
  obtain ⟨c₀, hLoad, hRun⟩ := h
  refine ⟨c₀, hLoad, ?_⟩
  have go : ∀ (fuel : ℕ) {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S_mem ansB memOK Post₁ fuel c →
      ramRunHaltsAt W w p T Q S_mem ansB memOK Post₂ fuel c := by
    intro fuel
    induction fuel with
    | zero => intro _ hf; nomatch hf
    | succ fuel ih =>
        intro c ⟨ht, hq, hs, hm, hpre, hnext⟩
        refine ⟨ht, hq, hs, hm, hpre, fun st hst => ?_⟩
        cases st with
        | fault => exact hnext .fault hst
        | halt out c' =>
            obtain ⟨ht', hq', hs', hm', hp'⟩ := hnext (.halt out c') hst
            exact ⟨ht', hq', hs', hm', hImp out _ hm' hp'⟩
        | next c' => exact ih (hnext (.next c') hst)
  exact go T hRun

private theorem abstract_cliHop1_stage1_bundle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (qcSpec : Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.CliHop1QueryCodecSpec S ℓ w hwWin)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (hOps : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps
      (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched.hop1PureOpOK ℓ) P_sat)
    (hU : Computational.Proofs.WordRAM.Compile.CompileSimOn.RedQueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (hEval : ∀ (MP : ModelPrimBundle ℓ X25519Pt) (A : CliGameAdversary S ℓ (BitVec 512)),
      simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (P_sat.eval (fun _ => cliGameAdversaryReassoc A) ()) =
      cliDslBA_hop1 S ℓ b qStart A)
    (W0 : Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.CliHop1PhaseWitness S ℓ P_sat.σ
      (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q)
    (hOK : Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.CliHop1PhaseResidualOKOf S ℓ qep b
      qStart qs w n hwWin qcSpec P_sat W0)
    (hRespCli : ∀ (m : ℕ) (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain),
      W0.Reach m s → (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp
          (adapterCompileIfaceR S ℓ w (hwPos hwWin)) qcSpec.A
          (wireEval P_sat.handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          cliGameAnsBudget S ℓ qep gq)
    (hHaltS_cli : ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k →
      0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) k) →
      (∀ a ∈ snap.touched, a < ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)) →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      let R₁ := withKindFuels (compileRedB 35 w (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qcSpec.qc)
        P_sat W0.rc)
        [hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n), hop1KFuel1 (sessionIOBound ℓ qep n)]
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R₁.handleP
        (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq) 1 W0.S_mem
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
        (fun touched => ∀ a ∈ touched, a < ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
        (fun out snap' =>
          out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, (adapterWire S ℓ).game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            W0.Reach m s')
        snap (BitCodec.encode gq)) :
    let hw0 := hwPos hwWin
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt)
      (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let R₁ := withKindFuels (compileRedB 35 w E EC P_sat W0.rc)
      [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    ∃ (S1 : FB3AStage1Spec S ℓ X25519Pt w n (cliGameAnsBudget S ℓ qep) nIO qTot (ramTime c1_exec qTot nIO)
        (adapterWire S ℓ) R₁),
      R₁.r ≤ 256 ∧
      R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + R₁.tFin ≤ ramTime c1_exec qTot nIO ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        R₁.initP R₁.tInit
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (bhAnsBudgetTight S ℓ))
        (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) ∧
      (∀ (qRem' : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
        S1.Inv_loop (qRem' + 1) rem snap → 0 < rem (S1.kindOf gq) → (BitCodec.encode gq).length ≤ n →
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
          (fun _ bs => match bs with | false :: _ => False | _ => True)
          R₁.handleP (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (bhAnsBudgetTight S ℓ))
          snap (BitCodec.encode gq)) ∧
      (∀ (qRem : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
        S1.Inv_loop qRem rem snap →
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
          (fun _ bs => match bs with | false :: _ => False | _ => True)
          R₁.finishP R₁.tFin
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (bhAnsBudgetTight S ℓ))
          snap (BitCodec.encode bOut)) ∧
      ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
        CliGameAdversaryPerInstanceBounded A b qStart qs →
        AllQueriesFit n (cliGameAdversaryReassoc A) →
        IsQueryBoundP (cliGameAdversaryReassoc A) (fun t => liftPred (fun _ => true) t = true) qTot ∧
        (∀ k : Fin S1.K, IsQueryBoundP (cliGameAdversaryReassoc A)
          (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k)) ∧
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (bhAnsBudgetTight S ℓ)))
            (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ) (fun _ => cliGameAdversaryReassoc A) () qTot))
          (fun t => liftPred (clsPredTwoSum 0) t = true) c1_exec ∧
        ∀ (X : UnreachedPqxdhPrimitives),
          CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
          let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
          deqOnAnsPred (spec := BhG S ℓ)
            (fun q a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧
              Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.BhAnsWordWFSat w S ℓ q a)
            (cliDslBA_hop1 S ℓ b qStart A)
            (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
              (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ)
                (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  intro hw0 qDR qTot nIO c1_exec E EC R₁
  let nAns := sessionGameAnsBound ℓ qep n
  have hw64 : 64 ≤ w := hwWin.1
  have ⟨_, _, _, _, _, _, hFixFuel, hReachI, hReachS, _, _, _, _, _, _, _, _, hFsLe,
    _, _, _, hHaltI, hHaltS, hHaltF⟩ := hOK
  let eW := adapterWireIsoR S ℓ w hw0
  let P_base := compileRedB 35 w E EC P_sat W0.rc
  let ws := adapterWire S ℓ
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  let counts := bhKindCounts b qStart qDR
  let stepMax := hop1StepMax w S ℓ b qStart nIO
  have hrR : R₁.r ≤ 256 := by show numRegs ≤ 256; unfold numRegs; decide
  obtain ⟨hTimeLe, _, hStepFuelLe⟩ :=
    hop1_stepMax_and_time_bounds S ℓ qep b qStart qDR w n hw64 P_base hFixFuel
  obtain ⟨hInitOK, hStepOK_canon, hRemUpd, _, hHonestKernelEq⟩ :=
    AutoFlatlinkTwoKind.hop1_phaseOK_and_kernelEq S ℓ qep b qStart qs w n hwWin qcSpec P_sat
      (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched.hop1PureOpOK ℓ) hOps
      (hop1EMF_extOKOn ℓ w 35 hw64 (by norm_num)) hU W0 hOK
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
  let InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop :=
    fun m rem snap => m ≤ qTot ∧ (∀ k, rem k ≤ counts k) ∧ memOK snap.touched ∧
      ∃ s, W0.InvN m rem snap s ∧ W0.Reach m s
  let InvH : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop :=
    fun m rem snap => m ≤ qTot ∧ (∀ k, rem k ≤ counts k) ∧
      ∃ s, W0.InvN m rem snap s ∧ W0.Reach m s
  have hHonEq : fb3aHonestW w S ℓ X25519Pt = hop1HonestW w S ℓ := by
    funext q a; rcases q with _ | _ <;> rfl
  have hAnsHonest := answersIn_restrictHonest_comp eW (hop1HonestW w S ℓ) qcSpec.A qcSpec.honest_to_A
  let S1 : FB3AStage1Spec S ℓ X25519Pt w n (cliGameAnsBudget S ℓ qep) nIO qTot (ramTime c1_exec qTot nIO) ws R₁ :=
    { K := 2, kindOf := bhQueryKind, counts := counts, stepMax := stepMax
      qInit := 0, qKind := fun _ => 1, qFin := 0, Inv_loop := InvL, Inv_honest := InvH
      hEncQ := fun _ => rfl, hInEnc := rfl, hAOutEnc := fun _ => rfl, hOutDec := fun _ => rfl
      hStepLe := hStepFuelLe
      hInitHalts := fun o ho => by
        obtain ⟨out, c, rfl, ht, hq, _, hMem, s₀, hI₀, hR₀⟩ := ramPhaseHaltsAt_of_stepAt hHaltI.1 o ho
        exact ⟨out, c, rfl, ht, hq, hMem, le_rfl, fun _ => le_rfl, hMem, s₀, hI₀, hR₀⟩
      hInitCanon := ramPhaseCanonQueriesWhere_onlyBh_to_fb3a S ℓ w nIO R₁.tInit R₁.initP ansW
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()) hHaltI.2
      hHandle := fun qRem' rem snap gq ⟨hqLe, hrem, hTch, s, hI, hR⟩ hpos hlen => by
        obtain ⟨_, hCH⟩ := hHaltS qRem' rem snap s gq (Nat.lt_of_succ_le hqLe) hpos hrem hTch hI hR hlen
        have hSH_cli := hHaltS_cli qRem' rem snap s gq (Nat.lt_of_succ_le hqLe) hpos hrem hTch hI hR hlen
        exact ⟨fun o ho => by
          obtain ⟨out, c, rfl, ht, hq, _, hMem, hLenCli, hEnc, s', hI', hR'⟩ := ramPhaseHaltsAt_of_stepAt hSH_cli o ho
          exact ⟨out, c, rfl, ht, hq, hMem, hEnc, hLenCli, Nat.le_of_succ_le hqLe, hRemUpd rem gq hrem, hMem, s', hI', hR'⟩,
          ramPhaseCanonQueriesWhere_onlyBh_to_fb3a S ℓ w nIO _ R₁.handleP ansW snap (BitCodec.encode gq) hCH⟩
      hFin := fun qRem rem snap bOut ⟨hqLe, hrem, hTch, s, hI, hR⟩ => by
        obtain ⟨hFH, hFC⟩ := hHaltF qRem rem snap s bOut hqLe hrem hTch hI hR
        exact ⟨fun o ho => by
          obtain ⟨out, c, rfl, ht, hq, _, hMem, hDec⟩ := ramPhaseHaltsAt_of_stepAt hFH o ho
          exact ⟨out, c, rfl, ht, hq, hMem, hDec⟩,
          ramPhaseCanonQueriesWhere_onlyBh_to_fb3a S ℓ w nIO R₁.tFin R₁.finishP ansW snap (BitCodec.encode bOut) hFC⟩
      hInitHonest := fun p₀ hp₀ => by
        rw [hHonEq] at hp₀
        obtain ⟨v₀, hv₀G, _, _, hI₀⟩ := phaseOK_support_of_answersIn eW w RAMMacros.none
          (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A R₁.initP R₁.tInit
          (RAMSnapshot.empty numRegs) (BitCodec.encode ()) P_sat.init (.cons () .nil) id _ hInitOK
          (restrictHonest (hop1HonestW w S ℓ)) hAnsHonest p₀ hp₀
        exact ⟨le_rfl, fun _ => le_rfl, v₀.2, hI₀, hReachI v₀ hv₀G⟩
      hHandleHonest := fun qRem' rem snap gq ⟨hqLe, hrem, s, hI, hR⟩ hpos hlen p hp => by
        rw [hHonEq] at hp
        have hStepM := phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
          R₁.handleP (hFsLe gq hlen) snap (ws.game.encQ gq) P_sat.handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
          (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq
            (W0.InvN qRem' (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1))))
          (hStepOK_canon qRem' rem gq snap s (Nat.lt_of_succ_le hqLe) hpos hrem hlen hI hR)
        obtain ⟨v, hvG, _, hEnc, hDecEq, _, hI'⟩ := phaseOKG_support_of_answersIn eW w RAMMacros.none
          (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A R₁.handleP _ snap
          (BitCodec.encode gq) P_sat.handle _ id _ hStepM
          (restrictHonest (hop1HonestW w S ℓ)) hAnsHonest p hp
        have hOutEq : p.1 = @BitCodec.encode ((BhCliGA S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1) := by
          have h1 := hEnc
          rw [hDecEq] at h1
          dsimp only [id] at h1
          rw [← encode_bhCli_sigma_eq gq ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)] at h1
          exact List.append_cancel_left h1
        have hLenCli : p.1.length ≤ cliGameAnsBudget S ℓ qep gq := by
          rw [hOutEq]
          exact hRespCli (qRem' + 1) s gq hR hlen v hvG
        exact ⟨hEnc, hLenCli, Nat.le_of_succ_le hqLe, hRemUpd rem gq hrem, v.2, hI',
          hReachS qRem' s (Nat.lt_of_succ_le hqLe) hR gq hlen v hvG⟩ }
  have hOnlyBhInit : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (fun _ bs => match bs with | false :: _ => False | _ => True)
      R₁.initP R₁.tInit ansW (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) :=
    ramPhaseCanonQueriesWhere_onlyBh_to_noFalse S ℓ w nIO R₁.tInit R₁.initP ansW
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) hHaltI.2
  have hOnlyBhHandle : ∀ (qRem' : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot R₁.r)
      (gq : (BhCliGA S ℓ).Domain),
      S1.Inv_loop (qRem' + 1) rem snap → 0 < rem (S1.kindOf gq) → (BitCodec.encode gq).length ≤ n →
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws.game gq) ansW snap (BitCodec.encode gq) := by
    intro qRem' rem snap gq hInv hpos hlen
    rcases hInv with ⟨hqLe, hrem, hTch, s, hI, hR⟩
    obtain ⟨_, hCH⟩ := hHaltS qRem' rem snap s gq (Nat.lt_of_succ_le hqLe) hpos hrem hTch hI hR hlen
    exact ramPhaseCanonQueriesWhere_onlyBh_to_noFalse S ℓ w nIO _ R₁.handleP ansW snap
      (BitCodec.encode gq) hCH
  have hOnlyBhFin : ∀ (qRem : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
      S1.Inv_loop qRem rem snap →
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        R₁.finishP R₁.tFin ansW snap (BitCodec.encode bOut) := by
    intro qRem rem snap bOut hInv
    rcases hInv with ⟨hqLe, hrem, hTch, s, hI, hR⟩
    obtain ⟨_, hFC⟩ := hHaltF qRem rem snap s bOut hqLe hrem hTch hI hR
    exact ramPhaseCanonQueriesWhere_onlyBh_to_noFalse S ℓ w nIO R₁.tFin R₁.finishP ansW snap
      (BitCodec.encode bOut) hFC
  refine ⟨S1, hrR, hTimeLe, hOnlyBhInit, hOnlyBhHandle, hOnlyBhFin, fun A hA hFitA => ?_⟩
  obtain ⟨hQTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA
  have hInitH' : RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R₁.initP R₁.tInit 0 W0.S_mem
      ansW memOK (fun _ snap₀ => InvL qTot counts snap₀)
      (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) :=
    ramPhaseHaltsStepAt_mono_mem_b3 (fun _ _ hm hp => ⟨le_rfl, fun _ => le_rfl, hm, hp⟩) hHaltI.1
  have hStepH' : ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
      InvL (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n →
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R₁.handleP
        (stepFuel w R₁.tStep R₁.tStepK ws.game gq) 1 W0.S_mem ansW memOK
        (fun _ snap' => InvL m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w (hop1OnlyBhQBufOK S ℓ nIO)
        R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws.game gq) ansW snap (BitCodec.encode gq) := by
    intro m rem snap gq ⟨hqLe, hrem, hTch, s, hI, hR⟩ hpos hlen
    obtain ⟨hSH, hCH⟩ := hHaltS m rem snap s gq (Nat.lt_of_succ_le hqLe) hpos hrem hTch hI hR hlen
    exact ⟨ramPhaseHaltsStepAt_mono_mem_b3
      (fun _ _ hm hp => ⟨Nat.le_of_succ_le hqLe, hRemUpd rem gq hrem, hm, hp.2⟩) hSH, hCH⟩
  have hFinH' : ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
      InvL m rem snap →
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R₁.finishP R₁.tFin 0 W0.S_mem ansW
        memOK (fun _ _ => True) snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w (hop1OnlyBhQBufOK S ℓ nIO)
        R₁.finishP R₁.tFin ansW snap (BitCodec.encode bOut) := by
    intro m rem snap bOut ⟨hqLe, hrem, hTch, s, hI, hR⟩
    obtain ⟨hFH, hFC⟩ := hHaltF m rem snap s bOut hqLe hrem hTch hI hR
    exact ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ _ => trivial) hFH, hFC⟩
  obtain ⟨hCap0, _⟩ := isQueryBoundP_evalKernel_of_hop1Phases S ℓ w n nIO qTot c1_exec W0.S_mem
    R₁ counts InvL hInitH' hHaltI.2 hStepH' hFinH' (cliGameAdversaryReassoc A) hFitA hKindA
  refine ⟨hQTotA, hKindA, hCap0, fun X hP => ?_⟩
  intro MP
  have hTreeEq := eqOnAnsPred_simMPrimAdv_of_restrictHonest S ℓ (modelPrims X realPEParams) hP
    (modelPrims_spqrOutBounded X realPEParams) (hHonestKernelEq A hA hFitA)
  exact deqOnAnsPred.of_eqOnAnsPred
    ((congrArg (simulateQ (restrictAnsPred (bhGoodAns w S ℓ))) (hEval MP A)).symm.trans hTreeEq)

private theorem cliHop1_stage1_bundle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    ∃ (S1 : FB3AStage1Spec S ℓ X25519Pt w n (cliGameAnsBudget S ℓ qep) nIO qTot (ramTime c1_exec qTot nIO)
        (adapterWire S ℓ) R₁),
      R₁.r ≤ 256 ∧
      R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + R₁.tFin ≤ ramTime c1_exec qTot nIO ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        R₁.initP R₁.tInit
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (bhAnsBudgetTight S ℓ))
        (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) ∧
      (∀ (qRem' : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
        S1.Inv_loop (qRem' + 1) rem snap → 0 < rem (S1.kindOf gq) → (BitCodec.encode gq).length ≤ n →
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
          (fun _ bs => match bs with | false :: _ => False | _ => True)
          R₁.handleP (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (bhAnsBudgetTight S ℓ))
          snap (BitCodec.encode gq)) ∧
      (∀ (qRem : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
        S1.Inv_loop qRem rem snap →
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
          (fun _ bs => match bs with | false :: _ => False | _ => True)
          R₁.finishP R₁.tFin
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (bhAnsBudgetTight S ℓ))
          snap (BitCodec.encode bOut)) ∧
      ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
        CliGameAdversaryPerInstanceBounded A b qStart qs →
        AllQueriesFit n (cliGameAdversaryReassoc A) →
        IsQueryBoundP (cliGameAdversaryReassoc A) (fun t => liftPred (fun _ => true) t = true) qTot ∧
        (∀ k : Fin S1.K, IsQueryBoundP (cliGameAdversaryReassoc A)
          (fun t => liftPred (fun gq => decide (S1.kindOf gq = k)) t = true) (S1.counts k)) ∧
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (bhAnsBudgetTight S ℓ)))
            (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ) (fun _ => cliGameAdversaryReassoc A) () qTot))
          (fun t => liftPred (clsPredTwoSum 0) t = true) c1_exec ∧
        ∀ (X : UnreachedPqxdhPrimitives),
          CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
          let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
          deqOnAnsPred (spec := BhG S ℓ)
            (fun q a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧
              Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.BhAnsWordWFSat w S ℓ q a)
            (cliDslBA_hop1 S ℓ b qStart A)
            (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
              (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ)
                (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  obtain ⟨hqSub2, hq192, _, _⟩ := qStart_and_width_bounds hwWin hℓ hW
  let hw0 := hwPos hwWin
  let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
  obtain ⟨hOps, _, _⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b hw0 hq192
  exact abstract_cliHop1_stage1_bundle S ℓ qep b qStart qs w n hwWin
    (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ)
    (cliAdapterHop1PureSat S ℓ b qStart w hw0)
    hOps
    (cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0)
    (fun MP A => simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq S ℓ b hw0 hqSub2 MP A)
    H.w0 H.ok
    (cliHop1_resp_bits_le_cliBudget S ℓ qep b qStart qs w n hwWin hS hℓ hW)
    (fun m rem snap s gq hm hpos hrem hTch hI hR hlen =>
      (cliHop1_handle_halts_canon_flat S ℓ qep b qStart qs w n hwWin hS hℓ hW
        m rem snap s gq hm hpos hrem hTch hI hR hlen).1)

end Stage1Builder

/-! ## §3. Deliverable 1 — Concrete Flat 2-Stage CLI Clause-1 (`D_cli_flat = 2 ^ 29 = 64 MiB`) -/

section Deliverable1CliClause1

private theorem ramWidthOK_lt_two_pow_b3 {w M nIO : ℕ} (hW : RAMWidthOK w M nIO) :
    (M + nIO + 1) * (w + 1) < 2 ^ w :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)

private theorem ramWidthOK_mono_b3 {w M₁ M₂ nIO : ℕ} (hM : M₁ ≤ M₂)
    (hW : RAMWidthOK w M₂ nIO) : RAMWidthOK w M₁ nIO :=
  le_trans (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_right _ (by omega))) 1) hW

private theorem ramTime_mono_c_b3 {c₁ c₂ q n : ℕ} (h : c₁ ≤ c₂) :
    ramTime c₁ q n ≤ ramTime c₂ q n := by
  unfold ramTime ramTimeK ramQueryIOK ramTime0
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _

private theorem bankSz_mul_16_b3 {w : ℕ} (hw64 : 64 ≤ w) :
    16 * bankSz w = 2 ^ w := by
  unfold bankSz
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]

private theorem cli_nIO_lt_bankSz_b3 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w T_A n : ℕ) (hw64 : 64 ≤ w)
    (hW_model : RAMWidthOK w
      (16 * modelAddrBudget S ℓ qep b qStart qs (cliTimeAdapted S ℓ qep b qStart qs T_A n) n)
      (sessionIOBound ℓ qep n)) :
    16 * sessionIOBound ℓ qep n + 16 < bankSz w := by
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  have hPow := bankSz_mul_16_b3 hw64
  have hWVal := ramWidthOK_lt_two_pow_b3 hW_model
  have hRamGe : 1024 * ((qTot + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    unfold modelRAMTime ramTime ramTimeK ramQueryIOK ramTime0
    dsimp only [qTot, qDR, nIO]; omega
  have hModGe : modelRAMTime S ℓ qep b qStart qs nIO ≤
      modelAddrBudget S ℓ qep b qStart qs (cliTimeAdapted S ℓ qep b qStart qs T_A n) n := by
    have hM : modelRAMTime S ℓ qep b qStart qs nIO ≤
        ramTime (CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
          CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) qTot nIO :=
      ramTime_mono_c_b3 (Nat.le_add_right _ _)
    unfold modelAddrBudget; dsimp only [qTot, qDR, qInst, nIO] at hM ⊢; omega
  have hN1 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := by
    calc nIO + 1 = 1 * (nIO + 1) := (Nat.one_mul _).symm
      _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
  have hMul : 16 * (1024 * (nIO + 1)) ≤
      (16 * modelAddrBudget S ℓ qep b qStart qs
        (cliTimeAdapted S ℓ qep b qStart qs T_A n) n + nIO + 1) * (w + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  dsimp only [nIO] at hMul hWVal ⊢
  omega

private theorem cli_sr1_le_bankSz_b3 {S : Setup} {ℓ qep : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {w n : ℕ} (hw64 : 64 ≤ w)
    (hW_adapt : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n) ≤ bankSz w := by
  have hPow := bankSz_mul_16_b3 hw64
  have hWVal := ramWidthOK_lt_two_pow_b3 hW_adapt
  have h1 : 16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) <
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) +
        sessionIOBound ℓ qep n + 1) * (w + 1) :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  omega

private theorem cli_sr2_le_bankSz_b3 {S : Setup} {ℓ qep : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {w n S_R2 : ℕ} (hw64 : 64 ≤ w)
    (hW_kind : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hSR2 : S_R2 ≤
      2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
        sessionIOBound ℓ qep n + 2) :
    S_R2 ≤ bankSz w := by
  have hPow := bankSz_mul_16_b3 hw64
  have hWVal := ramWidthOK_lt_two_pow_b3 hW_kind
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

private theorem cli_capsFit_b3 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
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
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let b_ki := keyIndReductionBudget S qStart b
    qTot < 2 ^ w ∧ c1_exec < 2 ^ w ∧ c2_exec < 2 ^ w ∧
    min b_ki.q_ro b_ki.q_total < 2 ^ w ∧ min S.N_send_tot b_ki.q_total < 2 ^ w ∧
    min S.N_recv_tot b_ki.q_total < 2 ^ w ∧ min b_ki.q_on b_ki.q_total < 2 ^ w ∧
    b_ki.q_total < 2 ^ w ∧ qTot < 2 ^ w ∧
    bhKindCounts b qStart qDR 0 < 2 ^ w ∧ bhKindCounts b qStart qDR 1 < 2 ^ w := by
  intro qDR qTot c1_exec b_ki
  let nIO := sessionIOBound ℓ qep n
  have hPow := bankSz_mul_16_b3 hw64
  have hWVal := ramWidthOK_lt_two_pow_b3 hW_kind
  have hQTotLt : qTot < bankSz w := by
    have h1 : qTot + 1 ≤ ramTime c1_exec qTot nIO := by
      have hMul : qTot + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_right _ (by omega)
      unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
    dsimp only [c1_exec, qTot, qDR, nIO] at h1 ⊢
    omega
  have hC1Lt : c1_exec < bankSz w := by
    have h1 : c1_exec + 1 ≤ ramTime c1_exec qTot nIO := by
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
      ramTime_mono_c_b3 (Nat.min_le_left _ _)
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

private theorem cli_ramWidthOK_adapt_b3
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_A n : ℕ}
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n) := by
  refine ramWidthOK_mono_b3 ?_ hW
  unfold cliAddrBudget cliTimeAdapted modelAddrBudget; dsimp only; omega

private theorem model_ramWidthOK_kind_b3
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_B n : ℕ}
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) (sessionIOBound ℓ qep n)) :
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
    ramTime_mono_c_b3 (Nat.le_add_right _ _)
  have hT₂ : modelRAMTimeByKind S ℓ qep b qStart qs nIO ≤ ramTime (c₁ + c₂) qTot nIO :=
    ramTime_mono_c_b3 (Nat.le_add_left _ _)
  refine ramWidthOK_mono_b3 ?_ hW
  dsimp only [c₁, c₂, qTot, qDR, qInst, nIO] at hT₁ hT₂ ⊢
  unfold modelAddrBudget; dsimp only; omega

private theorem isQueryBoundP_mono_pred_b3 {ι : Type} {T : OracleSpec ι}
    {P₁ P₂ : ι → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (hImp : ∀ t, P₁ t → P₂ t) {α : Type} (X : OracleComp T α) {k : ℕ}
    (h : IsQueryBoundP X P₂ k) : IsQueryBoundP X P₁ k := by
  induction X using OracleComp.inductionOn generalizing k with
  | pure _ => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨?_, fun u => ?_⟩
      · rcases h.1 with hn | hp
        · exact Or.inl fun h1 => hn (hImp t h1)
        · exact Or.inr hp
      · by_cases h1 : P₁ t
        · have h2 : P₂ t := hImp t h1
          simp only [h1, ↓reduceIte]
          exact ih u (by simpa only [h2, ↓reduceIte] using h.2 u)
        · simp only [h1, ↓reduceIte]
          by_cases h2 : P₂ t
          · exact isQueryBoundP_mono_nat (ih u (by simpa only [h2, ↓reduceIte] using h.2 u))
              (Nat.sub_le _ _)
          · exact ih u (by simpa only [h2, ↓reduceIte] using h.2 u)

private theorem isQueryBoundP_min_b3 {ι : Type} {T : OracleSpec ι} {α : Type}
    {P : ι → Prop} [DecidablePred P] {X : OracleComp T α} {a b : ℕ}
    (ha : IsQueryBoundP X P a) (hb : IsQueryBoundP X P b) :
    IsQueryBoundP X P (min a b) := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]; exact ha
  · rw [Nat.min_eq_right (le_of_not_ge h)]; exact hb

private theorem isQueryBoundP_or_add_b3 {ι : Type} {T : OracleSpec ι}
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

private theorem bhTargetAdvPerInstanceBounded_to_flat {S : Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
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
    isQueryBoundP_or_add_b3
      (fun q hq => by
        rcases q with u | ((kq | cq) | ⟨i, sq⟩)
        · simp [isGameQuery] at hq
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr rfl)
      B_A
      (isQueryBoundP_or_add_b3 (fun _ h => h) B_A hBh.tot hBh.start)
      hBh.dr
  have hK1 : IsQueryBoundP B_A
      (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true)
      (bhKindCounts b qStart qDR 1) := by
    refine isQueryBoundP_min_b3
      (isQueryBoundP_mono_pred_b3 (fun q hq => ?_) B_A hBh.ro)
      (isQueryBoundP_mono_pred_b3 (fun q hq => ?_) B_A hBh.tot)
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
    isQueryBoundP_min_b3 hBh.on
      (isQueryBoundP_mono_pred_b3 (fun q hq => by
        rcases q with u | ((kq | cq) | ⟨i, sq⟩)
        · cases hq
        · rfl
        · cases hq
        · cases hq) B_A hBh.tot)
  have hK0 : IsQueryBoundP B_A
      (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true)
      (bhKindCounts b qStart qDR 0) := by
    refine isQueryBoundP_or_add_b3
      (P₂ := fun q =>
        CryptoVerification.E2E.bhClassifyTarget
          (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false) q = true ∨
        CryptoVerification.E2E.bhClassifyTarget
          (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      (fun q hq => ?_) B_A
      (isQueryBoundP_or_add_b3 (fun _ h => h) B_A hKiOnMin hBh.start)
      hBh.dr
    rcases q with u | ((kq | cq) | ⟨i, sq⟩)
    · simp [liftPred] at hq
    · left; left
      cases kq <;> [rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl;
        simp [bhQueryKind, liftPred] at hq; rfl; rfl; rfl; rfl]
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  exact ⟨hTotG, hK1, hK0⟩

/-- **Deliverable 1 (Exact Raw + Clean Power-of-2 Caps) — Flat 2-Stage CLI Clause-1:**
links `A → adapter → kindRed` directly in a single Bank-`0..3` flat program via `FlatBank3Abort`,
producing `advK_ram : BoundedAdv (KeyIndAdversary S) b_ki` with:
* exact raw description cap **`512 * D_A + 457,152,040`** bits (`≈ 54.50 MiB`),
* clean power-of-2 cap **`ramLinkFactor * D_A + 2 ^ 29`** (**`64 MiB`**, adversary exponent **1**,
  down from `ramLinkFactor ^ 2 * D_A + 2 ^ 62`),
* split-aware time slack `T_exec + 64 * c_exec + 12 * W_exec ≤ cliTimeKi S ℓ qep b qStart qs T_A n`,
* `KeyIndMPrimRAMWithinWords`, `KeyIndMPrimRAMWithin`, `deqOnAnsAt`, exact
  `KeyInd1KeyRealAdvantage` equality, and `InSecKeyInd1KeyRealMPrim` bounds! -/
private theorem flatLink_cli_clause1_keyInd_raw_core
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsD : Fits w (ramLinkFactor * D_A + D_cli_flat))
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
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧
      c_exec ≤ cAdvK ∧
      KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec (512 * D_A + 457152040) b_ki.q_total
        c_exec W_exec advK_ram.1.run ∧
      KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (512 * D_A + 457152040) b_ki.q_total
        cAdvK advK_ram.1.run ∧
      KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total
        c_exec W_exec advK_ram.1.run ∧
      KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total
        cAdvK advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()) advK_ram.1.run ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()⟩ =
        KeyInd1KeyRealAdvantage S P advK_ram.1 ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()⟩ ≤
        InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki (512 * D_A + 457152040) b_ki cAdvK ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()⟩ ≤
        InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat)
          b_ki cAdvK ∧
      KeyIndMPrimSharedRoWitness ℓ S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat)
        b_ki cAdvK advK_ram := by
  intro P MP qDR qInst b_ki T_ki cAdvK Re
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  let qTot := b.q_total + qStart + qDR
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  have hPt : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := x25519Pt_fixed_width; intro p; rw [hEq p]; exact hk
  have ⟨hw64, hw192⟩ := hWin
  have hSpqr := modelPrims_spqrOutBounded X realPEParams
  have hSG := realSessionGroupAndKemOK hℓ
  have hW_model := cliRAMWidthOK_model_of_addrBudget S ℓ qep b qStart qs w T_A n hW
  have hW_adapt := cli_ramWidthOK_adapt_b3 hW
  have hW_kind := model_ramWidthOK_kind_b3 hW_model
  -- Unpack adversary `A`
  obtain ⟨⟨Sp_A, r_A, p_A, dOut_A, hProgBits, hCompA⟩, hFitA⟩ := hA_ram
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hCompA () (by simp)
  -- Stage 1: `cliHop1Transducer` + tight `relocTransducer1BitsTight ≤ 126.5M` + `FB3AStage1Spec`
  let H1 := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hWin
    (cliHop1QueryCodecSpecTotal S ℓ w hWin hℓ) H1
  obtain ⟨hRelocR1, hL1I, hL1H, hL1F, hL1Tot⟩ :=
    cliHop1Transducer_relocBitsTight_le_tight S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  obtain ⟨S1, hr₁, hTimeR1, hOnlyBhInit, hOnlyBhHandle, hOnlyBhFin, hA_s1⟩ :=
    cliHop1_stage1_bundle S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  obtain ⟨hTotA, hKindA, hMpR1, hDeqBA0⟩ := hA_s1 A hA_inst hFitA
  -- Stage 2: `haltedKindWideTransducer` + `relocTransducer1BitsTight ≤ 330.452M` + `KindChain`/`KindObs`
  let twoOps := compTwoOpsInst ℓ X25519Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin lawful_x25519Pt
    x25519Pt_fixed_width
  have hObl := @kindP6Obligations_spec17 X25519Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs
    lawful_x25519Pt x25519Pt_fixed_width hS hW_kind hSG.plain_bound
  let res2 := haltedKindResidualWide17_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps
    lawful_x25519Pt x25519Pt_fixed_width hS hW_kind hObl
  have hrc2 := haltedKindResidualWide17_of_obligations_rc S ℓ MP qep w n hWin b qStart qs twoOps
    lawful_x25519Pt x25519Pt_fixed_width hS hW_kind hObl
  let R₂ := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res2
  obtain ⟨S_R2, T_R2_tot, c2_exec, W_R2_tot, hr₂, hSR2, hc2Le, hBudR2, hChain0, hObs0, hB2⟩ :=
    haltedKindWideTransducer_bundle S ℓ lawful_x25519Pt x25519Pt_fixed_width hS P
      realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT
      CryptoGames.RFC7748.x25519Dh CryptoGames.RFC7748.x25519EncPt
      CryptoGames.RFC7748.x25519Delta hP hSpqr hSG b qStart qs hqs w n hWin
      (by unfold cliWireMin at hnMin; exact hnMin) hW_kind qcs res2
  obtain ⟨hRelocR2, hL2Tot, _, _, _, _, _, _⟩ :=
    haltedKindWideTransducer_relocBitsTight_le S ℓ MP qep w n hWin lawful_x25519Pt
      x25519Pt_fixed_width b qStart qs hW_kind res2 hrc2
  -- Geometry & numeric side conditions
  have hPow := bankSz_mul_16_b3 hw64
  have hNIOLt : 16 * nIO + 16 < bankSz w :=
    cli_nIO_lt_bankSz_b3 S ℓ qep b qStart qs w T_A n hw64 hW_model
  have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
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
    cli_sr1_le_bankSz_b3 hw64 hW_adapt
  have hSR2Le : S_R2 ≤ bankSz w :=
    cli_sr2_le_bankSz_b3 hw64 hW_kind hSR2
  -- Instantiate `P_fb : FB3AParams`
  let P_fb : FB3AParams :=
    { w := w
      slotWords := slotWords
      n_ki := n
      n0 := n
      nAns0 := nAns
      nIO := nIO
      nAns1 := nAns
      qFuel1 := qTot
      c_R1_cap := c1_exec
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
  -- Compute exact `T_exec` and verify `fb3aTimeSlack_le_cliTimeKi`
  let tR1_sum := R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + R₁.tFin
  let T_exec := T_A + fb3aStepGlueA n nAns w * qTot + 2 * tR1_sum +
    fb3aStepGlueR1Mp * c1_exec + fb3aStepGlueBh nIO nAns * qTot +
    22 * nIO + 2 * T_R2_tot + 12 * c2_exec + 140 * b_ki.q_total + 450
  have hT_sl : T_exec + 64 * (c1_exec + c2_exec) + 12 * (4096 * c1_exec + W_R2_tot) ≤ T_ki :=
    fb3aTimeSlack_le_cliTimeKi S ℓ qep b qStart qs w n T_A tR1_sum T_R2_tot c2_exec W_R2_tot
      hw192 hTimeR1 hBudR2
  have hTLe : T_exec ≤ T_ki := by clear * - hT_sl; omega
  have hcLe : c1_exec + c2_exec ≤ cAdvK := by
    have h1 : c1_exec ≤ cliAdapterStepCostMin S ℓ b qStart qDR := le_rfl
    have h2 : c2_exec ≤ modelAdvKMPrimCap S ℓ qep b qStart qs :=
      le_trans hc2Le (Nat.min_le_left _ _)
    unfold cAdvK cliAdvKMPrimCap; dsimp only [c1_exec, qDR] at h1 ⊢; clear * - h1 h2; omega
  -- Stage-2 `B_A` bounds & `oa_resamp` + `FB3ACapsFiveOK`
  let B_A := cliDslBA_hop1 S ℓ b qStart A
  have hBh := (cliDslBA_hop1_perInstanceQueryBounds S ℓ A b qStart qs hA_inst).2
  have hFitIOBA := (cliDslBA_hop1_allQueriesFit S ℓ qep n b qStart A hFitA).1
  have hFitKiBA := allBhKiQueriesFit_cliDslBA_hop1 S ℓ qep n b qStart A hFitA
  obtain ⟨hBhTot, hBhK1, hBhK0⟩ := bhTargetAdvPerInstanceBounded_to_flat hBh
  obtain ⟨oa_resamp, hQB_res, hFit_res, hEq_res, hDeqRe⟩ := hB2 B_A hBh hFitIOBA hFitKiBA
  have hCaps5_init := fb3aCapsFiveOK_of_resamp b_ki n c2_exec oa_resamp
    (simulateQ (simMPrimAdv ℓ X25519Pt MP (keyIndSpec S))
      (R₂.evalKernel w RAMMacros.none (CryptoVerification.E2E.RAM.kindWire S ℓ X25519Pt)
        (fun _ => B_A) () qTot))
    hQB_res hFit_res hEq_res
  -- Verify remaining numeric hypotheses of `flatBank3Abort_keyInd_link_slack`
  have hDecEncG : ∀ gq : (BhCliGA S ℓ).Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []) := by
    intro gq
    refine ⟨?_, ?_⟩
    · rcases gq with a | b
      · change 1 ≤ (false :: BitCodec.encode a).length; simp
      · change 1 ≤ (true :: BitCodec.encode b).length; simp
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
    unfold Fits ramLinkFactor D_cli_flat at hFitsD
    clear * - h1 hProgBits hFitsD; omega
  change R₁.initP.length ≤ 340 at hL1I
  change R₁.handleP.length ≤ 91267 at hL1H
  change R₁.finishP.length ≤ 114 at hL1F
  change R₁.initP.length + R₁.handleP.length + R₁.finishP.length ≤ 91721 at hL1Tot
  change R₂.initP.length + R₂.handleP.length + R₂.finishP.length ≤ 600203 at hL2Tot
  have hPCImm : 28 * (R₁.initP.length + R₁.handleP.length + R₁.finishP.length +
      R₂.initP.length + R₂.handleP.length + R₂.finishP.length) + 12 * D_A + 2000 < immCapC := by
    have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    unfold Fits ramLinkFactor D_cli_flat at hFitsD
    unfold immCapC
    clear * - hL1Tot hL2Tot hFitsD hPow192; omega
  have hDB_raw : 512 * D_A + relocTransducer1BitsTight R₁ + relocTransducer1BitsTight R₂ + 200000 ≤
      512 * D_A + 457152040 := by
    have h1 : relocTransducer1BitsTight R₁ ≤ 126500000 := hRelocR1
    have h2 : relocTransducer1BitsTight R₂ ≤ 330452040 := hRelocR2
    clear * - h1 h2; omega
  have hRawLeFlat : 512 * D_A + 457152040 ≤ ramLinkFactor * D_A + D_cli_flat := by
    unfold ramLinkFactor D_cli_flat; clear * -; omega
  have hCapsFit := cli_capsFit_b3 S ℓ qep b qStart qs w n c2_exec hw64 hSR1Le hW_kind hc2Le
  -- Invoke `flatBank3Abort_keyInd_link_slack_sharedRo`!
  have hNoChainR2 := haltedKindWideTransducer_noHkdf S ℓ MP qep w n hWin b qStart qs hW_kind qcs res2
  obtain ⟨advK_ram, hAdvK_words_raw, hAdvK_mprim_raw, hDeqKernel, hShared_raw⟩ :=
    flatBank3Abort_keyInd_link_slack_sharedRo (D_A := D_A) (D_B := 512 * D_A + 457152040)
      P_fb G_geom hPt MP hP hSpqr b_ki
      (cliGameAnsBudget S ℓ qep) (cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n)
      (adapterWire S ℓ) (ramTime c1_exec qTot nIO) S_R2
      hSR1Le hSR2Le S1 (shortAnsNonemptyAt_hop1 S ℓ P hP hSpqr) hDecEncG
      (le_trans (Nat.le_add_right _ _) hProgBits) hPCImm hDB_raw hLenA
      ⟨by dsimp only [P_fb]; clear * - hL1I; omega,
       by dsimp only [P_fb]; clear * - hL1H; omega,
       by dsimp only [P_fb]; clear * - hL1F; omega⟩
      ⟨by dsimp only [P_fb]; clear * - hL2Tot; omega,
       by dsimp only [P_fb]; clear * - hL2Tot; omega,
       by dsimp only [P_fb]; clear * - hL2Tot; omega⟩
      (by dsimp only [P_fb]; clear * - hPow hNIOLt hnLeAns hnAnsLeIO; omega)
      (by dsimp only [P_fb]; clear * - hPow hNIOLt hnAnsLeIO; omega)
      (by dsimp only [P_fb]; clear * - hPow hNIOLt hnLeAns hnAnsLeIO; omega)
      (fun gq => bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n gq)
      (le_trans (Nat.add_le_add_right (wordsFor_mono w
        (by dsimp only [P_fb]; clear * - hnLeAns hnAnsLeIO; omega)) 1)
        (le_max_left _ _))
      (le_max_left _ _)
      hCapsFit
      ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, Nat.min_le_left _ _, le_rfl, Nat.min_le_left _ _⟩
      dOut_A hTLe hcLe
      (kindChainWithin_to_modelAdvKLink hChain0) (kindObsChain_to_modelAdvKLink hObs0)
      (mprimMinBudget ℓ) (fun _ => Nat.min_le_right _ _)
      (mprimMinBudget_shortAnsAt ℓ X25519Pt hPt MP hP hSpqr) hNoChainR2
      hOnlyBhInit hOnlyBhHandle hOnlyBhFin
      (cliGameAdversaryReassoc A) hHaltsA hCanonA hEqA hTotA hKindA hFitA hMpR1
      B_A (hDeqBA0 X hP) hBhTot hBhK1 hBhK0 hFitIOBA hCaps5_init le_rfl
  -- Bridge `Re.kindRed.eval B_A ≈ oa_resamp ≈ simMPrimAdv (R₂.evalKernel B_A) ≈ advK_ram.1.run`
  have hDeqTotal : deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (Re.kindRed.eval (fun _ => B_A) ()) advK_ram.1.run :=
    hDeqRe.trans ((deqOnAnsAt.of_eqOnAnsAt hEq_res).trans hDeqKernel)
  have hAdvEq : KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ =
      KeyInd1KeyRealAdvantage S P advK_ram.1 :=
    keyInd1KeyReal_advantage_eq_of_deqOnAnsAt hP hDeqTotal
  have hAdvK_words_flat : KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec
      (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total (c1_exec + c2_exec)
      (4096 * c1_exec + W_R2_tot) advK_ram.1.run :=
    keyIndMPrimRAMWithinWords_mono_D hRawLeFlat hAdvK_words_raw
  have hAdvK_mprim_flat : KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki
      (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total cAdvK advK_ram.1.run :=
    keyIndMPrimRAMWithin_mono_D hRawLeFlat hAdvK_mprim_raw
  have hShared_flat : KeyIndMPrimSharedRoWitness ℓ S MP w n T_ki
      (ramLinkFactor * D_A + D_cli_flat) b_ki cAdvK advK_ram :=
    keyIndMPrimSharedRoWitness_mono_D hRawLeFlat hShared_raw
  exact ⟨T_exec, c1_exec + c2_exec, 4096 * c1_exec + W_R2_tot, advK_ram,
    hT_sl, hcLe, hAdvK_words_raw, hAdvK_mprim_raw, hAdvK_words_flat, hAdvK_mprim_flat,
    hDeqTotal, hAdvEq,
    hAdvEq.le.trans (le_inSecKeyInd1KeyRealMPrim (MP := MP) advK_ram hAdvK_mprim_raw),
    hAdvEq.le.trans (le_inSecKeyInd1KeyRealMPrim (MP := MP) advK_ram hAdvK_mprim_flat),
    hShared_flat⟩

theorem flatLink_cli_clause1_keyInd_raw
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsD : Fits w (ramLinkFactor * D_A + D_cli_flat))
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
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧
      c_exec ≤ cAdvK ∧
      KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec (512 * D_A + 457152040) b_ki.q_total
        c_exec W_exec advK_ram.1.run ∧
      KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (512 * D_A + 457152040) b_ki.q_total
        cAdvK advK_ram.1.run ∧
      KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total
        c_exec W_exec advK_ram.1.run ∧
      KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total
        cAdvK advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()) advK_ram.1.run ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()⟩ =
        KeyInd1KeyRealAdvantage S P advK_ram.1 ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()⟩ ≤
        InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki (512 * D_A + 457152040) b_ki cAdvK ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()⟩ ≤
        InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat)
          b_ki cAdvK := by
  obtain ⟨T_exec, c_exec, W_exec, advK_ram, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ :=
    flatLink_cli_clause1_keyInd_raw_core S ℓ hS X hP qep hℓ b qStart qs hqs w n T_A D_A hWin hnMin
      hW hFitsD A hA_inst hA_ram
  exact ⟨T_exec, c_exec, W_exec, advK_ram, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **Shared-RO sibling of `flatLink_cli_clause1_keyInd_raw`** exposing the pre-simulation
`KeyIndMPrimSharedRoWitness` at `ramLinkFactor * D_A + D_cli_flat` for Clause 2. -/
theorem flatLink_cli_clause1_keyInd_raw_sharedRo
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsD : Fits w (ramLinkFactor * D_A + D_cli_flat))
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
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    ∃ (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
      KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total
        cAdvK advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()) advK_ram.1.run ∧
      KeyIndMPrimSharedRoWitness ℓ S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat)
        b_ki cAdvK advK_ram := by
  obtain ⟨_, _, _, advK_ram, _, _, _, _, _, hMprim, hDeq, _, _, _, hShared⟩ :=
    flatLink_cli_clause1_keyInd_raw_core S ℓ hS X hP qep hℓ b qStart qs hqs w n T_A D_A hWin hnMin
      hW hFitsD A hA_inst hA_ram
  exact ⟨advK_ram, hMprim, hDeq, hShared⟩

private theorem fb3aHonestW_imp_shortAnsAt {w : ℕ} {S : Setup} {ℓ : ℕ}
    (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain)
    (a : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q)
    (h : fb3aHonestW w S ℓ X25519Pt q a) :
    ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) q a := by
  rcases q with mq | bq
  · unfold fb3aHonestW ShortAnsAt at h
    unfold ShortAnsAt ansBudgetSum
    change (false :: BitCodec.encode (⟨mq, a⟩ : Σ q', (MPrimGA ℓ X25519Pt).Range q')).length ≤
      (false :: BitCodec.encode mq).length + mprimAnsBudget ℓ mq
    simp only [List.length_cons]
    omega
  · have h1 := h.1
    unfold ShortAnsAt at h1
    unfold ShortAnsAt ansBudgetSum
    change (true :: BitCodec.encode (⟨bq, a⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤
      (true :: BitCodec.encode bq).length + bhAnsBudgetTight S ℓ bq
    simp only [List.length_cons]
    omega

private theorem supportHonest_subset_supportAnsAt_b3 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansB : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansB q a)
    {α : Type} (oa : OracleComp (unifSpec + W) α) :
    supportHonest honestW oa ⊆ supportAnsAt ansB oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro x hx
      simpa [supportHonest, supportAnsAt] using hx
  | query_bind q mx ih =>
      intro x hx
      rcases q with u | wq
      · simp only [supportHonest, supportAnsAt, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictHonest, restrictAnsAt,
          mem_support_bind_iff] at hx ⊢
        obtain ⟨r, _, hmx⟩ := hx
        exact ⟨r, by simp, ih r hmx⟩
      · simp only [supportHonest, supportAnsAt, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, restrictHonest, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
          mem_support_bind_iff] at hx ⊢
        obtain ⟨⟨a, ha⟩, _, hmx⟩ := hx
        exact ⟨⟨a, hImp wq a ha⟩, by simp, ih a hmx⟩

private theorem evalRAMPhase_supportHonest_of_stepAt_b3 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S_mem : ℕ} {ansB : W.Domain → ℕ}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansB q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    (hStep : RAMPhaseHaltsStepAt W w p T Q S_mem ansB memOK post snap bs) :
    ∀ pr ∈ supportHonest honestW (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs),
      post pr.1 pr.2 := by
  intro pr hpr
  have hpr' := supportHonest_subset_supportAnsAt_b3 hImp _ hpr
  unfold supportAnsAt evalRAMPhase at hpr'
  rw [simulateQ_bind, mem_support_bind_iff] at hpr'
  obtain ⟨o, ho, hprO⟩ := hpr'
  obtain ⟨out, c, rfl, _, _, _, _, hPost⟩ := ramPhaseHaltsAt_of_stepAt hStep o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hprO
  subst hprO
  exact hPost

private theorem ramCanonQueriesWhere_kindMatch_to_onlyBh_b3 {r : ℕ} {S : Setup} {ℓ w nIO T : ℕ}
    {k : Fin 2} {p : RAMProgram r} {ansW : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → ℕ} :
    ∀ (fuel : ℕ) {c : RAMCfg r},
      ramCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (hop1KindMatchQBufOK S ℓ nIO k) p T ansW fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (hop1OnlyBhQBufOK S ℓ nIO) p T ansW fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, h => by
      dsimp only [ramCanonQueriesWhere] at h ⊢
      refine ⟨?_, fun st hst => ?_⟩
      · cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len out outLen =>
                intro hPre
                rw [hpc] at h
                obtain ⟨bq, _, hLen, hRL, hBs⟩ := h.1 hPre
                exact ⟨by omega, bq, hBs⟩
            | _ => trivial
      · have hst' := h.2 st hst
        cases st with
        | next c' => exact ramCanonQueriesWhere_kindMatch_to_onlyBh_b3 fuel hst'
        | fault => trivial
        | halt _ _ => trivial

private theorem ramPhaseCanonQueriesWhere_kindMatch_to_onlyBh_b3 {r : ℕ} {S : Setup}
    {ℓ w nIO T : ℕ} {k : Fin 2} {p : RAMProgram r}
    {ansW : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → ℕ}
    {snap : RAMSnapshot r} {inp : List Bool}
    (h : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1KindMatchQBufOK S ℓ nIO k) p T ansW snap inp) :
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1OnlyBhQBufOK S ℓ nIO) p T ansW snap inp :=
  fun c₀ hL => ramCanonQueriesWhere_kindMatch_to_onlyBh_b3 T (h c₀ hL)

/-- **Public Stage-1 CLI Hop-1 Phase & Coupling Bundle (`cliHop1_flatStage1_bundle`)** for flat
Bank-`0..3` CLI 2-stage Session linking (`FlatSessionPrologueCliInst`), exposing ONLY public types
(zero `CliElfLib`, zero private `FB3AStage1Spec`):
* `R₁.r ≤ 256`, `relocTransducer1BitsTight R₁ ≤ 126,500,000`, phase length caps `340 / 91267 / 114`;
* `R₁.tInit + ∑ k, counts k * hop1StepMax ... k + R₁.tFin ≤ ramTime c1_exec qTot nIO` and
  `stepFuel ... ≤ hop1StepMax ... (bhQueryKind gq)`;
* Per-phase `RAMPhaseHaltsStepAt` (`qInit = 0, qStep = 1, qFin = 0`, `out.length ≤ nAns` on
  `handleP`!) + `RAMPhaseCanonQueriesWhere` (`hop1OnlyBhQBufOK` on `initP`/`finishP` and
  kind-preserving `hop1KindMatchQBufOK` on `handleP`);
* Adversary per-kind query counts and honest `BhG` coupling `deqOnAnsPred` against `cliDslBA_hop1`. -/
theorem cliHop1_flatStage1_bundle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let stepMax := hop1StepMax w S ℓ b qStart nIO
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
    R₁.r ≤ 256 ∧
    relocTransducer1BitsTight R₁ ≤ 126500000 ∧
    R₁.initP.length ≤ 340 ∧
    R₁.handleP.length ≤ 91267 ∧
    R₁.finishP.length ≤ 114 ∧
    R₁.tInit + (∑ k : Fin 2, counts k * stepMax k) + R₁.tFin ≤ ramTime c1_exec qTot nIO ∧
    (∀ gq : (BhCliGA S ℓ).Domain,
      (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤ stepMax (bhQueryKind gq)) ∧
    (∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop),
      (RAMPhaseHaltsStepAt W w R₁.initP R₁.tInit 0 H.w0.S_mem ansW memOK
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
        RAMPhaseHaltsStepAt W w R₁.handleP tH 1 H.w0.S_mem ansW memOK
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
        RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 H.w0.S_mem ansW memOK
          (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
          snap (BitCodec.encode bOut) ∧
        RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW
          snap (BitCodec.encode bOut))) ∧
    ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
      CliGameAdversaryPerInstanceBounded A b qStart qs →
      AllQueriesFit n (cliGameAdversaryReassoc A) →
      IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr _ => true) = true) qTot ∧
      (∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
        (counts k)) ∧
      ∀ (X : UnreachedPqxdhPrimitives),
        CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
        let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
        deqOnAnsPred (spec := BhG S ℓ)
          (fun q a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧
            Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.BhAnsWordWFSat w S ℓ q a)
          (cliDslBA_hop1 S ℓ b qStart A)
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  intro qDR qTot nIO c1_exec counts stepMax H R₁ W ansW ws memOK
  obtain ⟨hReloc, hLI, hLH, hLF, _⟩ :=
    cliHop1Transducer_relocBitsTight_le_tight S ℓ qep b qStart qs w n hwWin hS hℓ hW
  obtain ⟨S1, hrR, _, _, _, _, hBundleA⟩ :=
    cliHop1_stage1_bundle S ℓ qep b qStart qs w n hwWin hS hℓ hW
  obtain ⟨_, _, _, _, _, _, hFixFuel, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHaltI, _, hHaltF⟩ :=
    H.ok
  let hw0 := hwPos hwWin
  let P_base := compileRedB 35 w (hop1EMF ℓ w)
    (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0)
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
    (cliAdapterHop1PureSat S ℓ b qStart w hw0) H.w0.rc
  obtain ⟨hTimeLe, _, hStepFuelLe⟩ :=
    hop1_stepMax_and_time_bounds S ℓ qep b qStart qDR w n hwWin.1 P_base hFixFuel
  have hHandleFlat := cliHop1_handle_halts_canon_flat S ℓ qep b qStart qs w n hwWin hS hℓ hW
  let InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop :=
    fun m rem snap => m ≤ qTot ∧ (∀ k, rem k ≤ counts k) ∧ memOK snap.touched ∧
      ∃ s, H.w0.InvN m rem snap s ∧ H.w0.Reach m s
  have hRemUpd : ∀ (rem : Fin 2 → ℕ) (gq : (BhCliGA S ℓ).Domain),
      (∀ k, rem k ≤ counts k) →
      ∀ k, Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) k ≤ counts k := by
    intro rem gq hrem k
    by_cases heq : bhQueryKind gq = k
    · subst heq; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hrem _)
    · rw [Function.update_of_ne (Ne.symm heq)]; exact hrem k
  refine ⟨hrR, hReloc, hLI, hLH, hLF, hTimeLe, hStepFuelLe,
    ⟨InvL, ⟨?_, hHaltI.2⟩, ?_, ?_⟩, fun A hA hFitA => ?_⟩
  · exact ramPhaseHaltsStepAt_mono_mem_b3 (fun _ _ hm hp => ⟨le_rfl, fun _ => le_rfl, hm, hp⟩)
      hHaltI.1
  · intro m rem snap gq ⟨hqLe, hrem, hTch, s, hI, hR⟩ hpos hlen
    obtain ⟨hSH, hCH⟩ := hHandleFlat m rem snap s gq (Nat.lt_of_succ_le hqLe) hpos hrem hTch hI hR hlen
    exact ⟨ramPhaseHaltsStepAt_mono_mem_b3
      (fun _ _ hm ⟨hLenOut, hEnc, hp⟩ =>
        ⟨hLenOut, hEnc, Nat.le_of_succ_le hqLe, hRemUpd rem gq hrem, hm, hp⟩) hSH, hCH⟩
  · intro m rem snap bOut ⟨hqLe, hrem, hTch, s, hI, hR⟩
    exact hHaltF m rem snap s bOut hqLe hrem hTch hI hR
  · obtain ⟨hQTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA
    obtain ⟨_, _, _, hDeq⟩ := hBundleA A hA hFitA
    refine ⟨isQueryBoundP_mono_pred_b3 (by
        rintro (_ | gq) h
        · simp at h
        · exact h) _ hQTotA,
      fun k => isQueryBoundP_mono_pred_b3 (by
        rintro (_ | gq) h
        · simp at h
        · exact h) _ (hKindA k), hDeq⟩

/-- **Parametric Stage-1 Flat 2-Stage CLI Clause-1 Handshake Closer (`flatLink_cli_clause1_of_stage1`):**
links any native word-RAM CLI adversary `A` with any Stage-1 adapter `(B_A, R₁)` matching the
public `cliHop1_flatStage1_bundle` phase contract (`R₁.r ≤ 256`,
`relocTransducer1BitsTight R₁ ≤ D_r1_cap ≤ 206,000,000`, `totPhaseLen ≤ 200,000`,
`R₁.tInit + ∑ counts * stepMax + R₁.tFin ≤ ramTime c1_exec qTot nIO`), constructing `FB3AStage1Spec`
and zero-MPrim bounds internally and yielding `KeyIndMPrimRAMWithin` at both
`512 * D_A + (D_r1_cap + 330,652,040)` and `ramLinkFactor * D_A + D_cli_flat` (`2 ^ 29`). -/
theorem flatLink_cli_clause1_of_stage1
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsD : Fits w (ramLinkFactor * D_A + D_cli_flat))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hFitIOBA : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (hFitKiBA : AllBhKiQueriesFit S ℓ n B_A)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (D_r1_cap : ℕ) (hDr1Cap : D_r1_cap ≤ 206000000)
    (hRelocR1 : relocTransducer1BitsTight R₁ ≤ D_r1_cap)
    (hL1Tot : R₁.initP.length + R₁.handleP.length + R₁.finishP.length ≤ 200000)
    (S_mem : ℕ) (stepMax : Fin 2 → ℕ)
    (hTimeR1 :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n
      let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR
      R₁.tInit + (∑ k : Fin 2, counts k * stepMax k) + R₁.tFin ≤ ramTime c1_exec qTot nIO)
    (hStepFuel1 : ∀ gq : (BhCliGA S ℓ).Domain,
      (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq))
    (hPhases :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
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
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO)
            R₁.handleP tH ansW snap (BitCodec.encode gq)) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
          InvL m rem snap →
          RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 S_mem ansW memOK
            (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
            snap (BitCodec.encode bOut) ∧
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW
            snap (BitCodec.encode bOut)))
    (hDeqBA :
      let P := modelPrims X realPEParams
      let MP := cliModelPrimsA ℓ P
      let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
      deqOnAnsPred (spec := BhG S ℓ)
        (fun q a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧
          Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.BhAnsWordWFSat w S ℓ q a)
        B_A
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ)
            (fun _ => cliGameAdversaryReassoc A) () qTot))) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let b_ki := keyIndReductionBudget S qStart b
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧
      c_exec ≤ cAdvK ∧
      KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec (512 * D_A + (D_r1_cap + 330652040)) b_ki.q_total
        c_exec W_exec advK_ram.1.run ∧
      KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (512 * D_A + (D_r1_cap + 330652040)) b_ki.q_total
        cAdvK advK_ram.1.run ∧
      KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total
        c_exec W_exec advK_ram.1.run ∧
      KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total
        cAdvK advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (Re.kindRed.eval (fun _ => B_A) ()) advK_ram.1.run ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ =
        KeyInd1KeyRealAdvantage S P advK_ram.1 ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
        InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki (512 * D_A + (D_r1_cap + 330652040))
          b_ki cAdvK ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
        InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat)
          b_ki cAdvK ∧
      KeyIndMPrimSharedRoWitness ℓ S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat)
        b_ki cAdvK advK_ram := by
  intro P MP qDR qInst b_ki T_ki cAdvK Re
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  let qTot := b.q_total + qStart + qDR
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let counts := bhKindCounts b qStart qDR
  let ws := adapterWire S ℓ
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  have hPt : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := x25519Pt_fixed_width; intro p; rw [hEq p]; exact hk
  have ⟨hw64, hw192⟩ := hWin
  have hSpqr := modelPrims_spqrOutBounded X realPEParams
  have hSG := realSessionGroupAndKemOK hℓ
  have hW_model := cliRAMWidthOK_model_of_addrBudget S ℓ qep b qStart qs w T_A n hW
  have hW_adapt := cli_ramWidthOK_adapt_b3 hW
  have hW_kind := model_ramWidthOK_kind_b3 hW_model
  -- Unpack adversary `A`
  obtain ⟨⟨Sp_A, r_A, p_A, dOut_A, hProgBits, hCompA⟩, hFitA⟩ := hA_ram
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hCompA () (by simp)
  -- Stage 1: build `S1 : FB3AStage1Spec` and zero-MPrim `hMpR1` directly from `hPhases`!
  obtain ⟨InvL, ⟨hR1I_s, hR1I_c⟩, hR1H_sc, hR1F_sc⟩ := hPhases
  let S1 : FB3AStage1Spec S ℓ X25519Pt w n (cliGameAnsBudget S ℓ qep) nIO qTot (ramTime c1_exec qTot nIO) ws R₁ :=
    { K := 2
      kindOf := bhQueryKind
      counts := counts
      stepMax := stepMax
      qInit := 0
      qKind := fun _ => 1
      qFin := 0
      Inv_loop := InvL
      Inv_honest := InvL
      hEncQ := fun _ => rfl
      hInEnc := rfl
      hAOutEnc := fun _ => rfl
      hOutDec := fun _ => rfl
      hStepLe := hStepFuel1
      hInitHalts := fun o ho => by
        obtain ⟨out, c, rfl, ht, hq, _, hMem, hInv⟩ := ramPhaseHaltsAt_of_stepAt hR1I_s o ho
        exact ⟨out, c, rfl, ht, hq, hMem, hInv⟩
      hInitCanon := ramPhaseCanonQueriesWhere_onlyBh_to_fb3a S ℓ w nIO R₁.tInit R₁.initP ansW
        (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) hR1I_c
      hHandle := fun qRem' rem snap gq hInv hpos hlen => by
        obtain ⟨hSH, hCH⟩ := hR1H_sc qRem' rem snap gq hInv hpos hlen
        refine ⟨fun o ho => ?_,
          ramPhaseCanonQueriesWhere_onlyBh_to_fb3a S ℓ w nIO _ R₁.handleP ansW snap
            (BitCodec.encode gq) hCH⟩
        obtain ⟨out, c, rfl, ht, hq, _, hMem, hLenCli, hEnc, hInv'⟩ := ramPhaseHaltsAt_of_stepAt hSH o ho
        exact ⟨out, c, rfl, ht, hq, hMem, hEnc, hLenCli, hInv'⟩
      hFin := fun qRem rem snap bOut hInv => by
        obtain ⟨hFH, hFC⟩ := hR1F_sc qRem rem snap bOut hInv
        refine ⟨fun o ho => ?_,
          ramPhaseCanonQueriesWhere_onlyBh_to_fb3a S ℓ w nIO R₁.tFin R₁.finishP ansW snap
            (BitCodec.encode bOut) hFC⟩
        obtain ⟨out, c, rfl, ht, hq, _, hMem, hDec⟩ := ramPhaseHaltsAt_of_stepAt hFH o ho
        exact ⟨out, c, rfl, ht, hq, hMem, hDec⟩
      hInitHonest := fun p₀ hp₀ =>
        evalRAMPhase_supportHonest_of_stepAt_b3 fb3aHonestW_imp_shortAnsAt hR1I_s p₀ hp₀
      hHandleHonest := fun qRem' rem snap gq hInv hpos hlen p hp => by
        obtain ⟨hLenOut, hEnc, hInv'⟩ :=
          evalRAMPhase_supportHonest_of_stepAt_b3 fb3aHonestW_imp_shortAnsAt
            (hR1H_sc qRem' rem snap gq hInv hpos hlen).1 p hp
        exact ⟨hEnc, hLenOut, hInv'⟩ }
  obtain ⟨hTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA_inst
  obtain ⟨hMpR1, _⟩ := isQueryBoundP_evalKernel_of_hop1Phases S ℓ w n nIO qTot c1_exec S_mem
    R₁ counts InvL hR1I_s hR1I_c
    (fun m rem snap gq hInv hpos hlen =>
      let ⟨hSH, hCH⟩ := hR1H_sc m rem snap gq hInv hpos hlen
      ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ h => h.2.2) hSH, hCH⟩)
    (fun m rem snap bOut hInv =>
      let ⟨hFH, hFC⟩ := hR1F_sc m rem snap bOut hInv
      ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ _ => trivial) hFH, hFC⟩)
    (cliGameAdversaryReassoc A) hFitA hKindA
  -- Stage 2: `haltedKindWideTransducer` + `relocTransducer1BitsTight ≤ 330.452M` + `KindChain`/`KindObs`
  let twoOps := compTwoOpsInst ℓ X25519Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin lawful_x25519Pt
    x25519Pt_fixed_width
  have hObl := @kindP6Obligations_spec17 X25519Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs
    lawful_x25519Pt x25519Pt_fixed_width hS hW_kind hSG.plain_bound
  let res2 := haltedKindResidualWide17_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps
    lawful_x25519Pt x25519Pt_fixed_width hS hW_kind hObl
  have hrc2 := haltedKindResidualWide17_of_obligations_rc S ℓ MP qep w n hWin b qStart qs twoOps
    lawful_x25519Pt x25519Pt_fixed_width hS hW_kind hObl
  let R₂ := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res2
  obtain ⟨S_R2, T_R2_tot, c2_exec, W_R2_tot, hr₂, hSR2, hc2Le, hBudR2, hChain0, hObs0, hB2⟩ :=
    haltedKindWideTransducer_bundle S ℓ lawful_x25519Pt x25519Pt_fixed_width hS P
      realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT
      CryptoGames.RFC7748.x25519Dh CryptoGames.RFC7748.x25519EncPt
      CryptoGames.RFC7748.x25519Delta hP hSpqr hSG b qStart qs hqs w n hWin
      (by unfold cliWireMin at hnMin; exact hnMin) hW_kind qcs res2
  obtain ⟨hRelocR2, hL2Tot, _, _, _, _, _, _⟩ :=
    haltedKindWideTransducer_relocBitsTight_le S ℓ MP qep w n hWin lawful_x25519Pt
      x25519Pt_fixed_width b qStart qs hW_kind res2 hrc2
  -- Geometry & numeric side conditions
  have hPow := bankSz_mul_16_b3 hw64
  have hNIOLt : 16 * nIO + 16 < bankSz w :=
    cli_nIO_lt_bankSz_b3 S ℓ qep b qStart qs w T_A n hw64 hW_model
  have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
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
    cli_sr1_le_bankSz_b3 hw64 hW_adapt
  have hSR2Le : S_R2 ≤ bankSz w :=
    cli_sr2_le_bankSz_b3 hw64 hW_kind hSR2
  -- Instantiate `P_fb : FB3AParams`
  let P_fb : FB3AParams :=
    { w := w
      slotWords := slotWords
      n_ki := n
      n0 := n
      nAns0 := nAns
      nIO := nIO
      nAns1 := nAns
      qFuel1 := qTot
      c_R1_cap := c1_exec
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
  -- Compute exact `T_exec` and verify `fb3aTimeSlack_le_cliTimeKi`
  let tR1_sum := R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + R₁.tFin
  let T_exec := T_A + fb3aStepGlueA n nAns w * qTot + 2 * tR1_sum +
    fb3aStepGlueR1Mp * c1_exec + fb3aStepGlueBh nIO nAns * qTot +
    22 * nIO + 2 * T_R2_tot + 12 * c2_exec + 140 * b_ki.q_total + 450
  have hT_sl : T_exec + 64 * (c1_exec + c2_exec) + 12 * (4096 * c1_exec + W_R2_tot) ≤ T_ki :=
    fb3aTimeSlack_le_cliTimeKi S ℓ qep b qStart qs w n T_A tR1_sum T_R2_tot c2_exec W_R2_tot
      hw192 hTimeR1 hBudR2
  have hTLe : T_exec ≤ T_ki := by clear * - hT_sl; omega
  have hcLe : c1_exec + c2_exec ≤ cAdvK := by
    have h1 : c1_exec ≤ cliAdapterStepCostMin S ℓ b qStart qDR := le_rfl
    have h2 : c2_exec ≤ modelAdvKMPrimCap S ℓ qep b qStart qs :=
      le_trans hc2Le (Nat.min_le_left _ _)
    unfold cAdvK cliAdvKMPrimCap; dsimp only [c1_exec, qDR] at h1 ⊢; clear * - h1 h2; omega
  -- Stage-2 `B_A` bounds & `oa_resamp` + `FB3ACapsFiveOK`
  have hBh' : BhTargetAdvPerInstanceBounded S B_A b qStart qs :=
    ⟨hBh.1, hBh.2.1, hBh.2.2.1, hBh.2.2.2.1, hBh.2.2.2.2.1,
     hBh.2.2.2.2.2.1, hBh.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.2⟩
  obtain ⟨hBhTot, hBhK1, hBhK0⟩ := bhTargetAdvPerInstanceBounded_to_flat hBh'
  obtain ⟨oa_resamp, hQB_res, hFit_res, hEq_res, hDeqRe⟩ := hB2 B_A hBh' hFitIOBA hFitKiBA
  have hCaps5_init := fb3aCapsFiveOK_of_resamp b_ki n c2_exec oa_resamp
    (simulateQ (simMPrimAdv ℓ X25519Pt MP (keyIndSpec S))
      (R₂.evalKernel w RAMMacros.none (CryptoVerification.E2E.RAM.kindWire S ℓ X25519Pt)
        (fun _ => B_A) () qTot))
    hQB_res hFit_res hEq_res
  -- Verify remaining numeric hypotheses of `flatBank3Abort_keyInd_link_slack`
  have hDecEncG : ∀ gq : (BhCliGA S ℓ).Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []) := by
    intro gq
    refine ⟨?_, ?_⟩
    · rcases gq with a | b
      · change 1 ≤ (false :: BitCodec.encode a).length; simp
      · change 1 ≤ (true :: BitCodec.encode b).length; simp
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
    unfold Fits ramLinkFactor D_cli_flat at hFitsD
    clear * - h1 hProgBits hFitsD; omega
  change R₂.initP.length + R₂.handleP.length + R₂.finishP.length ≤ 600203 at hL2Tot
  have hPCImm : 28 * (R₁.initP.length + R₁.handleP.length + R₁.finishP.length +
      R₂.initP.length + R₂.handleP.length + R₂.finishP.length) + 12 * D_A + 2000 < immCapC := by
    have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    unfold Fits ramLinkFactor D_cli_flat at hFitsD
    unfold immCapC
    clear * - hL1Tot hL2Tot hFitsD hPow192; omega
  have hDB_raw : 512 * D_A + relocTransducer1BitsTight R₁ + relocTransducer1BitsTight R₂ + 200000 ≤
      512 * D_A + (D_r1_cap + 330652040) := by
    have h1 : relocTransducer1BitsTight R₁ ≤ D_r1_cap := hRelocR1
    have h2 : relocTransducer1BitsTight R₂ ≤ 330452040 := hRelocR2
    clear * - h1 h2; omega
  have hRawLeFlat : 512 * D_A + (D_r1_cap + 330652040) ≤ ramLinkFactor * D_A + D_cli_flat := by
    unfold ramLinkFactor D_cli_flat; clear * - hDr1Cap; omega
  have hCapsFit := cli_capsFit_b3 S ℓ qep b qStart qs w n c2_exec hw64 hSR1Le hW_kind hc2Le
  -- Invoke `flatBank3Abort_keyInd_link_slack_sharedRo`!
  have hNoChainR2 := haltedKindWideTransducer_noHkdf S ℓ MP qep w n hWin b qStart qs hW_kind qcs res2
  have hOnlyBhInit : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (fun _ bs => match bs with | false :: _ => False | _ => True)
      R₁.initP R₁.tInit ansW (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) :=
    ramPhaseCanonQueriesWhere_onlyBh_to_noFalse S ℓ w nIO R₁.tInit R₁.initP ansW
      (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) hR1I_c
  have hOnlyBhHandle : ∀ (qRem' : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot R₁.r)
      (gq : (BhCliGA S ℓ).Domain),
      S1.Inv_loop (qRem' + 1) rem snap → 0 < rem (S1.kindOf gq) → (BitCodec.encode gq).length ≤ n →
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws.game gq) ansW snap (BitCodec.encode gq) :=
    fun qRem' rem snap gq hInv hpos hlen =>
      ramPhaseCanonQueriesWhere_onlyBh_to_noFalse S ℓ w nIO _ R₁.handleP ansW snap
        (BitCodec.encode gq) (hR1H_sc qRem' rem snap gq hInv hpos hlen).2
  have hOnlyBhFin : ∀ (qRem : ℕ) (rem : Fin S1.K → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
      S1.Inv_loop qRem rem snap →
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (fun _ bs => match bs with | false :: _ => False | _ => True)
        R₁.finishP R₁.tFin ansW snap (BitCodec.encode bOut) :=
    fun qRem rem snap bOut hInv =>
      ramPhaseCanonQueriesWhere_onlyBh_to_noFalse S ℓ w nIO R₁.tFin R₁.finishP ansW snap
        (BitCodec.encode bOut) (hR1F_sc qRem rem snap bOut hInv).2
  obtain ⟨advK_ram, hAdvK_words_raw, hAdvK_mprim_raw, hDeqKernel, hShared_raw⟩ :=
    flatBank3Abort_keyInd_link_slack_sharedRo (D_A := D_A) (D_B := 512 * D_A + (D_r1_cap + 330652040))
      P_fb G_geom hPt MP hP hSpqr b_ki
      (cliGameAnsBudget S ℓ qep) (cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n)
      (adapterWire S ℓ) (ramTime c1_exec qTot nIO) S_R2
      hSR1Le hSR2Le S1 (shortAnsNonemptyAt_hop1 S ℓ P hP hSpqr) hDecEncG
      (le_trans (Nat.le_add_right _ _) hProgBits) hPCImm hDB_raw hLenA
      ⟨by dsimp only [P_fb]; clear * - hL1Tot; omega,
       by dsimp only [P_fb]; clear * - hL1Tot; omega,
       by dsimp only [P_fb]; clear * - hL1Tot; omega⟩
      ⟨by dsimp only [P_fb]; clear * - hL2Tot; omega,
       by dsimp only [P_fb]; clear * - hL2Tot; omega,
       by dsimp only [P_fb]; clear * - hL2Tot; omega⟩
      (by dsimp only [P_fb]; clear * - hPow hNIOLt hnLeAns hnAnsLeIO; omega)
      (by dsimp only [P_fb]; clear * - hPow hNIOLt hnAnsLeIO; omega)
      (by dsimp only [P_fb]; clear * - hPow hNIOLt hnLeAns hnAnsLeIO; omega)
      (fun gq => bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n gq)
      (le_trans (Nat.add_le_add_right (wordsFor_mono w
        (by dsimp only [P_fb]; clear * - hnLeAns hnAnsLeIO; omega)) 1)
        (le_max_left _ _))
      (le_max_left _ _)
      hCapsFit
      ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, Nat.min_le_left _ _, le_rfl, Nat.min_le_left _ _⟩
      dOut_A hTLe hcLe
      (kindChainWithin_to_modelAdvKLink hChain0) (kindObsChain_to_modelAdvKLink hObs0)
      (mprimMinBudget ℓ) (fun _ => Nat.min_le_right _ _)
      (mprimMinBudget_shortAnsAt ℓ X25519Pt hPt MP hP hSpqr) hNoChainR2
      hOnlyBhInit hOnlyBhHandle hOnlyBhFin
      (cliGameAdversaryReassoc A) hHaltsA hCanonA hEqA hTotA hKindA hFitA hMpR1
      B_A hDeqBA hBhTot hBhK1 hBhK0 hFitIOBA hCaps5_init le_rfl
  -- Bridge `Re.kindRed.eval B_A ≈ oa_resamp ≈ simMPrimAdv (R₂.evalKernel B_A) ≈ advK_ram.1.run`
  have hDeqTotal : deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (Re.kindRed.eval (fun _ => B_A) ()) advK_ram.1.run :=
    hDeqRe.trans ((deqOnAnsAt.of_eqOnAnsAt hEq_res).trans hDeqKernel)
  have hAdvEq : KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ =
      KeyInd1KeyRealAdvantage S P advK_ram.1 :=
    keyInd1KeyReal_advantage_eq_of_deqOnAnsAt hP hDeqTotal
  have hAdvK_words_flat : KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec
      (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total (c1_exec + c2_exec)
      (4096 * c1_exec + W_R2_tot) advK_ram.1.run :=
    keyIndMPrimRAMWithinWords_mono_D hRawLeFlat hAdvK_words_raw
  have hAdvK_mprim_flat : KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki
      (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total cAdvK advK_ram.1.run :=
    keyIndMPrimRAMWithin_mono_D hRawLeFlat hAdvK_mprim_raw
  have hShared_flat : KeyIndMPrimSharedRoWitness ℓ S MP w n T_ki
      (ramLinkFactor * D_A + D_cli_flat) b_ki cAdvK advK_ram :=
    keyIndMPrimSharedRoWitness_mono_D hRawLeFlat hShared_raw
  exact ⟨T_exec, c1_exec + c2_exec, 4096 * c1_exec + W_R2_tot, advK_ram,
    hT_sl, hcLe, hAdvK_words_raw, hAdvK_mprim_raw, hAdvK_words_flat, hAdvK_mprim_flat,
    hDeqTotal, hAdvEq,
    hAdvEq.le.trans (le_inSecKeyInd1KeyRealMPrim (MP := MP) advK_ram hAdvK_mprim_raw),
    hAdvEq.le.trans (le_inSecKeyInd1KeyRealMPrim (MP := MP) advK_ram hAdvK_mprim_flat),
    hShared_flat⟩

/-- **Deliverable 1 (Clean Headline Form) — Flat 2-Stage CLI Clause-1 Handshake Bound:**
for every `(T_A, D_A)`-bounded native word-RAM CLI adversary `A`, bounds
`KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()⟩` by
`InSecKeyInd1KeyRealMPrim` at **`D_B = ramLinkFactor * D_A + 2 ^ 29`** (**`64 MiB`**, adversary
factor **`512 * D_A ≤ ramLinkFactor * D_A`**, exponent **1**, down from
`ramLinkFactor ^ 2 * D_A + 2 ^ 62`)! -/
theorem flatLink_cli_clause1_keyInd
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsD : Fits w (ramLinkFactor * D_A + D_cli_flat))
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
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()⟩ ≤
      InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat)
        b_ki cAdvK := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBound⟩ :=
    flatLink_cli_clause1_keyInd_raw S ℓ hS X hP qep hℓ b qStart qs hqs w n T_A D_A hWin hnMin hW
      hFitsD A hA_inst hA_ram
  exact hBound

end Deliverable1CliClause1

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3
