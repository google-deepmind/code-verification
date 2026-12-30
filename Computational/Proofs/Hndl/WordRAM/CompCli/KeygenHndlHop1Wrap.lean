/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import TargetFsGuarded, guardPostCorrCli, bhE2EHndlExpWithKiSessionTracked, pqxdhKeyIndImpl1KeyHndl appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound, hndlBhAnsBudget, hndlBhGoodAns appear in public signatures
public import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase -- proof-setup: allow-public-import clampRevDhCli appears in public signatures
public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA -- proof-setup: allow-public-import cliDslBA_hop1Keygen appears in public signatures
public import Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift -- proof-setup: allow-public-import hop1KeygenKFuel0 appears in public signatures
public import Computational.Proofs.LibsignalCli.MainHaltedDefs -- proof-setup: allow-public-import TargetAdvPerInstanceBounded appears in public signatures
public import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore -- proof-setup: allow-public-import SessionHaltTracker appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile -- proof-setup: allow-public-import hop1KindMatchQBufOK appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import hop1OnlyBhQBufOK, hop1KFuel1 appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import AllBhKiQueriesFit, deqOnAnsPred, eqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in public signatures

import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.CliAdapterTblByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.Hndl.CompCli.HndlOomHopA
import Computational.Proofs.Hndl.WordRAM.CompCli.ClampDhGadget
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec
import Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach
import Computational.Proofs.LibsignalCli.Keygen.Hop1PureWireStep
import Computational.Proofs.LibsignalCli.Keygen.Hop1TightCompile
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Native Word-RAM Keygen HNDL Hop-1 CLI Adapter Transducer (`KeygenHndlHop1Wrap`)

**Not trusted.** Untrusted proof-side module (`Computational/Proofs/`), strictly disjoint from
`CliElfLib`.

Wraps the compiled `keygen` Hop-1 CLI adapter (`Hop1TightCompile.Hop1KeygenHndlBaseBundle`) with:
1. `hndlKeygenHop1FsPrologue` (112 instructions): identical to `hndlHop1FsPrologue` on `0..110`
   (4-way FS-guard + `.revealDhSecrets` dispatch), jumping at `pc = 111` to `clampPC`;
2. `shiftLift8 112 B.pH1.dropLast` (relocated `keygen` Hop-1 handle body);
3. `corrEpilogueCode` (12 instructions) + `clampDhSecretsCode` (96 instructions) + `[.halt s0 s1]`
   (1 instruction) = 109 epilogue instructions (`112 + 109 = 221 < 256`).

Produces `hndlKeygenHop1Transducer` (`relocTransducer1BitsTight ≤ 165_000_000`, `initP ≤ 340`,
`handleP ≤ 155_500`, `finishP ≤ 114`) and the `MP`-independent target adversary
`cliDslBA_hop1KeygenHndl`, proving:
* `hndlKeygenHop1_flatStage1_bundle`: exact Stage-1 halting, canonical-query, time, and
  `eqOnAnsPred (hndlBhGoodAns ...)` coupling for `HndlKindRam` and `MultiSessLift`;
* `targetAdvPerInstanceBounded_cliDslBA_hop1KeygenHndl`,
  `cliDslBA_hop1KeygenHndl_allQueriesFit`, `allBhKiQueriesFit_cliDslBA_hop1KeygenHndl`,
  `targetFsGuarded_cliDslBA_hop1KeygenHndl`;
* `deqOnAnsPred_cliDslBA_hop1Keygen_hndl` and
  `bhE2EHndlExpWithKiSessionTracked_eq_cliDslBA_hop1KeygenHndl`, bridging
  `cliDslBA_hop1Keygen ... (clampRevDhCli (guardPostCorrCli A))` to `cliDslBA_hop1KeygenHndl`.
-/

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.KeygenHndlHop1Wrap

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits LawfulBitCodec
  OracleRAMTransducer RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow ShortAnsAt
  ansBudgetSum bitsToNat evalRAMPhase packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost
  ramKindIO ramLoad ramRunHaltsAt ramRunWithin ramStep ramStepWithin ramTime ramTime0 ramTimeK
  ramQueryIOK restrictAnsAt runnerIOK specAnsAt stepFuel supportAnsAt unpackWords wordsFor
  writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ HandshakeHdr KeyIndQuery KeyIndResponse
  PreKeyBundleInput Primitives QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (BHDRCtlQuery CliGameAdversary CliGameAdversaryPerInstanceBounded
  SampledSessionKey bhCtlUnStart bhKindCounts bhQueryKind bhSmDefaultWithSpqr
  cliGameAdversaryReassoc)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  cliGameAnsBudget cliModelPrimsA mprimAnsBudget sessionAnsSlack sessionGameAnsBound
  sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG adapterWire)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty Var atomicPureOps
  atomicSig handlerImpl)
open Computational.Proofs.Hndl.CompCli.Defs (CliFsGuarded TargetFsGuarded
  bhE2EHndlDrvImplWithSessionTracked bhE2EHndlExpWithKiSessionTracked guardPostCorrCli
  guardPostCorrCliStep pqxdhKeyIndImpl1KeyHndl)
open Computational.Proofs.Hndl.CompCli.HndlOomHopA (cliFsGuarded_guardPostCorrCli
  cliGameAdversaryPerInstanceBounded_guardPostCorrCli)
open Computational.Proofs.Hndl.WordRAM.CompCli.ClampDhGadget (clampDhSecretsCode
  clampDhSecretsCode_haltSites clampDhSecretsCode_length clampDhSecretsCode_querySites
  encode_clampDhSecretsResp_length hndlKeygenHop1FsPrologue hndlKeygenHop1FsPrologue_getElem?_111
  hndlKeygenHop1FsPrologue_getElem?_lt111 hndlKeygenHop1FsPrologue_haltSites
  hndlKeygenHop1FsPrologue_length hndlKeygenHop1FsPrologue_querySites
  prepend_dropLast_append_relocPhaseBitsTight_le_256 ramInstrBits_clampDhSecretsCode_le
  ramInstrBits_hndlKeygenHop1FsPrologue_le revDhClampHandler_exec)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base (hndlHop1Base_corrBase_gt_HB
  lt13_numRegs lt14_numRegs)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (bhAnsBudgetTight_le_hndlBhAnsBudget
  eqOnAnsPred_simMPrimAdv_of_restrictHonest_hndl hndlBhAnsBudget
  hndlBhAnsBudget_eq_tight_of_ne hndlBhAnsBudget_le_sessionGameAnsBound hndlBhGoodAns
  hndlCliWireBound hndlHop1CorrBase hndlHop1FsPrologueSteps hndlHop1FsPrologue_dispatch
  hndlHop1HonestW shortAnsNonemptyAt_hndlBh)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (CfgLiftLtRel corrEpilogueCode
  corrEpilogueCode_haltSites corrEpilogueCode_length corrEpilogueCode_querySites corrHandlerCode
  emb8 encInRevDhBits encInRevDhBits_len encOutRevDhBhBits encOutRevDhBhBits_len
  encOutRevDhBhBits_nat hndlHop1FsPrologue liftRegs8 liftRegs8_relocPhaseBitsTight_le proj8Lt
  proj8LtData proj8Lt_empty proj8Lt_touched_lt revDhHandlerCode s0 s1 s2 s3 s4 s7 scanSmGuardCode
  shiftLift8 shiftLiftInstr8)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec corrEpilogueMem
  corrEpilogueSnap corrEpilogueTouched corrHandlerCode_exec eqOnAnsAt_to_restrictHonest
  evalRAMPhase_of_ramRunWithin_lt_restrictHonest isBadSum proj8Lt_corrEpilogueSnap
  proj8Lt_unproj8Lt ramLoad_proj8Lt ramRunHaltsAt_congr_ansBudget_oneQuery
  ramRunHaltsAt_zeroRemQueries_congr ramRun_dropLast_epilogue_lt ramRun_shiftLift8_lt unproj8Lt)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (clampDhSecretsResp clampRevDhCli
  clampRevDhCliStep)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (cliAdapterChArmKeygen
  cliAdapterDlArmKeygen cliAdapterHop1KeygenAtomic cliAdapterHop1KeygenAtomic_eval_eq
  cliAdapterHop1KeygenHandle cliAdapterHop1KeygenHandle_queries_eq_one cliAdapterHop1KeygenProg
  cliAdapterIjArmKeygen cliAdapterKeygenStateTy cliAdapterKiOrCtlArmHop1Keygen
  cliAdapterSmDispatchKeygen cliAdapterTrArmKeygen cliDslBA_hop1Keygen drvMirrorKeygenTy
  isUninitGenOpkExpr shiftBundleDownExpr shiftBundleDownPure shiftHdrDownExpr shiftHdrDownPure
  stepBaseMirrorKeygenNonInitExpr translateKeyIndQDownExpr translateKeyIndQDownPure
  translateKeyIndRUpExpr)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift (SimpleCompWithSamp clampSatGq
  cliAdapterHop1KeygenPureR cliAdapterHop1KeygenPureSat cliAdapterHop1KeygenPureSat_eval_eq_pureR
  cliAdapterHop1KeygenPureSat_queriesIn_active compOps_cliAdapterHop1KeygenProg
  deqOnAnsPred_cliDslBA_hop1Keygen_pureSat e2eAnsPred e2eQDom e2eQDom_ch_iff e2eQDom_cr_iff
  e2eQDom_ctl_iff e2eQDom_dl_iff e2eQDom_ij_iff e2eQDom_ki_iff e2eQDom_tr_iff fullLiftC
  hop1KeygenKFuel0 hop1Keygen_split_cost_le_two_stepCostMin pSatKeygen_finish_eq_fullLiftC
  pSatKeygen_handle_eq_fullLiftC pSatKeygen_init_eq_fullLiftC qenc_sat_eq_toAtomicVal
  rdec_sat_toAtomicVal redOps_isInl_cliAdapterHop1KeygenAtomic
  simulateQ_simMPrimAdv_cliAdapterHop1KeygenPureSat_eq_reSampR
  simpleCompWithSamp_cliAdapterHop1KeygenProg toAtomicVal_ofAtomicVal wireQDom_fullLiftC_samp_iff)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureReach (Hop1KeygenReach
  hop1KeygenReach_init hop1KeygenReach_step hop1KeygenSatStateTy hop1Keygen_compFitsW_finish
  hop1Keygen_compFitsW_handle hop1Keygen_compFitsW_init pSatKeygen_σ_eq)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureWireStep (
  cliAdapterHop1KeygenHandle_allQueriesFit hop1Keygen_exactX_finish_le hop1Keygen_exactX_init_le
  hop1Keygen_resp_bits_le hop1Keygen_resp_bits_le_ansBound hop1Keygen_step_budget_kind0
  hop1Keygen_step_budget_kind1 hop1Keygen_wireQDom_finish hop1Keygen_wireQDom_handle_kindMatch
  hop1Keygen_wireQDom_init)
open Computational.Proofs.LibsignalCli.Keygen.Hop1TightCompile (Hop1KeygenHndlBaseBundle
  hop1Keygen_hndlBase_bundle_of_reach_wire)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (SessionHaltTracker bhClassifyTarget
  bhClassifyTargetOnly)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_sum)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff wireQDom_mono)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG phaseOKG_coup)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireBridge wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (writeWords_input_ge)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup optionT_lift_inj
  runRAMHandleLoop_inl runRAMHandleLoop_inr runRAMHandleLoop_pure simulateQ_liftImpl
  wireHandlerImpl wireRed)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (lawful_x25519Pt x25519Pt_encode_le_512)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (BundleBytesBounded HdrBytesBounded
  Hop1AnsPredSpec Hop1QueryXQSpec Hop1WidthCore InstTblBytesBounded IsPureLeftOp
  hop1WidthCore_of_ramWidthOK ofAtomicVal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (adapterCompileIfaceR adapterWireIsoR
  e2eBhAdapterCodecSat hop1KFuel1 hop1OnlyBhQBufOK lawful_bhGADomain)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (hop1HonestW
  isQueryBoundP_cliGameAdversaryReassoc_counts)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1AnsPred_bounds
  cliHop1QueryCodeTotal_xq_bounds cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  bhAnsBudgetTight deqOnAnsPred eqOnAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (answersIn_restrictHonest_comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatHB)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (bhDfltWF_short_and_wf)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl compUnInl_eval)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndResponse)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn atomicSampFn_deq)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_length
  wordsFor_le_self)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalRAMPhase_transport)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (adapterCodecHom adapterIfaceHom adapterOpsHom
  castComp castCompCtx castComp_eval castDen castDen_symm_castDen castExpr castExpr_eval mapComp
  mapComp_eval mapCostedReduction mapEnv mapExpr mapExpr_eval mapTy toAtomicVal toDen toVal ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (cliQuery e2eBhAdapterCodec
  e2eBhAdapterIface)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterNoneSmRespExpr
  keyIndQdec_keyIndQenc keyIndRdec_keyIndRenc sidOfV_sidV)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eAdapterCodec
  e2eAdapterIface e2eAdapterOps e2eSig keyIndQT keyIndQdec keyIndQenc keyIndRT keyIndRdec keyIndRenc
  sidT smQenc smRdec)
open _root_.MainSecurity.RAMBound (unifBridge)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterRest)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)

/-! ## §1. Base Bundle, `hndlKeygenHop1Transducer`, and Static Bounds -/

private theorem hop1KeygenReach_stepBudgetOK_h (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (m : ℕ)
    (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote)
    (h : Hop1KeygenReach S ℓ b qStart w hw0 m s) :
    let s₀ := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
    ((∀ e ∈ s₀.2.2.1, e.2.1.length ≤ 15000) ∧
     (∀ e ∈ s₀.2.2.2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
     (∀ e ∈ s₀.2.2.2.2.1, e.2.length ≤ 15000) ∧
     (∀ e ∈ s₀.2.2.2.2.2.1,
       BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2)) ∧
    InstTblBytesBounded w s₀.1 ∧
    (∀ i, Fits w i → ∀ om, s₀.2.2.2.2.2.2 i = some om → HdrBytesBounded 15000 om.2) :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

section

attribute [local irreducible] cliAdapterHop1KeygenPureSat

private noncomputable def hndlKeygenHop1BaseBundle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    Hop1KeygenHndlBaseBundle S ℓ qep b qStart qs w n hwWin hℓ
      (Hop1KeygenReach S ℓ b qStart w (hwPos hwWin)) :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let Reach := Hop1KeygenReach S ℓ b qStart w hw0
  let hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR :=
    hop1WidthCore_of_ramWidthOK hwWin hW
  let hA : Hop1AnsPredSpec S ℓ w hw0 qcSpec.A := cliHop1AnsPred_bounds S ℓ w hw0
  let hQ : Hop1QueryXQSpec S ℓ w hw0 qcSpec.qc := cliHop1QueryCodeTotal_xq_bounds S ℓ w hwWin
  hop1Keygen_hndlBase_bundle_of_reach_wire S ℓ qep b qStart qs w n hwWin hS hℓ hW Reach
    (hop1Keygen_exactX_init_le S ℓ b qStart w hwWin hA qcSpec.qc)
    (hop1Keygen_exactX_finish_le S ℓ b qStart w hwWin hA qcSpec.qc)
    (hop1KeygenReach_init S ℓ b qStart w qTot hwWin qcSpec.A)
    (hop1KeygenReach_step S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA)
    (hop1Keygen_compFitsW_init S ℓ b qStart w hwWin qcSpec.A)
    (hop1Keygen_compFitsW_handle S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA)
    (hop1Keygen_compFitsW_finish S ℓ b qStart w hwWin (qTot := qTot) qcSpec.A)
    (hop1Keygen_wireQDom_init S ℓ b qStart w nIO hw0 qcSpec.A)
    (hop1Keygen_wireQDom_handle_kindMatch S ℓ qep b qStart qDR w n hwWin hℓ hWC qcSpec.A Reach)
    (hop1Keygen_wireQDom_finish S ℓ b qStart w nIO hw0 qcSpec.A)
    (hop1Keygen_resp_bits_le S ℓ b qStart w n hwWin hA Reach)
    (hop1Keygen_resp_bits_le_ansBound S ℓ qep b qStart w n hwWin hA Reach)
    (hop1Keygen_step_budget_kind0 S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQ Reach
      (hop1KeygenReach_stepBudgetOK_h S ℓ b qStart w hw0))
    (hop1Keygen_step_budget_kind1 S ℓ qep b qStart w n hwWin hA hQ)

end

public section

/-- Concrete native Word-RAM `keygen` HNDL Hop-1 CLI adapter transducer wrapping the compiled
`keygen` Hop-1 phases with `hndlKeygenHop1FsPrologue` (112 instrs), `corrEpilogueCode` (12 instrs),
`clampDhSecretsCode` (96 instrs), and terminal `.halt s0 s1` (1 instr). -/
noncomputable def hndlKeygenHop1Transducer (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) : OracleRAMTransducer :=
  let B := hndlKeygenHop1BaseBundle S ℓ qep b qStart qs w n hwWin hS hℓ hW
  let nIO := sessionIOBound ℓ qep n
  let corrBase := hndlHop1CorrBase S ℓ qep b qStart qs n
  let epPC := 112 + (B.pH1.length - 1)
  let clampPC := epPC + 12
  { r := numRegs + 8
    initP := liftRegs8 (r := numRegs) B.pI1
    handleP :=
      hndlKeygenHop1FsPrologue (r := numRegs) w qStart corrBase clampPC ++
        shiftLift8 (r := numRegs) 112 B.pH1.dropLast ++
        (corrEpilogueCode (r := numRegs) qStart corrBase epPC
            ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩ ++
          clampDhSecretsCode (r := numRegs) w clampPC ++
          [.halt s0 s1])
    finishP := liftRegs8 (r := numRegs) B.pF1
    tInit := B.tI1
    tStep := B.tS1 + 5 * (nIO + 1)
    tFin := B.tF1
    tStepK := [hop1KeygenKFuel0 S ℓ b qStart nIO + 5 * (nIO + 1), hop1KFuel1 nIO + (nIO + 1)] }

/-- Per-kind `stepMax` vector (`Fin 2 → ℕ`) for `hndlKeygenHop1Transducer`. -/
@[expose] def hndlKeygenHop1StepMax (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart nIO : ℕ) : Fin 2 → ℕ :=
  ![hop1KeygenKFuel0 S ℓ b qStart nIO + 5 * (nIO + 1) + ramKindIO w nIO,
    hop1KFuel1 nIO + (nIO + 1) + ramKindIO w nIO]

end

section StaticBoundsAux

private theorem advQuerySitesAux_append {r : ℕ} (pc : ℕ) (xs ys : RAMProgram r) :
    advQuerySitesAux pc (xs ++ ys) =
      advQuerySitesAux pc xs ++
      advQuerySitesAux (pc + xs.length) ys := by
  induction xs generalizing pc with
  | nil => simp [advQuerySitesAux]
  | cons i tl ih =>
      cases i <;> simp [advQuerySitesAux, ih, Nat.add_assoc, Nat.add_comm 1]

private theorem advHaltSitesAux_append {r : ℕ} (pc : ℕ) (xs ys : RAMProgram r) :
    advHaltSitesAux pc (xs ++ ys) =
      advHaltSitesAux pc xs ++
      advHaltSitesAux (pc + xs.length) ys := by
  induction xs generalizing pc with
  | nil => simp [advHaltSitesAux]
  | cons i tl ih =>
      cases i <;> simp [advHaltSitesAux, ih, Nat.add_assoc, Nat.add_comm 1]

private def SmallInstr192Kg {r : ℕ} (i : RAMInstr (r + 8)) : Prop :=
  match i with
  | .const _ v => v < 2 ^ 192
  | .branch _ tgt => tgt < 2 ^ 18
  | .jump tgt => tgt < 2 ^ 18
  | .macro _ _ _ _ _ => False
  | _ => True

private theorem ramInstrBits_small192Kg_le {r : ℕ} (hr : r ≤ 248) (i : RAMInstr (r + 8))
    (hi : SmallInstr192Kg i) : ramInstrBits i ≤ 425 := by
  have hReg : ∀ j : Fin (r + 8), _root_.MainSecurity.natFieldBits j.val ≤ 30 := fun j =>
    (natFieldBits_le_of_lt_pow (k := 12) (by omega)).trans (by decide)
  have hTgt : ∀ x < 2 ^ 18, _root_.MainSecurity.natFieldBits x ≤ 38 := fun x hx =>
    (natFieldBits_le_of_lt_pow (k := 18) hx).trans (by decide)
  cases i with
  | const d v =>
      dsimp only [ramInstrBits]
      have := hReg d
      have : _root_.MainSecurity.natFieldBits v ≤ 386 :=
        (natFieldBits_le_of_lt_pow (k := 192) hi).trans (by decide)
      omega
  | branch cond tgt =>
      cases cond with
      | eq a b | lt a b =>
          dsimp only [ramInstrBits]; have := hReg a; have := hReg b; have := hTgt tgt hi; omega
  | jump tgt => dsimp only [ramInstrBits]; have := hTgt tgt hi; omega
  | copy d s | load d s | store d s | halt d s | rand d s =>
      dsimp only [ramInstrBits]; have := hReg d; have := hReg s; omega
  | bin _ d a b =>
      dsimp only [ramInstrBits]; have := hReg d; have := hReg a; have := hReg b; omega
  | query p l o ol =>
      dsimp only [ramInstrBits]; have := hReg p; have := hReg l; have := hReg o; have := hReg ol; omega
  | «macro» _ _ _ _ _ => exact False.elim hi

private theorem ramInstrBits_small192Kg_sum_le {r : ℕ} (hr : r ≤ 248)
    (xs : List (RAMInstr (r + 8))) (hAll : xs.Forall SmallInstr192Kg) :
    (xs.map ramInstrBits).sum ≤ xs.length * 425 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.forall_cons, List.map_cons, List.sum_cons, List.length_cons] at hAll ⊢
      have := ramInstrBits_small192Kg_le hr a hAll.1
      have := ih hAll.2
      omega

private theorem ramInstrBits_corrEpilogueCode_le_kg {r qStart corrBase epPC : ℕ} {ptr len : Fin r}
    (hr : r ≤ 248) (hq192 : qStart < 2 ^ 192) (hcb192 : corrBase < 2 ^ 192)
    (hep : epPC + 11 < 2 ^ 18) :
    ((corrEpilogueCode (r := r) qStart corrBase epPC ptr len).map ramInstrBits).sum ≤ 6000 := by
  have hSum := ramInstrBits_small192Kg_sum_le hr
    (corrEpilogueCode (r := r) qStart corrBase epPC ptr len) (by
      have h192 : 8192 < (2 : ℕ) ^ 192 := by decide
      unfold corrEpilogueCode
      simp only [List.Forall, SmallInstr192Kg, true_and, and_true]
      repeat (apply And.intro; · omega)
      omega)
  rw [corrEpilogueCode_length] at hSum; omega

private theorem getD_two_zero_kg (a b d : ℕ) : [a, b].getD 0 d = a := rfl
private theorem getD_two_one_kg (a b d : ℕ) : [a, b].getD 1 d = b := rfl

private theorem width_ramTime_bounds_kg {w T_ram nIO : ℕ} (qStart : ℕ)
    (hwWin : RAMWordWindow w) (hW : RAMWidthOK w (16 * T_ram) nIO) (hqLe : qStart ≤ T_ram) :
    (16 * T_ram + nIO + 1) * (w + 1) < 2 ^ w ∧
    T_ram < 2 ^ 192 ∧ qStart ≤ 2 ^ (w - 2) ∧ qStart < 2 ^ 192 := by
  have hW_lt : (16 * T_ram + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hwWin.2
  have hMul : 16 * T_ram + nIO + 1 ≤ (16 * T_ram + nIO + 1) * (w + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hPowEq : 4 * 2 ^ (w - 2) = 2 ^ w := by
    have hw2 : 2 ≤ w := le_trans (by decide) hwWin.1
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.add_sub_of_le hw2]
  exact ⟨hW_lt, by omega, by omega, by omega⟩

private theorem stepFuel_two_le_kg {ι : Type} {G : OracleSpec ι} (w tS k0 k1 : ℕ)
    (gc : _root_.MainSecurity.GameWireCodec G) (gq : G.Domain) (bound : Fin 2 → ℕ)
    (k : Fin 2) (hk : gc.kind gq = k.val)
    (h0 : k = 0 → k0 + runnerIOK * ((gc.encQ gq).length / w + 1) ≤ bound 0)
    (h1 : k = 1 → k1 + runnerIOK * ((gc.encQ gq).length / w + 1) ≤ bound 1) :
    stepFuel w tS [k0, k1] gc gq ≤ bound k := by
  unfold stepFuel; rw [hk]
  rcases k with ⟨kval, hklt⟩
  match kval, hklt with
  | 0, _ => exact (Nat.min_le_right _ _).trans (by rw [getD_two_zero_kg]; exact h0 rfl)
  | 1, _ => exact (Nat.min_le_right _ _).trans (by rw [getD_two_one_kg]; exact h1 rfl)

private theorem hndlKeygenWrap_reloc_aux {r w qStart corrBase : ℕ} {ptr len : Fin r}
    (hr : r ≤ 248) (hw192 : w ≤ 192) (hq192 : qStart < 2 ^ 192) (hcb192 : corrBase < 2 ^ 192)
    (pI pH pF : RAMProgram r)
    (hReloc1 : relocPhaseBitsTight pI + relocPhaseBitsTight pH + relocPhaseBitsTight pF ≤ 162000000)
    (hLH1 : pH.length ≤ 155267) :
    let epPC := 112 + (pH.length - 1)
    let clampPC := epPC + 12
    relocPhaseBitsTight (liftRegs8 pI) +
      relocPhaseBitsTight
        (hndlKeygenHop1FsPrologue w qStart corrBase clampPC ++
          shiftLift8 112 pH.dropLast ++
          (corrEpilogueCode qStart corrBase epPC ptr len ++
            clampDhSecretsCode w clampPC ++ [.halt s0 s1])) +
      relocPhaseBitsTight (liftRegs8 pF) ≤ 165000000 := by
  intro epPC clampPC
  let pre := hndlKeygenHop1FsPrologue (r := r) w qStart corrBase clampPC
  let post := corrEpilogueCode (r := r) qStart corrBase epPC ptr len ++
    clampDhSecretsCode (r := r) w clampPC ++ [.halt s0 s1]
  have hPreLen : pre.length = 112 := hndlKeygenHop1FsPrologue_length w qStart corrBase clampPC
  have hPostLen : post.length = 109 := by
    simp only [post, List.length_append, corrEpilogueCode_length, clampDhSecretsCode_length,
      List.length_singleton]
  have hI := liftRegs8_relocPhaseBitsTight_le hr pI
  have hH := prepend_dropLast_append_relocPhaseBitsTight_le_256 hr pre post
    (by omega) (by omega) pH
  have hF := liftRegs8_relocPhaseBitsTight_le hr pF
  have hPreBits : (pre.map ramInstrBits).sum ≤ 50000 :=
    ramInstrBits_hndlKeygenHop1FsPrologue_le hr hw192 hq192 hcb192 (by dsimp [clampPC, epPC]; omega)
  have hEpBits : ((corrEpilogueCode (r := r) qStart corrBase epPC ptr len).map ramInstrBits).sum ≤ 6000 :=
    ramInstrBits_corrEpilogueCode_le_kg hr hq192 hcb192 (by dsimp [epPC]; omega)
  have hClBits : ((clampDhSecretsCode (r := r) w clampPC).map ramInstrBits).sum ≤ 41000 :=
    ramInstrBits_clampDhSecretsCode_le hr hw192 (by dsimp [clampPC, epPC]; omega)
  have hHaltBit : ramInstrBits (RAMInstr.halt (r := r + 8) s0 s1) ≤ 425 :=
    ramInstrBits_small192Kg_le hr (.halt s0 s1) trivial
  have hPostBits : (post.map ramInstrBits).sum ≤ 47425 := by
    simp only [post, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    omega
  have hPostQ : (advQuerySitesAux 0 post).length = 0 := by
    dsimp only [post]
    rw [advQuerySitesAux_append, advQuerySitesAux_append, List.length_append, List.length_append,
      corrEpilogueCode_querySites, clampDhSecretsCode_querySites]
    rfl
  have hPostH : (advHaltSitesAux 0 post).length = 2 := by
    dsimp only [post]
    rw [advHaltSitesAux_append, advHaltSitesAux_append, List.length_append, List.length_append,
      corrEpilogueCode_haltSites, clampDhSecretsCode_haltSites]
    rfl
  rw [hPreLen, hPostLen, hPostQ, hPostH, hndlKeygenHop1FsPrologue_querySites,
    hndlKeygenHop1FsPrologue_haltSites] at hH
  dsimp only [pre, post] at hH hPreBits hPostBits
  omega

private theorem hndlKeygenWrap_time_aux (w nIO qTot c1_exec cI cH cF tInit tFin k0 k1 : ℕ)
    (counts : Fin 2 → ℕ) (hw64 : 64 ≤ w) (hnIO512 : 512 ≤ nIO)
    (hc0 : counts 0 ≤ qTot) (hc1 : counts 1 ≤ qTot)
    (hCost2 : (cI + cF) + counts 0 * cH + counts 1 * 200 ≤ 2 * c1_exec)
    (hFixFuel : tInit + tFin ≤ 16384 * (cI + cF) + ((qTot + 1) * (nIO + 1) + 1024))
    (hk0 : k0 = 16384 * cH + 600 * (nIO + 1))
    (hk1 : k1 = 16384 * 200 + 380 * (nIO + 1)) :
    let stepMax : Fin 2 → ℕ :=
      ![k0 + 5 * (nIO + 1) + ramKindIO w nIO, k1 + (nIO + 1) + ramKindIO w nIO]
    tInit + (∑ k : Fin 2, counts k * stepMax k) + tFin ≤ ramTime c1_exec qTot nIO := by
  intro stepMax
  have hVec : (∑ k : Fin 2, counts k * stepMax k) =
      counts 0 * (k0 + 5 * (nIO + 1) + ramKindIO w nIO) +
      counts 1 * (k1 + (nIO + 1) + ramKindIO w nIO) := by simp [Fin.sum_univ_two, stepMax]
  have hio := hio_of_scaled w nIO qTot counts hw64 hnIO512 hc0 hc1
    (XF := (qTot + 1) * (nIO + 1) + 1024)
    (Xa := 605 * (nIO + 1)) (Xb := 381 * (nIO + 1))
    (kF := 1) (kF0 := 1024) (kA := 605) (kB := 381)
    (by simp) le_rfl le_rfl (by decide) le_rfl
  have eRam : ramTime c1_exec qTot nIO = 65536 * c1_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hmul0 : ∀ a b c d : ℕ, a * (16384 * b + 600 * c + 5 * c + d) =
      16384 * (a * b) + a * (605 * c + d) := fun a b c d => by ring
  have hmul1 : ∀ a c d : ℕ, a * (16384 * 200 + 380 * c + c + d) =
      16384 * (a * 200) + a * (381 * c + d) := fun a c d => by ring
  rw [hVec, eRam, hk0, hk1, hmul0, hmul1]
  have hC := Nat.mul_le_mul_left 16384 hCost2
  omega

private theorem hndlKeygenWrap_stepLe_aux (S : Setup) (ℓ : ℕ)
    (w n nIO tStep k0 k1 : ℕ) (hn : n ≤ nIO) :
    let stepMax : Fin 2 → ℕ :=
      ![k0 + 5 * (nIO + 1) + ramKindIO w nIO, k1 + (nIO + 1) + ramKindIO w nIO]
    ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w (tStep + 5 * (nIO + 1)) [k0 + 5 * (nIO + 1), k1 + (nIO + 1)]
        (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq) := by
  intro stepMax gq hlen
  have hnLe : (BitCodec.encode gq).length ≤ nIO := le_trans hlen hn
  have hioGq : runnerIOK * (((adapterWire S ℓ).game.encQ gq).length / w + 1) ≤ ramKindIO w nIO := by
    change runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ _
    dsimp only [ramKindIO]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hnLe) 1)
  exact stepFuel_two_le_kg w (tStep + 5 * (nIO + 1)) (k0 + 5 * (nIO + 1)) (k1 + (nIO + 1))
    (adapterWire S ℓ).game gq stepMax (bhQueryKind gq) rfl
    (fun _ => Nat.add_le_add_left hioGq _) (fun _ => Nat.add_le_add_left hioGq _)

end StaticBoundsAux

public section

theorem hndlKeygenHop1Transducer_static_bounds (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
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
    let stepMax := hndlKeygenHop1StepMax w S ℓ b qStart nIO
    let R_h := hndlKeygenHop1Transducer S ℓ qep b qStart qs w n hwWin hS hℓ hW
    R_h.r ≤ 256 ∧
    relocTransducer1BitsTight R_h ≤ 165000000 ∧
    R_h.initP.length ≤ 340 ∧
    R_h.handleP.length ≤ 155500 ∧
    R_h.finishP.length ≤ 114 ∧
    R_h.tInit + (∑ k : Fin 2, counts k * stepMax k) + R_h.tFin ≤ ramTime c1_exec qTot nIO ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R_h.tStep R_h.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq)) := by
  intro qDR qTot nIO c1_exec counts stepMax R_h
  let B := hndlKeygenHop1BaseBundle S ℓ qep b qStart qs w n hwWin hS hℓ hW
  have hCorrGt := hndlHop1Base_corrBase_gt_HB S ℓ qep b qStart qs n
  have hqLe : qStart ≤ ramTime c1_exec qTot nIO := by
    dsimp only [c1_exec, qTot, qDR, nIO] at hCorrGt ⊢; omega
  obtain ⟨_, hRamLt192, _, hq192⟩ := width_ramTime_bounds_kg qStart hwWin hW hqLe
  have hcb192 : hndlHop1CorrBase S ℓ qep b qStart qs n < 2 ^ 192 := by
    dsimp only [hndlHop1CorrBase]; omega
  have hr248 : numRegs ≤ 248 := by unfold numRegs; decide
  have hLI : R_h.initP.length ≤ 340 := by
    dsimp only [R_h, hndlKeygenHop1Transducer, liftRegs8]
    rw [RamGadgets.shiftLift8_length]; exact B.hLI
  have hLH : R_h.handleP.length ≤ 155500 := by
    have hBH := B.hLH
    dsimp only [R_h, B, hndlKeygenHop1Transducer] at hBH ⊢
    simp only [List.length_append, hndlKeygenHop1FsPrologue_length, RamGadgets.shiftLift8_length,
      List.length_dropLast, corrEpilogueCode_length, clampDhSecretsCode_length,
      List.length_singleton]
    omega
  have hLF : R_h.finishP.length ≤ 114 := by
    dsimp only [R_h, hndlKeygenHop1Transducer, liftRegs8]
    rw [RamGadgets.shiftLift8_length]; exact B.hLF
  have hnIO512 : 512 ≤ nIO := by
    dsimp only [nIO, sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; omega
  have hnLeIO : n ≤ nIO := Nat.le_trans (Nat.le_add_right n _) (Nat.le_add_right _ _)
  exact ⟨by dsimp only [R_h, hndlKeygenHop1Transducer]; unfold numRegs; decide,
    hndlKeygenWrap_reloc_aux hr248 hwWin.2 hq192 hcb192 B.pI1 B.pH1 B.pF1 B.hReloc B.hLH,
    hLI, hLH, hLF,
    hndlKeygenWrap_time_aux w nIO qTot c1_exec
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost
      B.tI1 B.tF1 (hop1KeygenKFuel0 S ℓ b qStart nIO) (hop1KFuel1 nIO) counts
      hwWin.1 hnIO512 (by dsimp [counts, bhKindCounts, qTot]; omega)
      (by dsimp [counts, bhKindCounts, qTot]; omega)
      (hop1Keygen_split_cost_le_two_stepCostMin S ℓ b qStart qDR) B.hFixFuel rfl rfl,
    hndlKeygenWrap_stepLe_aux S ℓ w n nIO B.tS1
      (hop1KeygenKFuel0 S ℓ b qStart nIO) (hop1KFuel1 nIO) hnLeIO⟩

end

/-! ## §2. `cliDslBA_hop1KeygenHndl` (`B_hndl`), Query Bounds, Fit, FS-Guard, & `hndlRevDhSafePred` -/

public section

/-- Answer predicate on `BhG S ℓ` asserting that `.revealDhSecrets` returns either `.noneResp` or
`.dhSecretsResp xs` (satisfied by every response in `bhE2EHndlDrvImplWithSessionTracked ...
(pqxdhKeyIndImpl1KeyHndl S P)`). Under this predicate, `translateKeyIndRUpPure kr = kr`. -/
@[expose] def hndlRevDhSafePred {S : Setup} {ℓ : ℕ} :
    (q : (BhG S ℓ).Domain) → (BhG S ℓ).Range q → Prop
  | .inl (.inl .revealDhSecrets), kr =>
      kr = .noneResp ∨ ∃ a b c d, kr = .dhSecretsResp a b c d
  | _, _ => True

end

private noncomputable def hop1KeygenHndlHandler (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    let R_rs := reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (atomicSampFn ℓ X25519Pt w hw0)
      (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
    QueryImpl (unifSpec + BhCliG S ℓ) (StateT R_rs.σ.denote (OracleComp (unifSpec + BhG S ℓ))) :=
  let R_rs := reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
    (atomicSampFn ℓ X25519Pt w hw0)
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
  QueryImpl.mk fun q => match q with
  | .inl u => StateT.lift (query (spec := unifSpec + BhG S ℓ) (.inl u))
  | .inr (.inl (.inl .revealDhSecrets)) => StateT.mk fun s =>
      (fun kr => (clampDhSecretsResp kr, s)) <$>
        query (spec := unifSpec + BhG S ℓ) (.inr (.inl (.inl .revealDhSecrets)))
  | .inr gq => handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) R_rs.handle (.inr gq)

private theorem hop1KeygenHndlHandler_inl_inl_of_ne (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) {kq : KeyIndQuery S} (hne : kq ≠ .revealDhSecrets) :
    let R_rs := reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (atomicSampFn ℓ X25519Pt w hw0)
      (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
    hop1KeygenHndlHandler S ℓ b qStart w hw0 (.inr (.inl (.inl kq))) =
      handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) R_rs.handle
        (.inr (.inl (.inl kq))) := by
  cases kq with
  | revealDhSecrets => exact absurd rfl hne
  | _ => rfl

public section

/-- `MP`-independent target `BhG S ℓ` adversary induced by `hndlKeygenHop1Transducer` on
`guardPostCorrCli A`: uses macro-free `atomicSampFn` coin draws on `.initPrin` and clamps
`.revealDhSecrets` responses via `clampDhSecretsResp` directly. -/
noncomputable def cliDslBA_hop1KeygenHndl (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (A : CliGameAdversary S ℓ (BitVec 512)) :
    OracleComp (unifSpec + BhG S ℓ) Bool :=
  let R_rs := reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
    (atomicSampFn ℓ X25519Pt w hw0)
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
  do
    let (_, s₀) ← R_rs.init.eval (.cons () .nil)
    let (bOut, s₁) ← (simulateQ (hop1KeygenHndlHandler S ℓ b qStart w hw0)
      (cliGameAdversaryReassoc (guardPostCorrCli A))).run s₀
    R_rs.finish.eval (.cons s₁ (.cons bOut .nil))

end

section HndlTargetProps

/-- Monadic relational lifting between `OracleComp (unifSpec + BhG S ℓ)` trees that agree on all
`BhG` queries and outcomes up to re-implementing `ProbComp` coin blocks with matching supports. -/
private inductive CoinSwapRel {S : Setup} {ℓ : ℕ} :
    {α β : Type} → (α → β → Prop) →
    OracleComp (unifSpec + BhG S ℓ) α → OracleComp (unifSpec + BhG S ℓ) β → Prop
  | pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
      CoinSwapRel R (pure a) (pure b)
  | coinSwap {α β γ₁ γ₂ : Type} {R : α → β → Prop} (p₁ : ProbComp γ₁) (p₂ : ProbComp γ₂)
      (k₁ : γ₁ → OracleComp (unifSpec + BhG S ℓ) α)
      (k₂ : γ₂ → OracleComp (unifSpec + BhG S ℓ) β)
      (f : (y : γ₂) → y ∈ support p₂ → γ₁)
      (hf : ∀ y (hy : y ∈ support p₂), f y hy ∈ support p₁)
      (h : ∀ y (hy : y ∈ support p₂), CoinSwapRel R (k₁ (f y hy)) (k₂ y)) :
      CoinSwapRel R (liftM p₁ >>= k₁) (liftM p₂ >>= k₂)
  | queryBh {α β : Type} {R : α → β → Prop} (q : (BhG S ℓ).Domain)
      (k₁ : (BhG S ℓ).Range q → OracleComp (unifSpec + BhG S ℓ) α)
      (k₂ : (BhG S ℓ).Range q → OracleComp (unifSpec + BhG S ℓ) β)
      (h : ∀ r, CoinSwapRel R (k₁ r) (k₂ r)) :
      CoinSwapRel R (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inr q)) >>= k₁)
                    (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inr q)) >>= k₂)

private theorem coinSwapRel_bind {S : Setup} {ℓ : ℕ} {α₁ α₂ β₁ β₂ : Type}
    {R₁ : α₁ → α₂ → Prop} {R₂ : β₁ → β₂ → Prop}
    {oa₁ : OracleComp (unifSpec + BhG S ℓ) α₁} {oa₂ : OracleComp (unifSpec + BhG S ℓ) α₂}
    {k₁ : α₁ → OracleComp (unifSpec + BhG S ℓ) β₁} {k₂ : α₂ → OracleComp (unifSpec + BhG S ℓ) β₂}
    (h : CoinSwapRel R₁ oa₁ oa₂) (hk : ∀ a b, R₁ a b → CoinSwapRel R₂ (k₁ a) (k₂ b)) :
    CoinSwapRel R₂ (oa₁ >>= k₁) (oa₂ >>= k₂) := by
  induction h with
  | pure hr => simpa using hk _ _ hr
  | coinSwap p₁ p₂ g₁ g₂ f hf _ ih =>
      simp only [bind_assoc]
      exact .coinSwap p₁ p₂ _ _ f hf fun y hy => ih y hy hk
  | queryBh q g₁ g₂ _ ih =>
      simp only [bind_assoc]
      exact .queryBh q _ _ fun r => ih r hk

private theorem coinSwapRel_map {S : Setup} {ℓ : ℕ} {α₁ α₂ β₁ β₂ : Type}
    {R₁ : α₁ → α₂ → Prop} {R₂ : β₁ → β₂ → Prop}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    {oa₁ : OracleComp (unifSpec + BhG S ℓ) α₁} {oa₂ : OracleComp (unifSpec + BhG S ℓ) α₂}
    (h : CoinSwapRel R₁ oa₁ oa₂) (hf : ∀ a b, R₁ a b → R₂ (f₁ a) (f₂ b)) :
    CoinSwapRel R₂ (f₁ <$> oa₁) (f₂ <$> oa₂) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact coinSwapRel_bind h fun a b hab => .pure (hf a b hab)

private theorem liftP_e2e_eq_liftM {S : Setup} {ℓ : ℕ} {α : Type} (p : ProbComp α) :
    (e2eBhAdapterIface S ℓ).liftP p = (liftM p : OracleComp (unifSpec + BhG S ℓ) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [_root_.ReductionDsl.Iface.liftP]
  | query_bind u _ ih =>
      simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_bind, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, liftM_bind]
      exact bind_congr ih

private theorem liftP_e2eBh_eq_liftM {S : Setup} {ℓ : ℕ} {α : Type} (p : ProbComp α) :
    (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt).liftP p = (liftM p : OracleComp (unifSpec + BhG S ℓ) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [_root_.ReductionDsl.Iface.liftP]
  | query_bind u _ ih =>
      simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_bind, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, liftM_bind]
      exact bind_congr ih

private theorem reSampC_castComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : SampFn I) {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂)
    (c : Comp O I Γ t₁) :
    reSampC f (castComp h c) = castComp h (reSampC f c) := by
  cases h; rfl

private theorem coinSwapRel_reSampC_e2e {S : Setup} {ℓ w : ℕ} (hw0 : 0 < w) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ) Γ t),
      SimpleCompWithSamp c →
      ∀ ρ : Env Γ,
      CoinSwapRel (fun a b => toAtomicVal ℓ X25519Pt t a = b)
        (c.eval ρ)
        ((reSampC (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
          (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c)).eval
            (mapEnv (adapterOpsHom ℓ x25519DecT x25519EncT).fSort
              (adapterOpsHom ℓ x25519DecT x25519EncT).toDen ρ))
  | _, _, .ret e, _, ρ => by
      dsimp only [mapComp, reSampC, Comp.eval]
      exact .pure (mapExpr_eval (adapterOpsHom ℓ x25519DecT x25519EncT) e ρ).symm
  | _, _, .query g e, _, ρ => by
      let H := adapterOpsHom ℓ x25519DecT x25519EncT
      let HI := adapterIfaceHom S ℓ X25519Pt
      dsimp only [mapComp]
      rw [reSampC_castComp, castComp_eval]
      dsimp only [reSampC, Comp.eval, Computational.Proofs.WordRAM.Compile.ReSamp.reSampI]
      have hCE : (castExpr (HI.qDom_eq g) (mapExpr H e)).eval (mapEnv H.fSort H.toDen ρ) =
          castDen (HI.qDom_eq g) (toVal H.fSort H.toDen _ (e.eval ρ)) :=
        (castExpr_eval (HI.qDom_eq g) (mapExpr H e) (mapEnv H.fSort H.toDen ρ)).trans
          (congrArg (castDen (HI.qDom_eq g)) (mapExpr_eval H e ρ))
      change CoinSwapRel (fun a b => toAtomicVal ℓ X25519Pt _ a = b) _
        (castDen (HI.qCod_eq g).symm <$>
          ((CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt).dec (HI.fTag g)
            ((castExpr (HI.qDom_eq g) (mapExpr H e)).eval (mapEnv H.fSort H.toDen ρ)) <$>
            liftM (OracleSpec.query ((CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt).enc
              (HI.fTag g) ((castExpr (HI.qDom_eq g) (mapExpr H e)).eval (mapEnv H.fSort H.toDen ρ))))))
      have hQ : (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt).dec (HI.fTag g)
          (castDen (HI.qDom_eq g) (toVal H.fSort H.toDen _ (e.eval ρ))) <$>
            (liftM (OracleSpec.query ((CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt).enc
              (HI.fTag g) (castDen (HI.qDom_eq g) (toVal H.fSort H.toDen _ (e.eval ρ))))) :
              OracleComp (unifSpec + BhG S ℓ) _) =
          (fun y => castDen (HI.qCod_eq g) (toVal H.fSort H.toDen _ y)) <$>
            ((e2eBhAdapterIface S ℓ).dec g (e.eval ρ) <$>
              (liftM (OracleSpec.query ((e2eBhAdapterIface S ℓ).enc g (e.eval ρ))) :
                OracleComp (unifSpec + BhG S ℓ) _)) := HI.query_eq g (e.eval ρ)
      rw [hCE, hQ, Functor.map_map]
      have hId : ∀ x, castDen (HI.qCod_eq g).symm (castDen (HI.qCod_eq g) (toVal H.fSort H.toDen _ x)) =
          toAtomicVal ℓ X25519Pt _ x := fun _ => castDen_symm_castDen _ _
      simp only [hId]
      rw [Functor.map_map]
      cases g <;>
        (dsimp only [e2eBhAdapterIface, e2eAdapterIface]
         rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
         exact .queryBh _ _ _ fun _ => .pure rfl)
  | _, _, .sample s e, _, ρ => by
      let H := adapterOpsHom ℓ x25519DecT x25519EncT
      let HI := adapterIfaceHom S ℓ X25519Pt
      dsimp only [mapComp]
      rw [reSampC_castComp, castComp_eval]
      dsimp only [reSampC, Comp.eval, Computational.Proofs.WordRAM.Compile.ReSamp.reSampI]
      have hCE : (castExpr (HI.sDom_eq s) (mapExpr H e)).eval (mapEnv H.fSort H.toDen ρ) =
          castDen (HI.sDom_eq s) (toVal H.fSort H.toDen _ (e.eval ρ)) :=
        (castExpr_eval (HI.sDom_eq s) (mapExpr H e) (mapEnv H.fSort H.toDen ρ)).trans
          (congrArg (castDen (HI.sDom_eq s)) (mapExpr_eval H e ρ))
      have hL := liftP_e2e_eq_liftM (S := S) (ℓ := ℓ) ((e2eBhAdapterIface S ℓ).smp.samp s (e.eval ρ))
      have hR := liftP_e2eBh_eq_liftM (S := S) (ℓ := ℓ)
        (atomicSampFn ℓ X25519Pt w hw0 (HI.fSamp s)
          (castDen (HI.sDom_eq s) (toVal H.fSort H.toDen _ (e.eval ρ))))
      change CoinSwapRel _ ((e2eBhAdapterIface S ℓ).liftP _)
        (castDen (HI.sTy_eq s).symm <$>
          (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt).liftP
            (atomicSampFn ℓ X25519Pt w hw0 (HI.fSamp s)
              ((castExpr (HI.sDom_eq s) (mapExpr H e)).eval (mapEnv H.fSort H.toDen ρ))))
      rw [hCE, hL, hR, ← bind_pure (liftM _), map_eq_bind_pure_comp]
      have hSuppEq := OracleComp.support_eq_of_evalDistEq
        (atomicSampFn_deq ℓ X25519Pt w hw0 (HI.fSamp s)
          (castDen (HI.sDom_eq s) (toVal H.fSort H.toDen _ (e.eval ρ))))
      have hHI := congrArg support (HI.samp_eq s (e.eval ρ))
      rw [support_map] at hHI
      have hEx : ∀ y ∈ support (atomicSampFn ℓ X25519Pt w hw0 (HI.fSamp s)
            (castDen (HI.sDom_eq s) (toVal H.fSort H.toDen _ (e.eval ρ)))),
          ∃ x ∈ support ((e2eBhAdapterIface S ℓ).smp.samp s (e.eval ρ)),
            castDen (HI.sTy_eq s) (toVal H.fSort H.toDen _ x) = y := fun y hy => by
        rw [hSuppEq, hHI, Set.mem_image] at hy
        exact hy
      exact .coinSwap _ _ _ _
        (fun y hy => Classical.choose (hEx y hy))
        (fun y hy => (Classical.choose_spec (hEx y hy)).1)
        (fun y hy => .pure ((castDen_symm_castDen (HI.sTy_eq s) _).symm.trans
          (congrArg (castDen (HI.sTy_eq s).symm) (Classical.choose_spec (hEx y hy)).2)))
  | _, _, .bind c k, hs, ρ => by
      dsimp only [mapComp, reSampC, Comp.eval]
      exact coinSwapRel_bind (coinSwapRel_reSampC_e2e hw0 c hs.1 ρ) fun a b hab => by
        subst hab; exact coinSwapRel_reSampC_e2e hw0 k hs.2 (.cons a ρ)
  | _, _, .ite b c d, hs, ρ => by
      dsimp only [mapComp, reSampC, Comp.eval]
      rw [mapExpr_eval (adapterOpsHom ℓ x25519DecT x25519EncT) b ρ]
      cases b.eval ρ <;> [exact coinSwapRel_reSampC_e2e hw0 d hs.2 ρ;
        exact coinSwapRel_reSampC_e2e hw0 c hs.1 ρ]
  | _, _, .caseOpt e n s, hs, ρ => by
      dsimp only [mapComp, reSampC, Comp.eval]
      rw [mapExpr_eval (adapterOpsHom ℓ x25519DecT x25519EncT) e ρ]
      cases hE : e.eval ρ with
      | none => exact coinSwapRel_reSampC_e2e hw0 n hs.1 ρ
      | some a => exact coinSwapRel_reSampC_e2e hw0 s hs.2 (.cons a ρ)
  | _, _, .caseSum e l r, hs, ρ => by
      dsimp only [mapComp, reSampC, Comp.eval]
      rw [mapExpr_eval (adapterOpsHom ℓ x25519DecT x25519EncT) e ρ]
      cases hE : e.eval ρ with
      | inl a => exact coinSwapRel_reSampC_e2e hw0 l hs.1 (.cons a ρ)
      | inr b => exact coinSwapRel_reSampC_e2e hw0 r hs.2 (.cons b ρ)
  | _, _, .iter _ _ _, hs, _ | _, _, .findM _ _ _, hs, _ | _, _, .anyM _ _ _, hs, _
  | _, _, .mapM _ _ _, hs, _ | _, _, .consumeFirstM _ _ _ _, hs, _ | _, _, .foldM _ _ _ _, hs, _ =>
      nomatch hs

private theorem cliAdapterHop1KeygenAtomic_handle_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart : ℕ) :
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle := by
  dsimp only [cliAdapterHop1KeygenAtomic, mapCostedReduction]
  have hCC : ∀ {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
      {Γ : List (Ty S₀)} {t : Ty S₀} (hΓ : Γ = Γ) (ht : t = t) (c : Comp O I Γ t),
      castCompCtx hΓ ht c = c := fun hΓ ht _ => by
    rw [Subsingleton.elim hΓ rfl, Subsingleton.elim ht rfl]; rfl
  exact hCC _ _ _

private theorem coinSwapRel_isQueryBoundP {S : Setup} {ℓ : ℕ} {α β : Type} {R : α → β → Prop}
    (P : (unifSpec + BhG S ℓ).Domain → Prop) [DecidablePred P] (hU : ∀ u, ¬ P (.inl u))
    {oa₁ : OracleComp (unifSpec + BhG S ℓ) α} {oa₂ : OracleComp (unifSpec + BhG S ℓ) β}
    (h : CoinSwapRel R oa₁ oa₂) {m : ℕ} (hm : oa₁.IsQueryBoundP P m) : oa₂.IsQueryBoundP P m := by
  have hProbL : ∀ {γ : Type} (p : ProbComp γ) (k : γ → OracleComp (unifSpec + BhG S ℓ) α) (n : ℕ),
      (liftM p >>= k).IsQueryBoundP P n → ∀ x ∈ support p, (k x).IsQueryBoundP P n := by
    intro γ p
    induction p using OracleComp.inductionOn with
    | pure a =>
        intro k n hB x hx
        simp only [support_pure, Set.mem_singleton_iff] at hx
        subst hx; simpa using hB
    | query_bind u f ih =>
        intro k n hB x hx
        rw [mem_support_bind_iff] at hx
        obtain ⟨v, _, hxv⟩ := hx
        simp only [liftM_bind, bind_assoc] at hB
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inl u)) >>= _) P n at hB
        rw [isQueryBoundP_query_bind_iff] at hB
        exact ih v k n (by simpa [hU u] using hB.2 v) x hxv
  have hProbR : ∀ {γ : Type} (p : ProbComp γ) (k : γ → OracleComp (unifSpec + BhG S ℓ) β) (n : ℕ),
      (∀ y ∈ support p, (k y).IsQueryBoundP P n) → (liftM p >>= k).IsQueryBoundP P n := by
    intro γ p
    induction p using OracleComp.inductionOn with
    | pure a =>
        intro k n hK; simpa using hK a (by simp)
    | query_bind u f ih =>
        intro k n hK
        simp only [liftM_bind, bind_assoc]
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inl u)) >>= _) P n
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inl (hU u), fun v => ?_⟩
        simp only [hU u, ↓reduceIte]
        exact ih v k n fun y hy => hK y (by rw [mem_support_bind_iff]; exact ⟨v, by simp [Set.mem_univ], hy⟩)
  induction h generalizing m with
  | pure _ => exact isQueryBoundP_pure P _ m
  | coinSwap p₁ p₂ k₁ k₂ f hf _ ih =>
      have hK1 := hProbL p₁ k₁ m hm
      exact hProbR p₂ k₂ m fun y hy => ih y hy (hK1 (f y hy) (hf y hy))
  | queryBh q k₁ k₂ _ ih =>
      rw [isQueryBoundP_query_bind_iff] at hm ⊢
      exact ⟨hm.1, fun r => ih r (hm.2 r)⟩

private theorem coinSwapRel_allQueriesP {S : Setup} {ℓ : ℕ} {α β : Type} {R : α → β → Prop}
    (Q : (BhG S ℓ).Domain → Prop)
    {oa₁ : OracleComp (unifSpec + BhG S ℓ) α} {oa₂ : OracleComp (unifSpec + BhG S ℓ) β}
    (h : CoinSwapRel R oa₁ oa₂)
    (hQ : Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q oa₁) :
    Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q oa₂ := by
  have hProbL : ∀ {γ : Type} (p : ProbComp γ) (k : γ → OracleComp (unifSpec + BhG S ℓ) α),
      Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q (liftM p >>= k) →
      ∀ x ∈ support p,
        Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q (k x) := by
    intro γ p
    induction p using OracleComp.inductionOn with
    | pure a =>
        intro k hB x hx; simp only [support_pure, Set.mem_singleton_iff] at hx
        subst hx; simpa using hB
    | query_bind u f ih =>
        intro k hB x hx
        rw [mem_support_bind_iff] at hx; obtain ⟨v, _, hxv⟩ := hx
        simp only [liftM_bind, bind_assoc] at hB
        exact ih v k (hB v) x hxv
  have hProbR : ∀ {γ : Type} (p : ProbComp γ) (k : γ → OracleComp (unifSpec + BhG S ℓ) β),
      (∀ y ∈ support p,
        Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q (k y)) →
      Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q (liftM p >>= k) := by
    intro γ p
    induction p using OracleComp.inductionOn with
    | pure a => intro k hK; simpa using hK a (by simp)
    | query_bind u f ih =>
        intro k hK; simp only [liftM_bind, bind_assoc]
        exact fun v => ih v k fun y hy => hK y (by rw [mem_support_bind_iff]; exact ⟨v, by simp; exact Set.mem_univ _, hy⟩)
  induction h with
  | pure _ => trivial
  | coinSwap p₁ p₂ k₁ k₂ f hf _ ih =>
      have hK1 := hProbL p₁ k₁ hQ
      exact hProbR p₂ k₂ fun y hy => ih y hy (hK1 (f y hy) (hf y hy))
  | queryBh q k₁ k₂ _ ih => exact ⟨hQ.1, fun r => ih r (hQ.2 r)⟩

private def TargetFsGuardedWithKg {S : Setup} {ℓ : ℕ} {α : Type}
    (Post : (ℕ → Bool) → α → Prop) :
    (ℕ → Bool) → OracleComp (unifSpec + BhG S ℓ) α → Prop
  | corr, .pure a => Post corr a
  | corr, .queryBind q k =>
    match q with
    | .inr (.inr ⟨i, .inr _⟩) =>
      TargetFsGuardedWithKg Post corr (k none) ∧
        ∀ st, TargetFsGuardedWithKg Post (Function.update corr i true) (k (some st))
    | .inr (.inr ⟨i, .inl _⟩) =>
      corr i = false ∧ ∀ r, TargetFsGuardedWithKg Post corr (k r)
    | _ => ∀ r, TargetFsGuardedWithKg Post corr (k r)

private theorem targetFsGuarded_iff_withKg {S : Setup} {ℓ : ℕ} {α : Type}
    {corr : ℕ → Bool} {oa : OracleComp (unifSpec + BhG S ℓ) α} :
    TargetFsGuarded corr oa ↔ TargetFsGuardedWithKg (fun _ _ => True) corr oa := by
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure _ => rfl
  | query_bind q k ih =>
    rcases q with _ | ((_ | _) | ⟨_, _ | _⟩)
    · exact forall_congr' fun _ => ih _
    · exact forall_congr' fun _ => ih _
    · exact forall_congr' fun _ => ih _
    · exact and_congr Iff.rfl (forall_congr' fun _ => ih _)
    · exact and_congr (ih none) (forall_congr' fun _ => ih _)

private theorem targetFsGuardedWithKg_bind {S : Setup} {ℓ : ℕ} {α β : Type}
    {P : (ℕ → Bool) → α → Prop} {Q : (ℕ → Bool) → β → Prop}
    {corr : ℕ → Bool} {oa : OracleComp (unifSpec + BhG S ℓ) α}
    {f : α → OracleComp (unifSpec + BhG S ℓ) β}
    (hoa : TargetFsGuardedWithKg P corr oa)
    (hf : ∀ c a, P c a → TargetFsGuardedWithKg Q c (f a)) :
    TargetFsGuardedWithKg Q corr (oa >>= f) := by
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure a => simpa using hf corr a hoa
  | query_bind q k ih =>
    rcases q with _ | ((_ | _) | ⟨_, _ | _⟩)
    · exact fun r => ih r (hoa r)
    · exact fun r => ih r (hoa r)
    · exact fun r => ih r (hoa r)
    · exact ⟨hoa.1, fun r => ih r (hoa.2 r)⟩
    · exact ⟨ih none hoa.1, fun st => ih (some st) (hoa.2 st)⟩

private theorem coinSwapRel_targetFsGuardedWith {S : Setup} {ℓ : ℕ} {α β : Type} {R : α → β → Prop}
    {Post₁ : (ℕ → Bool) → α → Prop} {Post₂ : (ℕ → Bool) → β → Prop}
    (hPost : ∀ c a b, R a b → Post₁ c a → Post₂ c b)
    {oa₁ : OracleComp (unifSpec + BhG S ℓ) α} {oa₂ : OracleComp (unifSpec + BhG S ℓ) β}
    (h : CoinSwapRel R oa₁ oa₂) {corr : ℕ → Bool}
    (hG : TargetFsGuardedWithKg Post₁ corr oa₁) :
    TargetFsGuardedWithKg Post₂ corr oa₂ := by
  have hProbL : ∀ {γ : Type} (p : ProbComp γ) (k : γ → OracleComp (unifSpec + BhG S ℓ) α) (c : ℕ → Bool),
      TargetFsGuardedWithKg Post₁ c (liftM p >>= k) → ∀ x ∈ support p, TargetFsGuardedWithKg Post₁ c (k x) := by
    intro γ p
    induction p using OracleComp.inductionOn with
    | pure a =>
        intro k c hB x hx; simp only [support_pure, Set.mem_singleton_iff] at hx
        subst hx; simpa using hB
    | query_bind u f ih =>
        intro k c hB x hx
        rw [mem_support_bind_iff] at hx; obtain ⟨v, _, hxv⟩ := hx
        simp only [liftM_bind, bind_assoc] at hB
        exact ih v k c (hB v) x hxv
  have hProbR : ∀ {γ : Type} (p : ProbComp γ) (k : γ → OracleComp (unifSpec + BhG S ℓ) β) (c : ℕ → Bool),
      (∀ y ∈ support p, TargetFsGuardedWithKg Post₂ c (k y)) →
      TargetFsGuardedWithKg Post₂ c (liftM p >>= k) := by
    intro γ p
    induction p using OracleComp.inductionOn with
    | pure a => intro k c hK; simpa using hK a (by simp)
    | query_bind u f ih =>
        intro k c hK; simp only [liftM_bind, bind_assoc]
        exact fun v => ih v k c fun y hy => hK y (by rw [mem_support_bind_iff]; exact ⟨v, by simp; exact Set.mem_univ _, hy⟩)
  induction h generalizing corr with
  | pure hr => exact hPost corr _ _ hr hG
  | coinSwap p₁ p₂ k₁ k₂ f hf _ ih =>
      have hK1 := hProbL p₁ k₁ corr hG
      exact hProbR p₂ k₂ corr fun y hy => ih y hy hPost (hK1 (f y hy) (hf y hy))
  | queryBh q k₁ k₂ _ ih =>
      rcases q with (_ | _) | ⟨i, _ | _⟩
      · exact fun r => ih r hPost (hG r)
      · exact fun r => ih r hPost (hG r)
      · exact ⟨hG.1, fun r => ih r hPost (hG.2 r)⟩
      · exact ⟨ih none hPost hG.1, fun st => ih (some st) hPost (hG.2 st)⟩

private theorem coinSwapRel_step_e2e_to_reSamp (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (s : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).σ.denote)
    (t : (BhCliG S ℓ).Domain) :
    let R_rs := reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (atomicSampFn ℓ X25519Pt w hw0)
      (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
    CoinSwapRel (fun p₁ p₂ => p₁.1 = p₂.1 ∧ toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) p₁.2 = p₂.2)
      ((handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ)
        (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT) (.inr t)).run
          (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s))
      ((handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) R_rs.handle (.inr t)).run s) := by
  intro R_rs
  let sE2e := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
  let qE2e := (e2eBhAdapterCodec S ℓ).qenc t
  have hEnv : mapEnv (Γ := [cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (adapterOpsHom ℓ x25519DecT x25519EncT).fSort (adapterOpsHom ℓ x25519DecT x25519EncT).toDen
      (.cons sE2e (.cons qE2e .nil)) =
      Env.cons s (.cons ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc t) .nil) := by
    dsimp only [mapEnv]; congr 1
    · exact toAtomicVal_ofAtomicVal ℓ X25519Pt _ s
    · congr 1
      have h0 := (adapterCodecHom S ℓ X25519Pt).qenc_eq t
      rw [Subsingleton.elim (adapterCodecHom S ℓ X25519Pt).Q_eq rfl] at h0
      exact h0.symm
  have hCS := coinSwapRel_reSampC_e2e (S := S) (ℓ := ℓ) hw0
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (.cons sE2e (.cons qE2e .nil))
  change CoinSwapRel _ _
    ((reSampC (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
        (atomicSampFn ℓ X25519Pt w hw0)
        (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
          (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle)).eval
      (mapEnv (Γ := [cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
        (adapterOpsHom ℓ x25519DecT x25519EncT).fSort
        (adapterOpsHom ℓ x25519DecT x25519EncT).toDen (.cons sE2e (.cons qE2e .nil)))) at hCS
  rw [hEnv, ← cliAdapterHop1KeygenAtomic_handle_eq] at hCS
  have hRdec : ∀ x : ((e2eBhAdapterCodec S ℓ).R.prod (cliAdapterKeygenStateTy S ℓ)).denote,
      (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).rdec t
        (toAtomicVal ℓ X25519Pt (e2eBhAdapterCodec S ℓ).R x.1) = (e2eBhAdapterCodec S ℓ).rdec t x.1 := fun x => by
    have h0 := (adapterCodecHom S ℓ X25519Pt).rdec_eq t x.1
    rw [Subsingleton.elim (adapterCodecHom S ℓ X25519Pt).R_eq rfl] at h0; exact h0
  dsimp only [handlerImpl, StateT.run_mk]
  exact coinSwapRel_bind hCS fun a c hac => by
    have h1 : toAtomicVal ℓ X25519Pt (e2eBhAdapterCodec S ℓ).R a.1 = c.1 ∧
        toAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) a.2 = c.2 := Prod.mk.inj hac
    exact .pure ⟨(hRdec a).symm.trans (congrArg _ h1.1), h1.2⟩

private theorem qb0_ret_kg {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : Ops Sig₀} {I : Iface Sig₀ T} {Γ : List (Ty Sig₀)} {t : Ty Sig₀}
    (P : T.Domain → Prop) [DecidablePred P] {e : Expr O Γ t} {ρ : Env Γ} :
    ((Comp.ret (I := I) e).eval ρ).IsQueryBoundP P 0 :=
  isQueryBoundP_pure P (e.eval ρ) 0

private theorem qb0_ite_kg {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : Ops Sig₀} {I : Iface Sig₀ T} {Γ : List (Ty Sig₀)} {t : Ty Sig₀}
    (P : T.Domain → Prop) [DecidablePred P] {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hc : (c.eval ρ).IsQueryBoundP P 0) (hd : (d.eval ρ).IsQueryBoundP P 0) :
    ((Comp.ite b c d).eval ρ).IsQueryBoundP P 0 := by
  dsimp only [Comp.eval]; split_ifs <;> [exact hc; exact hd]

private theorem qb0_caseOpt_kg {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : Ops Sig₀} {I : Iface Sig₀ T} {Γ : List (Ty Sig₀)} {a t : Ty Sig₀}
    (P : T.Domain → Prop) [DecidablePred P] {e : Expr O Γ (.opt a)} {n : Comp O I Γ t}
    {s : Comp O I (a :: Γ) t} {ρ : Env Γ}
    (hn : (n.eval ρ).IsQueryBoundP P 0) (hs : ∀ x, (s.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.caseOpt e n s).eval ρ).IsQueryBoundP P 0 := by
  dsimp only [Comp.eval]; cases e.eval ρ with | none => exact hn | some x => exact hs x

private theorem qb0_caseSum_kg {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : Ops Sig₀} {I : Iface Sig₀ T} {Γ : List (Ty Sig₀)} {a b t : Ty Sig₀}
    (P : T.Domain → Prop) [DecidablePred P] {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : Env Γ}
    (hl : ∀ x, (l.eval (.cons x ρ)).IsQueryBoundP P 0)
    (hr : ∀ y, (r.eval (.cons y ρ)).IsQueryBoundP P 0) :
    ((Comp.caseSum e l r).eval ρ).IsQueryBoundP P 0 := by
  dsimp only [Comp.eval]; cases e.eval ρ with | inl x => exact hl x | inr y => exact hr y

private theorem qb0_caseSum_inl_kg {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : Ops Sig₀} {I : Iface Sig₀ T} {Γ : List (Ty Sig₀)} {a b t : Ty Sig₀}
    (P : T.Domain → Prop) [DecidablePred P] {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : Env Γ}
    {x : a.denote} (he : e.eval ρ = .inl x) (hl : (l.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.caseSum e l r).eval ρ).IsQueryBoundP P 0 := by
  dsimp only [Comp.eval]; rw [he]; exact hl

private theorem qb0_caseSum_inr_kg {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : Ops Sig₀} {I : Iface Sig₀ T} {Γ : List (Ty Sig₀)} {a b t : Ty Sig₀}
    (P : T.Domain → Prop) [DecidablePred P] {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : Env Γ}
    {y : b.denote} (he : e.eval ρ = .inr y) (hr : (r.eval (.cons y ρ)).IsQueryBoundP P 0) :
    ((Comp.caseSum e l r).eval ρ).IsQueryBoundP P 0 := by
  dsimp only [Comp.eval]; rw [he]; exact hr

private theorem qb0_bind_ret_kg {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : Ops Sig₀} {I : Iface Sig₀ T} {Γ : List (Ty Sig₀)} {a t : Ty Sig₀}
    (P : T.Domain → Prop) [DecidablePred P] {e : Expr O Γ a} {k : Comp O I (a :: Γ) t} {ρ : Env Γ}
    (hk : (k.eval (.cons (e.eval ρ) ρ)).IsQueryBoundP P 0) :
    ((Comp.bind (.ret e) k).eval ρ).IsQueryBoundP P 0 := by
  dsimp only [Comp.eval]; rw [pure_bind]; exact hk

private theorem qb0_bind_kg {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : Ops Sig₀} {I : Iface Sig₀ T} {Γ : List (Ty Sig₀)} {a t : Ty Sig₀}
    (P : T.Domain → Prop) [DecidablePred P] {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t} {ρ : Env Γ}
    (hc : (c.eval ρ).IsQueryBoundP P 0) (hk : ∀ x, (k.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.bind c k).eval ρ).IsQueryBoundP P 0 :=
  isQueryBoundP_bind (n := 0) (m := 0) hc fun x _ => hk x

private theorem simulateQ_spec_q_kg {ι ι' : Type} {W : OracleSpec ι} {W' : OracleSpec ι'}
    (impl : QueryImpl W (OracleComp W')) (q : W.Domain) :
    simulateQ impl (query (spec := W) q) = impl q := by simp [simulateQ_query]

private theorem simulateQ_stateT_query_kg {ι : Type} {W : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl W m) (q : W.Domain) :
    simulateQ impl (query (spec := W) q) = impl q := by simp [simulateQ_query]

private theorem simulateQ_liftQ_kg {ι : Type} {W : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl W m) (q : W.Domain) :
    simulateQ impl (liftM (OracleSpec.query (spec := W) q) : OracleComp W (W.Range q)) = impl q := by
  simp [simulateQ_query]

private theorem reductionDsl_keyIndQdec_eq_costed_kg {S : Setup} {ℓ : ℕ}
    (x : (CryptoVerification.E2E.Costed.keyIndQT S (ℓ := ℓ)).denote) :
    _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := X25519Pt) x =
      CryptoVerification.E2E.Costed.keyIndQdec (ℓ := ℓ) x := by
  rcases x with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, b⟩ | ⟨u, i, b⟩ |
    ⟨k, j, o, h⟩ | ⟨k, j, l, h⟩ | sid | s | ⟨⟩ | sid | sk | ⟨u, j⟩
  all_goals first | rfl | (rcases sid with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl)

private theorem qb0_query_kg {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : Ops Sig₀} {I : Iface Sig₀ T} {Γ : List (Ty Sig₀)} (P : T.Domain → Prop) [DecidablePred P]
    {g : I.Tag} {e : Expr O Γ (I.dom g)} {ρ : Env Γ} {q : T.Domain}
    (hq : I.enc g (e.eval ρ) = q) (hP : ¬ P q) :
    ((Comp.query g e).eval ρ).IsQueryBoundP P 0 := by
  subst hq
  dsimp only [Comp.eval]
  rw [isQueryBoundP_map_iff]
  exact (isQueryBoundP_query_iff P _ 0).2 (fun h => absurd h hP)

private theorem qb0_sample_kg {Sig₀ : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {O : Ops Sig₀} {I : Iface Sig₀ T} {Γ : List (Ty Sig₀)} (P : T.Domain → Prop) [DecidablePred P]
    (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ)
    (hU : ∀ u, (I.fwdU u).IsQueryBoundP P 0) :
    ((Comp.sample s e).eval ρ).IsQueryBoundP P 0 := by
  dsimp only [Comp.eval]
  have hLift : ∀ {α : Type} (p : ProbComp α), (I.liftP p).IsQueryBoundP P 0 := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure _ => simp [_root_.ReductionDsl.Iface.liftP]
    | query_bind u _ ih =>
        simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, id_map]
        exact isQueryBoundP_bind (n := 0) (m := 0) (hU u) fun v _ => ih v
  exact hLift _

private theorem isQueryBoundP_cliAdapterHop1KeygenHandle_dl_kg {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (qStart : ℕ) (P_tgt : (unifSpec + BhG S ℓ).Domain → Prop) [DecidablePred P_tgt]
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (i : ℕ) (p : _root_.CryptoGames.Party)
    (c : CryptoVerification.E2E.Bytes)
    (hdl' : ∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inl (.inr (p', c')))⟩)))
    (hij' : ∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inr (p', c'))⟩))) :
    ((cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).eval
      (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩)) .nil))).IsQueryBoundP
      P_tgt 0 := by
  unfold cliAdapterHop1KeygenHandle
  refine qb0_caseSum_inr_kg P_tgt rfl (qb0_ite_kg P_tgt ?_ (qb0_ret_kg P_tgt))
  unfold cliAdapterSmDispatchKeygen
  refine qb0_caseSum_inr_kg P_tgt rfl (qb0_caseSum_inr_kg P_tgt rfl (qb0_caseSum_inl_kg P_tgt rfl ?_))
  unfold cliAdapterDlArmKeygen cliQuery
  cases p <;>
  · repeat' first
      | with_reducible exact qb0_ret_kg P_tgt
      | with_reducible apply qb0_ite_kg P_tgt
      | (with_reducible apply qb0_caseOpt_kg P_tgt) <;> try intro _
      | with_reducible apply qb0_bind_ret_kg P_tgt
      | refine qb0_bind_kg P_tgt (qb0_query_kg P_tgt rfl
          (by dsimp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, Expr.v1, Expr.v3,
                Expr.v4, Expr.v5, Expr.v6, _root_.ReductionDsl.Env.get]; first | exact hdl' _ _ | exact hij' _ _))
          fun _ => ?_

private theorem isQueryBoundP_cliAdapterHop1KeygenHandle_ij_kg {S : Setup} {ℓ : ℕ} (b : QueryBudget)
    (qStart : ℕ) (P_tgt : (unifSpec + BhG S ℓ).Domain → Prop) [DecidablePred P_tgt]
    (s : (cliAdapterKeygenStateTy S ℓ).denote) (i : ℕ) (p : _root_.CryptoGames.Party)
    (c : CryptoVerification.E2E.Bytes)
    (hij' : ∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inr (p', c'))⟩))) :
    ((cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).eval
      (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc (.inr ⟨i, .inl (.inr (p, c))⟩)) .nil))).IsQueryBoundP
      P_tgt 0 := by
  unfold cliAdapterHop1KeygenHandle
  refine qb0_caseSum_inr_kg P_tgt rfl (qb0_ite_kg P_tgt ?_ (qb0_ret_kg P_tgt))
  unfold cliAdapterSmDispatchKeygen
  refine qb0_caseSum_inr_kg P_tgt rfl (qb0_caseSum_inr_kg P_tgt rfl
    (qb0_caseSum_inr_kg P_tgt rfl (qb0_caseSum_inl_kg P_tgt rfl ?_)))
  unfold cliAdapterIjArmKeygen cliQuery
  repeat' first
    | with_reducible exact qb0_ret_kg P_tgt
    | with_reducible apply qb0_ite_kg P_tgt
    | (with_reducible apply qb0_caseOpt_kg P_tgt) <;> try intro _
    | with_reducible apply qb0_bind_ret_kg P_tgt
    | refine qb0_bind_kg P_tgt (qb0_query_kg P_tgt rfl
        (by dsimp only [e2eBhAdapterIface, e2eAdapterIface, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
              Expr.v3, Expr.v4, Expr.v5, Expr.v6, _root_.ReductionDsl.Env.get]; exact hij' _ _))
        fun _ => ?_

private theorem eval_shiftBundleDownExpr_kg {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.bundleT) (ρ : Env Γ)
    (b : PreKeyBundleInput)
    (he : e.eval ρ = Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.bundleV (ℓ := ℓ) b) :
    (shiftBundleDownExpr e).eval ρ =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.bundleV (ℓ :=
        ℓ) (shiftBundleDownPure b) := by
  unfold shiftBundleDownExpr shiftBundleDownPure
  rcases b with ⟨_, _, _, _, opkB?, _, _, _⟩
  cases opkB? <;> (dsimp only [Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get]; rw [he]; rfl)

private theorem eval_shiftHdrDownExpr_kg {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ CryptoVerification.E2E.Costed.hdrT) (ρ : Env Γ)
    (h : HandshakeHdr)
    (he : e.eval ρ = Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrV (ℓ := ℓ) h) :
    (shiftHdrDownExpr e).eval ρ =
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrV (ℓ := ℓ) (shiftHdrDownPure h) := by
  unfold shiftHdrDownExpr shiftHdrDownPure
  rcases h with ⟨_, _, _, opkId?, _, _⟩
  cases opkId? <;> (dsimp only [Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get]; rw [he]; rfl)

private theorem eval_translateKeyIndQDownExpr_kg {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)) (ρ : Env Γ)
    (kq : KeyIndQuery S) (he : e.eval ρ = CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) kq) :
    CryptoVerification.E2E.Costed.keyIndQdec (ℓ := ℓ) ((translateKeyIndQDownExpr e).eval ρ) =
      translateKeyIndQDownPure kq := by
  have hAux : ∀ (q : KeyIndQuery S), CryptoVerification.E2E.Costed.keyIndQdec (ℓ :=
    ℓ) (CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q) = q :=
    Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc
  have hVal : (translateKeyIndQDownExpr e).eval ρ =
      CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) (translateKeyIndQDownPure kq) := by
    unfold translateKeyIndQDownExpr
    rw [Expr.eval, he]
    cases kq with
    | initiateOPK u i b =>
      change Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (u, (i, (shiftBundleDownExpr _).eval _)))))) = _
      rw [eval_shiftBundleDownExpr_kg (b := b) _ _ rfl]; rfl
    | initiateNoOPK u i b =>
      change Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (u, (i, (shiftBundleDownExpr _).eval _))))))) = _
      rw [eval_shiftBundleDownExpr_kg (b := b) _ _ rfl]; rfl
    | acceptOPK k j o h =>
      change Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, (j, (o, (shiftHdrDownExpr _).eval _))))))))) = _
      rw [eval_shiftHdrDownExpr_kg (h := h) _ _ rfl]; rfl
    | acceptNoOPK k j o h =>
      change Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, (j, (o, (shiftHdrDownExpr _).eval _)))))))))) = _
      rw [eval_shiftHdrDownExpr_kg (h := h) _ _ rfl]; rfl
    | _ => rfl
  exact (congrArg _ hVal).trans (hAux (translateKeyIndQDownPure kq))

private theorem isQueryBoundP_cliDslBA_hop1KeygenHndl_classify (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w)
    (pKi : KeyIndQuery S → Bool) (hpKi : ∀ kq, pKi (translateKeyIndQDownPure kq) = pKi kq)
    (pCtl : BHDRCtlQuery S → Bool) (pInst : ℕ → Bool)
    {A : CliGameAdversary S ℓ (BitVec 512)} {m : ℕ}
    (hA : (guardPostCorrCli A).run.IsQueryBoundP
      (fun q => CryptoVerification.E2E.bhClassifyComposed pKi pCtl pInst q = true) m) :
    (cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A).IsQueryBoundP
      (fun q => bhClassifyTarget pKi pCtl pInst q = true) m := by
  let p_src_only := CryptoVerification.E2E.bhClassifyGameOnly (PQC := BitVec 512) (ℓ := ℓ) pKi pCtl pInst
  let P_tgt : (unifSpec + BhG S ℓ).Domain → Prop := fun q => bhClassifyTarget pKi pCtl pInst q = true
  have hU : ∀ u, ¬ P_tgt (.inl u) := fun _ => by simp [P_tgt, bhClassifyTarget]
  have hU0 : ∀ u, ((e2eBhAdapterIface S ℓ).fwdU u).IsQueryBoundP P_tgt 0 := fun u =>
    (isQueryBoundP_query_iff (spec := unifSpec + BhG S ℓ) P_tgt (.inl u) 0).2 (fun h => absurd h (hU u))
  have hHandleE2e : ∀ s t,
      ((cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).eval
        (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))).IsQueryBoundP
        P_tgt (if p_src_only t = true then 1 else 0) := by
    intro s t
    cases hp : p_src_only t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases t with (kq | cq) | ⟨i, (((⟨p, msg, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩
      · have hKi : ¬ P_tgt (.inr (.inl (.inl kq))) ∧ ¬ P_tgt (.inr (.inl (.inl (translateKeyIndQDownPure kq)))) := by
          simp [P_tgt, bhClassifyTarget, bhClassifyTargetOnly, hpKi]
          simpa [p_src_only, CryptoVerification.E2E.bhClassifyGameOnly] using hp
        unfold cliAdapterHop1KeygenHandle
        refine qb0_caseSum_inl_kg P_tgt rfl ?_
        unfold cliAdapterKiOrCtlArmHop1Keygen cliQuery
        refine qb0_caseSum_inl_kg P_tgt rfl ?_
        refine qb0_ite_kg P_tgt (qb0_bind_kg P_tgt (qb0_query_kg P_tgt rfl ?_) fun _ => qb0_ret_kg P_tgt)
          (qb0_ite_kg P_tgt (qb0_ret_kg P_tgt) ?_)
        · simpa [e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec,
            Expr.eval, Expr.v0, keyIndQdec_keyIndQenc] using hKi.1
        · cases hkq : kq with
          | initPrin u =>
              refine qb0_caseSum_inl_kg P_tgt rfl (qb0_bind_kg P_tgt (qb0_query_kg P_tgt rfl ?_) fun _ =>
                qb0_caseSum_kg P_tgt (fun _ => qb0_ret_kg P_tgt) fun _ =>
                qb0_caseSum_kg P_tgt (fun _ => qb0_bind_kg P_tgt (qb0_sample_kg P_tgt _ _ _ hU0) fun _ =>
                  qb0_ret_kg P_tgt) fun _ => qb0_ret_kg P_tgt)
              subst hkq
              simpa [e2eBhAdapterIface, e2eAdapterIface, keyIndQdec, Expr.eval, Expr.v0] using hKi.1
          | _ =>
              refine qb0_caseSum_inr_kg P_tgt (by subst hkq; rfl)
                (qb0_bind_kg P_tgt (qb0_query_kg P_tgt rfl ?_) fun _ => qb0_ret_kg P_tgt)
              dsimp only [e2eBhAdapterIface, e2eAdapterIface]
              rw [eval_translateKeyIndQDownExpr_kg (.inr .v0) _ kq (by subst hkq; rfl)]
              exact hKi.2
      · cases cq with | startDR sid =>
        have hCtl : ¬ P_tgt (.inr (.inl (.inr (.startDR sid)))) := by
          simpa [P_tgt, p_src_only, CryptoVerification.E2E.bhClassifyGameOnly, bhClassifyTarget,
            bhClassifyTargetOnly] using hp
        unfold cliAdapterHop1KeygenHandle
        refine qb0_caseSum_inl_kg P_tgt rfl ?_
        unfold cliAdapterKiOrCtlArmHop1Keygen cliQuery
        refine qb0_caseSum_inr_kg P_tgt rfl ?_
        refine qb0_bind_kg P_tgt (qb0_query_kg P_tgt rfl ?_) fun _ =>
          qb0_caseOpt_kg P_tgt (qb0_ret_kg P_tgt) fun _ => qb0_caseOpt_kg P_tgt (qb0_ret_kg P_tgt) fun _ =>
            qb0_ret_kg P_tgt
        show ¬ P_tgt (.inr (.inl (.inr (.startDR (CryptoVerification.E2E.Costed.sidOfV (CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) sid))))))
        rw [sidOfV_sidV]; exact hCtl
      · have hTr : ¬ P_tgt (.inr (.inr ⟨i, .inl (.inl (.inl (.inl (p, msg, r))))⟩)) := by
          simpa [P_tgt, p_src_only, CryptoVerification.E2E.bhClassifyGameOnly, bhClassifyTarget,
            bhClassifyTargetOnly] using hp
        unfold cliAdapterHop1KeygenHandle
        refine qb0_caseSum_inr_kg P_tgt rfl (qb0_ite_kg P_tgt ?_ (qb0_ret_kg P_tgt))
        unfold cliAdapterSmDispatchKeygen
        refine qb0_caseSum_inl_kg P_tgt rfl ?_
        unfold cliAdapterTrArmKeygen cliQuery
        refine qb0_caseOpt_kg P_tgt (qb0_ret_kg P_tgt) fun _ =>
          qb0_bind_kg P_tgt (qb0_query_kg P_tgt rfl ?_) fun _ =>
            qb0_caseOpt_kg P_tgt (qb0_ret_kg P_tgt) fun _ => qb0_ret_kg P_tgt
        cases p <;> cases r <;> simpa [e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec,
          e2eAdapterCodec, smQenc, Expr.eval, Expr.v1, Expr.v2, _root_.ReductionDsl.Env.get] using hTr
      · have hCh : ¬ P_tgt (.inr (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩)) := by
          simpa [P_tgt, p_src_only, CryptoVerification.E2E.bhClassifyGameOnly, bhClassifyTarget,
            bhClassifyTargetOnly] using hp
        unfold cliAdapterHop1KeygenHandle
        refine qb0_caseSum_inr_kg P_tgt rfl (qb0_ite_kg P_tgt ?_ (qb0_ret_kg P_tgt))
        unfold cliAdapterSmDispatchKeygen
        refine qb0_caseSum_inr_kg P_tgt rfl (qb0_caseSum_inl_kg P_tgt rfl ?_)
        unfold cliAdapterChArmKeygen cliQuery
        refine qb0_caseOpt_kg P_tgt (qb0_ret_kg P_tgt) fun _ =>
          qb0_bind_kg P_tgt (qb0_query_kg P_tgt rfl ?_) fun _ =>
            qb0_caseOpt_kg P_tgt (qb0_ret_kg P_tgt) fun _ => qb0_ret_kg P_tgt
        cases p <;> cases r <;> simpa [e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec,
          e2eAdapterCodec, smQenc, Expr.eval, Expr.v1, Expr.v3, _root_.ReductionDsl.Env.get] using hCh
      · have hDl : (∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inl (.inr (p', c')))⟩))) ∧
            (∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inr (p', c'))⟩))) := by
          refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩ <;>
            simpa [P_tgt, p_src_only, CryptoVerification.E2E.bhClassifyGameOnly, bhClassifyTarget,
              bhClassifyTargetOnly] using hp
        exact isQueryBoundP_cliAdapterHop1KeygenHandle_dl_kg b qStart P_tgt s i p c hDl.1 hDl.2
      · have hIj : ∀ p' c', ¬ P_tgt (.inr (.inr ⟨i, .inl (.inr (p', c'))⟩)) := fun _ _ => by
          simpa [P_tgt, p_src_only, CryptoVerification.E2E.bhClassifyGameOnly, bhClassifyTarget,
            bhClassifyTargetOnly] using hp
        exact isQueryBoundP_cliAdapterHop1KeygenHandle_ij_kg b qStart P_tgt s i p c hIj
      · have hCr : ¬ P_tgt (.inr (.inr ⟨i, .inr p⟩)) := by
          simpa [P_tgt, p_src_only, CryptoVerification.E2E.bhClassifyGameOnly, bhClassifyTarget,
            bhClassifyTargetOnly] using hp
        unfold cliAdapterHop1KeygenHandle
        refine qb0_caseSum_inr_kg P_tgt rfl (qb0_ite_kg P_tgt ?_ (qb0_ret_kg P_tgt))
        unfold cliAdapterSmDispatchKeygen
        refine qb0_caseSum_inr_kg P_tgt rfl (qb0_caseSum_inr_kg P_tgt rfl
          (qb0_caseSum_inr_kg P_tgt rfl (qb0_caseSum_inr_kg P_tgt rfl ?_)))
        unfold adapterCrArm
        refine qb0_caseOpt_kg P_tgt (qb0_ret_kg P_tgt) fun _ =>
          qb0_bind_kg P_tgt (qb0_query_kg P_tgt rfl ?_) fun _ =>
            qb0_caseOpt_kg P_tgt (qb0_ret_kg P_tgt) fun _ => qb0_ret_kg P_tgt
        cases p <;> simpa [e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec,
          smQenc, Expr.eval, Expr.v0, Expr.v1, Expr.v5, _root_.ReductionDsl.Env.get] using hCr
    · simp only [↓reduceIte]
      rw [← cliAdapterHop1KeygenHandle_queries_eq_one b qStart x25519DecT x25519EncT]
      exact Comp.queryBound_eval P_tgt (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) hU0
        (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT) _
  have hStep : ∀ s t,
      ((hop1KeygenHndlHandler S ℓ b qStart w hw0 (.inr t)).run s).IsQueryBoundP
        P_tgt (if p_src_only t = true then 1 else 0) := by
    intro s t
    by_cases hRev : t = .inl (.inl .revealDhSecrets)
    · subst hRev
      dsimp only [hop1KeygenHndlHandler, StateT.run, StateT.mk]
      rw [isQueryBoundP_map_iff]
      change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inr (.inl (.inl .revealDhSecrets))))) _ _
      rw [isQueryBoundP_query_iff]
      cases hp : p_src_only (.inl (.inl .revealDhSecrets))
      · intro h
        simp only [P_tgt, bhClassifyTarget, bhClassifyTargetOnly, p_src_only,
          CryptoVerification.E2E.bhClassifyGameOnly] at h hp
        simp [hp] at h
      · intro _; decide
    · have hEq : hop1KeygenHndlHandler S ℓ b qStart w hw0 (.inr t) =
          handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt)
            (reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
              (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)).handle (.inr t) := by
        rcases t with (kq | _) | _
        · cases kq with | revealDhSecrets => exact absurd rfl hRev | _ => rfl
        · rfl
        · rfl
      rw [hEq]
      refine coinSwapRel_isQueryBoundP P_tgt hU (coinSwapRel_step_e2e_to_reSamp S ℓ b qStart w hw0 s t) ?_
      dsimp only [handlerImpl, StateT.run_mk]
      rw [← Nat.add_zero (if p_src_only t = true then 1 else 0)]
      exact isQueryBoundP_bind (hHandleE2e _ t) fun _ _ => isQueryBoundP_pure P_tgt _ 0
  have hReassoc : (cliGameAdversaryReassoc (guardPostCorrCli A)).IsQueryBoundP
      (fun q => (match q with | .inl _ => false | .inr t => p_src_only t) = true) m := by
    have h0 := CryptoVerification.E2E.isQueryBoundP_bhAdvRun pKi pCtl pInst (guardPostCorrCli A) m hA
    exact isQueryBoundP_mono_pred h0 (fun q hq => by cases q with | inl _ => simp at hq | inr _ => exact hq) le_rfl
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + BhCliG S ℓ) α) (n : ℕ) s,
      oa.IsQueryBoundP (fun q => (match q with | .inl _ => false | .inr t => p_src_only t) = true) n →
      ((simulateQ (hop1KeygenHndlHandler S ℓ b qStart w hw0) oa).run s).IsQueryBoundP P_tgt n := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _; simp [simulateQ_pure]
    | query_bind q cont ih =>
        intro n s hoa
        rw [isQueryBoundP_query_bind_iff] at hoa
        rw [simulateQ_query_bind, StateT.run_bind]
        rcases q with u | t
        · have hStepU : ((hop1KeygenHndlHandler S ℓ b qStart w hw0 (.inl u)).run s).IsQueryBoundP P_tgt 0 := by
            dsimp only [hop1KeygenHndlHandler, StateT.run_lift]
            exact isQueryBoundP_bind (n := 0) (m := 0)
              ((isQueryBoundP_query_iff P_tgt (.inl u) 0).2 (fun h => absurd h (hU u)))
              fun a _ => isQueryBoundP_pure P_tgt (a, s) 0
          exact (isQueryBoundP_bind hStepU fun z _ => ih z.1 n z.2 (by simpa using hoa.2 z.1)).mono (by omega)
        · cases hp : p_src_only t
          · exact (isQueryBoundP_bind (hStep s t) fun z _ =>
              ih z.1 n z.2 (by simpa [hp] using hoa.2 z.1)).mono (by simp [hp])
          · have hpos : 0 < n := hoa.1.resolve_left (by simp [hp])
            exact (isQueryBoundP_bind (hStep s t) fun z _ =>
              ih z.1 (n - 1) z.2 (by simpa [hp] using hoa.2 z.1)).mono (by simp [hp]; omega)
  dsimp only [cliDslBA_hop1KeygenHndl]
  change IsQueryBoundP (pure _ >>= _) P_tgt m
  rw [pure_bind]
  exact isQueryBoundP_bind (m := 0) (hSim _ m _ hReassoc) fun _ _ => isQueryBoundP_pure P_tgt _ 0

public section

/-- `cliDslBA_hop1KeygenHndl` preserves all per-instance query bounds of `A`. -/
theorem targetAdvPerInstanceBounded_cliDslBA_hop1KeygenHndl (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w)
    (A : CliGameAdversary S ℓ (BitVec 512)) (qs : ℕ → ℕ)
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    TargetAdvPerInstanceBounded (cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A) b qStart qs := by
  obtain ⟨⟨hRo, hInit, hAcc, hTot, hOn, hStartTot, hDr⟩, hStart, hPerInst⟩ :=
    cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA
  have hC := isQueryBoundP_cliDslBA_hop1KeygenHndl_classify S ℓ b qStart w hw0
  have hMono : ∀ {p q : (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)).Domain → Prop}
      [DecidablePred p] [DecidablePred q] {m : ℕ},
      (∀ x, q x → p x) → (guardPostCorrCli A).run.IsQueryBoundP p m →
      (guardPostCorrCli A).run.IsQueryBoundP q m := fun hpq h => isQueryBoundP_mono_pred h hpq le_rfl
  refine ⟨hC _ (fun kq => by cases kq <;> rfl) _ _ (hMono
      (by rintro (((_ | kq) | _) | _) h <;> first | (cases kq <;> simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) | simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) hRo),
    hC _ (fun kq => by cases kq <;> rfl) _ _ (hMono
      (by rintro (((_ | kq) | _) | _) h <;> first | (cases kq <;> simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) | simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) hInit),
    hC _ (fun kq => by cases kq <;> rfl) _ _ (hMono
      (by rintro (((_ | kq) | _) | _) h <;> first | (cases kq <;> simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) | simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) hAcc),
    hC _ (fun _ => rfl) _ _ (hMono
      (by rintro (((_ | _) | _) | _) h <;> simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) hTot),
    hC _ (fun kq => by cases kq <;> rfl) _ _ (hMono
      (by rintro (((_ | kq) | _) | _) h <;> first | (cases kq <;> simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) | simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) hOn),
    hC _ (fun _ => rfl) _ _ (hMono
      (by rintro (((_ | _) | _) | _) h <;> simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) hStartTot),
    hC _ (fun _ => rfl) _ _ (hMono
      (by rintro (((_ | _) | _) | _) h <;> simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) hStart),
    hC _ (fun _ => rfl) _ _ (hMono
      (by rintro (((_ | _) | _) | _) h <;> simp [CryptoVerification.E2E.bhClassifyComposed] at h ⊢) hDr),
    fun k hk => hC _ (fun _ => rfl) _ _ (hMono
      (by
        rintro (((_ | _) | _) | ⟨i, _⟩) h
        · simp [CryptoVerification.E2E.bhClassifyComposed] at h
        · simp [CryptoVerification.E2E.bhClassifyComposed] at h
        · simp [CryptoVerification.E2E.bhClassifyComposed] at h
        · simpa [CryptoVerification.E2E.bhClassifyComposed, CryptoVerification.E2E.bhIsInstQueryWithSpqr] using h)
      (hPerInst k hk))⟩

end

private theorem allQueriesFit_cliGameAdversaryReassoc_guardPostCorrCli_kg (S : Setup) (ℓ n : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hFit : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesFit n (cliGameAdversaryReassoc (guardPostCorrCli A)) := by
  let reassocImpl : QueryImpl (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + BhCliG S ℓ)) := QueryImpl.mk fun
    | .inl (.inl (.inl u)) => query (spec := unifSpec + BhCliG S ℓ) (.inl u)
    | .inl (.inl (.inr kq)) => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inl kq)))
    | .inl (.inr cq) => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inr cq)))
    | .inr smq => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr smq))
  have hStep : ∀ {α : Type} (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α)
      (corr : ℕ → Bool),
      AllQueriesFit n (simulateQ reassocImpl oa) →
      AllQueriesFit n (simulateQ reassocImpl ((simulateQ guardPostCorrCliStep oa).run corr)) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; trivial
    | query_bind q oa ih =>
        intro corr hF
        rw [simulateQ_bind] at hF
        rcases q with ((u | kq) | cq) | ⟨i, sq | qp⟩
        · simp only [reassocImpl, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrCliStep, StateT.run_lift,
            bind_assoc, pure_bind] at hF ⊢
          exact fun r => ih r corr (hF r)
        · simp only [reassocImpl, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrCliStep, StateT.run_lift,
            bind_assoc, pure_bind] at hF ⊢
          exact ⟨hF.1, fun r => ih r corr (hF.2 r)⟩
        · simp only [reassocImpl, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrCliStep, StateT.run_lift,
            bind_assoc, pure_bind] at hF ⊢
          exact ⟨hF.1, fun r => ih r corr (hF.2 r)⟩
        · simp only [reassocImpl, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, guardPostCorrCliStep, StateT.run_get,
            bind_assoc, pure_bind] at hF ⊢
          split_ifs
          · simp only [StateT.run_pure, simulateQ_pure, pure_bind]
            exact ih (bhSmDefaultWithSpqr (.inl sq)) corr (hF.2 _)
          · simp only [StateT.run_lift, simulateQ_bind]
            exact ⟨hF.1, fun r => ih r corr (hF.2 r)⟩
        · have hQ : (simulateQ guardPostCorrCliStep
                (liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) (.inr ⟨i, .inr qp⟩)) >>= oa)).run corr =
              liftM (OracleSpec.query (spec := CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) (.inr ⟨i, .inr qp⟩)) >>=
                fun r => (simulateQ guardPostCorrCliStep (oa r)).run
                  (if r.isSome then Function.update corr i true else corr) := by
            rw [simulateQ_bind, simulateQ_liftQ_kg]
            dsimp only [guardPostCorrCliStep]
            simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
            refine bind_congr fun r => ?_
            split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          rw [hQ, simulateQ_bind, simulateQ_liftQ_kg]
          rw [simulateQ_liftQ_kg] at hF
          dsimp only [reassocImpl] at hF ⊢
          exact ⟨hF.1, fun r => ih r _ (hF.2 r)⟩
  have hMap : ∀ {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + BhCliG S ℓ) α),
      AllQueriesFit n oa → AllQueriesFit n (f <$> oa) := fun f oa => by
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _; trivial
    | query_bind q _ ih =>
        intro h
        rw [map_bind]
        rcases q with _ | _
        · exact fun r => ih r (h r)
        · exact ⟨h.1, fun r => ih r (h.2 r)⟩
  have hSimEq : ∀ oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) Bool,
      cliGameAdversaryReassoc ⟨oa⟩ = simulateQ reassocImpl oa := fun oa =>
    congrArg (fun f => simulateQ f oa) (QueryImpl.ext fun q => by
      rcases q with (((_ | _) | _) | _) <;> rfl)
  rw [hSimEq] at hFit
  change AllQueriesFit n (cliGameAdversaryReassoc ⟨Prod.fst <$> (simulateQ guardPostCorrCliStep A.run).run (fun _ => false)⟩)
  rw [hSimEq, simulateQ_map]
  exact hMap Prod.fst _ (hStep A.run (fun _ => false) hFit)

private theorem allQueriesP_of_allQueriesFit_bh {S : Setup} {ℓ n : ℕ} {α : Type}
    {oa : OracleComp (unifSpec + BhG S ℓ) α} (h : AllQueriesFit n oa) :
    Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ)
      (fun q => (BitCodec.encode q).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      rcases q with _ | _
      · exact fun r => ih r (h r)
      · exact ⟨h.1, fun r => ih r (h.2 r)⟩

private theorem allQueriesFit_of_allQueriesP_bh {S : Setup} {ℓ n : ℕ} {α : Type}
    {oa : OracleComp (unifSpec + BhG S ℓ) α}
    (h : Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ)
      (fun q => (BitCodec.encode q).length ≤ n) oa) :
    AllQueriesFit n oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      rcases q with _ | _
      · exact fun r => ih r (h r)
      · exact ⟨h.1, fun r => ih r (h.2 r)⟩

private theorem allQueriesP_bind_kg {S : Setup} {ℓ : ℕ} {Q : (BhG S ℓ).Domain → Prop}
    {α β : Type} {oa : OracleComp (unifSpec + BhG S ℓ) α} {f : α → OracleComp (unifSpec + BhG S ℓ) β}
    (h1 : Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q oa)
    (h2 : ∀ x, Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q (f x)) :
    Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using h2 a
  | query_bind q _ ih =>
      rcases q with _ | _
      · exact fun r => ih r (h1 r)
      · exact ⟨h1.1, fun r => ih r (h1.2 r)⟩

public section

/-- `AllQueriesFit (sessionIOBound ℓ qep n)` and `AllBhKiQueriesFit S ℓ n` for
`cliDslBA_hop1KeygenHndl`. -/
theorem cliDslBA_hop1KeygenHndl_allQueriesFit (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (A : CliGameAdversary S ℓ (BitVec 512))
    (hFitA : AllQueriesFit n (cliGameAdversaryReassoc A)) :
    AllQueriesFit (sessionIOBound ℓ qep n) (cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A) ∧
    AllBhKiQueriesFit S ℓ n (cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A) := by
  let Q : (BhG S ℓ).Domain → Prop := fun q =>
    (BitCodec.encode q).length ≤ sessionIOBound ℓ qep n ∧
    (match q with | .inl (.inl kq) => (BitCodec.encode kq).length ≤ n | _ => True)
  have hStep : ∀ s t, (BitCodec.encode t).length ≤ n →
      Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q
        ((hop1KeygenHndlHandler S ℓ b qStart w hw0 (.inr t)).run s) := by
    intro s t ht
    by_cases hRev : t = .inl (.inl .revealDhSecrets)
    · subst hRev
      dsimp only [hop1KeygenHndlHandler, StateT.run_mk]
      rw [map_eq_bind_pure_comp]
      have hKiLen : (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length ≤ n := by
        have h1 : (false :: false :: BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length ≤ n := ht
        simp only [List.length_cons] at h1; omega
      have hIOLen : (BitCodec.encode (Sum.inl (Sum.inl KeyIndQuery.revealDhSecrets) : (BhG S ℓ).Domain)).length ≤
          sessionIOBound ℓ qep n := by
        have h1 : (BitCodec.encode (Sum.inl (Sum.inl KeyIndQuery.revealDhSecrets) : (BhG S ℓ).Domain)).length =
            (BitCodec.encode (Sum.inl (Sum.inl KeyIndQuery.revealDhSecrets) : (BhCliG S ℓ).Domain)).length := rfl
        have h2 : n ≤ sessionIOBound ℓ qep n := by
          unfold sessionIOBound sessionGameAnsBound; omega
        omega
      exact ⟨⟨hIOLen, hKiLen⟩, fun _ => trivial⟩
    · have hEq : hop1KeygenHndlHandler S ℓ b qStart w hw0 (.inr t) =
          handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt)
            (reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
              (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)).handle (.inr t) := by
        rcases t with (kq | _) | _
        · cases kq with | revealDhSecrets => exact absurd rfl hRev | _ => rfl
        · rfl
        · rfl
      rw [hEq]
      refine coinSwapRel_allQueriesP Q (coinSwapRel_step_e2e_to_reSamp S ℓ b qStart w hw0 s t) ?_
      dsimp only [handlerImpl, StateT.run_mk]
      have hH := cliAdapterHop1KeygenHandle_allQueriesFit S ℓ qep n b qStart
        (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s) t ht
      have hQ1 := allQueriesP_of_allQueriesFit_bh hH.1
      have hQ2 : Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ)
          (fun q => match q with | .inl (.inl kq) => (BitCodec.encode kq).length ≤ n | _ => True)
          ((cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).eval
            (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
              (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))) := by
        have hK := hH.2.1
        generalize ((cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).eval
          (.cons (ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s)
            (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))) = oa at hK
        induction oa using OracleComp.inductionOn with
        | pure _ => trivial
        | query_bind q _ ih =>
            rcases q with _ | ((kq | _) | _)
            · exact fun v => ih v (hK v)
            · exact ⟨hK.1, fun v => ih v (hK.2 v)⟩
            · exact ⟨trivial, fun v => ih v (hK.2 v)⟩
            · exact ⟨trivial, fun v => ih v (hK.2 v)⟩
      have hAnd : ∀ {α : Type} {oa : OracleComp (unifSpec + BhG S ℓ) α},
          Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ)
            (fun q => (BitCodec.encode q).length ≤ sessionIOBound ℓ qep n) oa →
          Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ)
            (fun q => match q with | .inl (.inl kq) => (BitCodec.encode kq).length ≤ n | _ => True) oa →
          Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q oa := by
        intro α oa
        induction oa using OracleComp.inductionOn with
        | pure _ => intro _ _; trivial
        | query_bind q _ ih =>
            intro h1 h2
            rcases q with _ | _
            · exact fun v => ih v (h1 v) (h2 v)
            · exact ⟨⟨h1.1, h2.1⟩, fun v => ih v (h1.2 v) (h2.2 v)⟩
      exact allQueriesP_bind_kg (hAnd hQ1 hQ2) fun _ => trivial
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + BhCliG S ℓ) α) s,
      AllQueriesFit n oa →
      Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q
        ((simulateQ (hop1KeygenHndlHandler S ℓ b qStart w hw0) oa).run s) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; trivial
    | query_bind q _ ih =>
        intro s hF
        rw [simulateQ_bind, simulateQ_liftQ_kg, StateT.run_bind]
        rcases q with u | t
        · dsimp only [hop1KeygenHndlHandler, StateT.run_lift]
          simp only [bind_assoc, pure_bind]
          exact fun v => ih v s (hF v)
        · exact allQueriesP_bind_kg (hStep s t hF.1) fun z => ih z.1 z.2 (hF.2 z.1)
  have hAllQ : Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q
      (cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A) := by
    dsimp only [cliDslBA_hop1KeygenHndl]
    change Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries.AllQueriesP (G := BhG S ℓ) Q (pure _ >>= _)
    rw [pure_bind]
    exact allQueriesP_bind_kg (hSim _ _ (allQueriesFit_cliGameAdversaryReassoc_guardPostCorrCli_kg S ℓ n A hFitA))
      fun _ => trivial
  have hFitIO : AllQueriesFit (sessionIOBound ℓ qep n) (cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A) := by
    apply allQueriesFit_of_allQueriesP_bh
    generalize cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A = oa at hAllQ
    induction oa using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind q _ ih =>
        rcases q with _ | _
        · exact fun v => ih v (hAllQ v)
        · exact ⟨hAllQ.1.1, fun v => ih v (hAllQ.2 v)⟩
  have hFitKi : AllBhKiQueriesFit S ℓ n (cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A) := by
    generalize cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A = oa at hAllQ
    induction oa using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind q _ ih =>
        rcases q with _ | ((kq | _) | _)
        · exact fun v => ih v (hAllQ v)
        · exact ⟨hAllQ.1.2, fun v => ih v (hAllQ.2 v)⟩
        · exact ⟨trivial, fun v => ih v (hAllQ.2 v)⟩
        · exact ⟨trivial, fun v => ih v (hAllQ.2 v)⟩
  exact ⟨hFitIO, hFitKi⟩

end

private def OnlyNonCorrSmEnvKg {S : Setup} {ℓ : ℕ} (allowIdx : ℕ → Prop) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)},
      Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ) Γ t → Env Γ → Prop
  | _, _, .ret _, _ => True
  | _, _, .sample _ _, _ => True
  | _, _, .query g e, ρ =>
      match g with
      | .ki | .ctl => True
      | .tr | .ch | .dl | .ij => allowIdx (e.eval ρ).1
      | .cr => False
  | _, _, .bind c k, ρ =>
      match c with
      | .ret e => OnlyNonCorrSmEnvKg allowIdx k (.cons (e.eval ρ) ρ)
      | _ => OnlyNonCorrSmEnvKg allowIdx c ρ ∧ ∀ a, OnlyNonCorrSmEnvKg allowIdx k (.cons a ρ)
  | _, _, .ite _ c d, ρ => OnlyNonCorrSmEnvKg allowIdx c ρ ∧ OnlyNonCorrSmEnvKg allowIdx d ρ
  | _, _, .caseOpt _ n s, ρ =>
      OnlyNonCorrSmEnvKg allowIdx n ρ ∧ ∀ a, OnlyNonCorrSmEnvKg allowIdx s (.cons a ρ)
  | _, _, .caseSum _ l r, ρ =>
      (∀ a, OnlyNonCorrSmEnvKg allowIdx l (.cons a ρ)) ∧ (∀ b, OnlyNonCorrSmEnvKg allowIdx r (.cons b ρ))
  | _, _, .iter _ _ _, _ | _, _, .findM _ _ _, _ | _, _, .anyM _ _ _, _
  | _, _, .mapM _ _ _, _ | _, _, .consumeFirstM _ _ _ _, _ | _, _, .foldM _ _ _ _, _ => False

private theorem targetFsGuardedWithKg_of_onlyNonCorrSmEnv {S : Setup} {ℓ : ℕ}
    (corr : ℕ → Bool) {allowIdx : ℕ → Prop} (hAllow : ∀ j, allowIdx j → corr j = false)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ) Γ t)
    (ρ : Env Γ) (h : OnlyNonCorrSmEnvKg allowIdx c ρ) :
    TargetFsGuardedWithKg (fun c' _ => c' = corr) corr (c.eval ρ) := by
  induction c with
  | ret _ => rfl
  | sample _ _ =>
      have hL : ∀ {α : Type} (p : ProbComp α),
          TargetFsGuardedWithKg (S := S) (ℓ := ℓ) (fun c' _ => c' = corr) corr ((e2eBhAdapterIface S ℓ).liftP p) := by
        intro α p
        induction p using OracleComp.inductionOn with
        | pure _ => simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_pure]; rfl
        | query_bind _ _ ih =>
            simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_bind, simulateQ_query,
              OracleQuery.input_query, OracleQuery.cont_query, id_map]
            exact fun r => ih r
      exact hL _
  | query g e =>
      cases g with
      | ki | ctl =>
          simp only [Comp.eval, e2eBhAdapterIface, e2eAdapterIface, map_eq_bind_pure_comp]
          exact fun _ => rfl
      | tr | ch | dl | ij =>
          simp only [Comp.eval, e2eBhAdapterIface, e2eAdapterIface, map_eq_bind_pure_comp]
          exact ⟨hAllow _ h, fun _ => rfl⟩
      | cr => exact False.elim h
  | bind c k ihc ihk =>
      cases c with
      | ret e => dsimp only [Comp.eval]; rw [pure_bind]; exact ihk (.cons (e.eval ρ) ρ) h
      | _ => exact targetFsGuardedWithKg_bind (ihc ρ h.1) (fun c' a hc' => hc' ▸ ihk (.cons a ρ) (h.2 a))
  | ite b c d ihc ihd =>
      dsimp only [Comp.eval]; split_ifs
      · exact ihc ρ h.1
      · exact ihd ρ h.2
  | caseOpt e n s ihn ihs =>
      dsimp only [Comp.eval]; cases e.eval ρ with
      | none => exact ihn ρ h.1
      | some a => exact ihs (.cons a ρ) (h.2 a)
  | caseSum e l r ihl ihr =>
      dsimp only [Comp.eval]; cases e.eval ρ with
      | inl a => exact ihl (.cons a ρ) (h.1 a)
      | inr b => exact ihr (.cons b ρ) (h.2 b)
  | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ => exact False.elim h

private def BhFsGuardedKg {S : Setup} {ℓ : ℕ} {α : Type} :
    (ℕ → Bool) → OracleComp (unifSpec + BhCliG S ℓ) α → Prop
  | _, .pure _ => True
  | corr, .queryBind q k =>
    match q with
    | .inr (.inr ⟨i, .inr _⟩) =>
      BhFsGuardedKg corr (k none) ∧
        ∀ st, BhFsGuardedKg (Function.update corr i true) (k (some st))
    | .inr (.inr ⟨i, .inl _⟩) =>
      corr i = false ∧ ∀ r, BhFsGuardedKg corr (k r)
    | _ => ∀ r, BhFsGuardedKg corr (k r)

private theorem bhFsGuardedKg_cliGameAdversaryReassoc {S : Setup} {ℓ : ℕ}
    {corr : ℕ → Bool} {A : CliGameAdversary S ℓ (BitVec 512)} (hA : CliFsGuarded corr A.run) :
    BhFsGuardedKg corr (cliGameAdversaryReassoc A) := by
  unfold cliGameAdversaryReassoc
  generalize A.run = oa at hA ⊢
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure _ => trivial
  | query_bind q k ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      rcases q with ((qu | qk) | qc) | ⟨i, sq | qp⟩
      · exact fun r => ih r (hA r)
      · exact fun r => ih r (hA r)
      · exact fun r => ih r (hA r)
      · exact ⟨hA.1, fun r => ih r (hA.2 r)⟩
      · exact ⟨ih none hA.1, fun st => ih (some st) (hA.2 st)⟩

private def stepPostKg {S : Setup} {ℓ : ℕ} (corr c' : ℕ → Bool) :
    (t : (BhCliG S ℓ).Domain) → (BhCliG S ℓ).Range t → Prop
  | .inr ⟨i, .inr _⟩, r => (r = none → c' = corr) ∧ (r.isSome = true → c' = Function.update corr i true)
  | _, _ => c' = corr

public section

/-- Composing `cliDslBA_hop1KeygenHndl` unconditionally satisfies
`TargetFsGuarded (fun _ => false)`. -/
theorem targetFsGuarded_cliDslBA_hop1KeygenHndl (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    TargetFsGuarded (fun _ => false) (cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A) := by
  have hGet0 : ∀ {S₀ : _root_.ReductionDsl.Sig} {Γ : List (Ty S₀)} {t : Ty S₀} (x : t.denote) (ρ : Env Γ),
      (Env.cons x ρ).get Var.zero = x := fun _ _ => rfl
  have hGetS : ∀ {S₀ : _root_.ReductionDsl.Sig} {Γ : List (Ty S₀)} {t u : Ty S₀} (x : t.denote) (ρ : Env Γ)
      (v : Var Γ u), (Env.cons x ρ).get (Var.succ v) = ρ.get v := fun _ _ _ => rfl
  have hStepE2e : ∀ (corr : ℕ → Bool) (t : (BhCliG S ℓ).Domain)
      (s : (cliAdapterKeygenStateTy S ℓ).denote),
      (match t with | .inr ⟨i, .inl _⟩ => corr i = false | _ => True) →
      TargetFsGuardedWithKg
        (fun c' p => match t with
          | .inr ⟨i, .inr _⟩ =>
            (p.1 = none → c' = corr) ∧ (p.1.isSome = true → c' = Function.update corr i true)
          | _ => c' = corr)
        corr
        ((handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ)
          (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT) (.inr t)).run s) := by
    intro corr t s ht
    dsimp only [handlerImpl, StateT.run_mk]
    have hKiCtl : ∀ (v : (Ty.sum (keyIndQT (ℓ := ℓ) S) (sidT (ℓ := ℓ) S)).denote)
        (q : (e2eBhAdapterCodec S ℓ).Q.denote),
        TargetFsGuardedWithKg (fun c' _ => c' = corr) corr
          ((cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT).eval
              (.cons v (.cons s (.cons q .nil))) >>=
            fun res => pure ((e2eBhAdapterCodec S ℓ).rdec t res.1, res.2)) := fun _ _ =>
      targetFsGuardedWithKg_bind (targetFsGuardedWithKg_of_onlyNonCorrSmEnv corr
        (allowIdx := fun _ => False) (fun _ h => False.elim h)
        (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT) _
        (by simp [cliAdapterKiOrCtlArmHop1Keygen, cliQuery, OnlyNonCorrSmEnvKg])) (fun _ _ h => h)
    have hSmNonCorr : ∀ (i : ℕ) (hlt : corr i = false) {Γ : List (Ty (e2eSig ℓ))}
        (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ) Γ
          (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterKeygenStateTy S ℓ)))
        (ρ : Env Γ) (hnc : OnlyNonCorrSmEnvKg (· = i) c ρ),
        TargetFsGuardedWithKg (fun c' _ => c' = corr) corr
          ((if decide (i < qStart) = true then c.eval ρ
            else pure (.inr (none, (none, none)), s)) >>=
            fun res => pure ((e2eBhAdapterCodec S ℓ).rdec t res.1, res.2)) := fun i hlt {_} c ρ hnc => by
      have hInner : TargetFsGuardedWithKg (fun c' _ => c' = corr) corr
          (if decide (i < qStart) = true then c.eval ρ
            else pure (.inr (none, (none, none)), s)) := by
        by_cases hi : i < qStart
        · simp only [hi, decide_true, ↓reduceIte]
          exact targetFsGuardedWithKg_of_onlyNonCorrSmEnv corr (allowIdx := (· = i))
            (fun _ h => h ▸ hlt) c ρ hnc
        · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
      exact targetFsGuardedWithKg_bind hInner (fun _ _ h => h)
    rcases t with (kq | cq) | ⟨i, (((⟨p, m, optR⟩ | ⟨p, m0, m1, optR⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩
    · dsimp only [cliAdapterHop1KeygenHandle, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        hGet0, hGetS, e2eBhAdapterCodec, e2eAdapterCodec]
      exact hKiCtl _ _
    · dsimp only [cliAdapterHop1KeygenHandle, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        hGet0, hGetS, e2eBhAdapterCodec, e2eAdapterCodec]
      exact hKiCtl _ _
    · dsimp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, Comp.eval, Expr.eval,
        Expr.v0, Expr.v1, hGet0, hGetS, e2eBhAdapterCodec, e2eAdapterCodec, smQenc]
      exact hSmNonCorr i ht (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT) _
        (by simp [cliAdapterTrArmKeygen, cliQuery, OnlyNonCorrSmEnvKg, Expr.eval,
              Expr.v0, Expr.v1, Expr.v2, Expr.v3, hGet0, hGetS])
    · dsimp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, Comp.eval, Expr.eval,
        Expr.v0, Expr.v1, hGet0, hGetS, e2eBhAdapterCodec, e2eAdapterCodec, smQenc]
      exact hSmNonCorr i ht (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT) _
        (by simp [cliAdapterChArmKeygen, cliQuery, OnlyNonCorrSmEnvKg, Expr.eval,
              Expr.v0, Expr.v1, Expr.v2, Expr.v3, hGet0, hGetS])
    · dsimp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, Comp.eval, Expr.eval,
        Expr.v0, Expr.v1, hGet0, hGetS, e2eBhAdapterCodec, e2eAdapterCodec]
      exact hSmNonCorr i ht (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT) _
        (by simp [cliAdapterDlArmKeygen, cliQuery, OnlyNonCorrSmEnvKg, Expr.eval,
              Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, Expr.v6, hGet0, hGetS])
    · dsimp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, Comp.eval, Expr.eval,
        Expr.v0, Expr.v1, hGet0, hGetS, e2eBhAdapterCodec, e2eAdapterCodec]
      exact hSmNonCorr i ht (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT) _
        (by simp [cliAdapterIjArmKeygen, cliQuery, OnlyNonCorrSmEnvKg, Expr.eval,
              Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5, Expr.v6, hGet0, hGetS])
    · simp only [cliAdapterHop1KeygenHandle, cliAdapterSmDispatchKeygen, adapterCrArm,
        Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5,
        hGet0, hGetS, e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface,
        e2eAdapterIface, smQenc, adapterNoneSmRespExpr]
      by_cases hlt : i < qStart
      · simp only [hlt, decide_true, ↓reduceIte]
        cases s.1 i with
        | none => simp only [pure_bind, smRdec, Option.map]; exact ⟨fun _ => rfl, fun h => by simp at h⟩
        | some _ =>
            simp only [map_eq_bind_pure_comp, bind_assoc]
            change TargetFsGuardedWithKg _ corr
              ((liftM ((unifSpec + BhG S ℓ).query
                (.inr (.inr ⟨i, .inr (_root_.ReductionDsl.boolToParty (_root_.ReductionDsl.partyToBool p))⟩))) :
                  OracleComp _ _) >>= _)
            exact ⟨by simp only [smRdec, Option.map]; exact ⟨fun _ => rfl, fun h => by simp at h⟩,
              fun _ => by simp only [smRdec, Option.map]; exact ⟨(fun h => nomatch h), fun _ => rfl⟩⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind, smRdec, Option.map]
        exact ⟨fun _ => rfl, fun h => by simp at h⟩
  have hStep : ∀ (corr : ℕ → Bool) (t : (BhCliG S ℓ).Domain)
      (s : (reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
        (atomicSampFn ℓ X25519Pt w hw0)
        (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)).σ.denote),
      (match t with | .inr ⟨i, .inl _⟩ => corr i = false | _ => True) →
      TargetFsGuardedWithKg (fun c' p => stepPostKg corr c' t p.1)
        corr ((hop1KeygenHndlHandler S ℓ b qStart w hw0 (.inr t)).run s) := by
    intro corr t s ht
    by_cases hRev : t = .inl (.inl .revealDhSecrets)
    · subst hRev
      dsimp only [hop1KeygenHndlHandler, StateT.run, StateT.mk]
      rw [map_eq_bind_pure_comp]
      change TargetFsGuardedWithKg _ corr
        (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inr (.inl (.inl .revealDhSecrets)))) >>= _)
      exact fun _ => rfl
    · have hEq : hop1KeygenHndlHandler S ℓ b qStart w hw0 (.inr t) =
          handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt)
            (reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
              (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)).handle (.inr t) := by
        rcases t with (kq | _) | _
        · exact hop1KeygenHndlHandler_inl_inl_of_ne S ℓ b qStart w hw0 (fun h => hRev (by subst h; rfl))
        · rfl
        · rfl
      rw [hEq]
      refine coinSwapRel_targetFsGuardedWith (fun c' a b hab hP => ?_)
        (coinSwapRel_step_e2e_to_reSamp S ℓ b qStart w hw0 s t) (hStepE2e corr t _ ht)
      rcases t with (_ | _) | ⟨i, _ | _⟩
      · exact hP
      · exact hP
      · exact hP
      · dsimp only [stepPostKg] at hab hP ⊢; rw [← hab.1]; exact hP
  have hLoopGen : ∀ {σ : Type} (impl : QueryImpl (unifSpec + BhCliG S ℓ) (StateT σ (OracleComp (unifSpec + BhG S ℓ))))
      (_ : ∀ u, impl (.inl u) = StateT.lift (query (spec := unifSpec + BhG S ℓ) (.inl u)))
      (_ : ∀ (corr : ℕ → Bool) (t : (BhCliG S ℓ).Domain) (s : σ),
        (match t with | .inr ⟨i, .inl _⟩ => corr i = false | _ => True) →
        TargetFsGuardedWithKg (fun c' p => stepPostKg corr c' t p.1) corr ((impl (.inr t)).run s))
      (oa : OracleComp (unifSpec + BhCliG S ℓ) Bool) (corr : ℕ → Bool) (s : σ),
      BhFsGuardedKg corr oa →
      TargetFsGuardedWithKg (fun _ _ => True) corr ((simulateQ impl oa).run s) := by
    intro σ impl hInl hStepG oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _; trivial
    | query_bind q mx ih =>
        intro corr s hoa
        rw [simulateQ_bind, simulateQ_liftQ_kg, StateT.run_bind]
        rcases q with u | ((kq | cq) | ⟨i, sq | qp⟩)
        · rw [hInl u, StateT.run_lift]
          simp only [bind_assoc, pure_bind]
          exact fun r => ih r corr s (hoa r)
        · exact targetFsGuardedWithKg_bind (hStepG corr (.inl (.inl kq)) s trivial)
            fun _ p hp => by rw [hp]; exact ih p.1 corr p.2 (hoa p.1)
        · exact targetFsGuardedWithKg_bind (hStepG corr (.inl (.inr cq)) s trivial)
            fun _ p hp => by rw [hp]; exact ih p.1 corr p.2 (hoa p.1)
        · exact targetFsGuardedWithKg_bind (hStepG corr (.inr ⟨i, .inl sq⟩) s hoa.1)
            fun _ p hp => by rw [hp]; exact ih p.1 corr p.2 (hoa.2 p.1)
        · refine targetFsGuardedWithKg_bind (hStepG corr (.inr ⟨i, .inr qp⟩) s trivial) fun c' p hp => ?_
          cases hr : p.1 with
          | none => rw [hp.1 hr]; exact ih none corr p.2 hoa.1
          | some st => rw [hp.2 (by rw [hr]; rfl)]; exact ih (some st) (Function.update corr i true) p.2 (hoa.2 st)
  rw [targetFsGuarded_iff_withKg]
  dsimp only [cliDslBA_hop1KeygenHndl]
  change TargetFsGuardedWithKg _ _ (pure _ >>= _)
  rw [pure_bind]
  exact targetFsGuardedWithKg_bind
    (hLoopGen (hop1KeygenHndlHandler S ℓ b qStart w hw0) (fun _ => rfl) hStep _ (fun _ => false) _
      (bhFsGuardedKg_cliGameAdversaryReassoc (cliFsGuarded_guardPostCorrCli A)))
    fun _ _ _ => trivial

end

private theorem cliAdapterHop1KeygenProg_handle_revDh (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart : ℕ) (sE2e : (cliAdapterKeygenStateTy S ℓ).denote) :
    let qRev := (e2eBhAdapterCodec S ℓ).qenc (.inl (.inl .revealDhSecrets))
    ∃ f : KeyIndResponse → (keyIndRT (ℓ := ℓ)).denote,
      (∀ kr, hndlRevDhSafePred (S := S) (ℓ := ℓ) (.inl (.inl .revealDhSecrets)) kr →
        f kr = keyIndRenc (ℓ := ℓ) kr) ∧
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.eval (.cons sE2e (.cons qRev .nil)) =
        (fun kr : KeyIndResponse => ((Sum.inl (Sum.inl (f kr)), sE2e) :
          ((e2eBhAdapterCodec S ℓ).R.prod
            (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).σ).denote)) <$>
          query (spec := unifSpec + BhG S ℓ) (.inr (.inl (.inl .revealDhSecrets))) := by
  intro qRev
  have hGet0 : ∀ {S₀ : Sig} {t : Ty S₀} {Γ} (v : t.denote) (ρ : Env Γ), (Env.cons v ρ).get .zero = v := fun _ _ => rfl
  have hGetS : ∀ {S₀ : Sig} {t u : Ty S₀} {Γ} (v : u.denote) (ρ : Env Γ) (x : Var Γ t),
      (Env.cons v ρ).get (.succ x) = ρ.get x := fun _ _ _ => rfl
  let T_tail : Ty (e2eSig ℓ) :=
    Ty.sum (CryptoVerification.E2E.Costed.FinT S.N_id)
      (Ty.sum (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv))
      (Ty.sum (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_recv) (CryptoVerification.E2E.Costed.FinT S.N_opk)))
      (Ty.sum (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_send_opk) CryptoVerification.E2E.Costed.bundleT))
      (Ty.sum (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_send_no_opk) CryptoVerification.E2E.Costed.bundleT))
      (Ty.sum (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
            (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_opk) CryptoVerification.E2E.Costed.hdrT)))
      (Ty.sum (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
            (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_no_opk) CryptoVerification.E2E.Costed.hdrT)))
      (Ty.sum (sidT S) (Ty.sum (CryptoVerification.E2E.Costed.PB 192)
      (Ty.sum .unit (Ty.sum (sidT S) (Ty.sum (CryptoVerification.E2E.Costed.PB 32)
        (Ty.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv)))))))))))))
  let Γ_rev : List (Ty (e2eSig ℓ)) :=
    [keyIndRT (ℓ := ℓ), T_tail, keyIndQT S, Ty.sum (keyIndQT S) (sidT S),
     cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
  let qTail : T_tail.denote :=
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))
  let f : KeyIndResponse → (keyIndRT (ℓ := ℓ)).denote := fun kr =>
    (translateKeyIndRUpExpr (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT) (Γ := Γ_rev) .v0).eval
      (Env.cons (Γ := Γ_rev.tail) (keyIndRenc (ℓ := ℓ) kr) (.cons qTail (.cons (keyIndQenc (S := S) .revealDhSecrets)
        (.cons (.inl (keyIndQenc (S := S) .revealDhSecrets)) (.cons sE2e (.cons qRev .nil))))))
  refine ⟨f, fun kr hkr => by rcases hkr with rfl | ⟨a, b0, c0, d0, rfl⟩ <;> rfl, ?_⟩
  have hQEnc : keyIndQenc (S := S) (ℓ := ℓ) .revealDhSecrets =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))) := rfl
  have hIsRo : (Computational.Proofs.E2E.Dsl.CliAdapterTblByKind.isRoQueryExpr
      (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
      (Γ := [keyIndQT S, Ty.sum (keyIndQT S) (sidT S), cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (.var .zero)).eval
      (.cons (keyIndQenc (S := S) .revealDhSecrets)
        (.cons (.inl (keyIndQenc (S := S) .revealDhSecrets)) (.cons sE2e (.cons qRev .nil)))) = false := by
    unfold Computational.Proofs.E2E.Dsl.CliAdapterTblByKind.isRoQueryExpr
    rw [hQEnc]; simp only [Expr.eval, Expr.v0, hGet0]
  have hUninit : (isUninitGenOpkExpr S b (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
      (Γ := [keyIndQT S, Ty.sum (keyIndQT S) (sidT S), cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v2)) (.var .zero)).eval
      (.cons (keyIndQenc (S := S) .revealDhSecrets)
        (.cons (.inl (keyIndQenc (S := S) .revealDhSecrets)) (.cons sE2e (.cons qRev .nil)))) = false := by
    unfold isUninitGenOpkExpr; rw [hQEnc]; simp only [Expr.eval, Expr.v0, Expr.v2, Expr.rename, hGet0, hGetS]
  dsimp only [cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle]
  rw [Comp.eval.eq_def]; simp only [Expr.eval, hGet0, hGetS, qRev]
  dsimp only [cliAdapterKiOrCtlArmHop1Keygen]
  rw [Comp.eval.eq_def]; simp only [Expr.eval, Expr.v0, hGet0]
  rw [Comp.eval.eq_def]; dsimp only
  dsimp only [qRev] at hIsRo hUninit
  rw [hIsRo]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Comp.eval.eq_def]; dsimp only
  rw [hUninit]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Comp.eval.eq_def]; simp only [Expr.eval, hGet0]
  rw [hQEnc]; dsimp only
  rw [Comp.eval.eq_def]; dsimp only [cliQuery]; rw [Comp.eval.eq_def]; dsimp only
  simp only [e2eBhAdapterIface, e2eAdapterIface, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
  have hQDown : (translateKeyIndQDownExpr (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
      (Γ := Γ_rev.tail) (.inr .v0)).eval
      (Env.cons (Γ := Γ_rev.tail.tail) qTail (.cons (keyIndQenc (S := S) .revealDhSecrets)
        (.cons (.inl (keyIndQenc (S := S) .revealDhSecrets)) (.cons sE2e (.cons qRev .nil))))) =
      keyIndQenc (S := S) .revealDhSecrets := by
    unfold translateKeyIndQDownExpr; rfl
  have hQDec : keyIndQdec (S := S) (ℓ := ℓ)
      ((translateKeyIndQDownExpr (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
        (Γ := Γ_rev.tail) (.inr .v0)).eval
        (Env.cons (Γ := Γ_rev.tail.tail) qTail (.cons (keyIndQenc (S := S) .revealDhSecrets)
          (.cons (.inl (keyIndQenc (S := S) .revealDhSecrets)) (.cons sE2e (.cons qRev .nil)))))) =
      .revealDhSecrets := by
    rw [hQDown]; exact keyIndQdec_keyIndQenc .revealDhSecrets
  erw [hQDec]
  refine bind_congr fun kr => ?_
  have hQDown2 : (translateKeyIndQDownExpr (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
      (Γ := Γ_rev) (.inr .v1)).eval
      (Env.cons (Γ := Γ_rev.tail) (keyIndRenc (ℓ := ℓ) kr) (.cons qTail (.cons (keyIndQenc (S := S) .revealDhSecrets)
        (.cons (.inl (keyIndQenc (S := S) .revealDhSecrets)) (.cons sE2e (.cons qRev .nil)))))) =
      keyIndQenc (S := S) .revealDhSecrets := by
    unfold translateKeyIndQDownExpr; rfl
  have hStepM : (stepBaseMirrorKeygenNonInitExpr S b (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
      (Γ := Γ_rev) (.snd (.snd .v4)) (translateKeyIndQDownExpr (.inr .v1)) .v0).eval
      (Env.cons (Γ := Γ_rev.tail) (keyIndRenc (ℓ := ℓ) kr) (.cons qTail (.cons (keyIndQenc (S := S) .revealDhSecrets)
        (.cons (.inl (keyIndQenc (S := S) .revealDhSecrets)) (.cons sE2e (.cons qRev .nil)))))) = sE2e.2.2 := by
    unfold stepBaseMirrorKeygenNonInitExpr
    dsimp only [Expr.eval, Expr.v0, Expr.v4, hGet0, hGetS]
    erw [hQDown2, hQEnc]; rfl
  dsimp only [Comp.eval, Expr.eval, Expr.v0, Expr.v4, hGet0, hGetS]
  erw [hStepM]; rfl

private def NoSampPathKg {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Comp O I Γ t → Env Γ → Prop
  | _, _, .ret _, _ => True
  | _, _, .query _ _, _ => True
  | _, _, .sample _ _, _ => False
  | _, _, .bind c k, ρ => NoSampPathKg c ρ ∧ ∀ a, NoSampPathKg k (.cons a ρ)
  | _, _, .ite b c d, ρ => if b.eval ρ then NoSampPathKg c ρ else NoSampPathKg d ρ
  | _, _, .caseOpt e n s, ρ =>
      match e.eval ρ with | none => NoSampPathKg n ρ | some a => NoSampPathKg s (.cons a ρ)
  | _, _, .caseSum e l r, ρ =>
      match e.eval ρ with | .inl a => NoSampPathKg l (.cons a ρ) | .inr b => NoSampPathKg r (.cons b ρ)
  | _, _, .iter _ _ _, _ | _, _, .findM _ _ _, _ | _, _, .anyM _ _ _, _
  | _, _, .mapM _ _ _, _ | _, _, .consumeFirstM _ _ _ _, _ | _, _, .foldM _ _ _ _, _ => False

private theorem reSampC_eval_of_noSampPathKg {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : SampFn I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ),
      NoSampPathKg c ρ → (reSampC (I := I) f c).eval ρ = c.eval ρ
  | _, _, .ret _, _, _ => rfl
  | _, _, .query _ _, _, _ => rfl
  | _, _, .sample _ _, _, h => False.elim h
  | _, _, .bind c k, ρ, h => by
      dsimp only [reSampC, Comp.eval]
      rw [reSampC_eval_of_noSampPathKg f c ρ h.1]
      exact bind_congr fun a => reSampC_eval_of_noSampPathKg f k (.cons a ρ) (h.2 a)
  | _, _, .ite b c d, ρ, h => by
      dsimp only [reSampC, Comp.eval]
      dsimp only [NoSampPathKg] at h
      cases hb : b.eval ρ
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact reSampC_eval_of_noSampPathKg f d ρ h
      · simp only [hb, ↓reduceIte] at h ⊢
        exact reSampC_eval_of_noSampPathKg f c ρ h
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [reSampC, Comp.eval]
      dsimp only [NoSampPathKg] at h
      cases he : e.eval ρ with
      | none => simp only [he] at h; exact reSampC_eval_of_noSampPathKg f n ρ h
      | some a => simp only [he] at h; exact reSampC_eval_of_noSampPathKg f s (.cons a ρ) h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [reSampC, Comp.eval]
      dsimp only [NoSampPathKg] at h
      cases he : e.eval ρ with
      | inl a => simp only [he] at h; exact reSampC_eval_of_noSampPathKg f l (.cons a ρ) h
      | inr b => simp only [he] at h; exact reSampC_eval_of_noSampPathKg f r (.cons b ρ) h
  | _, _, .iter _ _ _, _, h | _, _, .findM _ _ _, _, h | _, _, .anyM _ _ _, _, h
  | _, _, .mapM _ _ _, _, h | _, _, .consumeFirstM _ _ _ _, _, h | _, _, .foldM _ _ _ _, _, h =>
      False.elim h

private theorem noSampPathKg_castComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (ht : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env Γ) :
    NoSampPathKg c ρ → NoSampPathKg (castComp ht c) ρ := by
  subst ht; exact id

private theorem noSampPathKg_mapComp_gen {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.OpsHom S₁ S₂ O₁ O₂)
    (HI : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (hSurj : ∀ (t : Ty S₁) (a : (mapTy H.fSort t).denote), ∃ a₀ : t.denote, toVal H.fSort H.toDen t a₀ = a) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ),
      NoSampPathKg c ρ → NoSampPathKg (mapComp H HI c) (mapEnv H.fSort H.toDen ρ) := by
  intro Γ t c
  induction c with
  | ret _ => intro _ _; trivial
  | query _ _ => intro _ _; exact noSampPathKg_castComp _ _ _ trivial
  | sample _ _ => intro _ h; exact False.elim h
  | bind c k ihc ihk =>
      intro ρ h
      refine ⟨ihc ρ h.1, fun a => ?_⟩
      obtain ⟨a₀, ha₀⟩ := hSurj _ a
      have h1 := ihk (.cons a₀ ρ) (h.2 a₀)
      dsimp only [mapEnv] at h1
      rwa [ha₀] at h1
  | ite b c d ihc ihd =>
      intro ρ h
      dsimp only [NoSampPathKg] at h
      dsimp only [mapComp, NoSampPathKg]
      rw [mapExpr_eval H b ρ]
      cases hb : b.eval ρ
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ihd ρ h
      · simp only [hb, ↓reduceIte] at h ⊢; exact ihc ρ h
  | caseOpt e n s ihn ihs =>
      intro ρ h
      dsimp only [NoSampPathKg] at h
      dsimp only [mapComp, NoSampPathKg]
      rw [mapExpr_eval H e ρ]
      cases he : e.eval ρ with
      | none => simp only [he] at h; exact ihn ρ h
      | some a => simp only [he] at h; exact ihs (.cons a ρ) h
  | caseSum e l r ihl ihr =>
      intro ρ h
      dsimp only [NoSampPathKg] at h
      dsimp only [mapComp, NoSampPathKg]
      rw [mapExpr_eval H e ρ]
      cases he : e.eval ρ with
      | inl a => simp only [he] at h; exact ihl (.cons a ρ) h
      | inr b => simp only [he] at h; exact ihr (.cons b ρ) h
  | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ => intro _ h; exact False.elim h

private theorem noSampPathKg_mapComp_kg (S : Setup) (ℓ : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ) Γ t) (ρ : Env Γ)
    (h : NoSampPathKg c ρ) :
    NoSampPathKg
      (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c)
      (mapEnv (adapterOpsHom ℓ x25519DecT x25519EncT).fSort
        (adapterOpsHom ℓ x25519DecT x25519EncT).toDen ρ) :=
  noSampPathKg_mapComp_gen (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
    (fun t a => ⟨ofAtomicVal ℓ X25519Pt t a, toAtomicVal_ofAtomicVal ℓ X25519Pt t a⟩) c ρ h

private theorem reSamp_handle_revDh_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (s : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).σ.denote) :
    let R_rs := reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (atomicSampFn ℓ X25519Pt w hw0)
      (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
    simulateQ (restrictAnsPred (spec := BhG S ℓ) hndlRevDhSafePred)
        ((handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) R_rs.handle
          (.inr (.inl (.inl .revealDhSecrets)))).run s) =
      (fun kr : { r : KeyIndResponse // hndlRevDhSafePred (S := S) (ℓ := ℓ) (.inl (.inl .revealDhSecrets)) r } =>
          (kr.val, s)) <$>
        query (spec := unifSpec + specAnsPred (BhG S ℓ) hndlRevDhSafePred)
          (.inr (.inl (.inl .revealDhSecrets))) := by
  intro R_rs
  let sE2e := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
  let qRevE2e := (e2eBhAdapterCodec S ℓ).qenc (.inl (.inl .revealDhSecrets))
  have hQEnc : (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inl (.inl .revealDhSecrets)) =
      toAtomicVal ℓ X25519Pt (e2eBhAdapterCodec S ℓ).Q qRevE2e := by
    have h0 := (adapterCodecHom S ℓ X25519Pt).qenc_eq (.inl (.inl .revealDhSecrets))
    rw [Subsingleton.elim (adapterCodecHom S ℓ X25519Pt).Q_eq rfl] at h0; exact h0.symm
  have hEnv : mapEnv (Γ := [cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (adapterOpsHom ℓ x25519DecT x25519EncT).fSort (adapterOpsHom ℓ x25519DecT x25519EncT).toDen
      (.cons sE2e (.cons qRevE2e .nil)) =
      Env.cons s (.cons ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inl (.inl .revealDhSecrets))) .nil) := by
    dsimp only [mapEnv]
    exact congrArg₂ Env.cons (toAtomicVal_ofAtomicVal ℓ X25519Pt _ s) (congrArg (Env.cons · .nil) hQEnc.symm)
  have hNoSampE2e : NoSampPathKg (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons sE2e (.cons qRevE2e .nil)) := by
    have hGet0 : ∀ {S₀ : Sig} {t : Ty S₀} {Γ} (v : t.denote) (ρ : Env Γ), (Env.cons v ρ).get .zero = v := fun _ _ => rfl
    have hGetS : ∀ {S₀ : Sig} {t u : Ty S₀} {Γ} (v : u.denote) (ρ : Env Γ) (x : Var Γ t),
        (Env.cons v ρ).get (.succ x) = ρ.get x := fun _ _ _ => rfl
    have hQEncK : keyIndQenc (S := S) (ℓ := ℓ) .revealDhSecrets =
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))) := rfl
    have hIsRo : (Computational.Proofs.E2E.Dsl.CliAdapterTblByKind.isRoQueryExpr
        (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
        (Γ := [keyIndQT S, Ty.sum (keyIndQT S) (sidT S), cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
        (.var .zero)).eval
        (.cons (keyIndQenc (S := S) .revealDhSecrets)
          (.cons (.inl (keyIndQenc (S := S) .revealDhSecrets)) (.cons sE2e (.cons qRevE2e .nil)))) = false := by
      unfold Computational.Proofs.E2E.Dsl.CliAdapterTblByKind.isRoQueryExpr
      rw [hQEncK]; simp only [Expr.eval, Expr.v0, hGet0]
    have hUninit : (isUninitGenOpkExpr S b (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
        (Γ := [keyIndQT S, Ty.sum (keyIndQT S) (sidT S), cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
        (.snd (.snd .v2)) (.var .zero)).eval
        (.cons (keyIndQenc (S := S) .revealDhSecrets)
          (.cons (.inl (keyIndQenc (S := S) .revealDhSecrets)) (.cons sE2e (.cons qRevE2e .nil)))) = false := by
      unfold isUninitGenOpkExpr; rw [hQEncK]; simp only [Expr.eval, Expr.v0, Expr.v2, Expr.rename, hGet0, hGetS]
    change NoSampPathKg (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
      (.cons sE2e (.cons qRevE2e .nil))
    unfold cliAdapterHop1KeygenHandle
    change NoSampPathKg (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT)
      (.cons (.inl (keyIndQenc (S := S) .revealDhSecrets)) (.cons sE2e (.cons qRevE2e .nil)))
    unfold cliAdapterKiOrCtlArmHop1Keygen
    rw [NoSampPathKg.eq_def]; simp only [Expr.eval, Expr.v0, hGet0]
    rw [NoSampPathKg.eq_def]; dsimp only
    rw [hIsRo]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [NoSampPathKg.eq_def]; dsimp only
    rw [hUninit]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [NoSampPathKg.eq_def]; simp only [Expr.eval, hGet0]
    rw [hQEncK]
    exact ⟨trivial, fun _ => trivial⟩
  have hNoSampAt : NoSampPathKg (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons s (.cons ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inl (.inl .revealDhSecrets))) .nil)) := by
    have h1 := noSampPathKg_mapComp_kg S ℓ (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons sE2e (.cons qRevE2e .nil)) hNoSampE2e
    change NoSampPathKg
      (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle)
      (mapEnv (Γ := [cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
        (adapterOpsHom ℓ x25519DecT x25519EncT).fSort (adapterOpsHom ℓ x25519DecT x25519EncT).toDen
        (.cons sE2e (.cons qRevE2e .nil))) at h1
    rw [hEnv, ← cliAdapterHop1KeygenAtomic_handle_eq] at h1
    exact h1
  have hMapEv := mapComp_eval (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle (.cons sE2e (.cons qRevE2e .nil))
  change (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle).eval
    (mapEnv (Γ := [cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (adapterOpsHom ℓ x25519DecT x25519EncT).fSort
      (adapterOpsHom ℓ x25519DecT x25519EncT).toDen (.cons sE2e (.cons qRevE2e .nil))) = _ at hMapEv
  rw [hEnv, ← cliAdapterHop1KeygenAtomic_handle_eq] at hMapEv
  show simulateQ (restrictAnsPred (spec := BhG S ℓ) hndlRevDhSafePred)
      ((reSampC (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
          (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle).eval
        (.cons s (.cons ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inl (.inl .revealDhSecrets))) .nil)) >>=
      fun p => pure ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).rdec (.inl (.inl .revealDhSecrets)) p.1, p.2)) = _
  rw [reSampC_eval_of_noSampPathKg (atomicSampFn ℓ X25519Pt w hw0) _ _ hNoSampAt]
  erw [hMapEv]
  obtain ⟨fRev, hfSafe, hRevProg⟩ := cliAdapterHop1KeygenProg_handle_revDh S ℓ b qStart sE2e
  rw [hRevProg]
  change simulateQ (restrictAnsPred (spec := BhG S ℓ) hndlRevDhSafePred)
      ((toVal (adapterOpsHom ℓ x25519DecT x25519EncT).fSort (adapterOpsHom ℓ x25519DecT x25519EncT).toDen
          ((e2eBhAdapterCodec S ℓ).R.prod
            (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).σ) <$> _) >>=
        fun p => pure ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).rdec (.inl (.inl .revealDhSecrets)) p.1, p.2)) = _
  simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind,
    simulateQ_bind, simulateQ_spec_q_kg, restrictAnsPred, simulateQ_pure]
  refine bind_congr fun ⟨kr, hkr⟩ => ?_
  apply congrArg pure
  refine Prod.ext ?_ (toAtomicVal_ofAtomicVal ℓ X25519Pt _ s)
  let rE2e : (e2eBhAdapterCodec S ℓ).R.denote := Sum.inl (Sum.inl (fRev kr))
  have hRdec : (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).rdec (.inl (.inl .revealDhSecrets))
      (toAtomicVal ℓ X25519Pt (e2eBhAdapterCodec S ℓ).R rE2e) =
      (e2eBhAdapterCodec S ℓ).rdec (.inl (.inl .revealDhSecrets)) rE2e := by
    have h0 := (adapterCodecHom S ℓ X25519Pt).rdec_eq (.inl (.inl .revealDhSecrets)) rE2e
    rw [Subsingleton.elim (adapterCodecHom S ℓ X25519Pt).R_eq rfl] at h0; exact h0
  change (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).rdec (.inl (.inl .revealDhSecrets))
      (toAtomicVal ℓ X25519Pt (e2eBhAdapterCodec S ℓ).R rE2e) = kr
  rw [hRdec]
  dsimp only [rE2e]
  rw [hfSafe kr hkr]
  rcases hkr with rfl | ⟨a, b0, c0, d0, rfl⟩
  · rfl
  · rfl

private theorem cliGameAdversaryReassoc_clampRevDhCli_eq (S : Setup) (ℓ : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    let clampStep : QueryImpl (unifSpec + BhCliG S ℓ) (OracleComp (unifSpec + BhCliG S ℓ)) := QueryImpl.mk fun q =>
      match q with
      | .inr (.inl (.inl .revealDhSecrets)) =>
          clampDhSecretsResp <$> query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inl .revealDhSecrets)))
      | q => query (spec := unifSpec + BhCliG S ℓ) q
    cliGameAdversaryReassoc (clampRevDhCli A) = simulateQ clampStep (cliGameAdversaryReassoc A) := by
  intro clampStep
  dsimp only [cliGameAdversaryReassoc, clampRevDhCli]
  generalize A.run = oa
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      simp only [simulateQ_bind, simulateQ_liftQ_kg]
      rcases q with ((u | kq) | cq) | smq
      · simp only [clampRevDhCliStep, clampStep, simulateQ_spec_q_kg]
        exact bind_congr ih
      · cases kq with
        | revealDhSecrets =>
            simp only [clampRevDhCliStep, clampStep, map_eq_bind_pure_comp, Function.comp,
              simulateQ_bind, simulateQ_spec_q_kg, simulateQ_pure, bind_assoc, pure_bind]
            exact bind_congr fun kr => ih (clampDhSecretsResp kr)
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
        | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
        | roQuery _ | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
            simp only [clampRevDhCliStep, clampStep, simulateQ_spec_q_kg]
            exact bind_congr ih
      · simp only [clampRevDhCliStep, clampStep, simulateQ_spec_q_kg]
        exact bind_congr ih
      · simp only [clampRevDhCliStep, clampStep, simulateQ_spec_q_kg]
        exact bind_congr ih

public section

/-- Distributional equivalence under `hndlRevDhSafePred` between
`cliDslBA_hop1Keygen S ℓ b qStart (clampRevDhCli (guardPostCorrCli A))` and
`cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A`. -/
theorem deqOnAnsPred_cliDslBA_hop1Keygen_hndl (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (A : CliGameAdversary S ℓ (BitVec 512)) :
    deqOnAnsPred (spec := BhG S ℓ) hndlRevDhSafePred
      (cliDslBA_hop1Keygen S ℓ b qStart (clampRevDhCli (guardPostCorrCli A)))
      (cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A) := by
  let R_at := cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT
  let R_rs := reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_at
  have hEqRs : eqOnAnsPred (spec := BhG S ℓ) hndlRevDhSafePred
      (R_rs.eval (fun _ => cliGameAdversaryReassoc (clampRevDhCli (guardPostCorrCli A))) ())
      (cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A) := by
    unfold eqOnAnsPred
    rw [cliGameAdversaryReassoc_clampRevDhCli_eq]
    dsimp only [_root_.ReductionDsl.CostedReduction.eval, _root_.ReductionDsl.CostedReduction.impl,
      cliDslBA_hop1KeygenHndl]
    simp only [simulateQ_bind]
    refine bind_congr fun p₀ => ?_
    have hStepNe : ∀ (t : (BhCliG S ℓ).Domain), t ≠ .inl (.inl .revealDhSecrets) →
        hop1KeygenHndlHandler S ℓ b qStart w hw0 (.inr t) =
          handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) R_rs.handle (.inr t) := by
      intro t ht
      rcases t with (kq | _) | _
      · exact hop1KeygenHndlHandler_inl_inl_of_ne S ℓ b qStart w hw0 (fun h => ht (by subst h; rfl))
      · rfl
      · rfl
    let clampStep : QueryImpl (unifSpec + BhCliG S ℓ) (OracleComp (unifSpec + BhCliG S ℓ)) := QueryImpl.mk fun q =>
      match q with
      | .inr (.inl (.inl .revealDhSecrets)) =>
          clampDhSecretsResp <$> query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inl .revealDhSecrets)))
      | q => query (spec := unifSpec + BhCliG S ℓ) q
    have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + BhCliG S ℓ) α) (s : R_rs.σ.denote),
        simulateQ (restrictAnsPred (spec := BhG S ℓ) hndlRevDhSafePred)
            ((simulateQ (handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) R_rs.handle)
              (simulateQ clampStep oa)).run s) =
          simulateQ (restrictAnsPred (spec := BhG S ℓ) hndlRevDhSafePred)
            ((simulateQ (hop1KeygenHndlHandler S ℓ b qStart w hw0) oa).run s) := by
      intro α oa
      induction oa using OracleComp.inductionOn with
      | pure _ => intro _; simp
      | query_bind q _ ih =>
          intro s
          rcases q with u | ((kq | cq) | smq)
          · simp only [simulateQ_bind, simulateQ_liftQ_kg, simulateQ_spec_q_kg, simulateQ_stateT_query_kg,
              StateT.run_bind, clampStep, handlerImpl, hop1KeygenHndlHandler, StateT.run_lift,
              bind_assoc, pure_bind]
            exact bind_congr fun a => ih a s
          · cases kq with
            | revealDhSecrets =>
                have hL : simulateQ (restrictAnsPred (spec := BhG S ℓ) hndlRevDhSafePred)
                      ((simulateQ (handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) R_rs.handle)
                        (clampStep (.inr (.inl (.inl .revealDhSecrets))))).run s) =
                    (fun kr : { r : KeyIndResponse // hndlRevDhSafePred (S := S) (ℓ := ℓ) (.inl (.inl .revealDhSecrets)) r } =>
                      (clampDhSecretsResp kr.val, s)) <$>
                      query (spec := unifSpec + specAnsPred (BhG S ℓ) hndlRevDhSafePred)
                        (.inr (.inl (.inl .revealDhSecrets))) := by
                  dsimp only [clampStep]
                  rw [simulateQ_map, simulateQ_stateT_query_kg, StateT.run_map, simulateQ_map,
                    reSamp_handle_revDh_eq S ℓ b qStart w hw0 s]
                  erw [Functor.map_map]
                have hR : simulateQ (restrictAnsPred (spec := BhG S ℓ) hndlRevDhSafePred)
                      ((hop1KeygenHndlHandler S ℓ b qStart w hw0 (.inr (.inl (.inl .revealDhSecrets)))).run s) =
                    (fun kr : { r : KeyIndResponse // hndlRevDhSafePred (S := S) (ℓ := ℓ) (.inl (.inl .revealDhSecrets)) r } =>
                      (clampDhSecretsResp kr.val, s)) <$>
                      query (spec := unifSpec + specAnsPred (BhG S ℓ) hndlRevDhSafePred)
                        (.inr (.inl (.inl .revealDhSecrets))) := by
                  dsimp only [hop1KeygenHndlHandler, StateT.run_mk]
                  rw [simulateQ_map, simulateQ_spec_q_kg, restrictAnsPred, Functor.map_map]
                  rfl
                rw [simulateQ_bind, simulateQ_liftQ_kg, simulateQ_bind, simulateQ_bind,
                  simulateQ_liftQ_kg, StateT.run_bind, StateT.run_bind,
                  simulateQ_bind, simulateQ_bind, hL, hR, bind_map_left, bind_map_left]
                exact bind_congr fun ⟨kr, _⟩ => ih (clampDhSecretsResp kr) s
            | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
            | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
            | roQuery _ | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
                simp only [simulateQ_bind, simulateQ_liftQ_kg, clampStep,
                  simulateQ_stateT_query_kg, StateT.run_bind]
                rw [hStepNe _ (by intro h; cases h)]
                exact bind_congr fun z => ih z.1 z.2
          · simp only [simulateQ_bind, simulateQ_liftQ_kg, clampStep,
              simulateQ_stateT_query_kg, StateT.run_bind]
            rw [hStepNe _ (by intro h; cases h)]
            exact bind_congr fun z => ih z.1 z.2
          · simp only [simulateQ_bind, simulateQ_liftQ_kg, clampStep,
              simulateQ_stateT_query_kg, StateT.run_bind]
            rw [hStepNe _ (by intro h; cases h)]
            exact bind_congr fun z => ih z.1 z.2
    rw [hSim _ p₀.2]
  have hDEq := eval_reSampR (atomicSampFn ℓ X25519Pt w hw0) (atomicSampFn_deq ℓ X25519Pt w hw0)
    R_at (fun _ => cliGameAdversaryReassoc (clampRevDhCli (guardPostCorrCli A))) ()
  intro σ impl hCoin s
  rw [← hEqRs]
  let impl' : QueryImpl (unifSpec + BhG S ℓ) (StateT σ ProbComp) := QueryImpl.mk fun q =>
    simulateQ impl (restrictAnsPred (spec := BhG S ℓ) hndlRevDhSafePred q)
  have hCoin' : CoinUnif (QueryImpl.mk fun n => (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt).fwdU n) impl' := fun n st => by
    have hEq : simulateQ impl' ((CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt).fwdU n) =
        simulateQ impl (advCoin (specAnsPred (BhG S ℓ) hndlRevDhSafePred) n) := by
      change simulateQ impl' (query (spec := unifSpec + BhG S ℓ) (.inl n)) =
        simulateQ impl (query (spec := unifSpec + specAnsPred (BhG S ℓ) hndlRevDhSafePred) (.inl n))
      rw [simulateQ_HasQuery_query]; rfl
    rw [QueryImpl.mk_apply, hEq]; exact hCoin n st
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + BhG S ℓ) α),
      simulateQ impl (simulateQ (restrictAnsPred (spec := BhG S ℓ) hndlRevDhSafePred) oa) =
        simulateQ impl' oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind _ _ ih => simp only [simulateQ_bind, simulateQ_liftQ_kg, impl']; exact bind_congr ih
  rw [hSim, hSim]
  exact (hDEq σ impl' hCoin' s).symm

/-- Exact distribution equality in `bhE2EHndlExpWithKiSessionTracked` between
`cliDslBA_hop1Keygen ... (clampRevDhCli (guardPostCorrCli A))` and
`cliDslBA_hop1KeygenHndl ... A` (since `pqxdhKeyIndImpl1KeyHndl` satisfies `hndlRevDhSafePred`). -/
theorem bhE2EHndlExpWithKiSessionTracked_eq_cliDslBA_hop1KeygenHndl {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState CryptoVerification.E2E.Bytes) (Plain ℓ) (BitVec 512)
      CryptoVerification.E2E.Bytes SampledSessionKey τ)
    (secb : Bool) (S : Setup) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    bhE2EHndlExpWithKiSessionTracked T secb S P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT
        (cliDslBA_hop1Keygen S ℓ b qStart (clampRevDhCli (guardPostCorrCli A))) =ᵈ
      bhE2EHndlExpWithKiSessionTracked T secb S P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT
        (cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A) := by
  let drv := bhE2EHndlDrvImplWithSessionTracked T P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT
  let drvSub : QueryImpl (unifSpec + specAnsPred (BhG S ℓ) hndlRevDhSafePred)
      (StateT (CryptoVerification.E2E.BHE2EDrvState S ℓ × List τ) ProbComp) := QueryImpl.mk fun q =>
    match q with
    | .inl u => drv (.inl u)
    | .inr (.inl (.inl .revealDhSecrets)) => StateT.mk fun σH =>
        if !Computational.Proofs.Hndl.CompCli.Defs.bhHndlDrvKiQueryOk P σH.1.toModelDriverBase .revealDhSecrets then
          pure (⟨.noneResp, Or.inl rfl⟩, σH)
        else if CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta .revealDhSecrets then
          pure (⟨.noneResp, Or.inl rfl⟩, σH)
        else
          let st := σH.1.st
          let kr := KeyIndResponse.dhSecretsResp
            (st.principals.map fun (_, e) => e.secIKA0)
            (st.spkBundles.map fun (_, b) => b.spkSk)
            (st.opkEntries.map fun (_, o) => o.opkSk)
            (st.sessions.map fun s => s.ekASk)
          pure (⟨kr, Or.inr ⟨_, _, _, _, rfl⟩⟩,
            (CryptoVerification.E2E.bhE2EMirror σH.1 .revealDhSecrets kr, σH.2))
    | .inr (.inl (.inl (.initPrin u))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.initPrin u))))).run σH
    | .inr (.inl (.inl (.corruptIK u))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.corruptIK u))))).run σH
    | .inr (.inl (.inl (.genSPK u j))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.genSPK u j))))).run σH
    | .inr (.inl (.inl (.genOPK u j o))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.genOPK u j o))))).run σH
    | .inr (.inl (.inl (.initiateOPK u i b0))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.initiateOPK u i b0))))).run σH
    | .inr (.inl (.inl (.initiateNoOPK u i b0))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.initiateNoOPK u i b0))))).run σH
    | .inr (.inl (.inl (.acceptOPK k j o h0))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.acceptOPK k j o h0))))).run σH
    | .inr (.inl (.inl (.acceptNoOPK k j o h0))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.acceptNoOPK k j o h0))))).run σH
    | .inr (.inl (.inl (.testSession sid))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.testSession sid))))).run σH
    | .inr (.inl (.inl (.roQuery sec))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.roQuery sec))))).run σH
    | .inr (.inl (.inl (.revealSessionKey sid))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.revealSessionKey sid))))).run σH
    | .inr (.inl (.inl (.registerKey sk))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.registerKey sk))))).run σH
    | .inr (.inl (.inl (.revealSpkSk u j))) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inl (.revealSpkSk u j))))).run σH
    | .inr (.inl (.inr cq)) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inl (.inr cq)))).run σH
    | .inr (.inr smq) => StateT.mk fun σH => (fun p => (⟨p.1, trivial⟩, p.2)) <$> (drv (.inr (.inr smq))).run σH
  have hFactor : ∀ {α : Type} (B : OracleComp (unifSpec + BhG S ℓ) α),
      simulateQ drvSub (simulateQ (restrictAnsPred (spec := BhG S ℓ) hndlRevDhSafePred) B) =
        simulateQ drv B := by
    intro α B
    induction B using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
        have hQ : simulateQ drvSub (restrictAnsPred (spec := BhG S ℓ) hndlRevDhSafePred q) = drv q := by
          rcases q with u | ((kq | cq) | smq)
          · simp [restrictAnsPred, drvSub]
          · cases kq with
            | revealDhSecrets =>
                ext σH
                dsimp only [restrictAnsPred, drvSub, drv, bhE2EHndlDrvImplWithSessionTracked,
                  pqxdhKeyIndImpl1KeyHndl, _root_.SignalPqxdh.pqxdhKeyIndImpl]
                simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_map, simulateQ_stateT_query_kg,
                  StateT.run_map, StateT.run_mk, StateT.run_bind, StateT.run_get, StateT.run_set,
                  StateT.run_pure, pure_bind]
                split_ifs
                · simp only [StateT.run_pure, map_pure]
                · simp only [StateT.run_pure, map_pure]
                · simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_bind,
                    StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
            | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
            | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
            | roQuery _ | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
                ext σH
                simp only [restrictAnsPred, drvSub, simulateQ_map, simulateQ_stateT_query_kg,
                  StateT.run_map]; simp
          · ext σH
            simp only [restrictAnsPred, drvSub, simulateQ_map, simulateQ_stateT_query_kg,
              StateT.run_map]; simp
          · ext σH
            simp only [restrictAnsPred, drvSub, simulateQ_map, simulateQ_stateT_query_kg,
              StateT.run_map]; simp
        rw [hQ]; exact bind_congr ih
  have hCoin : CoinUnif (advCoin (specAnsPred (BhG S ℓ) hndlRevDhSafePred)) drvSub := fun n σH => by
    change ((simulateQ drvSub (query (spec := unifSpec + specAnsPred (BhG S ℓ) hndlRevDhSafePred) (.inl n))).run σH) =ᵈ _
    rw [simulateQ_HasQuery_query]
    dsimp only [drvSub, drv, bhE2EHndlDrvImplWithSessionTracked]
    rfl
  unfold bhE2EHndlExpWithKiSessionTracked
  refine EvalDistEq.bind (EvalDistEq.refl _) fun b0 => ?_
  refine EvalDistEq.bind ?_ (fun _ => EvalDistEq.refl _)
  rw [← hFactor, ← hFactor]
  exact deqOnAnsPred_cliDslBA_hop1Keygen_hndl S ℓ b qStart w hw0 A _ drvSub hCoin _

end

end HndlTargetProps



/-! ## §3. Keygen HNDL Wrapper Engine (`KgWrapEnv`, Phases, & Coupling) -/

section KgWrapEngine

private def isBadInnerHop1QKg {S : Setup} {ℓ : ℕ} :
    (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → Bool
  | .inr (.inl (.inl .revealDhSecrets)) => true
  | _ => false

private theorem isQueryBoundP_zero_of_wireQDom_kg
    {S : Sig} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {J : Iface S (unifSpec + W)} {A : AnsPred J}
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) W) {P : (q : W.Domain) → W.Range q → Prop}
    (hAns : ∀ g x a, P (eW.toQ ⟨g, x⟩) a → A g x (eW.ansBack ⟨g, x⟩ a))
    {bad : W.Domain → Prop} [DecidablePred bad] {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J) α)
    (hWD : WireQDom J A (fun g x => ¬ bad (eW.toQ ⟨g, x⟩)) oa) :
    IsQueryBoundP (simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) oa)
      (isBadSum (W := W) bad) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      rcases q with u | ⟨g, x⟩
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, QueryImpl.compose, eW.impl_inl]
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specHonest W P) (.inl u)) >>=
            fun r => simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) _) (isBadSum (W := W) bad) 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl id, fun r => ih r (hWD r)⟩
      · obtain ⟨hNotBad, hCont⟩ := hWD
        simp only [simulateQ_bind, simulateQ_liftQ_kg, QueryImpl.compose, eW.impl_inr,
          simulateQ_spec_q_kg, restrictHonest, map_eq_bind_pure_comp, Function.comp,
          bind_assoc, pure_bind]
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specHonest W P) (.inr (eW.toQ ⟨g, x⟩))) >>=
            fun r => simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) _)
          (isBadSum (W := W) bad) 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl hNotBad, fun ⟨a, ha⟩ => by
          simp only [isBadSum, hNotBad, ↓reduceIte]; exact ih _ (hCont _ (hAns g x a ha))⟩

private theorem isQueryBoundP_zero_evalRAMPhase_of_phaseOKG_kg
    {S : Sig} {O : _root_.ReductionDsl.Ops S} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {J : Iface S (unifSpec + W)} [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) W) {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {p : RAMProgram numRegs} {t : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S)} {τ : Ty S} {c : Comp O J Γ τ} {ρ : Env Γ} {β : Type} {m : τ.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hOK : PhaseOKG w RAMMacros.none enc A p t snap bs c ρ m Rel)
    {P : (q : W.Domain) → W.Range q → Prop}
    (hAns : ∀ g x a, P (eW.toQ ⟨g, x⟩) a → A g x (eW.ansBack ⟨g, x⟩ a))
    {bad : W.Domain → Prop} [DecidablePred bad]
    (hWD : WireQDom J A (fun g x => ¬ bad (eW.toQ ⟨g, x⟩)) (wireEval c ρ)) :
    IsQueryBoundP (simulateQ (restrictHonest (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p t snap bs)) (isBadSum (W := W) bad) 0 := by
  have hCoup := phaseOKG_coup w RAMMacros.none enc A p t snap bs c ρ m Rel hOK
    (restrictHonest (spec := W) P ∘ₛ eW.impl) (answersIn_restrictHonest_comp eW P A hAns)
  rw [simulateQ_liftImpl, simulateQ_liftImpl, QueryImpl.simulateQ_compose,
    ← evalRAMPhase_transport eW w RAMMacros.none p t snap bs] at hCoup
  have hQ0 := isQueryBoundP_zero_of_wireQDom_kg eW hAns (wireEval c ρ) hWD
  have hTrans :
      (fun _ => ()) <$> simulateQ (restrictHonest (spec := W) P)
          (evalRAMPhase (spec := W) w RAMMacros.none p t snap bs) =
        (fun _ => ()) <$> simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl) (wireEval c ρ) := by
    obtain ⟨joint, hFst, hSnd, _⟩ := hCoup
    have hLift : ∀ {α' : Type} (X : OracleComp (unifSpec + specHonest W P) α'),
        (fun _ => ()) <$> (OptionT.lift X).run = (fun _ => ()) <$> X := fun X => by
      simp [OptionT.run_lift, map_eq_bind_pure_comp, bind_assoc]
    rw [← hLift, ← hFst, OptionT.run_map, Functor.map_map]
    have hS : (fun _ => ()) <$> (OptionT.lift (simulateQ (restrictHonest (spec := W) P ∘ₛ eW.impl)
        (m <$> wireEval c ρ))).run = (fun _ => ()) <$> joint.run := by
      rw [← hSnd, OptionT.run_map, Functor.map_map]
    rw [← hS, hLift, simulateQ_map, Functor.map_map]
  exact (isQueryBoundP_map_iff _ _ _).1 (hTrans ▸ (isQueryBoundP_map_iff _ _ _).2 hQ0)

private def OnlyNonRevDhEnvKg {S : Setup} {ℓ : ℕ} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)},
      Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
        (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t → Env Γ → Prop
  | _, _, .ret _, _ => True
  | _, _, .sample _ _, _ => True
  | _, _, .query g e, ρ =>
      match g with
      | .ki => keyIndQdec (S := S) (ℓ := ℓ) (e.eval ρ) ≠ .revealDhSecrets
      | _ => True
  | _, _, .bind c k, ρ =>
      match c with
      | .ret e => OnlyNonRevDhEnvKg k (.cons (e.eval ρ) ρ)
      | _ => OnlyNonRevDhEnvKg c ρ ∧ ∀ a, OnlyNonRevDhEnvKg k (.cons a ρ)
  | _, _, .ite b c d, ρ => if b.eval ρ then OnlyNonRevDhEnvKg c ρ else OnlyNonRevDhEnvKg d ρ
  | _, _, .caseOpt _ n s, ρ =>
      OnlyNonRevDhEnvKg n ρ ∧ ∀ a, OnlyNonRevDhEnvKg s (.cons a ρ)
  | _, _, .caseSum e l r, ρ =>
      match e.eval ρ with
      | .inl a => OnlyNonRevDhEnvKg l (.cons a ρ)
      | .inr b => OnlyNonRevDhEnvKg r (.cons b ρ)
  | _, _, .iter _ _ _, _ | _, _, .findM _ _ _, _ | _, _, .anyM _ _ _, _
  | _, _, .mapM _ _ _, _ | _, _, .consumeFirstM _ _ _ _, _ | _, _, .foldM _ _ _ _, _ => False

private theorem wireQDom_of_onlyNonRevDhEnvKg {S : Setup} {ℓ w : ℕ} (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t)
    (ρ : Env Γ) (h : OnlyNonRevDhEnvKg c ρ) :
    WireQDom (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (e2eAnsPred S ℓ w hw0 A)
      (e2eQDom S ℓ w hw0 (fun g x => isBadInnerHop1QKg ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false))
      (wireEval c ρ) := by
  let Q := fun g x => isBadInnerHop1QKg ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false
  induction c with
  | ret _ => trivial
  | sample _ _ =>
      dsimp only [wireEval]
      have hW : ∀ {α : Type} (p : ProbComp α),
          WireQDom (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (e2eAnsPred S ℓ w hw0 A)
            (e2eQDom S ℓ w hw0 Q) (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireCoins _) p) := by
        intro α p
        induction p using OracleComp.inductionOn with
        | pure _ => trivial
        | query_bind _ _ ih => simp only [simulateQ_bind]; exact ih
      exact hW _
  | query g e =>
      dsimp only [wireEval]
      refine ⟨?_, fun _ _ => trivial⟩
      cases g with
      | ki =>
          rw [e2eQDom_ki_iff]
          show isBadInnerHop1QKg (.inr (.inl (.inl (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := X25519Pt) (e.eval ρ))))) = false
          rw [reductionDsl_keyIndQdec_eq_costed_kg]
          cases hq : keyIndQdec (S := S) (ℓ := ℓ) (e.eval ρ) <;> first | exact absurd hq h | rfl
      | ctl => rw [e2eQDom_ctl_iff]; rfl
      | tr => rw [e2eQDom_tr_iff]; rfl
      | ch => rw [e2eQDom_ch_iff]; rfl
      | dl => rw [e2eQDom_dl_iff]; rfl
      | ij => rw [e2eQDom_ij_iff]; rfl
      | cr => rw [e2eQDom_cr_iff]; rfl
  | bind c k ihc ihk =>
      cases c with
      | ret e => dsimp only [wireEval]; rw [pure_bind]; exact ihk (.cons (e.eval ρ) ρ) h
      | _ =>
          dsimp only [wireEval]
          exact (wireQDom_bind_iff _ _ _).2 ⟨ihc ρ h.1, fun a _ => ihk (.cons a ρ) (h.2 a)⟩
  | ite b c d ihc ihd =>
      dsimp only [wireEval]
      cases hb : b.eval ρ <;> simp only [OnlyNonRevDhEnvKg, hb, Bool.false_eq_true, ↓reduceIte] at h
      · exact ihd ρ h
      · exact ihc ρ h
  | caseOpt e n s ihn ihs =>
      dsimp only [wireEval]; cases e.eval ρ with
      | none => exact ihn ρ h.1
      | some a => exact ihs (.cons a ρ) (h.2 a)
  | caseSum e l r ihl ihr =>
      dsimp only [wireEval]
      cases he : e.eval ρ with
      | inl a => simp only [OnlyNonRevDhEnvKg, he] at h; exact ihl (.cons a ρ) h
      | inr b => simp only [OnlyNonRevDhEnvKg, he] at h; exact ihr (.cons b ρ) h
  | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ => exact False.elim h

private def NoKiQueryCompKg {S : Setup} {ℓ : ℕ} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)},
      Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
        (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t → Prop
  | _, _, .ret _ | _, _, .sample _ _ => True
  | _, _, .query g _ => g ≠ Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EAdapterTag.ki
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      NoKiQueryCompKg c ∧ NoKiQueryCompKg k
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => False

private theorem onlyNonRevDhEnvKg_of_noKi {S : Setup} {ℓ : ℕ} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
        (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      NoKiQueryCompKg c → ∀ ρ, OnlyNonRevDhEnvKg c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EAdapterTag.ki _, h, _ => False.elim (h rfl)
  | _, _, .query Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EAdapterTag.ctl _, _, _
  | _, _, .query Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EAdapterTag.tr _, _, _
  | _, _, .query Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EAdapterTag.ch _, _, _
  | _, _, .query Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EAdapterTag.dl _, _, _
  | _, _, .query Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EAdapterTag.ij _, _, _
  | _, _, .query Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EAdapterTag.cr _, _, _ => trivial
  | _, _, .bind (.ret _) k, h, _ρ => onlyNonRevDhEnvKg_of_noKi k h.2 _
  | _, _, .bind (.sample _ _) k, h, ρ | _, _, .bind (.query _ _) k, h, ρ
  | _, _, .bind (.bind _ _) k, h, ρ | _, _, .bind (.ite _ _ _) k, h, ρ
  | _, _, .bind (.caseOpt _ _ _) k, h, ρ | _, _, .bind (.caseSum _ _ _) k, h, ρ
  | _, _, .bind (.iter _ _ _) k, h, ρ | _, _, .bind (.findM _ _ _) k, h, ρ
  | _, _, .bind (.anyM _ _ _) k, h, ρ | _, _, .bind (.mapM _ _ _) k, h, ρ
  | _, _, .bind (.consumeFirstM _ _ _ _) k, h, ρ | _, _, .bind (.foldM _ _ _ _) k, h, ρ =>
      ⟨onlyNonRevDhEnvKg_of_noKi _ h.1 ρ, fun _ => onlyNonRevDhEnvKg_of_noKi k h.2 _⟩
  | _, _, .ite b c d, h, ρ => by
      dsimp only [OnlyNonRevDhEnvKg]
      split_ifs
      · exact onlyNonRevDhEnvKg_of_noKi c h.1 ρ
      · exact onlyNonRevDhEnvKg_of_noKi d h.2 ρ
  | _, _, .caseOpt _ n s, h, ρ =>
      ⟨onlyNonRevDhEnvKg_of_noKi n h.1 ρ, fun _ => onlyNonRevDhEnvKg_of_noKi s h.2 _⟩
  | _, _, .caseSum e l r, h, ρ => by
      dsimp only [OnlyNonRevDhEnvKg]
      cases e.eval ρ with
      | inl a => exact onlyNonRevDhEnvKg_of_noKi l h.1 (.cons a ρ)
      | inr b => exact onlyNonRevDhEnvKg_of_noKi r h.2 (.cons b ρ)
  | _, _, .iter _ _ _, h, _ | _, _, .findM _ _ _, h, _ | _, _, .anyM _ _ _, h, _
  | _, _, .mapM _ _ _, h, _ | _, _, .consumeFirstM _ _ _ _, h, _ | _, _, .foldM _ _ _ _, h, _ =>
      False.elim h

private theorem noKi_smDispatch_kg (S : Setup) (ℓ : ℕ) :
    NoKiQueryCompKg (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT) := by
  unfold cliAdapterSmDispatchKeygen cliAdapterTrArmKeygen cliAdapterChArmKeygen
    cliAdapterDlArmKeygen cliAdapterIjArmKeygen adapterCrArm cliQuery
  simp only [NoKiQueryCompKg, ne_eq, reduceCtorEq, not_false_eq_true, and_self]

private theorem onlyNonRevDhEnvKg_caseSum {S : Setup} {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))} {a b t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.sum a b))
    (l : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (a :: Γ) t)
    (r : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (b :: Γ) t)
    (ρ : Env Γ) :
    OnlyNonRevDhEnvKg (.caseSum e l r) ρ =
      match e.eval ρ with | .inl x => OnlyNonRevDhEnvKg l (.cons x ρ) | .inr y => OnlyNonRevDhEnvKg r (.cons y ρ) := rfl

private theorem onlyNonRevDhEnvKg_ite {S : Setup} {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .bool)
    (c d : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t)
    (ρ : Env Γ) :
    OnlyNonRevDhEnvKg (.ite b c d) ρ =
      if b.eval ρ then OnlyNonRevDhEnvKg c ρ else OnlyNonRevDhEnvKg d ρ := rfl

private theorem onlyNonRevDhEnvKg_cliAdapterHop1KeygenHandle (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (sE2e : (cliAdapterKeygenStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain)
    (hneRev : gq ≠ .inl (.inl .revealDhSecrets)) :
    OnlyNonRevDhEnvKg (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons sE2e (.cons ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) .nil)) := by
  let qE2e := (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)
  change OnlyNonRevDhEnvKg (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
    (.cons sE2e (.cons qE2e .nil))
  have hEval0 : ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (x : t.denote) (ρ : Env Γ),
      (Expr.v0 (O := e2eAdapterOps ℓ x25519DecT x25519EncT) (Γ := Γ)).eval (.cons x ρ) = x :=
    fun _ _ => rfl
  dsimp only [cliAdapterHop1KeygenHandle]
  rw [onlyNonRevDhEnvKg_caseSum]
  have hEvalV1 : (Expr.var (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
      (Γ := [cliAdapterKeygenStateTy S ℓ, (e2eAdapterCodec S ℓ bhCtlUnStart).Q])
      (.succ .zero)).eval (.cons sE2e (.cons qE2e .nil)) = qE2e := rfl
  rw [hEvalV1]
  rcases gq with (kq | cq) | ⟨i, sq⟩
  · have hneKq : kq ≠ .revealDhSecrets := fun h => hneRev (by subst h; rfl)
    have hDownNe : translateKeyIndQDownPure kq ≠ .revealDhSecrets := by
      cases kq <;> first | exact absurd rfl hneKq | (intro h; cases h)
    have hqE2e : qE2e = Sum.inl (Sum.inl (keyIndQenc (S := S) kq)) := rfl
    rw [hqE2e]; dsimp only
    dsimp only [cliAdapterKiOrCtlArmHop1Keygen]
    rw [onlyNonRevDhEnvKg_caseSum, hEval0]; dsimp only
    rw [onlyNonRevDhEnvKg_ite]
    split_ifs
    · dsimp only [OnlyNonRevDhEnvKg, cliQuery]
      rw [hEval0, keyIndQdec_keyIndQenc]
      exact ⟨hneKq, fun _ => trivial⟩
    · rw [onlyNonRevDhEnvKg_ite]
      split_ifs
      · trivial
      · rw [onlyNonRevDhEnvKg_caseSum, hEval0]
        cases hkq : keyIndQenc (S := S) (ℓ := ℓ) kq with
        | inl u =>
            dsimp only [OnlyNonRevDhEnvKg, cliQuery]
            refine ⟨(by dsimp only [Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get]; intro h; cases h), fun a => ?_⟩
            rcases a with _ | (_ | _)
            · trivial
            · exact ⟨trivial, fun _ => trivial⟩
            · trivial
        | inr tail =>
            dsimp only [OnlyNonRevDhEnvKg, cliQuery]
            refine ⟨?_, fun _ => trivial⟩
            rw [eval_translateKeyIndQDownExpr_kg (.inr .v0) _ kq
              (by dsimp only [Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get]; exact hkq.symm)]
            exact hDownNe
  · have hqE2e : qE2e = Sum.inl (Sum.inr (CryptoVerification.E2E.Costed.sidV (bhCtlUnStart cq))) := rfl
    rw [hqE2e]; dsimp only
    dsimp only [cliAdapterKiOrCtlArmHop1Keygen]
    rw [onlyNonRevDhEnvKg_caseSum, hEval0]; dsimp only
    exact onlyNonRevDhEnvKg_of_noKi _ (by unfold cliQuery; simp only [NoKiQueryCompKg, ne_eq, reduceCtorEq, not_false_eq_true, and_self]) _
  · have hqE2e : qE2e = Sum.inr (min i (2 ^ (w - 2)), smQenc sq) := rfl
    rw [hqE2e]; dsimp only
    rw [onlyNonRevDhEnvKg_ite]
    split_ifs
    · exact onlyNonRevDhEnvKg_of_noKi _ (noKi_smDispatch_kg S ℓ) _
    · trivial

private theorem pSatKg_handle_noBad_wireQDom_of (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    {σ : Ty (atomicSig ℓ X25519Pt)}
    {handleC : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      [σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R σ)}
    (hσ : σ = hop1KeygenSatStateTy S ℓ)
    (hHandle : handleC = Eq.rec (motive := fun τ _ =>
      Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
        [τ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q]
        (.prod (e2eBhAdapterCodecSat S ℓ X25519Pt w).R τ))
      (fullLiftC S ℓ w hw0
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) hσ.symm)
    (s : σ.denote) (gq : (BhCliGA S ℓ).Domain)
    (hneRev : gq ≠ .inl (.inl .revealDhSecrets)) :
    WireQDom (adapterCompileIfaceR S ℓ w hw0) A
      (fun g x => isBadInnerHop1QKg ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false)
      (wireEval handleC (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) := by
  cases hσ
  rw [hHandle]
  let sE2e := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
  let qE2e := (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)
  have hEnv : mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
      (Γ := [cliAdapterKeygenStateTy S ℓ, (e2eAdapterCodec S ℓ bhCtlUnStart).Q])
      (.cons sE2e (.cons qE2e .nil)) =
      Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil) := by
    dsimp only [mapEnv]; congr 1
    · exact toAtomicVal_ofAtomicVal ℓ X25519Pt _ s
    · congr 1; exact (qenc_sat_eq_toAtomicVal S ℓ w gq).symm
  rw [← hEnv]
  refine (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A
    (fun g x => isBadInnerHop1QKg ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.1
    (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.1 _).2 ?_
  exact wireQDom_of_onlyNonRevDhEnvKg hw0 A _ _
    (onlyNonRevDhEnvKg_cliAdapterHop1KeygenHandle S ℓ b qStart w sE2e gq hneRev)

section
attribute [local irreducible] wireEval

private theorem pSatKg_handle_noBad_wireQDom (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote) (gq : (BhCliGA S ℓ).Domain)
    (hneRev : gq ≠ .inl (.inl .revealDhSecrets)) :
    WireQDom (adapterCompileIfaceR S ℓ w hw0) A
      (fun g x => isBadInnerHop1QKg ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) = false)
      (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) :=
  pSatKg_handle_noBad_wireQDom_of S ℓ b qStart w hw0 A
    (σ := (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ)
    (handleC := (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle)
    rfl (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w hw0) s gq hneRev

end

private theorem simulateQ_wireComp_eq_of_wireQDom_kg
    {S : Sig} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {J : Iface S (unifSpec + W)} {A : AnsPred J}
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) W) {honestH : (q : W.Domain) → W.Range q → Prop}
    {impl₁ : QueryImpl (unifSpec + W) (OracleComp (unifSpec + specHonest W honestH))}
    (hInl : ∀ u, impl₁ (.inl u) = restrictHonest honestH (.inl u)) (Q : W.Domain → Prop)
    (hInr : ∀ q, Q q → impl₁ (.inr q) = restrictHonest honestH (.inr q))
    (hHonA : ∀ g x a, Q (eW.toQ ⟨g, x⟩) → honestH (eW.toQ ⟨g, x⟩) a → A g x (eW.ansBack ⟨g, x⟩ a))
    {α : Type} (oa : OracleComp (unifSpec + wireSpec J) α)
    (hWD : WireQDom J A (fun g x => Q (eW.toQ ⟨g, x⟩)) oa) :
    simulateQ (impl₁ ∘ₛ eW.impl) oa = simulateQ (restrictHonest honestH ∘ₛ eW.impl) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      rcases q with u | ⟨g, x⟩
      · simp only [simulateQ_bind, simulateQ_liftQ_kg, QueryImpl.compose, eW.impl_inl,
          simulateQ_spec_q_kg, hInl]
        exact bind_congr fun v => ih v (hWD v)
      · obtain ⟨hQ, hCont⟩ := hWD
        have hEqQ : (impl₁ ∘ₛ eW.impl) (.inr ⟨g, x⟩) = (restrictHonest honestH ∘ₛ eW.impl) (.inr ⟨g, x⟩) := by
          simp only [QueryImpl.compose, eW.impl_inr, simulateQ_map, simulateQ_spec_q_kg, hInr _ hQ]
        simp only [simulateQ_bind, simulateQ_liftQ_kg]
        rw [hEqQ]
        simp only [QueryImpl.compose, eW.impl_inr, simulateQ_map, simulateQ_spec_q_kg, restrictHonest]
        simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
        exact bind_congr fun ⟨a, ha⟩ => ih _ (hCont _ (hHonA g x a hQ ha))

private theorem pSatKg_init_castImpl_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    {honestH : (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) → (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop}
    {impl₁ : QueryImpl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) honestH))}
    (hInl : ∀ u, impl₁ (.inl u) = restrictHonest honestH (.inl u))
    (hInr : ∀ q, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      impl₁ (.inr q) = restrictHonest honestH (.inr q))
    (hHonA : ∀ g x a, (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
        (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      honestH ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) a →
      A g x ((adapterWireIsoR S ℓ w hw0).ansBack ⟨g, x⟩ a)) :
    simulateQ (impl₁ ∘ₛ (adapterWireIsoR S ℓ w hw0).impl)
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).init (.cons () .nil)) =
      simulateQ (restrictHonest honestH ∘ₛ (adapterWireIsoR S ℓ w hw0).impl)
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).init (.cons () .nil)) := by
  have hWD : WireQDom (adapterCompileIfaceR S ℓ w hw0) A
      (fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
        (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
      (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).init (.cons () .nil)) := by
    have hσ := pSatKeygen_σ_eq S ℓ b qStart w hw0
    have hI := pSatKeygen_init_eq_fullLiftC S ℓ b qStart w hw0
    have hT : ∀ {σ₀ : Ty (atomicSig ℓ X25519Pt)} (hσ' : σ₀ = hop1KeygenSatStateTy S ℓ)
        (c₀ : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) [.unit] (.prod .unit σ₀))
        (hc' : HEq c₀ (fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init)),
        WireQDom (adapterCompileIfaceR S ℓ w hw0) A
          (fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
            (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
          (wireEval c₀ (.cons () .nil)) := by
      intro σ₀ hσ' c₀ hc'; subst hσ'; cases hc'
      have hEnv : mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
          (Γ := [.unit]) (.cons () .nil) = .cons () .nil := rfl
      rw [← hEnv]
      exact (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A
        (fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
          (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init
        (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).1
        (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).1 _).2 trivial
    exact hT hσ _ (heq_of_eq hI)
  exact simulateQ_wireComp_eq_of_wireQDom_kg (adapterWireIsoR S ℓ w hw0) hInl _ hInr hHonA _ hWD

private theorem pSatKg_finish_castImpl_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    {honestH : (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) → (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop}
    {impl₁ : QueryImpl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) honestH))}
    (hInl : ∀ u, impl₁ (.inl u) = restrictHonest honestH (.inl u))
    (hInr : ∀ q, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      impl₁ (.inr q) = restrictHonest honestH (.inr q))
    (hHonA : ∀ g x a, (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
        (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      honestH ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) a →
      A g x ((adapterWireIsoR S ℓ w hw0).ansBack ⟨g, x⟩ a))
    (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote) (bOut : Bool) :
    simulateQ (impl₁ ∘ₛ (adapterWireIsoR S ℓ w hw0).impl)
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).finish (.cons s (.cons bOut .nil))) =
      simulateQ (restrictHonest honestH ∘ₛ (adapterWireIsoR S ℓ w hw0).impl)
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).finish (.cons s (.cons bOut .nil))) := by
  have hWD : WireQDom (adapterCompileIfaceR S ℓ w hw0) A
      (fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
        (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
      (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).finish (.cons s (.cons bOut .nil))) := by
    have hσ := pSatKeygen_σ_eq S ℓ b qStart w hw0
    have hF := pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w hw0
    let sE2e := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s
    have hEnv : mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
        (Γ := [cliAdapterKeygenStateTy S ℓ, .bool]) (.cons sE2e (.cons bOut .nil)) =
        Env.cons s (.cons bOut .nil) := by
      dsimp only [mapEnv]; congr 1; exact toAtomicVal_ofAtomicVal ℓ X25519Pt _ s
    have hT : ∀ {σ₀ : Ty (atomicSig ℓ X25519Pt)} (hσ' : σ₀ = hop1KeygenSatStateTy S ℓ)
        (c₀ : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) [σ₀, .bool] .bool)
        (hc' : HEq c₀ (fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish))
        (ρ₀ : Env [σ₀, .bool])
        (hρ' : HEq ρ₀ (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
          (Γ := [cliAdapterKeygenStateTy S ℓ, .bool]) (.cons sE2e (.cons bOut .nil)))),
        WireQDom (adapterCompileIfaceR S ℓ w hw0) A
          (fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
            (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
          (wireEval c₀ ρ₀) := by
      intro σ₀ hσ' c₀ hc' ρ₀ hρ'; subst hσ'; cases hc'; cases hρ'
      exact (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A
        (fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
          (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish
        (simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart).2.2
        (compOps_cliAdapterHop1KeygenProg S ℓ b qStart).2.2 _).2 trivial
    exact hT hσ _ (heq_of_eq hF) _ (heq_of_eq hEnv.symm)
  exact simulateQ_wireComp_eq_of_wireQDom_kg (adapterWireIsoR S ℓ w hw0) hInl _ hInr hHonA _ hWD

section
attribute [local irreducible] cliAdapterHop1KeygenPureSat

private theorem pSatKg_handle_castImpl_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    {honestH : (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) → (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q → Prop}
    {impl₁ : QueryImpl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) honestH))}
    (hInl : ∀ u, impl₁ (.inl u) = restrictHonest honestH (.inl u))
    (hInr : ∀ q, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      impl₁ (.inr q) = restrictHonest honestH (.inr q))
    (hHonA : ∀ g x a, (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
        (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) →
      honestH ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) a →
      A g x ((adapterWireIsoR S ℓ w hw0).ansBack ⟨g, x⟩ a))
    (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote) (gq : (BhCliGA S ℓ).Domain)
    (hneRev : gq ≠ .inl (.inl .revealDhSecrets)) :
    simulateQ (impl₁ ∘ₛ (adapterWireIsoR S ℓ w hw0).impl)
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) =
      simulateQ (restrictHonest honestH ∘ₛ (adapterWireIsoR S ℓ w hw0).impl)
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) :=
  simulateQ_wireComp_eq_of_wireQDom_kg (adapterWireIsoR S ℓ w hw0) hInl _ hInr hHonA _
    (wireQDom_mono (adapterCompileIfaceR S ℓ w hw0)
      (Q₂ := fun g x => (adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩ ≠
        (.inr (.inl (.inl .revealDhSecrets)) : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain))
      (fun _ _ hF hEq => by rw [hEq] at hF; simp [isBadInnerHop1QKg] at hF)
      (pSatKg_handle_noBad_wireQDom S ℓ b qStart w hw0 A s gq hneRev))

end

private def hndlKgCastImpl (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    QueryImpl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ) (hndlHop1HonestW w S ℓ b qStart))) where
  toFun
  | .inl u => query (spec := unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (hndlHop1HonestW w S ℓ b qStart)) (.inl u)
  | .inr (.inr (.inl (.inl .revealDhSecrets))) => pure KeyIndResponse.noneResp
  | .inr q' => Subtype.val <$> query (spec := unifSpec + specHonest (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (hndlHop1HonestW w S ℓ b qStart)) (.inr q')

private theorem hndlKgCastImpl_props (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let eW := adapterWireIsoR S ℓ w hw0
    let honestH := hndlHop1HonestW w S ℓ b qStart
    let castImpl := hndlKgCastImpl w S ℓ b qStart
    (∀ q a, honestH q a → ShortAnsAt W ansW q a) ∧
    AnswersIn (castImpl ∘ₛ eW.impl) qcSpec.A ∧
    (∀ q : W.Domain, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : W.Domain) →
      castImpl (.inr q) = restrictHonest honestH (.inr q)) ∧
    (∀ g x a, eW.toQ ⟨g, x⟩ ≠ (.inr (.inl (.inl .revealDhSecrets)) : W.Domain) →
      honestH (eW.toQ ⟨g, x⟩) a → qcSpec.A g x (eW.ansBack ⟨g, x⟩ a)) := by
  intro W ansW hw0 qcSpec eW honestH castImpl
  have hSubQ : ∀ (q : W.Domain) (a : W.Range q),
      a ∈ support (Subtype.val <$> (query (spec := unifSpec + specHonest W honestH) (.inr q) :
        OracleComp (unifSpec + specHonest W honestH) _)) → honestH q a := by
    intro q a ha; rw [support_map, Set.mem_image] at ha
    obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha; exact ha'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (mp | bq) a ha
    · exact (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart) mp a).2 ha
    · exact (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart) bq a).2 ha.1
  · intro g x y hy
    have h1 : (castImpl ∘ₛ eW.impl) (.inr ⟨g, x⟩) = eW.ansBack ⟨g, x⟩ <$> castImpl (.inr (eW.toQ ⟨g, x⟩)) := by
      simp only [QueryImpl.compose, eW.impl_inr, simulateQ_map, simulateQ_spec_q_kg]
    rw [h1, support_map, Set.mem_image] at hy; obtain ⟨a, ha, rfl⟩ := hy
    apply qcSpec.honest_to_A g x a; revert a ha
    rcases hq : eW.toQ ⟨g, x⟩ with mp | ((kq | cq) | sm)
    · exact fun a ha => hSubQ (.inl mp) a ha
    · cases kq with
      | revealDhSecrets =>
          intro a ha
          simp only [castImpl, hndlKgCastImpl, support_pure, Set.mem_singleton_iff] at ha
          subst ha; exact bhDfltWF_short_and_wf w S ℓ (.inl (.inl .revealDhSecrets))
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
      | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
      | roQuery _ | revealSessionKey _ | registerKey _ | revealSpkSk _ _ =>
          exact fun a ha => hSubQ _ a ha
    · exact fun a ha => hSubQ _ a ha
    · exact fun a ha => hSubQ _ a ha
  · intro q hNe; rcases q with _ | ((kq | _) | _)
    · rfl
    · cases kq with | revealDhSecrets => exact absurd rfl hNe | _ => rfl
    · rfl
    · rfl
  · intro g x a hNe ha; apply qcSpec.honest_to_A g x a; revert a ha
    rcases hq : eW.toQ ⟨g, x⟩ with _ | bq
    · exact fun _ ha => ha
    · intro _ ha
      have hEq := hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart (fun hb => hNe (hq.trans (congrArg Sum.inr hb)))
      exact ⟨by simpa [ShortAnsAt, hEq] using ha.1, ha.2⟩

private theorem hndlKg_castImpl_eq_restrictHonest (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) {α : Type} (oa : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α)
    (hQ : IsQueryBoundP (simulateQ (restrictHonest (hop1HonestW w S ℓ)) oa)
      (isBadSum (W := MPrimGA ℓ X25519Pt + BhGA S ℓ) (fun q => isBadInnerHop1QKg q = true)) 0) :
    simulateQ (hndlKgCastImpl w S ℓ b qStart) oa =
      simulateQ (restrictHonest (hndlHop1HonestW w S ℓ b qStart)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      rcases q with _ | q'
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, restrictHonest, hndlKgCastImpl] at hQ ⊢
        rw [isQueryBoundP_query_bind_iff] at hQ; exact bind_congr fun a => ih a (hQ.2 a)
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          restrictHonest, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind] at hQ
        rw [isQueryBoundP_query_bind_iff] at hQ
        have hNotBad : isBadInnerHop1QKg q' ≠ true := hQ.1.resolve_right (by omega)
        have hCastQ : hndlKgCastImpl w S ℓ b qStart (.inr q') =
            restrictHonest (hndlHop1HonestW w S ℓ b qStart) (.inr q') := by
          rcases q' with _ | ((kq | _) | _)
          · rfl
          · cases kq with | revealDhSecrets => exact absurd rfl hNotBad | _ => rfl
          · rfl
          · rfl
        have hHonEq : ∀ a, hndlHop1HonestW w S ℓ b qStart q' a → hop1HonestW w S ℓ q' a := by
          intro a ha
          rcases q' with _ | bq
          · exact ha
          · have hne' : bq ≠ .inl (.inl .revealDhSecrets) := fun h => hNotBad (by subst h; rfl)
            have hEq := hndlBhAnsBudget_eq_tight_of_ne S ℓ b qStart hne'
            exact ⟨by simpa [ShortAnsAt, hEq] using ha.1, ha.2⟩
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          hCastQ, restrictHonest, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
        exact bind_congr fun ⟨a, ha⟩ => by
          have hNext := hQ.2 ⟨a, hHonEq a ha⟩
          simp only [isBadSum, hNotBad] at hNext; exact ih a hNext

private theorem ramRunHaltsAt_mono_post_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, memOK snap.touched → post₁ out snap → post₂ out snap) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S ansW memOK post₁ fuel c →
      ramRunHaltsAt W w p T Q S ansW memOK post₂ fuel c
  | 0, _, h => False.elim h
  | _ + 1, _, ⟨h1, h2, h3, h4, h5, hNext⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hN := hNext st hst
        cases st with
        | fault => exact hN
        | halt out _ => exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hImp out _ hN.2.2.2.1 hN.2.2.2.2⟩
        | next _ => exact ramRunHaltsAt_mono_post_kg hImp hN⟩

private theorem ramLoad_eq_some_props_kg {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c : RAMCfg r}
    (hL : ramLoad w snap bs = some c) :
    Fits w bs.length ∧ Fits w ((packBits w bs).length + 1) ∧
    c.pc = 0 ∧ c.time = 0 ∧ c.queries = 0 ∧ c.data.regs = snap.data.regs ∧
    c.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) ∧
    c.touched = snap.touched ∪ Finset.range ((packBits w bs).length + 1) := by
  dsimp only [ramLoad] at hL; split_ifs at hL with hF; cases hL
  exact ⟨hF.1, hF.2, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mem_supportAnsAt_pure_eq_kg {ι α : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {a b : α} (h : a ∈ supportAnsAt (spec := W) ansW (pure b)) : a = b := by
  simpa [supportAnsAt] using h

private theorem ramRunHaltsAt_preserves_mem_ge_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w B T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      (∀ a, B ≤ a → c.data.mem a = 0) →
      ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < B) post fuel c →
      ramRunHaltsAt W w p T Q S ansW (fun t => ∀ a ∈ t, a < B)
        (fun out snap => post out snap ∧ ∀ a, B ≤ a → snap.data.mem a = 0) fuel c
  | 0, _, _, h => False.elim h
  | fuel + 1, c, hMem0, ⟨ht, hq, hs, hm, hPre, hNext⟩ => by
      have hNotFault : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T p c) := fun hf => hNext .fault hf
      have hStepMem : ∀ st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c),
          match st with | .fault => False | .halt _ c' | .next c' => ∀ a, B ≤ a → c'.data.mem a = 0 := by
        intro st hst
        have hN := hNext st hst
        have hMemT : ∀ c', st = .next c' → ∀ x ∈ c'.touched, x < B := fun c' heq => by
          subst heq; cases fuel with | zero => exact False.elim hN | succ _ => exact hN.2.2.2.1
        cases hp : p[c.pc]? with
        | none => exfalso; apply hNotFault; simp [ramStepWithin, hp, supportAnsAt]
        | some ins =>
            have hPreT : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T := by
              by_contra hOver; apply hNotFault; simp [ramStepWithin, hp, hOver, supportAnsAt]
            have hStepB : ∀ s ∈ supportAnsAt (spec := W) ansW (ramStep w RAMMacros.none p c),
                match s with
                | .fault => True
                | .halt _ c' => ∀ a, B ≤ a → c'.data.mem a = 0
                | .next c' => (∀ x ∈ c'.touched, x < B) → ∀ a, B ≤ a → c'.data.mem a = 0 := by
              intro s hs
              cases ins with
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | jump _ | branch _ _ | halt _ _ =>
                  simp only [ramStep, hp] at hs
                  try split_ifs at hs
                  all_goals (
                    have hEq := mem_supportAnsAt_pure_eq_kg hs
                    subst hEq
                    first | exact trivial | exact hMem0 | exact fun _ => hMem0)
              | store addr src =>
                  simp only [ramStep, hp] at hs
                  have hEq := mem_supportAnsAt_pure_eq_kg hs; subst hEq
                  intro hT a ha
                  have hAddrLt : c.data.regs addr < B := hT _ (Finset.mem_insert_self _ _)
                  simp only [Function.update_of_ne (show a ≠ c.data.regs addr by omega)]; exact hMem0 a ha
              | rand d hi =>
                  simp only [ramStep, hp, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hs
                  obtain ⟨_, _, hs⟩ := hs; split_ifs at hs <;>
                    (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs; subst hs)
                  · exact fun _ => hMem0
                  · exact trivial
              | query ptr len out outLen =>
                  simp only [ramStep, hp] at hs; split_ifs at hs
                  · cases hDec : BitCodec.decode (α := W.Domain)
                        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                    | none =>
                        rw [hDec] at hs; have hEq := mem_supportAnsAt_pure_eq_kg hs; subst hEq; exact trivial
                    | some qPair =>
                        rcases qPair with ⟨q0, rest⟩
                        simp only [hDec, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hs
                        obtain ⟨ans, _, hs⟩ := hs; split_ifs at hs <;>
                          (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hs; subst hs)
                        · intro hT a ha
                          have hNotIn : ¬ (c.data.regs out ≤ a ∧
                              a < c.data.regs out + (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length) :=
                            fun ⟨h1, h2⟩ => absurd (hT a (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h1, h2⟩))) (by omega)
                          dsimp only [RAMData.set]; simp only [writeWords, hNotIn, ↓reduceIte]; exact hMem0 a ha
                        · exact trivial
                  · have hEq := mem_supportAnsAt_pure_eq_kg hs; subst hEq; exact trivial
              | «macro» _ _ _ _ _ =>
                  exfalso; apply hNotFault; simp [ramStepWithin, hp, ramStep, RAMMacros.none, supportAnsAt]
            unfold ramStepWithin at hst; rw [hp] at hst; dsimp only at hst
            simp only [hPreT, ↓reduceIte, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst
            obtain ⟨s, hs, hchk⟩ := hst; have hSB := hStepB s hs
            cases s with
            | fault => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hchk; subst hchk; exact False.elim hN
            | next c' =>
                dsimp only at hchk; split_ifs at hchk <;>
                  (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hchk; subst hchk)
                · exact hSB (hMemT c' rfl)
                · exact False.elim hN
            | halt _ _ =>
                dsimp only at hchk; split_ifs at hchk <;>
                  (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hchk; subst hchk)
                · exact hSB
                · exact False.elim hN
      refine ⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩
      have hN := hNext st hst; have hM := hStepMem st hst
      cases st with
      | fault => exact hN
      | halt _ _ => exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2, hM⟩
      | next _ => exact ramRunHaltsAt_preserves_mem_ge_kg hM hN

private theorem ramRunWithin_supportAnsAt_subset_of_canon_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (hLaw : LawfulBitCodec W.Domain)
    {r w T Q S : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    (hEq : ∀ rawLen bs, qBufOK rawLen bs → ∀ q : W.Domain, BitCodec.decode bs = some (q, []) → ans₁ q = ans₂ q)
    (hCanQ : ∀ rawLen bs, qBufOK rawLen bs → ∃ q : W.Domain, bs = BitCodec.encode q) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere W w qBufOK p T ans₂ fuel c →
      ramRunHaltsAt W w p T Q S ans₂ memOK post fuel c →
      ∀ o, o ∈ supportAnsAt (spec := W) ans₂ (ramRunWithin (spec := W) w RAMMacros.none p T fuel c) →
        o ∈ supportAnsAt (spec := W) ans₁ (ramRunWithin (spec := W) w RAMMacros.none p T fuel c)
  | 0, _, _, hH, _, _ => False.elim hH
  | _ + 1, c, ⟨hCan, hCanN⟩, ⟨_, _, _, _, _, hNext⟩, o, ho => by
      have hStepSub : ∀ st, st ∈ supportAnsAt (spec := W) ans₂ (ramStepWithin (spec := W) w RAMMacros.none T p c) →
          st ∈ supportAnsAt (spec := W) ans₁ (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
        intro st hst; unfold ramStepWithin at hst ⊢
        cases hpc : p[c.pc]? with
        | none => simpa [hpc, supportAnsAt] using hst
        | some ins =>
            simp only [hpc] at hst ⊢; split_ifs at hst ⊢ with hLe
            · simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst ⊢
              obtain ⟨s, hs, hchk⟩ := hst
              refine ⟨s, ?_, ?_⟩
              · cases ins with
                | query ptr len out outLen =>
                    rw [hpc] at hCan; dsimp only [ramStep] at hs ⊢; rw [hpc] at hs ⊢; dsimp only at hs ⊢
                    split_ifs at hs ⊢
                    · have hQBuf := hCan (by dsimp only [ramInstrPreCost] at hLe; omega)
                      obtain ⟨q0, hBs⟩ := hCanQ _ _ hQBuf
                      have hDec : BitCodec.decode (α := W.Domain)
                          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q0, []) := by
                        rw [hBs]; simpa using hLaw q0 []
                      rw [hDec] at hs ⊢
                      have hAEq := hEq _ _ hQBuf q0 hDec
                      simp only [simulateQ_bind, mem_support_bind_iff] at hs ⊢
                      obtain ⟨ans, hMem, hRest⟩ := hs
                      refine ⟨ans, ?_, by split_ifs at hRest ⊢ <;> simpa using hRest⟩
                      have hQ : ∀ b, simulateQ (restrictAnsAt (spec := W) b) (query (spec := unifSpec + W) (.inr q0)) =
                          restrictAnsAt (spec := W) b (.inr q0) := fun _ => by simp [OracleSpec.query]
                      rw [hQ] at hMem ⊢; simp only [restrictAnsAt, support_map, Set.mem_image] at hMem ⊢
                      obtain ⟨⟨a, ha⟩, _, rfl⟩ := hMem
                      exact ⟨⟨a, by unfold ShortAnsAt at ha ⊢; omega⟩, by simp, rfl⟩
                    · simpa using hs
                | rand _ _ =>
                    simp only [ramStep, hpc, simulateQ_bind, mem_support_bind_iff] at hs ⊢
                    obtain ⟨v, _, hv⟩ := hs
                    exact ⟨v, by erw [simulateQ_query]; simp [restrictAnsAt], by split_ifs at hv ⊢ <;> simpa using hv⟩
                | «macro» _ _ _ _ _ => simp only [ramStep, hpc, RAMMacros.none] at hs ⊢; simpa using hs
                | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ =>
                    simp only [ramStep, hpc] at hs ⊢; try split_ifs at hs ⊢
                    all_goals simpa using hs
              · cases s with
                | fault => simpa using hchk
                | next _ | halt _ _ => dsimp only at hchk ⊢; split_ifs at hchk ⊢ <;> simpa using hchk
            · simpa [supportAnsAt] using hst
      rw [_root_.MainSecurity.ramRunWithin.eq_def] at ho ⊢; dsimp only at ho ⊢
      simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at ho ⊢
      obtain ⟨st, hst, hRest⟩ := ho
      refine ⟨st, hStepSub st hst, ?_⟩
      have hN := hNext st hst
      cases st with
      | fault => exact False.elim hN
      | halt _ _ => simpa only [simulateQ_pure, support_pure] using hRest
      | next _ => exact ramRunWithin_supportAnsAt_subset_of_canon_kg hLaw hEq hCanQ (hCanN _ hst) hN o hRest

private theorem out_head_eq_isSome_of_encEq_kg {S : Setup} {ℓ : ℕ} (i : ℕ)
    (P : _root_.CryptoGames.Party) (out : List Bool)
    (hEnc : BitCodec.encode (Sum.inr ⟨i, .inr P⟩ : (BhCliGA S ℓ).Domain) ++ out =
      BitCodec.encode (⟨.inr ⟨i, .inr P⟩,
        (adapterWire S ℓ).game.decR (.inr ⟨i, .inr P⟩) out⟩ : Σ q', (BhCliGA S ℓ).Range q')) :
    0 < out.length ∧ out.getD 0 false = ((adapterWire S ℓ).game.decR (.inr ⟨i, .inr P⟩) out).isSome := by
  let r : Option CryptoVerification.E2E.BinState := (adapterWire S ℓ).game.decR (.inr ⟨i, .inr P⟩) out
  change (true :: (BitCodec.encode i ++ (true :: BitCodec.encode P))) ++ out =
    true :: (BitCodec.encode i ++ (true :: (BitCodec.encode P ++ BitCodec.encode r))) at hEnc
  rw [List.cons_append, List.append_assoc, List.cons_append] at hEnc
  have hOut : out = BitCodec.encode r :=
    List.append_cancel_left (List.cons.inj (List.append_cancel_left (List.cons.inj hEnc).2)).2
  change 0 < out.length ∧ out.getD 0 false = r.isSome; rw [hOut]
  cases r with | none => exact ⟨by decide, rfl⟩ | some _ => exact ⟨by change 0 < (true :: _).length; simp, rfl⟩

private theorem sm_nonCorr_decR_false_kg {S : Setup} {ℓ : ℕ} (i : ℕ)
    (sq : ((_root_.CryptoGames.Party × Plain ℓ × Option (BitVec 512) ⊕
            _root_.CryptoGames.Party × Plain ℓ × Plain ℓ × Option (BitVec 512)) ⊕
          _root_.CryptoGames.Party × CryptoVerification.E2E.Bytes) ⊕
        _root_.CryptoGames.Party × CryptoVerification.E2E.Bytes) :
    (adapterWire S ℓ).game.decR (.inr ⟨i, .inl sq⟩) [false] = bhSmDefaultWithSpqr (.inl sq) ∧
    BitCodec.encode (Sum.inr ⟨i, .inl sq⟩ : (BhCliGA S ℓ).Domain) ++ [false] =
      BitCodec.encode (⟨.inr ⟨i, .inl sq⟩,
        (adapterWire S ℓ).game.decR (.inr ⟨i, .inl sq⟩) [false]⟩ : Σ q', (BhCliGA S ℓ).Range q') := by
  rcases sq with ((tr | ch) | dl) | ij
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (false :: (false :: (false :: BitCodec.encode tr)))))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (false :: (false :: (false :: (BitCodec.encode tr ++ [false]))))))
    simp only [List.cons_append, List.append_assoc]
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (false :: (false :: (true :: BitCodec.encode ch)))))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (false :: (false :: (true :: (BitCodec.encode ch ++ [false]))))))
    simp only [List.cons_append, List.append_assoc]
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (false :: (true :: BitCodec.encode dl))))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (false :: (true :: (BitCodec.encode dl ++ [false])))))
    simp only [List.cons_append, List.append_assoc]
  · refine ⟨rfl, ?_⟩
    change (true :: (BitCodec.encode i ++ (false :: (true :: BitCodec.encode ij)))) ++ [false] =
      true :: (BitCodec.encode i ++ (false :: (true :: (BitCodec.encode ij ++ [false]))))
    simp only [List.cons_append, List.append_assoc]

private theorem stepFuel_add_k_le_kg {w : ℕ} {S : Setup} {ℓ : ℕ} (tS k0 k1 d0 d1 : ℕ)
    (hd : d1 ≤ d0) (gq : (BhCliGA S ℓ).Domain) :
    stepFuel w tS [k0, k1] (adapterWire S ℓ).game gq + (if bhQueryKind gq = 0 then d0 else d1) ≤
      stepFuel w (tS + d0) [k0 + d0, k1 + d1] (adapterWire S ℓ).game gq := by
  unfold stepFuel; rw [show (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val from rfl]
  generalize bhQueryKind gq = k; fin_cases k
  · change min tS ([k0, k1].getD 0 tS + _) + (if (0 : Fin 2) = 0 then d0 else d1) ≤
      min (tS + d0) ([k0 + d0, k1 + d1].getD 0 (tS + d0) + _)
    rw [getD_two_zero_kg, getD_two_zero_kg]; simp only [↓reduceIte]; omega
  · change min tS ([k0, k1].getD 1 tS + _) + (if (1 : Fin 2) = 0 then d0 else d1) ≤
      min (tS + d0) ([k0 + d0, k1 + d1].getD 1 (tS + d0) + _)
    rw [getD_two_one_kg, getD_two_one_kg]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; omega

private theorem isQueryBoundP_zero_ramRunWithin_of_evalRAMPhase_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) {P : (q : W.Domain) → W.Range q → Prop}
    {bad : W.Domain → Prop} [DecidablePred bad]
    (hQ : IsQueryBoundP (simulateQ (restrictHonest (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs)) (isBadSum (W := W) bad) 0) :
    IsQueryBoundP (simulateQ (restrictHonest (spec := W) P)
        (ramRunWithin (spec := W) w RAMMacros.none p T T c₀)) (isBadSum (W := W) bad) 0 := by
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase at hQ; rw [hLoad, simulateQ_bind] at hQ
  have hLeft : ∀ {ι' : Type} {T' : OracleSpec ι'} {α β : Type}
      (M : OracleComp T' α) (N : α → OracleComp T' β) (q : ι' → Prop) [DecidablePred q] {b : ℕ},
      IsQueryBoundP (M >>= N) q b → IsQueryBoundP M q b := by
    intro _ _ _ _ M N q _
    induction M using OracleComp.inductionOn with
    | pure _ => intro _ _; exact isQueryBoundP_pure _ _ _
    | query_bind _ _ ih =>
        intro _ h; rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
        rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun u => ih u (h.2 u)⟩
  exact hLeft _ _ _ hQ

private theorem ramStepWithin_nonQuery_eq_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {ins : RAMInstr r}
    (hp : p[c.pc]? = some ins) (hPre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T)
    (hNotQ : ∀ a b d e, ins ≠ .query a b d e) (hNotR : ∀ d s, ins ≠ .rand d s)
    (hNotM : ∀ a b d e f, ins ≠ .macro a b d e f) :
    ∃ st, ramStepWithin (spec := W) w RAMMacros.none T p c = pure st ∧
      (∀ c', st = .next c' → c'.queries = c.queries) := by
  cases ins with
  | query _ _ _ _ => exact absurd rfl (hNotQ _ _ _ _)
  | rand _ _ => exact absurd rfl (hNotR _ _)
  | «macro» _ _ _ _ _ => exact absurd rfl (hNotM _ _ _ _ _)
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ =>
      simp only [ramStepWithin, hp, hPre, ↓reduceIte, ramStep, pure_bind]
      split_ifs
      all_goals (try simp only [pure_bind])
      all_goals (try split_ifs)
      all_goals exact ⟨_, rfl, by simp⟩

private theorem ramRunWithin_zeroRemQueries_impl_eq_kg {ι ι' : Type} {W : OracleSpec ι}
    {Tgt : OracleSpec ι'} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {impl₁ impl₂ : QueryImpl (unifSpec + W) (OracleComp Tgt)}
    (hInl : ∀ u, impl₁ (.inl u) = impl₂ (.inl u))
    {r' w T' Q' S' : ℕ} {p' : RAMProgram r'} {ansW : W.Domain → ℕ}
    {memOK' : Finset ℕ → Prop} {post' : List Bool → RAMSnapshot r' → Prop} :
    ∀ (fuel : ℕ) (c' : RAMCfg r'), c'.queries = Q' →
      ramRunHaltsAt W w p' T' Q' S' ansW memOK' post' fuel c' →
      simulateQ impl₁ (ramRunWithin (spec := W) w RAMMacros.none p' T' fuel c') =
        simulateQ impl₂ (ramRunWithin (spec := W) w RAMMacros.none p' T' fuel c')
  | 0, _, _, h => False.elim h
  | fuel + 1, c', hqEq, ⟨_, _, _, _, hPre, hNext⟩ => by
      have hNF : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T' p' c') := fun hf => hNext .fault hf
      cases hp : p'[c'.pc]? with
      | none => exfalso; apply hNF; simp [ramStepWithin, hp, supportAnsAt]
      | some ins =>
          have hPreT : c'.time + ramInstrPreCost w RAMMacros.none ins c'.data.regs ≤ T' := by
            by_contra hOver; apply hNF; simp [ramStepWithin, hp, hOver, supportAnsAt]
          cases ins with
          | query _ _ _ _ => unfold _root_.MainSecurity.ramQueryPreOK at hPre; rw [hp] at hPre; omega
          | «macro» _ _ _ _ _ => exfalso; apply hNF; simp [ramStepWithin, hp, ramStep, RAMMacros.none, supportAnsAt]
          | rand _ _ =>
              simp only [ramRunWithin, ramStepWithin, hp, hPreT, ↓reduceIte, ramStep, bind_assoc,
                pure_bind, simulateQ_bind, simulateQ_spec_q_kg, hInl]
              refine bind_congr fun v => ?_
              split_ifs with hF
              · dsimp only; split_ifs with hT'
                · refine ramRunWithin_zeroRemQueries_impl_eq_kg hInl fuel _ hqEq (hNext (.next _) ?_)
                  simp only [supportAnsAt, ramStepWithin, hp, hPreT, ↓reduceIte, ramStep,
                    bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_q_kg, restrictAnsAt,
                    mem_support_bind_iff]
                  exact ⟨v, by simp, by simp [hF, hT']⟩
                · simp
              · simp
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ =>
              obtain ⟨st, hSt, hQSt⟩ := ramStepWithin_nonQuery_eq_kg (W := W) hp hPreT
                (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ _ _ _ h; cases h)
              rw [ramRunWithin, hSt, pure_bind]
              have hMem : st ∈ supportAnsAt (spec := W) ansW
                  (ramStepWithin (spec := W) w RAMMacros.none T' p' c') := by rw [hSt]; simp [supportAnsAt]
              cases st with
              | fault => exact False.elim (hNext .fault hMem)
              | halt _ _ => simp
              | next c'' => exact ramRunWithin_zeroRemQueries_impl_eq_kg hInl fuel c'' ((hQSt c'' rfl).trans hqEq) (hNext _ hMem)

private theorem optionT_map_lift_kg {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (f : α → β) (x : m α) :
    f <$> (OptionT.lift x : OptionT m α) = OptionT.lift (f <$> x) := by
  apply OptionT.ext
  simp only [map_eq_bind_pure_comp, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
    Option.elimM, Option.elim, Function.comp, bind_assoc, pure_bind]

private theorem coup_with_both_supp_kg {ι : Type} {T : OracleSpec ι} {α β : Type}
    {R : α → β → Prop} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {X : OracleComp T α} {Y : OracleComp T β}
    (hC : Coup R (OptionT.lift X) (OptionT.lift Y))
    (hQ₁ : ∀ a ∈ support X, Q₁ a) (hQ₂ : ∀ b ∈ support Y, Q₂ b) :
    Coup (fun a b => R a b ∧ Q₁ a ∧ Q₂ b) (OptionT.lift X) (OptionT.lift Y) := by
  obtain ⟨J', h1, h2, hR⟩ := hC
  refine ⟨J', h1, h2, fun p hp => ⟨hR p hp, ?_, ?_⟩⟩
  · have hm : some p.1 ∈ support (OptionT.lift X).run := by
      rw [← h1, OptionT.run_map, support_map]; exact Set.mem_image_of_mem _ hp
    rw [OptionT.run_lift, mem_support_bind_iff] at hm
    obtain ⟨a, ha, hEq⟩ := hm
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hEq
    exact hEq ▸ hQ₁ a ha
  · have hm : some p.2 ∈ support (OptionT.lift Y).run := by
      rw [← h2, OptionT.run_map, support_map]; exact Set.mem_image_of_mem _ hp
    rw [OptionT.run_lift, mem_support_bind_iff] at hm
    obtain ⟨b, hb, hEq⟩ := hm
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hEq
    exact hEq ▸ hQ₂ b hb

private theorem ramPhaseHaltsStepAt_support_restrictHonest_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestH : (q : W.Domain) → W.Range q → Prop}
    (hHonSub : ∀ q a, honestH q a → ShortAnsAt W ansW q a)
    {r' w T' Q' S' : ℕ} {p' : RAMProgram r'} {memOK' : Finset ℕ → Prop}
    {post' : List Bool → RAMSnapshot r' → Prop} {snap' : RAMSnapshot r'} {bs' : List Bool}
    (hPhase : RAMPhaseHaltsStepAt W w p' T' Q' S' ansW memOK' post' snap' bs') :
    ∀ z ∈ support (simulateQ (restrictHonest honestH)
      (evalRAMPhase (spec := W) w RAMMacros.none p' T' snap' bs')),
      memOK' z.2.touched ∧ post' z.1 z.2 := by
  obtain ⟨c0, hLoad0, hRun0⟩ := hPhase
  have hSub : ∀ {α : Type} (oa : OracleComp (unifSpec + W) α) (x : α),
      x ∈ support (simulateQ (restrictHonest honestH) oa) → x ∈ supportAnsAt (spec := W) ansW oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ hx; simpa [supportAnsAt] using hx
    | query_bind q _ ih =>
        intro x hx
        rcases q with u | q'
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, restrictHonest, mem_support_bind_iff, supportAnsAt, restrictAnsAt] at hx ⊢
          obtain ⟨v, _, hx⟩ := hx; exact ⟨v, by simp, ih v x hx⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            restrictHonest, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind,
            mem_support_bind_iff, supportAnsAt, restrictAnsAt] at hx ⊢
          obtain ⟨⟨a, ha⟩, _, hx⟩ := hx
          exact ⟨⟨a, hHonSub q' a ha⟩, by simp, ih a x hx⟩
  have hAux : ∀ (fuel : ℕ) {c : RAMCfg r'},
      ramRunHaltsAt W w p' T' Q' S' ansW memOK' post' fuel c →
      ∀ o ∈ support (simulateQ (restrictHonest honestH) (ramRunWithin w RAMMacros.none p' T' fuel c)),
        ∃ out cEnd, o = some (out, cEnd) ∧ memOK' cEnd.touched ∧ post' out ⟨cEnd.data, cEnd.touched⟩ := by
    intro fuel
    induction fuel with
    | zero => intro _ h; exact False.elim h
    | succ fuel ih =>
        intro c ⟨_, _, _, _, _, hNext⟩ o ho
        rw [_root_.MainSecurity.ramRunWithin.eq_def] at ho
        simp only [simulateQ_bind, mem_support_bind_iff] at ho
        obtain ⟨st, hst, ho⟩ := ho; have hIn := hSub _ st hst
        cases st with
        | fault => exact False.elim (hNext .fault hIn)
        | halt out cEnd =>
            obtain ⟨_, _, _, hm, hp⟩ := hNext (.halt out cEnd) hIn
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
            exact ⟨out, cEnd, ho, hm, hp⟩
        | next _ => exact ih (hNext (.next _) hIn) o ho
  intro z hz
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase at hz
  rw [hLoad0, simulateQ_bind, mem_support_bind_iff] at hz
  obtain ⟨o, ho, hz⟩ := hz
  obtain ⟨out, cEnd, rfl, hm, hp⟩ := hAux T' hRun0 o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz; exact ⟨hm, hp⟩

private theorem mk_ramPhaseHaltsStepAt_of_pureExec_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S steps fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ c₁ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) (e : PureExec w T S memOK p steps c₀ c₁)
    (hq : c₀.queries ≤ Q) (hRest : ramRunHaltsAt W w p T Q S ansW memOK post fuel c₁)
    (hf : steps + fuel = T) : RAMPhaseHaltsStepAt W w p T Q S ansW memOK post snap bs :=
  ⟨c₀, hLoad, hf ▸ e.ramRunHaltsAt hq hRest⟩

private theorem evalRAMPhase_eq_of_ramLoad_pureExec_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S steps fuel : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ c₁ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) (e : PureExec w T S memOK p steps c₀ c₁)
    (hf : steps + fuel = T) :
    evalRAMPhase (spec := W) w RAMMacros.none p T snap bs =
      (fun o => match o with | some p => p | none => ([], RAMSnapshot.empty r)) <$>
        ((fun o => o.map fun (out, c) => (out, (⟨c.data, c.touched⟩ : RAMSnapshot r))) <$>
          ramRunWithin (spec := W) w RAMMacros.none p T fuel c₁) := by
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase; rw [hLoad]; dsimp only
  have hRun := e.ramRunWithin (W := W) (fuel := fuel)
  rw [hf] at hRun; rw [hRun]
  simp only [map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
  exact bind_congr fun o => by cases o <;> rfl

private theorem mk_ramPhaseCanonQueriesWhere_of_pureExec_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S steps fuel : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ c₁ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) (e : PureExec w T S memOK p steps c₀ c₁)
    (hRest : ramCanonQueriesWhere W w qBufOK p T ansW fuel c₁) (hf : steps + fuel = T) :
    RAMPhaseCanonQueriesWhere W w qBufOK p T ansW snap bs := fun _ hL' => by
  cases Option.some.inj (hLoad.symm.trans hL'); exact hf ▸ e.ramCanonQueriesWhere hRest

private theorem ramCanonQueriesWhere_mono_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ} {qBuf₁ qBuf₂ : ℕ → List Bool → Prop}
    (hImp : ∀ rawLen bs, qBuf₁ rawLen bs → qBuf₂ rawLen bs) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere W w qBuf₁ p T ansW fuel c →
      ramCanonQueriesWhere W w qBuf₂ p T ansW fuel c
  | 0, _, _ => trivial
  | _ + 1, c, h =>
      ⟨by cases hp : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query _ _ _ _ => intro hT; have h1 := h.1; rw [hp] at h1; exact hImp _ _ (h1 hT)
            | _ => trivial,
       fun st hst => match st with
        | .next _ => ramCanonQueriesWhere_mono_kg hImp (h.2 _ hst)
        | .fault | .halt _ _ => trivial⟩

private theorem ramLoad_of_proj8Lt_kg {r w B : ℕ} (snap : RAMSnapshot (r + 8)) (bs : List Bool)
    (hInB : 1 + wordsFor w bs.length ≤ B) (hw0 : 0 < w) {c₀ : RAMCfg r}
    (hLoad₀ : ramLoad w (proj8Lt B snap) bs = some c₀) :
    ∃ c : RAMCfg (r + 8), ramLoad w snap bs = some c ∧
      CfgLiftLtRel B 0 0 snap.data.regs snap.data.mem (snap.touched.filter (B ≤ ·)) c c₀ := by
  obtain ⟨hFit1, hFit2, _⟩ := ramLoad_eq_some_props_kg hLoad₀
  obtain ⟨c, hc⟩ : ∃ c, ramLoad w snap bs = some c := by
    unfold ramLoad; simp only [hFit1, hFit2, and_self, ↓reduceIte]; exact ⟨_, rfl⟩
  obtain ⟨c₀', hLoad₀', hRel⟩ := RamGadgetsExec.ramLoad_proj8Lt snap bs hInB hw0 hc
  cases Option.some.inj (hLoad₀'.symm.trans hLoad₀)
  have hF : snap.touched.filter (fun a => ¬ a < B) = snap.touched.filter (B ≤ ·) := by
    ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
  exact ⟨c, hc, hF ▸ hRel⟩

private theorem shortAnsNonemptyAt_mprim_kg (ℓ : ℕ) :
    ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) := fun q =>
  let ⟨a, ha⟩ := Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch.shortAnsNonemptyAt_mprimAllCapBudget
    (ℓ := ℓ) (Pt := X25519Pt) x25519Pt_encode_le_512 q
  ⟨a, le_trans ha (Nat.add_le_add_left
    (Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch.mprimAllCapBudget_le_mprimAnsBudget ℓ q) _)⟩

private theorem cliGameAnsBudget_le_sessionGameAnsBound_kg (S : Setup) (ℓ qep n : ℕ)
    (gq : (BhCliGA S ℓ).Domain) :
    cliGameAnsBudget S ℓ qep gq ≤ sessionGameAnsBound ℓ qep n := by
  rcases gq with (_ | _) | ⟨_, ((_ | _) | _) | _⟩ <;>
    (dsimp only [cliGameAnsBudget, sessionGameAnsBound, sessionAnsSlack]; omega)

private theorem nat_4517_le_2p28_kg : 4517 ≤ 2 ^ 28 :=
  le_trans (show 4517 ≤ 2 ^ 13 by decide) (Nat.pow_le_pow_right (by decide) (by decide))

private theorem nat_fsProl_sub_le_kg (ct L N : ℕ) (h1 : ct = 0) (h2 : L ≤ N) (h3 : 2 ^ 28 ≤ N) :
    ct + (4 * L + 4506) + 11 ≤ 5 * (N + 1) := by
  subst h1
  have h4517 : 4517 ≤ N := le_trans nat_4517_le_2p28_kg h3
  have h4 : 4 * L ≤ 4 * N := Nat.mul_le_mul_left 4 h2
  calc 0 + (4 * L + 4506) + 11 = 4 * L + 4517 := by omega
    _ ≤ 4 * N + N := Nat.add_le_add h4 h4517
    _ = 5 * N := (Nat.succ_mul 4 N).symm
    _ ≤ 5 * (N + 1) := Nat.mul_le_mul_left 5 (Nat.le_succ N)

private theorem nat_sub_of_add3_kg {a b c d : ℕ} (h : a + b + c ≤ d) :
    a + c ≤ d - b ∧ b ≤ d ∧ b + (d - b) = d :=
  ⟨by omega, by omega, by omega⟩

private theorem gsupp_reach_of_simEq_kg {S_dsl : Sig} {ιW ιW' : Type}
    {W : OracleSpec ιW} {W' : OracleSpec ιW'} {J : Iface S_dsl (unifSpec + W)} {A : AnsPred J}
    {impl₁ impl₂ : QueryImpl (unifSpec + wireSpec J) (OracleComp (unifSpec + W'))}
    {α : Type} {P : α → Prop} {oa : OracleComp (unifSpec + wireSpec J) α}
    (hCA : AnswersIn impl₁ A) (hEq : simulateQ impl₁ oa = simulateQ impl₂ oa)
    (hRS : ∀ v ∈ gsupp J A oa, P v) : ∀ v ∈ support (simulateQ impl₂ oa), P v := fun v hv =>
  hRS v (Computational.Proofs.WordRAM.Compile.Compiled.gsupp_of_simulateQ impl₁ A hCA oa (hEq.symm ▸ hv))

private theorem mem_support_map_eq_fst_of_pure_kg {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    {α β γ : Type} (impl : QueryImpl W₁ (OracleComp W₂)) (f : α → β × γ)
    (oa : OracleComp W₁ α) (b₀ : β) (c₀ : γ) (h : f <$> oa = pure (b₀, c₀))
    {z : α} (hz : z ∈ support (simulateQ impl oa)) : (f z).1 = b₀ := by
  have h1 : f z ∈ support (f <$> simulateQ impl oa) := by rw [support_map]; exact Set.mem_image_of_mem f hz
  rw [← simulateQ_map, h, simulateQ_pure, support_pure, Set.mem_singleton_iff] at h1
  exact (Prod.mk.inj h1).1

private theorem adapterWireIsoR_impl_eq_wireBridge_kg (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    (adapterWireIsoR S ℓ w hw0).impl = wireBridge (adapterCompileIfaceR S ℓ w hw0) := by
  apply QueryImpl.ext; intro q
  have h1 := Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.adapterBridgeCompatJR S ℓ w hw0 q
  have hSimId : ∀ {α : Type} (oa : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) α),
      simulateQ (adapterWire S ℓ).bridge.toQueryImpl oa = oa := by
    intro _ oa
    induction oa using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q' _ ih =>
        rcases q' with _ | _ <;>
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, adapterWire, _root_.MainSecurity.TargetWireBridge.toQueryImpl, unifBridge] <;>
          exact bind_congr ih
  rwa [hSimId] at h1

private theorem pureAdapterRedOf_phases_eval_eq_reSamp (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt)
    (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (ReductionDsl.atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ)
      (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hOp : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps IsInlOp R_orig)
    (hS_at : SimpleCompWithSamp R_orig.init ∧ SimpleCompWithSamp R_orig.handle ∧ SimpleCompWithSamp R_orig.finish) :
    let R_rs := reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (atomicSampFn ℓ X25519Pt w hw0) R_orig
    let P_r := Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.pureAdapterRedOf S ℓ MP₀ w hw0 R_orig
    (P_r.init.eval (.cons () .nil) =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl (R_rs.init.eval (.cons () .nil))) ∧
    (∀ (s : R_rs.σ.denote) q, P_r.handle.eval (.cons s (.cons q .nil)) =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl (R_rs.handle.eval (.cons s (.cons q .nil)))) ∧
    (∀ (s : R_rs.σ.denote) bOut, P_r.finish.eval (.cons s (.cons bOut .nil)) =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl (R_rs.finish.eval (.cons s (.cons bOut .nil)))) := by
  intro R_rs P_r
  have hStep : ∀ {Γ t} (c : Comp (ReductionDsl.atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) Γ t) (hOpC : CompOps IsInlOp c) (hSimp : SimpleCompWithSamp c)
      (hUn : CompOps IsInlOp (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _ (adapterRest ℓ X25519Pt (BhG S ℓ))
        (Computational.Proofs.ReductionDsl.OpQuery.liftC _ (modelE ℓ X25519Pt (BhG S ℓ))
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl (BhG S ℓ) MP₀)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _)
          (reSampC (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) c))))
      (ρ : Env Γ),
      (compUnInl _ hUn).eval ρ =
        simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl
          ((reSampC (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) c).eval ρ) := by
    intro Γ t c hOpC hSimp hUn ρ
    rw [compUnInl_eval, Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_eval]
    have hSimpleRe : ∀ {Γ' t'} (c'' : Comp (ReductionDsl.atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
          (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)) Γ' t'),
        SimpleCompWithSamp c'' → CompOps IsInlOp c'' →
        ∀ ρ', (Computational.Proofs.ReductionDsl.OpQuery.liftC _ (modelE ℓ X25519Pt (BhG S ℓ))
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl (BhG S ℓ) MP₀)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) c'').eval ρ' =
          simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl (c''.eval ρ') := by
      have htbl : ∀ o, IsInlOp o →
          Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl (BhG S ℓ) MP₀ o = none := by
        rintro (_ | _) h <;> [rfl; exact nomatch h]
      have hQFree : ∀ {Γ₁ t₁} (e : Expr (ReductionDsl.atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT) Γ₁ t₁),
          Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps IsInlOp e →
          Computational.Proofs.ReductionDsl.OpQuery.qFree
            (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl (BhG S ℓ) MP₀) e = true := by
        intro Γ₁ t₁ e he
        induction e with
        | var _ | unit | bool _ | nat _ | none | nil => rfl
        | op o a ih =>
            simp only [Computational.Proofs.ReductionDsl.OpQuery.qFree, htbl o he.1,
              Option.isSome_none, Bool.not_false, Bool.true_and]
            exact ih he.2
        | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih
        | mulK _ a ih | divK _ a ih | modK _ a ih => exact ih he
        | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
        | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | tget a b iha ihb | letE a b iha ihb
        | appendL _ a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
            simp [Computational.Proofs.ReductionDsl.OpQuery.qFree, iha he.1, ihb he.2]
        | ite cc a b ihc iha ihb | caseOpt cc a b ihc iha ihb | caseSum cc a b ihc iha ihb
        | tset cc a b ihc iha ihb | foldrB _ cc a b ihc iha ihb =>
            simp [Computational.Proofs.ReductionDsl.OpQuery.qFree, ihc he.1, iha he.2.1, ihb he.2.2]
      have hLiftE : ∀ {Γ₁ t₁} (e : Expr (ReductionDsl.atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT) Γ₁ t₁),
          Computational.Proofs.ReductionDsl.OpQuery.qFree
            (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl (BhG S ℓ) MP₀) e = true →
          Computational.Proofs.ReductionDsl.OpQuery.liftE
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
              (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0))
            (modelE ℓ X25519Pt (BhG S ℓ))
            (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl (BhG S ℓ) MP₀)
            (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) e = .ret e := by
        intro Γ₁ t₁ e hq
        cases e with
        | var _ | unit | bool _ | nat _ | none | nil => rfl
        | op o a =>
            have hNone : (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl
                (BhG S ℓ) MP₀ o).isSome = false := by
              simp only [Computational.Proofs.ReductionDsl.OpQuery.qFree, Bool.and_eq_true,
                Bool.not_eq_true'] at hq
              exact hq.1
            simp only [Computational.Proofs.ReductionDsl.OpQuery.liftE, hNone, Bool.false_eq_true,
              ↓reduceDIte, Computational.Proofs.ReductionDsl.OpQuery.guardQ, hq, ↓reduceIte]
        | _ =>
            simp only [Computational.Proofs.ReductionDsl.OpQuery.liftE,
              Computational.Proofs.ReductionDsl.OpQuery.guardQ, hq, ↓reduceIte]
      intro Γ' t' c'' hS' hO' ρ'
      induction c'' with
      | ret e =>
          dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
          rw [hLiftE e (hQFree e hO')]
          simp only [Comp.eval, simulateQ_pure]
      | query g e =>
          have hq := hQFree e hO'
          simp only [Computational.Proofs.ReductionDsl.OpQuery.liftC, hq, ↓reduceIte,
            Comp.eval, Computational.Proofs.ReductionDsl.OpQuery.withOpQ]
          rw [simulateQ_map]
          erw [simulateQ_liftQ_kg]
          dsimp only [Computational.Proofs.ReductionDsl.OpQuery.TEmbed.impl]
          rw [Functor.map_map]; rfl
      | sample s e =>
          simp only [Computational.Proofs.ReductionDsl.OpQuery.liftC,
            Computational.Proofs.ReductionDsl.OpQuerySess.noStbl, Option.isSome_none, Bool.false_eq_true,
            ↓reduceDIte, hQFree e hO', ↓reduceIte, Comp.eval, Computational.Proofs.ReductionDsl.OpQuery.withOpQ]
          have hLiftP : ∀ {α : Type} (p : ProbComp α),
              simulateQ (QueryImpl.mk fun u => simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl
                  ((Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
                    (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)).fwdU u)) p =
                simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl
                  ((Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
                    (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)).liftP p) := by
            intro α p
            induction p using OracleComp.inductionOn with
            | pure _ => simp [_root_.ReductionDsl.Iface.liftP]
            | query_bind u _ ih =>
                simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_bind, simulateQ_query,
                  OracleQuery.input_query, OracleQuery.cont_query, id_map]
                exact bind_congr ih
          exact hLiftP _
      | bind c₁ k₁ ihc ihk =>
          simp only [Computational.Proofs.ReductionDsl.OpQuery.liftC, Comp.eval, simulateQ_bind]
          rw [ihc hS'.1 hO'.1 ρ']; exact bind_congr fun x => ihk hS'.2 hO'.2 (.cons x ρ')
      | ite bb c₁ d₁ ihc ihd =>
          simp only [Computational.Proofs.ReductionDsl.OpQuery.liftC, hQFree bb hO'.1, ↓reduceIte, Comp.eval]
          cases bb.eval ρ' <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact ihd hS'.2 hO'.2.2 ρ'
          · exact ihc hS'.1 hO'.2.1 ρ'
      | caseOpt e n s ihn ihs =>
          simp only [Computational.Proofs.ReductionDsl.OpQuery.liftC, hQFree e hO'.1, ↓reduceIte, Comp.eval]
          cases he : e.eval ρ' with
          | none => exact ihn hS'.1 hO'.2.1 ρ'
          | some x => exact ihs hS'.2 hO'.2.2 (.cons x ρ')
      | caseSum e l r ihl ihr =>
          simp only [Computational.Proofs.ReductionDsl.OpQuery.liftC, hQFree e hO'.1, ↓reduceIte, Comp.eval]
          cases he : e.eval ρ' with
          | inl x => exact ihl hS'.1 hO'.2.1 (.cons x ρ')
          | inr y => exact ihr hS'.2 hO'.2.2 (.cons y ρ')
      | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
      | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ => exact False.elim hS'
    have hSimpRe : ∀ {Γ' t'} (c' : Comp (ReductionDsl.atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
        (CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) Γ' t'),
        SimpleCompWithSamp c' →
        SimpleCompWithSamp (reSampC (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
          (atomicSampFn ℓ X25519Pt w hw0) c') := by
      intro Γ' t' c'
      induction c' with
      | ret _ | query _ _ | sample _ _ => intro _; trivial
      | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
          intro h; exact ⟨ih1 h.1, ih2 h.2⟩
      | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
      | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ => intro h; exact False.elim h
    exact hSimpleRe _ (hSimpRe c hSimp) ((compOps_reSampC _ _ c).2 hOpC) ρ
  have hUnAll := Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.redOps_isInl_liftRestAdapter
    S ℓ MP₀ w hw0 R_rs
  exact ⟨hStep R_orig.init hOp.1 hS_at.1 hUnAll.1 (.cons () .nil),
    fun s q => hStep R_orig.handle hOp.2.1 hS_at.2.1 hUnAll.2.1 (.cons s (.cons q .nil)),
    fun s bOut => hStep R_orig.finish hOp.2.2 hS_at.2.2 hUnAll.2.2 (.cons s (.cons bOut .nil))⟩

private theorem pSatKg_phase_eval_eq_reSamp (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    let R_at := cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT
    let R_rs := reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_at
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    (P_sat.init.eval (.cons () .nil) =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl (R_rs.init.eval (.cons () .nil))) ∧
    (∀ (s : R_rs.σ.denote) q, P_sat.handle.eval (.cons s (.cons q .nil)) =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl (R_rs.handle.eval (.cons s (.cons q .nil)))) ∧
    (∀ (s : R_rs.σ.denote) bOut, P_sat.finish.eval (.cons s (.cons bOut .nil)) =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl (R_rs.finish.eval (.cons s (.cons bOut .nil)))) := by
  intro R_at R_rs P_sat
  have hS_at : SimpleCompWithSamp R_at.init ∧ SimpleCompWithSamp R_at.handle ∧ SimpleCompWithSamp R_at.finish := by
    have hCastT : ∀ {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
        {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (ht : t₁ = t₂) (c : Comp O I Γ t₁),
        SimpleCompWithSamp c → SimpleCompWithSamp (castComp ht c) := fun ht _ h => by
      cases ht; exact h
    have hMap : ∀ {Γ t} (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ) Γ t),
        SimpleCompWithSamp c →
        SimpleCompWithSamp (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c) := by
      intro Γ t c hs
      induction c with
      | ret _ => trivial
      | query _ _ => exact hCastT _ _ trivial
      | sample _ _ => exact hCastT _ _ trivial
      | bind _ _ ih1 ih2 => exact ⟨ih1 hs.1, ih2 hs.2⟩
      | ite _ _ _ ih1 ih2 => exact ⟨ih1 hs.1, ih2 hs.2⟩
      | caseOpt _ _ _ ih1 ih2 => exact ⟨ih1 hs.1, ih2 hs.2⟩
      | caseSum _ _ _ ih1 ih2 => exact ⟨ih1 hs.1, ih2 hs.2⟩
      | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
      | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ => nomatch hs
    have hP := simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart
    refine ⟨hMap _ hP.1, ?_, hMap _ hP.2.2⟩
    rw [cliAdapterHop1KeygenAtomic_handle_eq]
    exact hMap _ hP.2.1
  exact pureAdapterRedOf_phases_eval_eq_reSamp S ℓ (adapterBaseMP ℓ) w hw0 R_at
    (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart) hS_at

private theorem reSamp_handle_smGe_eq_kg (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (s0 : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).σ.denote)
    (j : ℕ) (hj : ¬ (j < qStart)) (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain) :
    (reSampC (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
        (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle).eval
        (.cons s0 (.cons ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inr ⟨j, sq⟩)) .nil)) =
      pure ((Sum.inr (none, (none, none)) : (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).R.denote), s0) := by
  let sE2e := ofAtomicVal ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s0
  let qE2e := (e2eBhAdapterCodec S ℓ).qenc (.inr ⟨j, sq⟩)
  have hQEnc : (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inr ⟨j, sq⟩) =
      toAtomicVal ℓ X25519Pt (e2eBhAdapterCodec S ℓ).Q qE2e := by
    have h0 := (adapterCodecHom S ℓ X25519Pt).qenc_eq (.inr ⟨j, sq⟩)
    rw [Subsingleton.elim (adapterCodecHom S ℓ X25519Pt).Q_eq rfl] at h0
    simpa [castDen] using h0
  have hEnv : mapEnv (Γ := [cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (adapterOpsHom ℓ x25519DecT x25519EncT).fSort (adapterOpsHom ℓ x25519DecT x25519EncT).toDen
      (.cons sE2e (.cons qE2e .nil)) =
      Env.cons s0 (.cons ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inr ⟨j, sq⟩)) .nil) := by
    dsimp only [mapEnv]
    exact congrArg₂ Env.cons (toAtomicVal_ofAtomicVal ℓ X25519Pt _ s0) (congrArg (Env.cons · .nil) hQEnc.symm)
  have hNoSampE2e : NoSampPathKg (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons sE2e (.cons qE2e .nil)) := by
    change NoSampPathKg (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT)
      (.cons sE2e (.cons qE2e .nil))
    unfold cliAdapterHop1KeygenHandle
    change if decide (j < qStart) = true then _ else True
    rw [decide_eq_false hj]; trivial
  have hNoSampAt : NoSampPathKg (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons s0 (.cons ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inr ⟨j, sq⟩)) .nil)) := by
    have h1 := noSampPathKg_mapComp_kg S ℓ (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons sE2e (.cons qE2e .nil)) hNoSampE2e
    change NoSampPathKg
      (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle)
      (mapEnv (Γ := [cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
        (adapterOpsHom ℓ x25519DecT x25519EncT).fSort (adapterOpsHom ℓ x25519DecT x25519EncT).toDen
        (.cons sE2e (.cons qE2e .nil))) at h1
    rwa [hEnv, ← cliAdapterHop1KeygenAtomic_handle_eq] at h1
  have hMapEv := mapComp_eval (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle (.cons sE2e (.cons qE2e .nil))
  change (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle).eval
    (mapEnv (Γ := [cliAdapterKeygenStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (adapterOpsHom ℓ x25519DecT x25519EncT).fSort (adapterOpsHom ℓ x25519DecT x25519EncT).toDen
      (.cons sE2e (.cons qE2e .nil))) = _ at hMapEv
  rw [hEnv, ← cliAdapterHop1KeygenAtomic_handle_eq] at hMapEv
  rw [reSampC_eval_of_noSampPathKg (atomicSampFn ℓ X25519Pt w hw0) _ _ hNoSampAt]
  erw [hMapEv]
  have hProg : (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.eval
      (.cons sE2e (.cons qE2e .nil)) =
      (pure (Sum.inr (none, (none, none)), sE2e) :
        OracleComp (unifSpec + SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eComposedGameSpec S
          (BHDRCtlQuery S) (GhostState CryptoVerification.E2E.Bytes) ℓ)
          ((e2eBhAdapterCodec S ℓ).R.prod
            (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).σ).denote) := by
    change (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).eval
      (.cons sE2e (.cons qE2e .nil)) = _
    unfold cliAdapterHop1KeygenHandle
    change (if decide (j < qStart) = true then _ else pure (Sum.inr (none, (none, none)), sE2e)) = _
    rw [decide_eq_false hj]; rfl
  refine Eq.trans (congrArg
    (toVal (adapterOpsHom ℓ x25519DecT x25519EncT).fSort (adapterOpsHom ℓ x25519DecT x25519EncT).toDen
      ((e2eBhAdapterCodec S ℓ).R.prod
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).σ) <$> ·) hProg) ?_
  rw [map_pure]
  exact congrArg pure (Prod.ext rfl (toAtomicVal_ofAtomicVal ℓ X25519Pt _ s0))

private theorem pSatKg_handle_smGe_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (hqSub2 : qStart ≤ 2 ^ (w - 2))
    (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote) (i : ℕ) (hiGe : qStart ≤ i)
    (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain) :
    simulateQ (adapterWireIsoR S ℓ w hw0).impl
      ((wireHandlerImpl (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle (.inr (.inr ⟨i, sq⟩))).run s) =
      pure (bhSmDefaultWithSpqr sq, s) := by
  have hNotLt : ¬ (min i (2 ^ (w - 2)) < qStart) := by omega
  let s0 : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).σ.denote := s
  dsimp only [wireHandlerImpl, StateT.run_mk]
  rw [simulateQ_map, adapterWireIsoR_impl_eq_wireBridge_kg, wireBridge_sound]
  change (fun p => ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec (.inr ⟨i, sq⟩) p.1, p.2)) <$>
      (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle.eval
        (.cons s0 (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc (.inr ⟨i, sq⟩)) .nil)) =
    pure (bhSmDefaultWithSpqr sq, s0)
  rw [(pSatKg_phase_eval_eq_reSamp S ℓ b qStart w hw0).2.1 s0]
  have hCore := reSamp_handle_smGe_eq_kg S ℓ b qStart w hw0 s0 (min i (2 ^ (w - 2))) hNotLt sq
  change (fun p => ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec (.inr ⟨i, sq⟩) p.1, p.2)) <$>
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl
        ((reSampC (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
            (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle).eval
          (.cons s0 (.cons ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc
            (.inr ⟨min i (2 ^ (w - 2)), sq⟩)) .nil))) =
    pure (bhSmDefaultWithSpqr sq, s0)
  rw [hCore, simulateQ_pure, map_pure]
  refine congrArg pure (Prod.ext ?_ rfl)
  rcases sq with (((_ | _) | _) | _) | _ <;> rfl

private theorem simMPrimAdv_modelE_id_kg (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ X25519Pt)
    {α : Type} (m : OracleComp (unifSpec + BhG S ℓ) α) :
    simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) (simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl m) = m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      simp only [simulateQ_bind]
      have hq' : simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) ((modelE ℓ X25519Pt (BhG S ℓ)).impl q) =
          liftM (OracleSpec.query q) := by
        rcases q with _ | _ <;>
          (dsimp only [Computational.Proofs.ReductionDsl.OpQuery.TEmbed.impl, modelE,
            Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid]; rw [id_map, simulateQ_query]; rfl)
      change (simulateQ _ ((modelE ℓ X25519Pt (BhG S ℓ)).impl q) >>= _) = liftM (OracleSpec.query q) >>= _
      rw [hq']; exact bind_congr ih

private theorem pSatKg_handle_sat_eq_reSamp (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (hqSub2 : qStart ≤ 2 ^ (w - 2))
    (MP : ModelPrimBundle ℓ X25519Pt)
    (s : (reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (atomicSampFn ℓ X25519Pt w hw0)
      (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)).σ.denote)
    (gq : (BhCliGA S ℓ).Domain) :
    let R_rs := reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (atomicSampFn ℓ X25519Pt w hw0)
      (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
    simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
      (simulateQ (adapterWireIsoR S ℓ w hw0).impl
        ((wireHandlerImpl (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle (.inr gq)).run s)) =
      (handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) R_rs.handle (.inr gq)).run s := by
  intro R_rs
  let sP : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote := s
  let qSat : (CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).Q.denote :=
    (e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq
  change simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
      (simulateQ (adapterWireIsoR S ℓ w hw0).impl
        ((fun p => ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq p.1, p.2)) <$>
          wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle
            (.cons sP (.cons qSat .nil)))) =
    (handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) R_rs.handle (.inr gq)).run s
  rw [simulateQ_map, simulateQ_map, adapterWireIsoR_impl_eq_wireBridge_kg, wireBridge_sound,
    (pSatKg_phase_eval_eq_reSamp S ℓ b qStart w hw0).2.1 s qSat]
  erw [simMPrimAdv_modelE_id_kg S ℓ MP]
  dsimp only [handlerImpl, StateT.run_mk]
  erw [map_eq_bind_pure_comp]
  dsimp only [qSat]
  rcases gq with (_ | _) | ⟨idx, sq⟩
  · rfl
  · rfl
  · by_cases hlt : idx < qStart
    · dsimp only [e2eBhAdapterCodecSat]; rw [Nat.min_eq_left (by omega)]; rfl
    · have hL : R_rs.handle.eval (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc (.inr ⟨idx, sq⟩)) .nil)) =
          R_rs.handle.eval (.cons s (.cons ((CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inr ⟨idx, sq⟩)) .nil)) :=
        (reSamp_handle_smGe_eq_kg S ℓ b qStart w hw0 s (min idx (2 ^ (w - 2))) (by omega) sq).trans
          (reSamp_handle_smGe_eq_kg S ℓ b qStart w hw0 s idx hlt sq).symm
      rw [hL]; rfl

private def wImplFsGuardClampOf {S : Setup} {ℓ : ℕ} {S_dsl : Sig} {O : _root_.ReductionDsl.Ops S_dsl}
    {J : Iface S_dsl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))}
    {C : _root_.ReductionDsl.GameCodec S_dsl (BhCliG S ℓ)} {σ : Ty S_dsl}
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (eW : WireIso (wireSpec J) (MPrimGA ℓ X25519Pt + BhGA S ℓ))
    (hComp : Comp O J [σ, C.Q] (.prod C.R σ)) :
    QueryImpl (unifSpec + BhCliG S ℓ)
      (StateT (σ.denote × (ℕ → Bool)) (OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)))) where
  toFun
  | .inl u => StateT.lift (query (spec := unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) (.inl u))
  | .inr (.inl (.inl .revealDhSecrets)) => StateT.mk fun st =>
      (fun kr => (clampDhSecretsResp kr, st)) <$>
        query (spec := unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))
          (.inr (.inr (.inl (.inl .revealDhSecrets))))
  | .inr (.inr ⟨i, .inr P⟩) => StateT.mk fun (s, corr) => do
      let (r, s') ← simulateQ eW.impl ((wireHandlerImpl (C := C) hComp (.inr (.inr ⟨i, .inr P⟩))).run s)
      pure (r, (s', if r.isSome then Function.update corr i true else corr))
  | .inr (.inr ⟨i, .inl sq⟩) => StateT.mk fun (s, corr) =>
      if corr i then pure (bhSmDefaultWithSpqr (.inl sq), (s, corr))
      else do
        let (r, s') ← simulateQ eW.impl ((wireHandlerImpl (C := C) hComp (.inr (.inr ⟨i, .inl sq⟩))).run s)
        pure (r, (s', corr))
  | .inr (.inl t) => StateT.mk fun (s, corr) => do
      let (r, s') ← simulateQ eW.impl ((wireHandlerImpl (C := C) hComp (.inr (.inl t))).run s)
      pure (r, (s', corr))

private def updCorrKg {S : Setup} {ℓ : ℕ} (corr : ℕ → Bool) :
    (gq : (BhCliG S ℓ).Domain) → (BhCliG S ℓ).Range gq → (ℕ → Bool)
  | .inr ⟨i, .inr _⟩, r => if r.isSome then Function.update corr i true else corr
  | _, _ => corr

section
variable {S : Setup} {ℓ : ℕ} {S_dsl : Sig} {O : _root_.ReductionDsl.Ops S_dsl}
  {J : Iface S_dsl (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ))}
  {C : _root_.ReductionDsl.GameCodec S_dsl (BhCliG S ℓ)} {σ : Ty S_dsl}
  [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]

private theorem wImplFsGuardClampOf_inl_inl_of_ne
    (eW : WireIso (wireSpec J) (MPrimGA ℓ X25519Pt + BhGA S ℓ))
    (hComp : Comp O J [σ, C.Q] (.prod C.R σ)) {kq : KeyIndQuery S} (hne : kq ≠ .revealDhSecrets) :
    wImplFsGuardClampOf (S := S) (ℓ := ℓ) eW hComp (.inr (.inl (.inl kq))) =
      (StateT.mk fun (s, corr) => do
        let (r, s') ← simulateQ eW.impl ((wireHandlerImpl (C := C) hComp (.inr (.inl (.inl kq)))).run s)
        pure (r, (s', corr))) := by
  cases kq with
  | revealDhSecrets => exact absurd rfl hne
  | _ => rfl

private theorem wImplFsGuardClampOf_run_of_else
    (eW : WireIso (wireSpec J) (MPrimGA ℓ X25519Pt + BhGA S ℓ))
    (hComp : Comp O J [σ, C.Q] (.prod C.R σ)) (gq : (BhCliG S ℓ).Domain) (st : σ.denote × (ℕ → Bool))
    (hRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hNotRef : ∀ i sqL, gq = .inr ⟨i, .inl sqL⟩ → st.2 i = false) :
    (wImplFsGuardClampOf (S := S) (ℓ := ℓ) eW hComp (.inr gq)).run st =
      (fun p => (p.1, (p.2, updCorrKg st.2 gq p.1))) <$>
        simulateQ eW.impl ((wireHandlerImpl (C := C) hComp (.inr gq)).run st.1) := by
  rcases gq with (kq | _) | ⟨i, sqL | _⟩
  · rw [wImplFsGuardClampOf_inl_inl_of_ne _ _ (fun h => hRev (by subst h; rfl))]
    dsimp only [updCorrKg, StateT.run_mk]; rw [map_eq_bind_pure_comp]; rfl
  · dsimp only [wImplFsGuardClampOf, updCorrKg, StateT.run_mk]; rw [map_eq_bind_pure_comp]; rfl
  · dsimp only [wImplFsGuardClampOf, updCorrKg, StateT.run_mk]
    rw [hNotRef i sqL rfl]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [map_eq_bind_pure_comp]; rfl
  · dsimp only [wImplFsGuardClampOf, updCorrKg, StateT.run_mk]; rw [map_eq_bind_pure_comp]; rfl

end

private def guardStepKg (S : Setup) (ℓ : ℕ) :
    QueryImpl (unifSpec + BhCliG S ℓ) (StateT (ℕ → Bool) (OracleComp (unifSpec + BhCliG S ℓ))) where
  toFun
  | .inr (.inr ⟨i, .inr P⟩) => do
      let r ← StateT.lift (query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr ⟨i, .inr P⟩)))
      if r.isSome then modify (fun c => Function.update c i true)
      return r
  | .inr (.inr ⟨i, .inl sq⟩) => do
      let c ← get
      if c i then return bhSmDefaultWithSpqr (.inl sq)
      else StateT.lift (query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr ⟨i, .inl sq⟩)))
  | q => StateT.lift (query (spec := unifSpec + BhCliG S ℓ) q)

private def reassocImplKg (S : Setup) (ℓ : ℕ) :
    QueryImpl (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + BhCliG S ℓ)) where
  toFun
  | .inl (.inl (.inl u)) => query (spec := unifSpec + BhCliG S ℓ) (.inl u)
  | .inl (.inl (.inr kq)) => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inl kq)))
  | .inl (.inr cq) => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inr cq)))
  | .inr smq => query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr smq))

private theorem cliGameAdversaryReassoc_guardPostCorrCli_eq (S : Setup) (ℓ : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    cliGameAdversaryReassoc (guardPostCorrCli A) =
      (simulateQ (guardStepKg S ℓ) (cliGameAdversaryReassoc A)).run' (fun _ => false) := by
  have hAux : ∀ {α : Type} (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α)
      (corr : ℕ → Bool),
      simulateQ (reassocImplKg S ℓ) ((simulateQ guardPostCorrCliStep oa).run corr) =
        (simulateQ (guardStepKg S ℓ) (simulateQ (reassocImplKg S ℓ) oa)).run corr := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _; simp
    | query_bind q _ ih =>
        intro corr
        rcases q with ((u | kq) | cq) | ⟨i, sqL | P⟩
        · simp only [simulateQ_bind, simulateQ_liftQ_kg, simulateQ_spec_q_kg, simulateQ_stateT_query_kg,
            StateT.run_bind, guardPostCorrCliStep, reassocImplKg, StateT.run_lift, bind_assoc,
            pure_bind, guardStepKg]
          exact bind_congr fun a => ih a corr
        · simp only [simulateQ_bind, simulateQ_liftQ_kg, simulateQ_spec_q_kg, simulateQ_stateT_query_kg,
            StateT.run_bind, guardPostCorrCliStep, reassocImplKg, StateT.run_lift, bind_assoc,
            pure_bind, guardStepKg]
          exact bind_congr fun a => ih a corr
        · simp only [simulateQ_bind, simulateQ_liftQ_kg, simulateQ_spec_q_kg, simulateQ_stateT_query_kg,
            StateT.run_bind, guardPostCorrCliStep, reassocImplKg, StateT.run_lift, bind_assoc,
            pure_bind, guardStepKg]
          exact bind_congr fun a => ih a corr
        · simp only [simulateQ_bind, simulateQ_liftQ_kg, simulateQ_stateT_query_kg,
            StateT.run_bind, guardPostCorrCliStep, reassocImplKg, StateT.run_get, bind_assoc,
            pure_bind, guardStepKg]
          split_ifs
          · simp only [StateT.run_pure, simulateQ_pure, pure_bind]; exact ih (bhSmDefaultWithSpqr (.inl sqL)) corr
          · simp only [StateT.run_lift, simulateQ_bind, simulateQ_spec_q_kg, simulateQ_pure, bind_assoc, pure_bind]
            exact bind_congr fun a => ih a corr
        · simp only [simulateQ_bind, simulateQ_liftQ_kg, simulateQ_spec_q_kg, simulateQ_stateT_query_kg,
            StateT.run_bind, guardPostCorrCliStep, reassocImplKg, StateT.run_lift, bind_assoc,
            pure_bind, guardStepKg]
          refine bind_congr fun r => ?_
          split_ifs
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, pure_bind]
            exact ih r (Function.update corr i true)
          · simp only [StateT.run_pure, simulateQ_pure, pure_bind]
            exact ih r corr
  have hCongr : ∀ {α : Type} (f g : QueryImpl (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + BhCliG S ℓ))) (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) α),
      (∀ q, f q = g q) → simulateQ f oa = simulateQ g oa := fun _ _ oa h => congrArg (simulateQ · oa) (QueryImpl.ext h)
  have hEqImpl : ∀ q, CryptoVerification.E2E.bhAdvToGameImpl S ℓ (BitVec 512) q = reassocImplKg S ℓ q := by
    rintro (((_ | _) | _) | _) <;> rfl
  change simulateQ (CryptoVerification.E2E.bhAdvToGameImpl S ℓ (BitVec 512))
      (Prod.fst <$> (simulateQ guardPostCorrCliStep A.run).run (fun _ => false)) =
    Prod.fst <$> (simulateQ (guardStepKg S ℓ) (simulateQ (CryptoVerification.E2E.bhAdvToGameImpl S ℓ (BitVec 512)) A.run)).run
      (fun _ => false)
  rw [hCongr _ (reassocImplKg S ℓ) _ hEqImpl, hCongr _ (reassocImplKg S ℓ) A.run hEqImpl, simulateQ_map]
  exact congrArg (Prod.fst <$> ·) (hAux A.run (fun _ => false))

private theorem simulateQ_simMPrimAdv_wGuardClamp_eq_hndl (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) (hqSub2 : qStart ≤ 2 ^ (w - 2))
    (MP : ModelPrimBundle ℓ X25519Pt) (A : CliGameAdversary S ℓ (BitVec 512)) :
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    let eW := adapterWireIsoR S ℓ w hw0
    let wGuard := wImplFsGuardClampOf (S := S) (ℓ := ℓ) eW P_sat.handle
    simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
      (wireRed ((fun p => (p.1, (p.2, fun (_ : ℕ) => false))) <$>
          simulateQ eW.impl (wireEval P_sat.init (.cons () .nil)))
        wGuard
        (fun st bOut => simulateQ eW.impl (wireEval P_sat.finish (.cons st.1 (.cons bOut .nil))))
        (fun _ => cliGameAdversaryReassoc A)) =
      cliDslBA_hop1KeygenHndl S ℓ b qStart w hw0 A := by
  intro P_sat eW wGuard
  let R_rs := reSampR (I := CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
  have hInit : simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
      (simulateQ eW.impl (wireEval P_sat.init (.cons () .nil))) = R_rs.init.eval (.cons () .nil) := by
    rw [adapterWireIsoR_impl_eq_wireBridge_kg, wireBridge_sound,
      (pSatKg_phase_eval_eq_reSamp S ℓ b qStart w hw0).1]
    exact simMPrimAdv_modelE_id_kg S ℓ MP _
  have hFin : ∀ (s : R_rs.σ.denote) bOut, simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
      (simulateQ eW.impl (wireEval P_sat.finish (.cons s (.cons bOut .nil)))) =
      R_rs.finish.eval (.cons s (.cons bOut .nil)) := fun s bOut => by
    rw [adapterWireIsoR_impl_eq_wireBridge_kg, wireBridge_sound,
      (pSatKg_phase_eval_eq_reSamp S ℓ b qStart w hw0).2.2 s]
    exact simMPrimAdv_modelE_id_kg S ℓ MP _
  let toP : R_rs.σ.denote → P_sat.σ.denote := id
  let toR : P_sat.σ.denote → R_rs.σ.denote := id
  have hStep : ∀ (s : R_rs.σ.denote) (gq : (BhCliG S ℓ).Domain),
      simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (simulateQ eW.impl ((wireHandlerImpl P_sat.handle (.inr gq)).run (toP s))) =
      (handlerImpl (C := CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt) R_rs.handle (.inr gq)).run s :=
    fun s gq => pSatKg_handle_sat_eq_reSamp S ℓ b qStart w hw0 hqSub2 MP s gq
  have hLoop : ∀ {α : Type} (oa : OracleComp (unifSpec + BhCliG S ℓ) α) (s : R_rs.σ.denote) (corr : ℕ → Bool),
      (fun p : α × (P_sat.σ.denote × (ℕ → Bool)) => ((p.1, p.2.2), toR p.2.1)) <$>
        simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) ((simulateQ wGuard oa).run (toP s, corr)) =
        (simulateQ (hop1KeygenHndlHandler S ℓ b qStart w hw0) ((simulateQ (guardStepKg S ℓ) oa).run corr)).run s := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; simp only [simulateQ_pure, StateT.run_pure, map_pure]; rfl
    | query_bind q oa ih =>
        intro s corr
        rcases q with u | ((kq | cq) | ⟨i, sqL | P⟩)
        · simp only [simulateQ_bind, simulateQ_liftQ_kg, simulateQ_spec_q_kg, simulateQ_stateT_query_kg,
            StateT.run_bind, wGuard, wImplFsGuardClampOf, guardStepKg, hop1KeygenHndlHandler,
            StateT.run_lift, map_bind, bind_assoc, pure_bind]
          exact bind_congr fun a => ih a s corr
        · by_cases hRev : kq = .revealDhSecrets
          · subst hRev
            have hStepL : simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
                  ((wGuard (.inr (.inl (.inl .revealDhSecrets)))).run (toP s, corr)) =
                (fun kr => (clampDhSecretsResp kr, (toP s, corr))) <$>
                  query (spec := unifSpec + BhGA S ℓ) (.inr (.inl (.inl .revealDhSecrets))) := by
              dsimp only [wGuard, wImplFsGuardClampOf, StateT.run_mk]
              rw [simulateQ_map, simulateQ_spec_q_kg]; rfl
            have hStepR : (hop1KeygenHndlHandler S ℓ b qStart w hw0 (.inr (.inl (.inl .revealDhSecrets)))).run s =
                (fun kr => (clampDhSecretsResp kr, s)) <$>
                  query (spec := unifSpec + BhG S ℓ) (.inr (.inl (.inl .revealDhSecrets))) := rfl
            have hGuardRev : (simulateQ (guardStepKg S ℓ)
                  (liftM (OracleSpec.query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inl .revealDhSecrets)))) >>= oa)).run corr =
                liftM (OracleSpec.query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inl .revealDhSecrets)))) >>=
                  fun kr => (simulateQ (guardStepKg S ℓ) (oa kr)).run corr := by
              rw [simulateQ_bind, simulateQ_liftQ_kg]; dsimp only [guardStepKg]
              rw [StateT.run_bind, StateT.run_lift, bind_assoc]
              exact bind_congr fun kr => by rw [pure_bind]
            rw [hGuardRev]
            simp only [simulateQ_bind, simulateQ_liftQ_kg, StateT.run_bind]
            rw [hStepL, hStepR, map_bind, bind_map_left, bind_map_left]
            exact bind_congr fun kr => ih (clampDhSecretsResp kr) s corr
          · have hEqH := hop1KeygenHndlHandler_inl_inl_of_ne S ℓ b qStart w hw0 hRev
            have hEqW := wImplFsGuardClampOf_inl_inl_of_ne eW P_sat.handle hRev
            have hGuardK : (simulateQ (guardStepKg S ℓ)
                  (liftM (OracleSpec.query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inl kq)))) >>= oa)).run corr =
                liftM (OracleSpec.query (spec := unifSpec + BhCliG S ℓ) (.inr (.inl (.inl kq)))) >>=
                  fun r => (simulateQ (guardStepKg S ℓ) (oa r)).run corr := by
              rw [simulateQ_bind, simulateQ_liftQ_kg]; dsimp only [guardStepKg]
              simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]; rfl
            rw [hGuardK]
            simp only [simulateQ_bind, simulateQ_liftQ_kg, StateT.run_bind, hEqH, hEqW,
              wGuard, StateT.run_mk, map_bind, bind_assoc, pure_bind]
            rw [hStep s (.inl (.inl kq))]
            exact bind_congr fun p => ih p.1 p.2 corr
        · simp only [simulateQ_bind, simulateQ_liftQ_kg, simulateQ_stateT_query_kg,
            StateT.run_bind, wGuard, wImplFsGuardClampOf, guardStepKg, hop1KeygenHndlHandler,
            StateT.run_mk, StateT.run_lift, map_bind, bind_assoc, pure_bind]
          rw [hStep s (.inl (.inr cq))]
          exact bind_congr fun p => ih p.1 p.2 corr
        · simp only [simulateQ_bind, simulateQ_liftQ_kg,
            StateT.run_bind, wGuard, wImplFsGuardClampOf, guardStepKg, StateT.run_mk,
            StateT.run_get, map_bind, bind_assoc, pure_bind]
          split_ifs
          · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
            exact ih (bhSmDefaultWithSpqr (.inl sqL)) s corr
          · simp only [StateT.run_lift, simulateQ_bind, simulateQ_stateT_query_kg, StateT.run_bind,
              simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
            rw [hStep s (.inr ⟨i, .inl sqL⟩)]
            exact bind_congr fun p => ih p.1 p.2 corr
        · have hGuardP : (simulateQ (guardStepKg S ℓ)
                (liftM (OracleSpec.query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr ⟨i, .inr P⟩))) >>= oa)).run corr =
              liftM (OracleSpec.query (spec := unifSpec + BhCliG S ℓ) (.inr (.inr ⟨i, .inr P⟩))) >>=
                fun r => (simulateQ (guardStepKg S ℓ) (oa r)).run (if r.isSome then Function.update corr i true else corr) := by
            rw [simulateQ_bind, simulateQ_liftQ_kg]; dsimp only [guardStepKg]
            simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
            refine bind_congr fun r => ?_
            split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          rw [hGuardP]
          simp only [simulateQ_bind, simulateQ_liftQ_kg, StateT.run_bind, wGuard, wImplFsGuardClampOf,
            StateT.run_mk, map_bind, bind_assoc, pure_bind]
          rw [hStep s (.inr ⟨i, .inr P⟩)]
          exact bind_congr fun p => ih p.1 p.2 (if p.1.isSome then Function.update corr i true else corr)
  have hLoop' : ∀ (s : R_rs.σ.denote),
      (fun p : Bool × (P_sat.σ.denote × (ℕ → Bool)) => (p.1, toR p.2.1)) <$>
        simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          ((simulateQ wGuard (cliGameAdversaryReassoc A)).run (toP s, fun _ => false)) =
        (simulateQ (hop1KeygenHndlHandler S ℓ b qStart w hw0)
          (cliGameAdversaryReassoc (guardPostCorrCli A))).run s := fun s => by
    rw [cliGameAdversaryReassoc_guardPostCorrCli_eq]
    have h1 := congrArg ((fun p : (Bool × (ℕ → Bool)) × R_rs.σ.denote => (p.1.1, p.2)) <$> ·)
      (hLoop (cliGameAdversaryReassoc A) s (fun _ => false))
    rw [Functor.map_map] at h1
    rw [StateT.run', simulateQ_map, StateT.run_map]
    exact h1
  dsimp only [wireRed, cliDslBA_hop1KeygenHndl]
  simp only [simulateQ_bind, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind]
  rw [hInit]
  refine bind_congr fun p₀ => ?_
  have hL := hLoop' p₀.2
  rw [map_eq_bind_pure_comp] at hL
  refine Eq.trans ?_ (congrArg (· >>= fun __x => R_rs.finish.eval (.cons __x.2 (.cons __x.1 .nil))) hL)
  symm; rw [bind_assoc]; symm
  exact bind_congr fun p₁ => by dsimp only [Function.comp, toR]; rw [pure_bind]; exact hFin p₁.2.1 p₁.1

private structure KgWrapEnv where
  S : Setup
  ℓ : ℕ
  qep : ℕ
  b : QueryBudget
  qStart : ℕ
  qs : ℕ → ℕ
  w : ℕ
  n : ℕ
  hwWin : RAMWordWindow w
  hS : SetupFits32 S
  hℓ : ℓ < 10 ^ 6
  hW : RAMWidthOK w
    (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))

namespace KgWrapEnv

abbrev hw0 (E : KgWrapEnv) : 0 < E.w := hwPos E.hwWin
abbrev nH (E : KgWrapEnv) : ℕ := hndlCliWireBound E.S E.b E.qStart E.n
abbrev qDR (E : KgWrapEnv) : ℕ := ∑ k ∈ Finset.range E.qStart, E.qs k
abbrev qTot (E : KgWrapEnv) : ℕ := E.b.q_total + E.qStart + E.qDR
abbrev nAns (E : KgWrapEnv) : ℕ := sessionGameAnsBound E.ℓ E.qep E.nH
abbrev nIO (E : KgWrapEnv) : ℕ := sessionIOBound E.ℓ E.qep E.nH
abbrev c1 (E : KgWrapEnv) : ℕ := cliAdapterStepCostMin E.S E.ℓ E.b E.qStart E.qDR
abbrev counts (E : KgWrapEnv) : Fin 2 → ℕ := bhKindCounts E.b E.qStart E.qDR
abbrev cBase (E : KgWrapEnv) : ℕ := hndlHop1CorrBase E.S E.ℓ E.qep E.b E.qStart E.qs E.nH
abbrev ramT (E : KgWrapEnv) : ℕ := ramTime E.c1 E.qTot E.nIO
abbrev W (E : KgWrapEnv) := MPrimGA E.ℓ X25519Pt + BhGA E.S E.ℓ
abbrev ws (E : KgWrapEnv) := adapterWire E.S E.ℓ
noncomputable abbrev qcSpec (E : KgWrapEnv) := cliHop1QueryCodecSpecTotal E.S E.ℓ E.w E.hwWin E.hℓ
noncomputable abbrev eW (E : KgWrapEnv) := adapterWireIsoR E.S E.ℓ E.w E.hw0
abbrev ansW (E : KgWrapEnv) : E.W.Domain → ℕ :=
  ansBudgetSum (W₁ := MPrimGA E.ℓ X25519Pt) (W₂ := BhGA E.S E.ℓ)
    (mprimAnsBudget E.ℓ) (hndlBhAnsBudget E.S E.ℓ E.b E.qStart)
abbrev ansT (E : KgWrapEnv) : E.W.Domain → ℕ :=
  ansBudgetSum (W₁ := MPrimGA E.ℓ X25519Pt) (W₂ := BhGA E.S E.ℓ)
    (mprimAnsBudget E.ℓ) (bhAnsBudgetTight E.S E.ℓ)
abbrev honestH (E : KgWrapEnv) := hndlHop1HonestW E.w E.S E.ℓ E.b E.qStart
abbrev castImpl (E : KgWrapEnv) := hndlKgCastImpl E.w E.S E.ℓ E.b E.qStart
abbrev memOK (E : KgWrapEnv) : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < E.ramT
noncomputable abbrev pSat (E : KgWrapEnv) := cliAdapterHop1KeygenPureSat E.S E.ℓ E.b E.qStart E.w E.hw0
abbrev Reach (E : KgWrapEnv) := Hop1KeygenReach E.S E.ℓ E.b E.qStart E.w E.hw0
noncomputable abbrev B (E : KgWrapEnv) :=
  hndlKeygenHop1BaseBundle E.S E.ℓ E.qep E.b E.qStart E.qs E.w E.nH E.hwWin E.hS E.hℓ E.hW
noncomputable abbrev pI1 (E : KgWrapEnv) : RAMProgram numRegs := E.B.pI1
noncomputable abbrev pH1 (E : KgWrapEnv) : RAMProgram numRegs := E.B.pH1
noncomputable abbrev pF1 (E : KgWrapEnv) : RAMProgram numRegs := E.B.pF1
noncomputable abbrev Rh (E : KgWrapEnv) :=
  hndlKeygenHop1Transducer E.S E.ℓ E.qep E.b E.qStart E.qs E.w E.nH E.hwWin E.hS E.hℓ E.hW
noncomputable abbrev pI (E : KgWrapEnv) : RAMProgram (numRegs + 8) := E.Rh.initP
noncomputable abbrev pH (E : KgWrapEnv) : RAMProgram (numRegs + 8) := E.Rh.handleP
noncomputable abbrev pF (E : KgWrapEnv) : RAMProgram (numRegs + 8) := E.Rh.finishP
noncomputable abbrev epPC (E : KgWrapEnv) : ℕ := 112 + (E.pH1.length - 1)
noncomputable abbrev clampPC (E : KgWrapEnv) : ℕ := E.epPC + 12
noncomputable abbrev wGuard (E : KgWrapEnv) := wImplFsGuardClampOf (S := E.S) (ℓ := E.ℓ) E.eW E.pSat.handle
noncomputable abbrev tH1 (E : KgWrapEnv) (gq : (BhCliGA E.S E.ℓ).Domain) : ℕ :=
  stepFuel E.w E.B.tS1 [hop1KeygenKFuel0 E.S E.ℓ E.b E.qStart E.nIO, hop1KFuel1 E.nIO] E.ws.game gq
noncomputable abbrev tH (E : KgWrapEnv) (gq : (BhCliGA E.S E.ℓ).Domain) : ℕ :=
  stepFuel E.w E.Rh.tStep E.Rh.tStepK E.ws.game gq
abbrev rem' (E : KgWrapEnv) (rem : Fin 2 → ℕ) (gq : (BhCliGA E.S E.ℓ).Domain) : Fin 2 → ℕ :=
  Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
abbrev invL (E : KgWrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot E.Rh.r) : Prop :=
  m ≤ E.qTot ∧ (∀ k, rem k ≤ E.counts k) ∧ E.memOK snap.touched ∧
  ∃ s, E.B.InvN m rem (proj8Lt E.cBase snap) s ∧ E.Reach m s
abbrev invC (E : KgWrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot (numRegs + 8))
    (st : E.pSat.σ.denote × (ℕ → Bool)) : Prop :=
  m ≤ E.qTot ∧ (∀ k, rem k ≤ E.counts k) ∧ E.memOK snap.touched ∧
  E.B.InvN m rem (proj8Lt E.cBase snap) st.1 ∧ E.Reach m st.1 ∧
  (∀ k < E.qStart, (snap.data.mem (E.cBase + k) ≠ 0) ↔ st.2 k = true) ∧
  (∀ k, E.qStart ≤ k → st.2 k = false)

attribute [local irreducible] cliAdapterHop1KeygenPureSat

structure KgWrapFacts (E : KgWrapEnv) : Prop where
  hW_lt : (16 * E.ramT + E.nIO + 1) * (E.w + 1) < 2 ^ E.w
  hPow64 : 2 ^ 64 ≤ 2 ^ E.w
  hnIO_ge_28 : 2 ^ 28 ≤ E.nIO
  hnHLeIO : E.nH ≤ E.nIO
  hnAnsLeIO : E.nAns ≤ E.nIO
  hRamGe : 1024 * (E.nIO + 1) ≤ E.ramT
  hCorrAdd : E.cBase + E.qStart = E.ramT
  hCorrBaseGeHB : compNatHB E.nIO ≤ E.cBase
  hFitCorrEnd : Fits E.w (E.cBase + E.qStart)
  hqSub2 : E.qStart ≤ 2 ^ (E.w - 2)
  hq192 : E.qStart < 2 ^ 192
  hLawW : LawfulBitCodec E.W.Domain
  hNE : ShortAnsNonemptyAt E.W E.ansW
  hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → E.memOK s₂ → E.memOK s₁
  hBaseCard : (Finset.range E.ramT).card ≤ E.ramT
  hBaseMem : E.memOK (Finset.range E.ramT)
  hCorrTch : ∀ k < E.qStart, E.cBase + k ∈ Finset.range E.ramT
  hRemUpd : ∀ (rem : Fin 2 → ℕ) (gq : (BhCliGA E.S E.ℓ).Domain),
    (∀ k, rem k ≤ E.counts k) → ∀ k, E.rem' rem gq k ≤ E.counts k
  hSliceI : ∀ k, E.pI[k + 0]? = (E.pI1[k]?).map (shiftLiftInstr8 0)
  hSliceF : ∀ k, E.pF[k + 0]? = (E.pF1[k]?).map (shiftLiftInstr8 0)
  hSliceH_pre73 : ∀ j < 73, E.pH[j]? = (hndlHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase)[j]?
  hSliceH_body : ∀ k < E.pH1.length - 1, E.pH[k + 112]? = (E.pH1[k]?).map (shiftLiftInstr8 112)
  hSliceH_ep : ∀ j < 12,
    E.pH[(E.pH1.length - 1 + 112) + j]? =
    (corrEpilogueCode (r := numRegs) E.qStart E.cBase (E.pH1.length - 1 + 112)
      ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[j]?
  hSliceRev33 : ∀ j < 33, E.pH[78 + j]? = (revDhHandlerCode (r := numRegs) E.w 1769 13 78)[j]?
  hSliceRevJmp : E.pH[78 + 33]? = some (.jump E.clampPC)
  hSliceClamp : ∀ j < 96, E.pH[E.clampPC + j]? = (clampDhSecretsCode (r := numRegs) E.w E.clampPC)[j]?
  hSliceHalt : E.pH[E.clampPC + 96]? = some (.halt s0 s1)
  hSliceCorr : ∀ j < 5, E.pH[73 + j]? = (corrHandlerCode (r := numRegs))[j]?
  hFuelDeltaAll : ∀ gq : (BhCliGA E.S E.ℓ).Domain,
    E.tH1 gq + (if bhQueryKind gq = 0 then 5 * (E.nIO + 1) else E.nIO + 1) ≤ E.tH gq
  hHonSub : ∀ q a, E.honestH q a → ShortAnsAt E.W E.ansW q a
  hCastAns : AnswersIn (E.castImpl ∘ₛ E.eW.impl) E.qcSpec.A
  hCastInr : ∀ q : E.W.Domain, q ≠ (.inr (.inl (.inl .revealDhSecrets)) : E.W.Domain) →
    E.castImpl (.inr q) = restrictHonest E.honestH (.inr q)
  hHonA : ∀ g x a, E.eW.toQ ⟨g, x⟩ ≠ (.inr (.inl (.inl .revealDhSecrets)) : E.W.Domain) →
    E.honestH (E.eW.toQ ⟨g, x⟩) a → E.qcSpec.A g x (E.eW.ansBack ⟨g, x⟩ a)

theorem facts (E : KgWrapEnv) : E.KgWrapFacts := by
  have hCorrGt := hndlHop1Base_corrBase_gt_HB E.S E.ℓ E.qep E.b E.qStart E.qs E.nH
  have hCorrLe : E.qStart ≤ E.ramT := by
    dsimp only [ramT, c1, qTot, qDR, nIO] at hCorrGt ⊢; omega
  obtain ⟨hW_lt, _, hqSub2, hq192⟩ := width_ramTime_bounds_kg E.qStart E.hwWin E.hW hCorrLe
  have hCorrAdd : E.cBase + E.qStart = E.ramT := by
    dsimp only [cBase, hndlHop1CorrBase, ramT, c1, qTot, qDR, nIO] at hCorrGt ⊢; omega
  have hMulW : 16 * E.ramT + E.nIO + 1 ≤ (16 * E.ramT + E.nIO + 1) * (E.w + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hPreLen : (hndlKeygenHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase E.clampPC).length = 112 :=
    hndlKeygenHop1FsPrologue_length _ _ _ _
  have hBodyLen : (shiftLift8 (r := numRegs) 112 E.pH1.dropLast).length = E.pH1.length - 1 := by
    rw [RamGadgets.shiftLift8_length, List.length_dropLast]
  have hL12 : (hndlKeygenHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase E.clampPC ++
      shiftLift8 (r := numRegs) 112 E.pH1.dropLast).length = E.epPC := by
    rw [List.length_append, hPreLen, hBodyLen]
  have hSlicePre : ∀ j < 112,
      E.pH[j]? = (hndlKeygenHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase E.clampPC)[j]? := fun j hj => by
    change (hndlKeygenHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase E.clampPC ++
      shiftLift8 (r := numRegs) 112 E.pH1.dropLast ++ _)[j]? = _
    rw [List.getElem?_append_left (by rw [hL12]; dsimp [epPC]; omega),
      List.getElem?_append_left (by rw [hPreLen]; exact hj)]
  have hSliceTail : ∀ j,
      E.pH[E.epPC + j]? =
      (corrEpilogueCode (r := numRegs) E.qStart E.cBase E.epPC ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩ ++
        clampDhSecretsCode (r := numRegs) E.w E.clampPC ++ [.halt s0 s1])[j]? := fun j => by
    change (hndlKeygenHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase E.clampPC ++
      shiftLift8 (r := numRegs) 112 E.pH1.dropLast ++ _)[E.epPC + j]? = _
    rw [List.getElem?_append_right (by rw [hL12]; omega), hL12, Nat.add_sub_cancel_left]
  obtain ⟨hHonSub, hCastAns, hCastInr, hHonA⟩ := hndlKgCastImpl_props E.S E.ℓ E.b E.qStart E.w E.hwWin E.hℓ
  refine ⟨hW_lt, Nat.pow_le_pow_right (by decide) E.hwWin.1,
    by dsimp only [nIO, sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; omega,
    by dsimp only [nIO, sessionIOBound, sessionGameAnsBound]; omega,
    by dsimp only [nAns, nIO, sessionIOBound]; omega,
    by unfold ramT ramTime ramTimeK ramQueryIOK ramTime0
       have : 1 * (E.nIO + 1) ≤ (E.qTot + 1) * (E.nIO + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
       omega,
    hCorrAdd,
    by dsimp only [cBase, hndlHop1CorrBase, ramT, c1, qTot, qDR, nIO] at hCorrGt ⊢; omega,
    by rw [hCorrAdd]; dsimp only [ramT, c1, qTot, qDR, nIO, nH] at hMulW ⊢; exact lt_of_le_of_lt (by omega) hW_lt,
    hqSub2, hq192,
    lawfulBitCodec_sum (lawful_mPrimG_domain E.ℓ X25519Pt lawful_x25519Pt) (lawful_bhGADomain E.S E.ℓ),
    Computational.Proofs.WordRAM.Link.BankedChainLinkers.shortAnsNonemptyAt_sum
      (shortAnsNonemptyAt_mprim_kg E.ℓ) (shortAnsNonemptyAt_hndlBh E.S E.ℓ E.b E.qStart),
    fun _ _ hSub hm a ha => hm a (hSub ha),
    by simp, fun _ ha => Finset.mem_range.mp ha,
    fun k hk => Finset.mem_range.mpr (by omega),
    fun rem gq hrem k => by
      dsimp only [rem']
      by_cases heq : bhQueryKind gq = k
      · subst heq; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hrem _)
      · rw [Function.update_of_ne (Ne.symm heq)]; exact hrem k,
    fun k => by change (liftRegs8 (r := numRegs) E.pI1)[k + 0]? = _; simp [liftRegs8, shiftLift8],
    fun k => by change (liftRegs8 (r := numRegs) E.pF1)[k + 0]? = _; simp [liftRegs8, shiftLift8],
    fun j hj => (hSlicePre j (by omega)).trans (hndlKeygenHop1FsPrologue_getElem?_lt111 E.w E.qStart E.cBase E.clampPC j (by omega)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun gq => stepFuel_add_k_le_kg _ (hop1KeygenKFuel0 E.S E.ℓ E.b E.qStart E.nIO) (hop1KFuel1 E.nIO)
      (5 * (E.nIO + 1)) (E.nIO + 1) (by omega) gq,
    hHonSub, hCastAns, hCastInr, hHonA⟩
  · intro k hk
    change (hndlKeygenHop1FsPrologue (r := numRegs) E.w E.qStart E.cBase E.clampPC ++
      shiftLift8 (r := numRegs) 112 E.pH1.dropLast ++ _)[k + 112]? = (E.pH1[k]?).map (shiftLiftInstr8 112)
    rw [List.getElem?_append_left (by rw [hL12]; dsimp [epPC]; omega),
      List.getElem?_append_right (by rw [hPreLen]; omega), hPreLen, Nat.add_sub_cancel]
    unfold shiftLift8; rw [List.getElem?_map]; congr 1
    rw [List.dropLast_eq_take, List.getElem?_take_of_lt hk]
  · intro j hj
    rw [show E.pH1.length - 1 + 112 = E.epPC by dsimp [epPC]; omega, hSliceTail j]
    rw [List.getElem?_append_left (by simp [corrEpilogueCode_length, clampDhSecretsCode_length]; omega),
      List.getElem?_append_left (by rw [corrEpilogueCode_length]; exact hj)]
  · intro j hj
    rw [hSlicePre (78 + j) (by omega), hndlKeygenHop1FsPrologue_getElem?_lt111 E.w E.qStart E.cBase E.clampPC (78 + j) (by omega)]
    unfold hndlHop1FsPrologue
    have hL : ([RAMInstr.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2,
        .branch (.eq s4 s2) 14, .const s4 12, .branch (.eq s1 s4) 10, .const s7 E.qStart, .jump 112,
        .const s4 884, .branch (.eq s3 s4) 78, .const s7 E.qStart, .jump 112] ++
        scanSmGuardCode E.w E.qStart E.cBase 14 73 112 ++ corrHandlerCode : RAMProgram (numRegs + 8)).length = 78 := rfl
    rw [List.getElem?_append_right (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]
  · exact (hSlicePre 111 (by decide)).trans (hndlKeygenHop1FsPrologue_getElem?_111 E.w E.qStart E.cBase E.clampPC)
  · intro j hj
    rw [show E.clampPC + j = E.epPC + (12 + j) by dsimp [clampPC]; omega, hSliceTail (12 + j)]
    rw [List.getElem?_append_left (by simp [corrEpilogueCode_length, clampDhSecretsCode_length]; omega),
      List.getElem?_append_right (by rw [corrEpilogueCode_length]; omega), corrEpilogueCode_length, Nat.add_sub_cancel_left]
  · rw [show E.clampPC + 96 = E.epPC + 108 by dsimp [clampPC], hSliceTail 108]
    rw [List.getElem?_append_right (by simp [corrEpilogueCode_length, clampDhSecretsCode_length])]
    simp [corrEpilogueCode_length, clampDhSecretsCode_length]
  · intro j hj
    rw [hSlicePre (73 + j) (by omega), hndlKeygenHop1FsPrologue_getElem?_lt111 E.w E.qStart E.cBase E.clampPC (73 + j) (by omega)]
    unfold hndlHop1FsPrologue
    have hL : ([RAMInstr.const s0 0, .load s1 s0, .const s2 1, .load s3 s2, .bin .and s4 s3 s2,
        .branch (.eq s4 s2) 14, .const s4 12, .branch (.eq s1 s4) 10, .const s7 E.qStart, .jump 112,
        .const s4 884, .branch (.eq s3 s4) 78, .const s7 E.qStart, .jump 112] ++
        scanSmGuardCode E.w E.qStart E.cBase 14 73 112 : RAMProgram (numRegs + 8)).length = 73 := rfl
    rw [List.getElem?_append_left (by simp [RamGadgets.corrHandlerCode_length]; omega),
      List.getElem?_append_right (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]

theorem wrap_init_shift (E : KgWrapEnv) (F : E.KgWrapFacts) :
    let snapFnI := unproj8Lt E.cBase (RAMSnapshot.empty (numRegs + 8)).data.regs
      (RAMSnapshot.empty (numRegs + 8)).data.mem
      ((RAMSnapshot.empty (numRegs + 8)).touched.filter (E.cBase ≤ ·))
    (RAMPhaseHaltsStepAt E.W E.w E.pI E.Rh.tInit 0 E.ramT E.ansW E.memOK
        (fun _ snap₀ => E.invL E.qTot E.counts snap₀) (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere E.W E.w (hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.pI E.Rh.tInit E.ansW
        (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ())) ∧
    RAMPhaseHaltsStepAt E.W E.w E.pI1 E.B.tI1 0 E.ramT E.ansW
      (fun t => ∀ a ∈ t, a < E.cBase)
      (fun _ snap₀ => (∃ s, E.B.InvN E.qTot E.counts snap₀ s ∧ E.Reach E.qTot s) ∧
        ∀ a, E.cBase ≤ a → snap₀.data.mem a = 0)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    (simulateQ E.castImpl (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI1 E.B.tI1
        (RAMSnapshot.empty numRegs) (BitCodec.encode ())) =
      simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI1 E.B.tI1
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()))) ∧
    (simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI E.Rh.tInit
        (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ())) =
      (fun p => (p.1, snapFnI p.2)) <$> simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI1 E.B.tI1
          (RAMSnapshot.empty numRegs) (BitCodec.encode ()))) := by
  intro snapFnI
  obtain ⟨cI₀, hLoadI₀, hRunI₀⟩ := E.B.hInitHaltsLt.1
  have hqI0 : cI₀.queries = 0 := (ramLoad_eq_some_props_kg hLoadI₀).2.2.2.2.1
  have hI_ans := ramRunHaltsAt_zeroRemQueries_congr (ans₁ := E.ansT) (ans₂ := E.ansW)
    (qBufOK' := hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.B.tI1 hqI0 hRunI₀
  have hWfI : wordsFor E.w (BitCodec.encode ()).length ≤ 1 := by
    have hw0 := E.hw0
    change wordsFor E.w 0 ≤ 1; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]; omega
  have hInLtI : 1 + wordsFor E.w (BitCodec.encode ()).length ≤ E.cBase := by
    have := F.hCorrBaseGeHB; dsimp only [compNatHB] at this; omega
  have hI_mem0 : ∀ a, E.cBase ≤ a → cI₀.data.mem a = 0 := fun a ha => by
    rw [(ramLoad_eq_some_props_kg hLoadI₀).2.2.2.2.2.2.1]
    exact (writeWords_input_ge _ _ _ _ (by rw [packBits_length E.hw0]; omega)).trans rfl
  have hI_runM := ramRunHaltsAt_preserves_mem_ge_kg hI_mem0 hI_ans.1
  have hLoadI_p : ramLoad E.w (proj8Lt E.cBase (RAMSnapshot.empty (numRegs + 8))) (BitCodec.encode ()) = some cI₀ := by
    simpa [proj8Lt_empty] using hLoadI₀
  obtain ⟨cI_h, hLI_h, hRelI⟩ := ramLoad_of_proj8Lt_kg (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ()) hInLtI E.hw0 hLoadI_p
  have hBS_I : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < E.cBase) →
      (t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (E.cBase ≤ ·)).card ≤ E.ramT ∧
      E.memOK (t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (E.cBase ≤ ·)) := fun t₀ ht₀ => by
    have hAll : ∀ a ∈ t₀ ∪ (RAMSnapshot.empty (numRegs + 8)).touched.filter (E.cBase ≤ ·), a < E.ramT := fun a ha => by
      simp [RAMSnapshot.empty] at ha; have := ht₀ a ha; have := F.hCorrAdd; omega
    exact ⟨le_trans (Finset.card_le_card fun x hx => Finset.mem_range.mpr (hAll x hx)) (by rw [Finset.card_range]), hAll⟩
  have hShiftI_all := ramRun_shiftLift8_lt (P := E.honestH) E.hw0 F.hSliceI
    (le_of_eq (Nat.add_zero E.B.tI1)) F.hNE F.hHonSub hBS_I le_rfl hRelI hI_runM hI_ans.2
  have hShiftI : simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI E.Rh.tInit
        (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ())) =
      (fun p => (p.1, snapFnI p.2)) <$> simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI1 E.B.tI1
          (RAMSnapshot.empty numRegs) (BitCodec.encode ())) := by
    change simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI E.B.tI1
        (RAMSnapshot.empty (numRegs + 8)) (BitCodec.encode ())) = _
    have hEq := evalRAMPhase_of_ramRunWithin_lt_restrictHonest F.hHonSub hLI_h hLoadI_p
      (Nat.zero_le E.B.tI1) (PureExec.refl (memOK := E.memOK) cI_h) hI_runM (fun _ => snapFnI) hShiftI_all.2.2
    rw [proj8Lt_empty] at hEq; exact hEq
  refine ⟨⟨⟨cI_h, hLI_h, ramRunHaltsAt_mono_post_kg (fun _ _ hm ⟨snap₀, ⟨hp₀, hM0⟩, hT0, hEq⟩ => by
      refine ⟨le_rfl, fun _ => le_rfl, hm, ?_⟩
      rw [hEq, proj8Lt_unproj8Lt _ _ _ (fun a ha => (Finset.mem_filter.mp ha).2) snap₀ hM0 hT0]; exact hp₀) hShiftI_all.1⟩,
    fun _ hL' => by cases Option.some.inj (hLI_h.symm.trans hL'); exact hShiftI_all.2.1⟩,
    ⟨cI₀, hLoadI₀, hI_runM⟩, ?_, hShiftI⟩
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase
  rw [show ramLoad E.w (RAMSnapshot.empty numRegs) (BitCodec.encode ()) = some cI₀ from hLoadI₀]; dsimp only
  rw [simulateQ_bind, simulateQ_bind]
  have hRunEq : simulateQ E.castImpl (ramRunWithin E.w RAMMacros.none E.pI1 E.B.tI1 E.B.tI1 cI₀) =
      simulateQ (restrictHonest E.honestH) (ramRunWithin E.w RAMMacros.none E.pI1 E.B.tI1 E.B.tI1 cI₀) :=
    ramRunWithin_zeroRemQueries_impl_eq_kg (impl₁ := E.castImpl) (impl₂ := restrictHonest E.honestH) (fun _ => rfl) E.B.tI1 cI₀ hqI0 hI_ans.1
  exact (congrArg (· >>= _) hRunEq).trans (bind_congr fun o => by cases o <;> simp)

theorem wrap_fin_shift (E : KgWrapEnv) (F : E.KgWrapFacts) (m : ℕ) (rem : Fin 2 → ℕ)
    (snap : RAMSnapshot (numRegs + 8)) (s : E.pSat.σ.denote) (bOut : Bool)
    (hqLe : m ≤ E.qTot) (hrem : ∀ k, rem k ≤ E.counts k) (hTch : E.memOK snap.touched)
    (hI : E.B.InvN m rem (proj8Lt E.cBase snap) s) (hR : E.Reach m s) :
    let snapFnF := unproj8Lt E.cBase snap.data.regs snap.data.mem (snap.touched.filter (E.cBase ≤ ·))
    (RAMPhaseHaltsStepAt E.W E.w E.pF E.Rh.tFin 0 E.ramT E.ansW E.memOK
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail)) snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere E.W E.w (hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.pF E.Rh.tFin E.ansW snap (BitCodec.encode bOut)) ∧
    (simulateQ E.castImpl (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF1 E.B.tF1
        (proj8Lt E.cBase snap) (BitCodec.encode bOut)) =
      simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF1 E.B.tF1
        (proj8Lt E.cBase snap) (BitCodec.encode bOut))) ∧
    (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF E.Rh.tFin snap (BitCodec.encode bOut)) =
      (fun p => (p.1, snapFnF p.2)) <$> simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF1 E.B.tF1 (proj8Lt E.cBase snap) (BitCodec.encode bOut))) := by
  intro snapFnF
  obtain ⟨⟨cF₀, hLoadF₀, hRunF₀⟩, _⟩ := E.B.hFinHaltsLt m rem (proj8Lt E.cBase snap) s bOut
    hqLe hrem (proj8Lt_touched_lt _ snap) hI hR
  have hqF0 : cF₀.queries = 0 := (ramLoad_eq_some_props_kg hLoadF₀).2.2.2.2.1
  have hF_ans := ramRunHaltsAt_zeroRemQueries_congr (ans₁ := E.ansT) (ans₂ := E.ansW)
    (qBufOK' := hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.B.tF1 hqF0 hRunF₀
  have hInLtF : 1 + wordsFor E.w (BitCodec.encode bOut).length ≤ E.cBase := by
    have : wordsFor E.w (BitCodec.encode bOut).length ≤ 1 := by
      rw [show (BitCodec.encode bOut).length = 1 by cases bOut <;> rfl]
      unfold wordsFor; simp only [Nat.ne_of_gt E.hw0, ↓reduceIte]
      rw [show 1 + E.w - 1 = E.w by omega, Nat.div_self E.hw0]
    have := F.hCorrBaseGeHB; dsimp only [compNatHB] at this; omega
  obtain ⟨cF_h, hLF_h, hRelF⟩ := ramLoad_of_proj8Lt_kg snap (BitCodec.encode bOut) hInLtF E.hw0 hLoadF₀
  have hBS_F : ∀ t₀ : Finset ℕ, (∀ a ∈ t₀, a < E.cBase) →
      (t₀ ∪ snap.touched.filter (E.cBase ≤ ·)).card ≤ E.ramT ∧
      E.memOK (t₀ ∪ snap.touched.filter (E.cBase ≤ ·)) := fun t₀ ht₀ => by
    have hAll : ∀ a ∈ t₀ ∪ snap.touched.filter (E.cBase ≤ ·), a < E.ramT := fun a ha => by
      rw [Finset.mem_union] at ha; rcases ha with ha | ha
      · have := ht₀ a ha; have := F.hCorrAdd; omega
      · exact hTch a (Finset.mem_filter.mp ha).1
    exact ⟨le_trans (Finset.card_le_card fun x hx => Finset.mem_range.mpr (hAll x hx)) (by rw [Finset.card_range]), hAll⟩
  have hF_run1 : ramRunHaltsAt E.W E.w E.pF1 E.B.tF1 0 E.ramT E.ansW _ _ E.B.tF1 cF₀ := hF_ans.1
  have hShiftF_all := ramRun_shiftLift8_lt (P := E.honestH) E.hw0 F.hSliceF
    (le_of_eq (Nat.add_zero E.B.tF1)) F.hNE F.hHonSub hBS_F le_rfl hRelF hF_run1 hF_ans.2
  have hShiftF : simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF E.Rh.tFin snap (BitCodec.encode bOut)) =
      (fun p => (p.1, snapFnF p.2)) <$> simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF1 E.B.tF1 (proj8Lt E.cBase snap) (BitCodec.encode bOut)) := by
    change simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF E.B.tF1 snap (BitCodec.encode bOut)) = _
    exact evalRAMPhase_of_ramRunWithin_lt_restrictHonest F.hHonSub hLF_h hLoadF₀
      (Nat.zero_le E.B.tF1) (PureExec.refl (memOK := fun _ => True) cF_h) hF_run1 (fun _ => snapFnF) hShiftF_all.2.2
  refine ⟨⟨⟨cF_h, hLF_h, ramRunHaltsAt_mono_post_kg (fun _ _ _ h => h.choose_spec.1) hShiftF_all.1⟩,
    fun _ hL' => by cases Option.some.inj (hLF_h.symm.trans hL'); exact hShiftF_all.2.1⟩, ?_, hShiftF⟩
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase
  rw [show ramLoad E.w (proj8Lt E.cBase snap) (BitCodec.encode bOut) = some cF₀ from hLoadF₀]; dsimp only
  rw [simulateQ_bind, simulateQ_bind]
  have hRunEq : simulateQ E.castImpl (ramRunWithin E.w RAMMacros.none E.pF1 E.B.tF1 E.B.tF1 cF₀) =
      simulateQ (restrictHonest E.honestH) (ramRunWithin E.w RAMMacros.none E.pF1 E.B.tF1 E.B.tF1 cF₀) :=
    ramRunWithin_zeroRemQueries_impl_eq_kg (impl₁ := E.castImpl) (impl₂ := restrictHonest E.honestH) (fun _ => rfl) E.B.tF1 cF₀ hqF0 hF_ans.1
  exact (congrArg (· >>= _) hRunEq).trans (bind_congr fun o => by cases o <;> simp)

private def handleProlDispPKg {S : Setup} {ℓ : ℕ} (qStart cBase : ℕ)
    (c_h0 cP : RAMCfg (numRegs + 8)) : (BhCliGA S ℓ).Domain → Prop
  | .inl (.inl .revealDhSecrets) => cP.pc = 78
  | .inr ⟨i, .inl _⟩ =>
      if i < qStart ∧ c_h0.data.mem (cBase + i) ≠ 0 then cP.pc = 73
      else cP.pc = 112 ∧ qStart ≤ cP.data.regs s7
  | .inr ⟨i, .inr _⟩ =>
      cP.pc = 112 ∧ (i < qStart → cP.data.regs s7 = i) ∧ (qStart ≤ i → qStart ≤ cP.data.regs s7)
  | _ => cP.pc = 112 ∧ qStart ≤ cP.data.regs s7

private theorem handleProlDispPKg_of_ne_revDh {S : Setup} {ℓ : ℕ} {qStart cBase : ℕ}
    {c_h0 cP : RAMCfg (numRegs + 8)} {kq : KeyIndQuery S}
    (hne : kq ≠ .revealDhSecrets) :
    handleProlDispPKg (ℓ := ℓ) qStart cBase c_h0 cP (.inl (.inl kq)) =
      (cP.pc = 112 ∧ qStart ≤ cP.data.regs s7) := by
  cases kq with
  | revealDhSecrets => exact absurd rfl hne
  | _ => rfl

structure HandleProlRes (E : KgWrapEnv) (pH1 : RAMProgram numRegs) (tH1 : ℕ)
    (pH : RAMProgram (numRegs + 8)) (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot (numRegs + 8))
    (s : E.pSat.σ.denote) (gq : (BhCliGA E.S E.ℓ).Domain) (tH_v : ℕ) where
  c₁₀ : RAMCfg numRegs
  c_h0 : RAMCfg (numRegs + 8)
  stepsP : ℕ
  cP : RAMCfg (numRegs + 8)
  hLoad10 : ramLoad E.w (proj8Lt E.cBase snap) (BitCodec.encode gq) = some c₁₀
  hRun10 : ramRunHaltsAt E.W E.w pH1 tH1 1 E.ramT E.ansT (fun t => ∀ a ∈ t, a < E.cBase)
    (fun out snap' => out.length ≤ E.nAns ∧
      BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
      ∃ s', E.B.InvN m (E.rem' rem gq) snap' s' ∧ E.Reach m s') tH1 c₁₀
  hCan10 : RAMPhaseCanonQueriesWhere E.W E.w (hop1KindMatchQBufOK E.S E.ℓ E.nIO (bhQueryKind gq))
    pH1 tH1 E.ansT (proj8Lt E.cBase snap) (BitCodec.encode gq)
  hHaltLast10 : ∀ out c_end, some (out, c_end) ∈ supportAnsAt (spec := E.W) E.ansT
    (_root_.MainSecurity.ramRunPhase E.w RAMMacros.none pH1 tH1 (proj8Lt E.cBase snap) (BitCodec.encode gq)) →
    c_end.pc = pH1.length - 1
  hLH0 : ramLoad E.w snap (BitCodec.encode gq) = some c_h0
  hRel0 : CfgLiftLtRel E.cBase 0 0 snap.data.regs snap.data.mem (snap.touched.filter (E.cBase ≤ ·)) c_h0 c₁₀
  hc0t : c_h0.time = 0
  hc0q : c_h0.queries = 0
  hc0regs : c_h0.data.regs = snap.data.regs
  hc0mem : c_h0.data.mem = writeWords snap.data.mem 0 ((BitCodec.encode gq).length :: packBits E.w (BitCodec.encode gq))
  hInLtPack : (packBits E.w (BitCodec.encode gq)).length + 1 ≤ E.cBase
  hInTch0 : Finset.range (wordsFor E.w (BitCodec.encode gq).length + 1) ⊆ c_h0.touched
  hMemCorr0 : ∀ k, c_h0.data.mem (E.cBase + k) = snap.data.mem (E.cBase + k)
  hFuelDelta : tH1 + (if bhQueryKind gq = 0 then 5 * (E.nIO + 1) else E.nIO + 1) ≤ tH_v
  hStepsP : stepsP ≤ hndlHop1FsPrologueSteps gq
  eProl : PureExec E.w tH_v E.ramT E.memOK pH stepsP c_h0 cP
  hMemP : cP.data.mem = c_h0.data.mem
  hTchPSub : cP.touched ⊆ Finset.range E.ramT
  hTchPLt : ∀ a < E.cBase, a ∈ cP.touched ↔ a ∈ c_h0.touched
  hEmbP : ∀ j : Fin numRegs, cP.data.regs (emb8 j) = c_h0.data.regs (emb8 j)
  hTimeP : cP.time = c_h0.time + stepsP
  hQP : cP.queries = c_h0.queries
  hDispP : handleProlDispPKg E.qStart E.cBase c_h0 cP gq

theorem HandleProlRes.corrSync_of_memHi {E : KgWrapEnv} {pH1 tH1 pH m rem snap s gq tH_v} (F : E.KgWrapFacts)
    (P : E.HandleProlRes pH1 tH1 pH m rem snap s gq tH_v) {corr : ℕ → Bool}
    (hCorrSync : ∀ k < E.qStart, (snap.data.mem (E.cBase + k) ≠ 0) ↔ corr k = true)
    {c' : RAMCfg (numRegs + 8)} (hMemHi : ∀ a ≥ compNatHB E.nIO, c'.data.mem a = P.cP.data.mem a) :
    ∀ k < E.qStart, (c'.data.mem (E.cBase + k) ≠ 0) ↔ corr k = true := fun k hk => by
  rw [hMemHi (E.cBase + k) (by have := F.hCorrBaseGeHB; omega), congrFun P.hMemP _, P.hMemCorr0 k]
  exact hCorrSync k hk

theorem mkHandleProl (E : KgWrapEnv) (F : E.KgWrapFacts) (m : ℕ) (rem : Fin 2 → ℕ)
    (snap : RAMSnapshot (numRegs + 8)) (s : E.pSat.σ.denote) (gq : (BhCliGA E.S E.ℓ).Domain)
    (hm : m < E.qTot) (hpos : 0 < rem (bhQueryKind gq)) (hrem : ∀ k, rem k ≤ E.counts k)
    (hTch : E.memOK snap.touched) (hI : E.B.InvN (m + 1) rem (proj8Lt E.cBase snap) s)
    (hR : E.Reach (m + 1) s) (hlen : (BitCodec.encode gq).length ≤ E.nH)
    (tH_v : ℕ) (hFuelDelta : E.tH1 gq + (if bhQueryKind gq = 0 then 5 * (E.nIO + 1) else E.nIO + 1) ≤ tH_v) :
    Nonempty (E.HandleProlRes E.pH1 (E.tH1 gq) E.pH m rem snap s gq tH_v) := by
  obtain ⟨⟨c₁₀, hLoad10, hRun10Raw⟩, hCan10⟩ := E.B.hHandleHaltsLt m rem (proj8Lt E.cBase snap) s gq
    hm hpos hrem (proj8Lt_touched_lt _ snap) hI hR hlen
  have hRun10 := ramRunHaltsAt_mono_post_kg
    (post₂ := fun out snap' => out.length ≤ E.nAns ∧
      BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
      ∃ s', E.B.InvN m (E.rem' rem gq) snap' s' ∧ E.Reach m s')
    (fun out snap' _ ⟨hOutL, hEnc, hRest⟩ =>
      ⟨le_trans hOutL (cliGameAnsBudget_le_sessionGameAnsBound_kg E.S E.ℓ E.qep E.nH gq), hEnc, hRest⟩)
    hRun10Raw
  have hInLtH : 1 + wordsFor E.w (BitCodec.encode gq).length ≤ E.cBase := by
    clear hFuelDelta
    have := wordsFor_le_self E.w (BitCodec.encode gq).length
    have hCG := F.hCorrBaseGeHB; have := F.hnHLeIO; dsimp only [compNatHB] at hCG; omega
  have hInLtPack : (packBits E.w (BitCodec.encode gq)).length + 1 ≤ E.cBase := by
    clear hFuelDelta; rw [packBits_length E.hw0]; omega
  obtain ⟨c_h0, hLH0, hRel0⟩ := ramLoad_of_proj8Lt_kg snap (BitCodec.encode gq) hInLtH E.hw0 hLoad10
  obtain ⟨hFitLen, _, hc0pc, hc0t, hc0q, hc0regs, hc0mem, hTch0⟩ := ramLoad_eq_some_props_kg hLH0
  have hInTch0 : Finset.range (wordsFor E.w (BitCodec.encode gq).length + 1) ⊆ c_h0.touched := by
    rw [hTch0, packBits_length E.hw0]; exact Finset.subset_union_right
  have hMemW_c : ∀ j < wordsFor E.w (BitCodec.encode gq).length,
      c_h0.data.mem (1 + j) = (packBits E.w (BitCodec.encode gq)).getD j 0 := fun j hj => by
    rw [hc0mem]; have hj' : j < (packBits E.w (BitCodec.encode gq)).length := by rw [packBits_length E.hw0]; exact hj
    simp [writeWords, Nat.add_comm 1 j, hj']
  have hMemCorr0 : ∀ k, c_h0.data.mem (E.cBase + k) = snap.data.mem (E.cBase + k) := fun k => by
    clear hFuelDelta; rw [hc0mem]; exact writeWords_input_ge _ _ _ _ (by omega)
  have hTch0Sub : c_h0.touched ⊆ Finset.range E.ramT := fun a ha => by
    clear hFuelDelta; rw [hTch0, Finset.mem_union] at ha; apply Finset.mem_range.mpr
    rcases ha with ha | ha
    · exact hTch a ha
    · rw [Finset.mem_range] at ha; have := F.hCorrAdd; omega
  have hDispTime : c_h0.time + hndlHop1FsPrologueSteps gq ≤ tH_v := by
    have hFD' := hFuelDelta; clear hFuelDelta
    generalize E.tH1 gq = t1 at hFD'
    cases gq with
    | inl gInl =>
        dsimp only [hndlHop1FsPrologueSteps]
        have h28 : 4517 ≤ E.nIO := le_trans nat_4517_le_2p28_kg F.hnIO_ge_28
        have h1 : E.nIO + 1 ≤ (if bhQueryKind (.inl gInl : (BhCliGA E.S E.ℓ).Domain) = 0
            then 5 * (E.nIO + 1) else E.nIO + 1) := by split_ifs <;> omega
        omega
    | inr gInr =>
        dsimp only [hndlHop1FsPrologueSteps]
        have hk0 : bhQueryKind (.inr gInr : (BhCliGA E.S E.ℓ).Domain) = 0 := rfl
        rw [hk0] at hFD'; simp only [↓reduceIte] at hFD'
        exact le_trans (le_trans (Nat.le_add_right _ 11) (nat_fsProl_sub_le_kg _ _ _ hc0t (le_trans hlen F.hnHLeIO) F.hnIO_ge_28))
          (le_trans (Nat.le_add_left _ _) hFD')
  obtain ⟨stepsP, cP, hStepsP, eProl, hMemP, hTchPSub, hTchPLt, hEmbP, hTimeP, hQP, hDispP⟩ :=
    hndlHop1FsPrologue_dispatch F.hMemMono E.pH F.hSliceH_pre73 E.hwWin.1 E.hwWin.2 F.hqSub2 F.hFitCorrEnd
      gq hFitLen c_h0 hc0pc (Finset.range E.ramT) F.hBaseCard F.hBaseMem hTch0Sub F.hCorrTch hInTch0
      (by rw [hc0mem]; simp [writeWords]) hMemW_c hDispTime
  exact ⟨⟨c₁₀, c_h0, stepsP, cP, hLoad10, hRun10, hCan10,
    fun _ _ h => E.B.hHandleHaltLast m rem (proj8Lt E.cBase snap) s gq hm hpos hrem hI hR hlen h,
    hLH0, hRel0, hc0t, hc0q,
    hc0regs, hc0mem, hInLtPack, hInTch0, hMemCorr0, hFuelDelta, hStepsP, eProl, hMemP, hTchPSub,
    hTchPLt, hEmbP, hTimeP, hQP, by
      rcases gq with (kq | _) | ⟨i, _ | _⟩
      · cases kq <;> exact hDispP
      · exact hDispP
      · exact hDispP
      · exact hDispP⟩⟩

theorem lowMem_invN_preserved (E : KgWrapEnv) (F : E.KgWrapFacts) {pH1 tH1 pH m rem snap s gq tH_v}
    (P : E.HandleProlRes pH1 tH1 pH m rem snap s gq tH_v)
    (hrem : ∀ k, rem k ≤ E.counts k) (hpos : 0 < rem (bhQueryKind gq))
    (hlen : (BitCodec.encode gq).length ≤ E.nH)
    (hI : E.B.InvN (m + 1) rem (proj8Lt E.cBase snap) s) (hR : E.Reach (m + 1) s)
    (c' : RAMCfg (numRegs + 8)) (hRegsC : ∀ j : Fin numRegs, c'.data.regs (emb8 j) = P.cP.data.regs (emb8 j))
    (hMemHi : ∀ a ≥ compNatHB E.nIO, c'.data.mem a = P.cP.data.mem a) :
    E.B.InvN m (E.rem' rem gq) (proj8Lt E.cBase ⟨c'.data, c'.touched⟩) s ∧ E.Reach m s := by
  have hRegsEq : (proj8Lt E.cBase ⟨c'.data, c'.touched⟩).data.regs = (proj8Lt E.cBase snap).data.regs := by
    funext j; exact (hRegsC j).trans ((P.hEmbP j).trans (congrFun P.hc0regs (emb8 j)))
  have hMemHiSnap : ∀ a ≥ compNatHB E.nIO,
      (proj8Lt E.cBase ⟨c'.data, c'.touched⟩).data.mem a = (proj8Lt E.cBase snap).data.mem a := fun a ha => by
    dsimp only [proj8Lt, proj8LtData]; split_ifs
    · have h3 : P.c_h0.data.mem a = snap.data.mem a := by
        rw [P.hc0mem]; apply writeWords_input_ge; rw [packBits_length E.hw0]
        have := wordsFor_le_self E.w (BitCodec.encode gq).length; have := F.hnHLeIO; dsimp [compNatHB] at ha; omega
      exact (hMemHi a ha).trans ((congrFun P.hMemP a).trans h3)
    · rfl
  exact ⟨E.B.hInvLowMem gq hrem hpos hI hRegsEq hMemHiSnap, hR⟩

theorem wrap_revDh_exec (E : KgWrapEnv) (F : E.KgWrapFacts) {m rem snap s tH_v}
    (P : E.HandleProlRes E.pH1 (E.tH1 (.inl (.inl .revealDhSecrets))) E.pH m rem snap s (.inl (.inl .revealDhSecrets)) tH_v)
    {post : List Bool → RAMSnapshot (numRegs + 8) → Prop}
    (hPost : ∀ (ans : KeyIndResponse) (c' : RAMCfg (numRegs + 8)),
      (BitCodec.encode (clampDhSecretsResp ans)).length ≤ E.nAns →
      (∀ a ≥ compNatHB E.nIO, c'.data.mem a = P.cP.data.mem a) →
      (∀ j : Fin numRegs, c'.data.regs (emb8 j) = P.cP.data.regs (emb8 j)) →
      c'.touched ⊆ Finset.range E.ramT →
      post (BitCodec.encode (clampDhSecretsResp ans)) ⟨c'.data, c'.touched⟩) :
    let revQ : E.W.Domain := .inr (.inl (.inl .revealDhSecrets))
    P.stepsP + (tH_v - P.stepsP) = tH_v ∧
    ramRunHaltsAt E.W E.w E.pH tH_v 1 E.ramT E.ansW E.memOK post (tH_v - P.stepsP) P.cP ∧
    ramCanonQueriesWhere E.W E.w (hop1KindMatchQBufOK E.S E.ℓ E.nIO 0) E.pH tH_v E.ansW (tH_v - P.stepsP) P.cP ∧
    (∃ snapOf : KeyIndResponse → RAMSnapshot (numRegs + 8),
      (∀ ans, ShortAnsAt E.W E.ansW revQ ans → post (BitCodec.encode (clampDhSecretsResp ans)) (snapOf ans)) ∧
      _root_.MainSecurity.eqOnAnsAt (spec := E.W) E.ansW
        ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (numRegs + 8)))) <$>
          ramRunWithin (spec := E.W) E.w RAMMacros.none E.pH tH_v (tH_v - P.stepsP) P.cP)
        ((fun ans => some (BitCodec.encode (clampDhSecretsResp ans), snapOf ans)) <$>
          query (spec := unifSpec + E.W) (.inr revQ))) := by
  intro revQ
  have hk0 : bhQueryKind (.inl (.inl .revealDhSecrets) : (BhCliGA E.S E.ℓ).Domain) = 0 := rfl
  let mMax : ℕ := max 1 (wordsFor E.w (13 + E.ansW revQ))
  have hAnsQ0Le : E.ansW revQ ≤ E.nAns :=
    hndlBhAnsBudget_le_sessionGameAnsBound E.S E.ℓ E.qep E.b E.qStart E.n (.inl (.inl .revealDhSecrets))
  have hmMaxLe : mMax ≤ E.nIO / 64 + 3 := by
    dsimp only [mMax]; have := F.hnAnsLeIO
    have hwf : wordsFor E.w (13 + E.ansW revQ) ≤ (13 + E.nIO) / 64 + 2 := by
      unfold wordsFor; split_ifs
      · omega
      · have : (13 + E.ansW revQ + E.w - 1) / E.w ≤ (13 + E.nIO) / E.w + 1 := by
          rw [show 13 + E.ansW revQ + E.w - 1 = (13 + E.ansW revQ - 1) + 1 * E.w by omega,
            Nat.add_mul_div_right _ _ E.hw0]
          exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
        have : (13 + E.nIO) / E.w ≤ (13 + E.nIO) / 64 := Nat.div_le_div_left E.hwWin.1 (by decide)
        omega
    omega
  have hmMaxLtHB : mMax ≤ compNatHB E.nIO := by dsimp [compNatHB]; omega
  have hQ0Enc : BitCodec.encode revQ = encOutRevDhBhBits := rfl
  have hPairEnc : ∀ ans : KeyIndResponse,
      (BitCodec.encode (⟨revQ, ans⟩ : Σ q' : E.W.Domain, E.W.Range q')).drop 13 = BitCodec.encode ans ∧
      13 ≤ (BitCodec.encode (⟨revQ, ans⟩ : Σ q' : E.W.Domain, E.W.Range q')).length := fun ans => by
    change (BitCodec.encode revQ ++ BitCodec.encode ans).drop 13 = _ ∧ 13 ≤ (BitCodec.encode revQ ++ BitCodec.encode ans).length
    rw [hQ0Enc]; have hL := encOutRevDhBhBits_len
    exact ⟨by rw [← hL, List.drop_left], by rw [List.length_append, hL]; omega⟩
  have hQBuf0 : hop1KindMatchQBufOK E.S E.ℓ E.nIO 0 13 (BitCodec.encode revQ) :=
    ⟨.inl (.inl .revealDhSecrets), rfl,
      by change encInRevDhBits.length ≤ _; rw [encInRevDhBits_len]; have := F.hnIO_ge_28; omega,
      by change (13 : ℕ) = encInRevDhBits.length + 1; rw [encInRevDhBits_len], rfl⟩
  have hFD := P.hFuelDelta; rw [hk0] at hFD; simp only [↓reduceIte] at hFD
  have hT1Ge : 600 * (E.nIO + 1) ≤ E.tH1 (.inl (.inl .revealDhSecrets)) := by
    have hTS := E.B.hTStepGe
    have hK0Ge : 600 * (E.nIO + 1) ≤ hop1KeygenKFuel0 E.S E.ℓ E.b E.qStart E.nIO := by
      unfold hop1KeygenKFuel0; omega
    dsimp only [tH1, stepFuel]
    dsimp only [nIO] at hK0Ge
    rw [show E.ws.game.kind (.inl (.inl .revealDhSecrets)) = 0 from rfl, getD_two_zero_kg]
    exact le_min (le_trans hK0Ge (by omega)) (le_trans hK0Ge (Nat.le_add_right _ _))
  have hSP := P.hStepsP; dsimp only [hndlHop1FsPrologueSteps] at hSP
  have h28 : 4517 ≤ E.nIO := le_trans nat_4517_le_2p28_kg F.hnIO_ge_28
  have hMulW : 16 * E.ramT + E.nIO + 1 ≤ (16 * E.ramT + E.nIO + 1) * (E.w + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hAnsLeIO : E.ansW revQ ≤ E.nIO := le_trans hAnsQ0Le F.hnAnsLeIO
  have hExec := revDhClampHandler_exec (W := E.W) (w := E.w) (qConst := 1769) (qLen := 13)
    (basePC := 78) (clampPC := E.clampPC) (T := tH_v) (Q := 1) (S := E.ramT) (fuel := tH_v - P.stepsP)
    (memOK := E.memOK) F.hMemMono (ansW := E.ansW) (qBufOK := hop1KindMatchQBufOK E.S E.ℓ E.nIO 0)
    (post := post) E.pH F.hSliceRev33 F.hSliceRevJmp F.hSliceClamp F.hSliceHalt
    E.hwWin.1 (by decide) (by have := E.hwWin.1; omega) revQ rfl
    (by rw [hQ0Enc]; exact encOutRevDhBhBits_len) (by rw [hQ0Enc]; exact encOutRevDhBhBits_nat)
    (by simpa using F.hLawW revQ []) hQBuf0 hPairEnc P.cP P.hDispP mMax le_rfl
    (Finset.range E.ramT) F.hBaseCard F.hBaseMem
    (Finset.range_mono (by have := F.hCorrBaseGeHB; have := F.hCorrAdd; omega)) P.hTchPSub
    (lt_of_lt_of_le (by decide) F.hPow64) (lt_of_lt_of_le (by have := E.hwWin.2; omega) F.hPow64)
    (lt_of_le_of_lt (by have := E.hwWin.2; have := F.hRamGe; omega) F.hW_lt)
    (lt_of_le_of_lt (by have := F.hRamGe; omega) F.hW_lt)
    (by rw [P.hQP, P.hc0q])
    (by rw [P.hTimeP, P.hc0t]; dsimp only [mMax] at hmMaxLe ⊢; omega)
    (by dsimp only [mMax] at hmMaxLe ⊢; omega)
    (fun ans c' hSh hMemHi hRegsC hTchC _ => by
      have hLenOut : (BitCodec.encode (clampDhSecretsResp ans)).length ≤ E.nAns := by
        rw [encode_clampDhSecretsResp_length]
        have hE : (BitCodec.encode (⟨revQ, ans⟩ : Σ q' : E.W.Domain, E.W.Range q')).length =
            13 + (BitCodec.encode (α := KeyIndResponse) ans).length := by
          change (BitCodec.encode revQ ++ BitCodec.encode (α := KeyIndResponse) ans).length = _
          rw [List.length_append, hQ0Enc, encOutRevDhBhBits_len]
        omega
      exact hPost ans c' hLenOut (fun a ha => hMemHi a (le_trans hmMaxLtHB ha)) hRegsC hTchC)
  refine ⟨Nat.add_sub_cancel' (by omega), hExec.1, hExec.2.1, ?_⟩
  obtain ⟨snapOf, hSnapPost, hEq⟩ := hExec.2.2
  exact ⟨snapOf, hSnapPost, hEq⟩

theorem wrap_corr_exec (E : KgWrapEnv) (F : E.KgWrapFacts) {pH1 tH1 m rem snap s i sqL tH_v}
    (P : E.HandleProlRes pH1 tH1 E.pH m rem snap s (.inr ⟨i, .inl sqL⟩) tH_v)
    (hlen : (BitCodec.encode (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA E.S E.ℓ).Domain)).length ≤ E.nH)
    (hiLt : i < E.qStart) (hNZ : P.c_h0.data.mem (E.cBase + i) ≠ 0)
    {post : List Bool → RAMSnapshot (numRegs + 8) → Prop}
    (hPost : ∀ c' : RAMCfg (numRegs + 8),
      c'.data.mem = Function.update P.cP.data.mem 0 0 →
      (∀ a ≥ compNatHB E.nIO, c'.data.mem a = P.cP.data.mem a) →
      (∀ j : Fin numRegs, c'.data.regs (emb8 j) = P.cP.data.regs (emb8 j)) →
      c'.touched = P.cP.touched → post [false] ⟨c'.data, c'.touched⟩) :
    P.stepsP + (tH_v - P.stepsP) = tH_v ∧
    ramRunHaltsAt E.W E.w E.pH tH_v 1 E.ramT E.ansW E.memOK post (tH_v - P.stepsP) P.cP ∧
    ramCanonQueriesWhere E.W E.w (hop1KindMatchQBufOK E.S E.ℓ E.nIO 0) E.pH tH_v E.ansW (tH_v - P.stepsP) P.cP ∧
    ∃ c' : RAMCfg (numRegs + 8),
      c'.data.mem = Function.update P.cP.data.mem 0 0 ∧
      (∀ j : Fin numRegs, c'.data.regs (emb8 j) = P.cP.data.regs (emb8 j)) ∧
      c'.touched = P.cP.touched ∧
      ramRunWithin (spec := E.W) E.w RAMMacros.none E.pH tH_v (tH_v - P.stepsP) P.cP = pure (some ([false], c')) := by
  have hpc73 : P.cP.pc = 73 := by simpa [handleProlDispPKg, hiLt, hNZ] using P.hDispP
  have h0TchP : 0 ∈ P.cP.touched := (P.hTchPLt 0 (by have := F.hCorrBaseGeHB; dsimp [compNatHB] at this; omega)).2
    (P.hInTch0 (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hFD := P.hFuelDelta
  have hk0 : bhQueryKind (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA E.S E.ℓ).Domain) = 0 := rfl
  rw [hk0] at hFD; simp only [↓reduceIte] at hFD
  have hSP := P.hStepsP; dsimp only [hndlHop1FsPrologueSteps] at hSP
  have hTSub := nat_fsProl_sub_le_kg 0 _ _ rfl (le_trans hlen F.hnHLeIO) F.hnIO_ge_28
  exact ⟨Nat.add_sub_cancel' (by omega), corrHandlerCode_exec (W := E.W) (w := E.w) (basePC := 73) (T := tH_v) (Q := 1)
    (S := E.ramT) (fuel := tH_v - P.stepsP) (memOK := E.memOK) (ansW := E.ansW)
    (qBufOK := hop1KindMatchQBufOK E.S E.ℓ E.nIO 0) (post := post) E.pH F.hSliceCorr E.hw0
    (lt_of_lt_of_le (by decide) F.hPow64) h0TchP hpc73 (by rw [P.hTimeP, P.hc0t]; omega) (by omega)
    (by rw [P.hQP, P.hc0q]; omega) (le_trans (Finset.card_le_card P.hTchPSub) F.hBaseCard)
    (F.hMemMono _ _ P.hTchPSub F.hBaseMem) (fun c' hMemC hRegsC hTchC _ _ =>
      hPost c' hMemC (fun a ha => by rw [hMemC, Function.update_of_ne (by dsimp [compNatHB] at ha; omega)]) hRegsC hTchC)⟩

private theorem wrap_fall_shift_core (E : KgWrapEnv) (F : E.KgWrapFacts)
    {pH1 : RAMProgram numRegs} {tH1 : ℕ} {pH : RAMProgram (numRegs + 8)} {m rem snap s gq tH_v}
    (P : E.HandleProlRes pH1 tH1 pH m rem snap s gq tH_v)
    (hLastH : 0 < pH1.length ∧ pH1[pH1.length - 1]? = some (.halt ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩))
    (hSliceBody : ∀ k < pH1.length - 1, pH[k + 112]? = (pH1[k]?).map (shiftLiftInstr8 112))
    (hSliceEp : ∀ j < 12,
      pH[(pH1.length - 1 + 112) + j]? =
      (corrEpilogueCode (r := numRegs) E.qStart E.cBase (pH1.length - 1 + 112)
        ⟨13, lt13_numRegs⟩ ⟨14, lt14_numRegs⟩)[j]?)
    (hStepM : PhaseOKG E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A pH1 tH1
      (proj8Lt E.cBase snap) (E.ws.game.encQ gq) E.pSat.handle
      (.cons s (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil)) id
      (fun p v => E.ws.game.decR gq p.1 = (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq v.1 ∧
        E.B.InvN m (E.rem' rem gq) p.2 v.2))
    (hlen : (BitCodec.encode gq).length ≤ E.nH) (hRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hPc112 : P.cP.pc = 112)
    (hS7Lt : P.cP.data.regs s7 < E.qStart → ∃ i P', gq = .inr ⟨i, .inr P'⟩ ∧ i < E.qStart ∧ P.cP.data.regs s7 = i) :
    let hiTchP := P.cP.touched.filter (E.cBase ≤ ·)
    let snapFnH := corrEpilogueSnap E.cBase E.qStart (P.cP.data.regs s7) P.cP.data.regs P.cP.data.mem hiTchP
    (∀ a ∈ hiTchP, E.cBase ≤ a ∧ a < E.cBase + E.qStart) ∧
    (RAMPhaseHaltsStepAt E.W E.w pH tH_v 1 E.ramT E.ansW E.memOK
        (fun out snap' => ∃ snap₀,
          ((out.length ≤ E.nAns ∧
            BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
            ∃ s', E.B.InvN m (E.rem' rem gq) snap₀ s' ∧ E.Reach m s') ∧
            ∀ a, E.cBase ≤ a → snap₀.data.mem a = 0) ∧
          (∀ a ∈ snap₀.touched, a < E.cBase) ∧ snap' = snapFnH out snap₀)
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere E.W E.w (hop1KindMatchQBufOK E.S E.ℓ E.nIO (bhQueryKind gq))
        pH tH_v E.ansW snap (BitCodec.encode gq)) ∧
    PhaseOKG E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A pH1 tH1
      (proj8Lt E.cBase snap) (E.ws.game.encQ gq) E.pSat.handle
      (.cons s (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil)) id
      (fun p v => E.ws.game.decR gq p.1 = (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq v.1 ∧
        E.B.InvN m (E.rem' rem gq) p.2 v.2) ∧
    RAMPhaseHaltsStepAt E.W E.w pH1 tH1 1 E.ramT E.ansW (fun t => ∀ a ∈ t, a < E.cBase)
      (fun out snap' => (out.length ≤ E.nAns ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
          ∃ s', E.B.InvN m (E.rem' rem gq) snap' s' ∧ E.Reach m s') ∧
        ∀ a, E.cBase ≤ a → snap'.data.mem a = 0)
      (proj8Lt E.cBase snap) (BitCodec.encode gq) ∧
    (simulateQ E.castImpl (evalRAMPhase (spec := E.W) E.w RAMMacros.none pH1 tH1
        (proj8Lt E.cBase snap) (BitCodec.encode gq)) =
      simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none pH1 tH1
        (proj8Lt E.cBase snap) (BitCodec.encode gq))) ∧
    (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none pH tH_v snap (BitCodec.encode gq)) =
      (fun p => (p.1, snapFnH p.1 p.2)) <$> simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none pH1 tH1
          (proj8Lt E.cBase snap) (BitCodec.encode gq))) := by
  intro hiTchP snapFnH
  have hNoBadPhase : IsQueryBoundP (simulateQ (restrictHonest (hop1HonestW E.w E.S E.ℓ))
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none pH1 tH1 (proj8Lt E.cBase snap) (BitCodec.encode gq)))
      (isBadSum (W := E.W) (fun q => isBadInnerHop1QKg q = true)) 0 := by
    have hWD := wireQDom_mono (adapterCompileIfaceR E.S E.ℓ E.w E.hw0)
      (Q₂ := fun g x => ¬ (isBadInnerHop1QKg ((adapterWireIsoR E.S E.ℓ E.w E.hw0).toQ ⟨g, x⟩) = true))
      (fun _ _ hF hT => by rw [hF] at hT; cases hT)
      (pSatKg_handle_noBad_wireQDom E.S E.ℓ E.b E.qStart E.w E.hw0 E.qcSpec.A s gq hRev)
    exact isQueryBoundP_zero_evalRAMPhase_of_phaseOKG_kg (adapterWireIsoR E.S E.ℓ E.w E.hw0) hStepM
      E.qcSpec.honest_to_A hWD
  have hNoBadRun := isQueryBoundP_zero_ramRunWithin_of_evalRAMPhase_kg P.hLoad10 hNoBadPhase
  have hStepsBound : P.stepsP + 11 ≤ if bhQueryKind gq = 0 then 5 * (E.nIO + 1) else E.nIO + 1 := by
    have hSP := P.hStepsP; cases gq with
    | inl gInl =>
        dsimp only [hndlHop1FsPrologueSteps] at hSP
        have h28 : 4517 ≤ E.nIO := le_trans nat_4517_le_2p28_kg F.hnIO_ge_28
        split_ifs <;> omega
    | inr gInr =>
        dsimp only [hndlHop1FsPrologueSteps] at hSP
        have hk0 : bhQueryKind (.inr gInr : (BhCliGA E.S E.ℓ).Domain) = 0 := rfl
        rw [hk0]; simp only [↓reduceIte]
        have := nat_fsProl_sub_le_kg 0 _ _ rfl (le_trans hlen F.hnHLeIO) F.hnIO_ge_28; omega
  have hT1Le : tH1 + P.stepsP + 11 ≤ tH_v := by
    have := P.hFuelDelta; clear * - this hStepsBound; omega
  obtain ⟨hT1Sub, hSpLe, hfEq⟩ := nat_sub_of_add3_kg (show tH1 + P.stepsP + 11 ≤ tH_v from hT1Le)
  have hq10 : P.c₁₀.queries = 0 := (ramLoad_eq_some_props_kg P.hLoad10).2.2.2.2.1
  have hCan10_c := P.hCan10 P.c₁₀ P.hLoad10
  have hCanQ : ∀ rawLen bs, hop1KindMatchQBufOK E.S E.ℓ E.nIO (bhQueryKind gq) rawLen bs →
      ∃ q : E.W.Domain, bs = BitCodec.encode q := fun _ _ ⟨bq, _, _, _, h⟩ => ⟨.inr bq, h⟩
  have hAnsEq : ∀ q : E.W.Domain, ¬ (isBadInnerHop1QKg q = true) → E.ansT q = E.ansW q := by
    rintro (_ | bq) hNb
    · rfl
    · have hne' : bq ≠ .inl (.inl .revealDhSecrets) := fun h => hNb (by subst h; rfl)
      exact (hndlBhAnsBudget_eq_tight_of_ne E.S E.ℓ E.b E.qStart hne').symm
  obtain ⟨hRun10_h, hCan10_h⟩ := ramRunHaltsAt_congr_ansBudget_oneQuery F.hLawW hAnsEq hCanQ
    tH1 hq10 P.hRun10 hCan10_c hNoBadRun
  have hHaltLast10_h : ∀ out c_end, some (out, c_end) ∈ supportAnsAt (spec := E.W) E.ansW
      (ramRunWithin (spec := E.W) E.w RAMMacros.none pH1 tH1 tH1 P.c₁₀) →
      c_end.pc = pH1.length - 1 := fun out c_end ho => by
    apply P.hHaltLast10; unfold _root_.MainSecurity.ramRunPhase
    rw [show ramLoad E.w (proj8Lt E.cBase snap) (BitCodec.encode gq) = some P.c₁₀ from P.hLoad10]
    exact ramRunWithin_supportAnsAt_subset_of_canon_kg F.hLawW (ans₁ := E.ansT) (ans₂ := E.ansW)
      (fun _ _ ⟨_, hNb⟩ q hDec => hAnsEq q (hNb q hDec)) (fun _ _ ⟨hQ, _⟩ => hCanQ _ _ hQ)
      hCan10_h hRun10_h _ ho
  have hMem10_0 : ∀ a, E.cBase ≤ a → P.c₁₀.data.mem a = 0 := fun a ha => by
    clear hT1Le hT1Sub hSpLe hfEq
    rw [(ramLoad_eq_some_props_kg P.hLoad10).2.2.2.2.2.2.1]
    exact (writeWords_input_ge _ _ _ _ (by have := P.hInLtPack; omega)).trans
      (by dsimp only [proj8Lt, proj8LtData]; simp [show ¬ a < E.cBase by omega])
  have hRun10_m := ramRunHaltsAt_preserves_mem_ge_kg hMem10_0 hRun10_h
  have hHiTchP : ∀ a ∈ hiTchP, E.cBase ≤ a ∧ a < E.cBase + E.qStart :=
    fun a ha => ⟨(Finset.mem_filter.mp ha).2, F.hCorrAdd ▸ F.hMemMono _ _ P.hTchPSub F.hBaseMem a (Finset.mem_filter.mp ha).1⟩
  have hRel112 : CfgLiftLtRel E.cBase 112 P.stepsP P.cP.data.regs P.cP.data.mem hiTchP P.cP P.c₁₀ := by
    clear hT1Le hT1Sub hSpLe hfEq
    refine ⟨by have := (ramLoad_eq_some_props_kg P.hLoad10).2.2.1; omega, fun j => (P.hEmbP j).trans (P.hRel0.2.1 j), fun _ _ => rfl,
      fun a ha => (congrFun P.hMemP a).trans (P.hRel0.2.2.2.1 a ha), fun _ _ => rfl,
      by rw [P.hTimeP, P.hRel0.2.2.2.2.2.1]; omega, P.hQP.trans P.hRel0.2.2.2.2.2.2.1, ?_⟩
    ext a; simp only [Finset.mem_union, hiTchP, Finset.mem_filter]
    by_cases hlt : a < E.cBase
    · have hNotGe : ¬ E.cBase ≤ a := by omega
      simp only [hNotGe, and_false, or_false]
      rw [P.hTchPLt a hlt, P.hRel0.2.2.2.2.2.2.2, Finset.mem_union, Finset.mem_filter]; simp [hNotGe]
    · have hNotIn10 : a ∉ P.c₁₀.touched := fun hmem => by
        rw [(ramLoad_eq_some_props_kg P.hLoad10).2.2.2.2.2.2.2, Finset.mem_union] at hmem
        rcases hmem with hmem | hmem
        · exact absurd (proj8Lt_touched_lt _ snap a hmem) hlt
        · rw [Finset.mem_range] at hmem; have := P.hInLtPack; omega
      simp [Nat.le_of_not_lt hlt, hNotIn10]
  have hNonEmpty : P.cP.data.regs s7 < E.qStart → ∀ out snap₀,
      ((out.length ≤ E.nAns ∧
        BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
        ∃ s', E.B.InvN m (E.rem' rem gq) snap₀ s' ∧ E.Reach m s') ∧
        ∀ a, E.cBase ≤ a → snap₀.data.mem a = 0) → 0 < out.length := fun hlt out _ ⟨⟨_, hEnc, _⟩, _⟩ => by
    obtain ⟨i, P', rfl, _, _⟩ := hS7Lt hlt; exact (out_head_eq_isSome_of_encEq_kg i P' out hEnc).1
  have hShiftH_all := ramRun_dropLast_epilogue_lt (P := E.honestH) (fuel' := tH_v - P.stepsP)
    E.hw0 (lt_of_lt_of_le (by decide) F.hPow64) F.hFitCorrEnd (by rw [F.hCorrAdd])
    hLastH hSliceBody hSliceEp hT1Le F.hNE F.hHonSub hHiTchP hNonEmpty
    hT1Sub hRel112 hRun10_m hCan10_h hHaltLast10_h
  have hShiftH := evalRAMPhase_of_ramRunWithin_lt_restrictHonest F.hHonSub P.hLH0 P.hLoad10
    hSpLe P.eProl hRun10_m snapFnH hShiftH_all.2.2
  refine ⟨hHiTchP,
    ⟨mk_ramPhaseHaltsStepAt_of_pureExec_kg P.hLH0 P.eProl (by rw [P.hc0q]; exact Nat.zero_le 1)
       (by
         have hM : (fun t : Finset ℕ => ∀ a ∈ t, a < E.cBase + E.qStart) = E.memOK := by
           funext t; dsimp only [memOK]; rw [F.hCorrAdd]
         exact hM ▸ hShiftH_all.1) hfEq,
     mk_ramPhaseCanonQueriesWhere_of_pureExec_kg P.hLH0 P.eProl
       (ramCanonQueriesWhere_mono_kg (fun _ _ h => h.1) hShiftH_all.2.1) hfEq⟩,
    hStepM, ⟨P.c₁₀, P.hLoad10, hRun10_m⟩,
    hndlKg_castImpl_eq_restrictHonest E.S E.ℓ E.b E.qStart E.w _ hNoBadPhase, hShiftH⟩

theorem wrap_fall_shift (E : KgWrapEnv) (F : E.KgWrapFacts) {m rem snap s gq tH_v}
    (P : E.HandleProlRes E.pH1 (E.tH1 gq) E.pH m rem snap s gq tH_v)
    (hm : m < E.qTot) (hpos : 0 < rem (bhQueryKind gq)) (hrem : ∀ k, rem k ≤ E.counts k)
    (hI : E.B.InvN (m + 1) rem (proj8Lt E.cBase snap) s) (hR : E.Reach (m + 1) s)
    (hlen : (BitCodec.encode gq).length ≤ E.nH) (hRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hPc112 : P.cP.pc = 112)
    (hS7Lt : P.cP.data.regs s7 < E.qStart → ∃ i P', gq = .inr ⟨i, .inr P'⟩ ∧ i < E.qStart ∧ P.cP.data.regs s7 = i) :
    let hiTchP := P.cP.touched.filter (E.cBase ≤ ·)
    let snapFnH := corrEpilogueSnap E.cBase E.qStart (P.cP.data.regs s7) P.cP.data.regs P.cP.data.mem hiTchP
    (∀ a ∈ hiTchP, E.cBase ≤ a ∧ a < E.cBase + E.qStart) ∧
    (RAMPhaseHaltsStepAt E.W E.w E.pH tH_v 1 E.ramT E.ansW E.memOK
        (fun out snap' => ∃ snap₀,
          ((out.length ≤ E.nAns ∧
            BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
            ∃ s', E.B.InvN m (E.rem' rem gq) snap₀ s' ∧ E.Reach m s') ∧
            ∀ a, E.cBase ≤ a → snap₀.data.mem a = 0) ∧
          (∀ a ∈ snap₀.touched, a < E.cBase) ∧ snap' = snapFnH out snap₀)
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere E.W E.w (hop1KindMatchQBufOK E.S E.ℓ E.nIO (bhQueryKind gq))
        E.pH tH_v E.ansW snap (BitCodec.encode gq)) ∧
    PhaseOKG E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A E.pH1 (E.tH1 gq)
      (proj8Lt E.cBase snap) (E.ws.game.encQ gq) E.pSat.handle
      (.cons s (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil)) id
      (fun p v => E.ws.game.decR gq p.1 = (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq v.1 ∧
        E.B.InvN m (E.rem' rem gq) p.2 v.2) ∧
    RAMPhaseHaltsStepAt E.W E.w E.pH1 (E.tH1 gq) 1 E.ramT E.ansW (fun t => ∀ a ∈ t, a < E.cBase)
      (fun out snap' => (out.length ≤ E.nAns ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
          ∃ s', E.B.InvN m (E.rem' rem gq) snap' s' ∧ E.Reach m s') ∧
        ∀ a, E.cBase ≤ a → snap'.data.mem a = 0)
      (proj8Lt E.cBase snap) (BitCodec.encode gq) ∧
    (simulateQ E.castImpl (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH1 (E.tH1 gq)
        (proj8Lt E.cBase snap) (BitCodec.encode gq)) =
      simulateQ (restrictHonest E.honestH) (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH1 (E.tH1 gq)
        (proj8Lt E.cBase snap) (BitCodec.encode gq))) ∧
    (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH tH_v snap (BitCodec.encode gq)) =
      (fun p => (p.1, snapFnH p.1 p.2)) <$> simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH1 (E.tH1 gq)
          (proj8Lt E.cBase snap) (BitCodec.encode gq))) :=
  E.wrap_fall_shift_core F P E.B.hHandleLast F.hSliceH_body F.hSliceH_ep
    (E.B.hStepOK m rem gq (proj8Lt E.cBase snap) s hm hpos hrem hlen hI hR) hlen hRev hPc112 hS7Lt

theorem phases_closed (E : KgWrapEnv) :
    (RAMPhaseHaltsStepAt E.W E.w E.pI E.Rh.tInit 0 E.ramT E.ansW E.memOK
      (fun _ snap₀ => E.invL E.qTot E.counts snap₀) (RAMSnapshot.empty E.Rh.r) (BitCodec.encode ()) ∧
     RAMPhaseCanonQueriesWhere E.W E.w (hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.pI E.Rh.tInit E.ansW
      (RAMSnapshot.empty E.Rh.r) (BitCodec.encode ())) ∧
    (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot E.Rh.r) (gq : (BhCliGA E.S E.ℓ).Domain),
      E.invL (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ E.nH →
      RAMPhaseHaltsStepAt E.W E.w E.pH (E.tH gq) 1 E.ramT E.ansW E.memOK
        (fun out snap' => out.length ≤ E.nAns ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, E.ws.game.decR gq out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
          E.invL m (E.rem' rem gq) snap') snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere E.W E.w (hop1KindMatchQBufOK E.S E.ℓ E.nIO (bhQueryKind gq))
        E.pH (E.tH gq) E.ansW snap (BitCodec.encode gq)) ∧
    (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot E.Rh.r) (bOut : Bool),
      E.invL m rem snap →
      RAMPhaseHaltsStepAt E.W E.w E.pF E.Rh.tFin 0 E.ramT E.ansW E.memOK
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail)) snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere E.W E.w (hop1OnlyBhQBufOK E.S E.ℓ E.nIO) E.pF E.Rh.tFin E.ansW
        snap (BitCodec.encode bOut)) := by
  have F := E.facts
  refine ⟨(E.wrap_init_shift F).1, ?_,
    fun m rem snap bOut ⟨hqLe, hrem, hTch, s, hI, hR⟩ => (E.wrap_fin_shift F m rem snap s bOut hqLe hrem hTch hI hR).1⟩
  intro m rem snap gq ⟨hqLe, hrem, hTch, s, hI, hR⟩ hpos hlen
  have hFD0 := F.hFuelDeltaAll gq
  generalize E.tH gq = tH_v at hFD0 ⊢
  obtain ⟨P⟩ := E.mkHandleProl F m rem snap s gq (Nat.lt_of_succ_le hqLe) hpos hrem hTch hI hR hlen tH_v hFD0
  clear hFD0
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · subst hRev
    have hExec := E.wrap_revDh_exec F P
      (post := fun out snap' => out.length ≤ E.nAns ∧
        BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhCliGA E.S E.ℓ).Domain) ++ out =
          BitCodec.encode (⟨.inl (.inl .revealDhSecrets),
            E.ws.game.decR (.inl (.inl .revealDhSecrets)) out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
          E.invL m (E.rem' rem _) snap')
      (fun ans c' hLenOut hMemHi hRegsC hTchC => by
        have hDecAns : E.ws.game.decR (.inl (.inl .revealDhSecrets)) (BitCodec.encode (clampDhSecretsResp ans)) =
            clampDhSecretsResp ans := by
          change _root_.MainSecurity.decodeOrDefault (Out := KeyIndResponse) _
            (BitCodec.encode (clampDhSecretsResp ans)) = _
          unfold _root_.MainSecurity.decodeOrDefault
          have hL := lawful_keyIndResponse (clampDhSecretsResp ans) []; simp only [List.append_nil] at hL; rw [hL]
        obtain ⟨hI', hR'⟩ := E.lowMem_invN_preserved F P hrem hpos hlen hI hR c' hRegsC hMemHi
        exact ⟨hLenOut, by rw [hDecAns]; rfl, Nat.le_of_succ_le hqLe, F.hRemUpd rem _ hrem,
          fun a ha => Finset.mem_range.mp (hTchC ha), s, hI', hR'⟩)
    exact ⟨mk_ramPhaseHaltsStepAt_of_pureExec_kg P.hLH0 P.eProl (by rw [P.hc0q]; exact Nat.zero_le 1) hExec.2.1 hExec.1,
      mk_ramPhaseCanonQueriesWhere_of_pureExec_kg P.hLH0 P.eProl hExec.2.2.1 hExec.1⟩
  · by_cases hRef : ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ i < E.qStart ∧ P.c_h0.data.mem (E.cBase + i) ≠ 0
    · rcases hRef with ⟨i, sqL, rfl, hiLt, hNZ⟩
      have hExec := E.wrap_corr_exec F P hlen hiLt hNZ
        (post := fun out snap' => out.length ≤ E.nAns ∧
          BitCodec.encode (Sum.inr ⟨i, .inl sqL⟩ : (BhCliGA E.S E.ℓ).Domain) ++ out =
            BitCodec.encode (⟨.inr ⟨i, .inl sqL⟩, E.ws.game.decR (.inr ⟨i, .inl sqL⟩) out⟩ : Σ q', (BhCliGA E.S E.ℓ).Range q') ∧
          E.invL m (E.rem' rem _) snap')
        (fun c' _ hMemHi hRegsC hTchC => by
          obtain ⟨hI', hR'⟩ := E.lowMem_invN_preserved F P hrem hpos hlen hI hR c' hRegsC hMemHi
          exact ⟨by dsimp only [nAns, sessionGameAnsBound, sessionAnsSlack]
                    have h1 : 1 ≤ 2 ^ 28 := le_trans (by decide) nat_4517_le_2p28_kg
                    exact le_trans h1 (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))),
            (sm_nonCorr_decR_false_kg i sqL).2, Nat.le_of_succ_le hqLe, F.hRemUpd rem _ hrem,
            hTchC ▸ F.hMemMono _ _ P.hTchPSub F.hBaseMem, s, hI', hR'⟩)
      exact ⟨mk_ramPhaseHaltsStepAt_of_pureExec_kg P.hLH0 P.eProl (by rw [P.hc0q]; exact Nat.zero_le 1) hExec.2.1 hExec.1,
        mk_ramPhaseCanonQueriesWhere_of_pureExec_kg P.hLH0 P.eProl hExec.2.2.1 hExec.1⟩
    · have hFallP : P.cP.pc = 112 ∧
          (P.cP.data.regs s7 < E.qStart → ∃ i P', gq = .inr ⟨i, .inr P'⟩ ∧ i < E.qStart ∧ P.cP.data.regs s7 = i) := by
        have hD := P.hDispP
        rcases gq with (kq | _) | ⟨i, sqL | P'⟩
        · rw [handleProlDispPKg_of_ne_revDh (fun h => hRev (by subst h; rfl))] at hD
          exact ⟨hD.1, fun h => absurd hD.2 (by omega)⟩
        · dsimp only [handleProlDispPKg] at hD; exact ⟨hD.1, fun h => absurd hD.2 (by omega)⟩
        · dsimp only [handleProlDispPKg] at hD
          simp only [show ¬ (i < E.qStart ∧ P.c_h0.data.mem (E.cBase + i) ≠ 0) from
            fun ⟨h1, h2⟩ => hRef ⟨i, sqL, rfl, h1, h2⟩, ↓reduceIte] at hD
          exact ⟨hD.1, fun h => absurd hD.2 (by omega)⟩
        · dsimp only [handleProlDispPKg] at hD
          refine ⟨hD.1, fun h => ?_⟩
          by_cases hi : i < E.qStart
          · exact ⟨i, P', rfl, hi, hD.2.1 hi⟩
          · exact absurd (hD.2.2 (Nat.le_of_not_lt hi)) (by omega)
      obtain ⟨hHiTchP, ⟨⟨c0, hL0, hRun0⟩, hCanF⟩, _⟩ := E.wrap_fall_shift F P
        (Nat.lt_of_succ_le hqLe) hpos hrem hI hR hlen hRev hFallP.1 hFallP.2
      refine ⟨⟨c0, hL0, ramRunHaltsAt_mono_post_kg (fun out _ hm ⟨snap₀, ⟨⟨hOutL, hEnc, s', hI', hR'⟩, hM0⟩, hT0, hEq⟩ => by
        refine ⟨hOutL, hEnc, Nat.le_of_succ_le hqLe, F.hRemUpd rem gq hrem, hm, s', ?_, hR'⟩
        rw [hEq, proj8Lt_corrEpilogueSnap _ _ _ (fun a ha => (hHiTchP a ha).1) out snap₀ hM0 hT0]; exact hI') hRun0⟩, hCanF⟩

section
attribute [local irreducible] wireEval gsupp

theorem initCoup (E : KgWrapEnv) :
    Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8)) (q : Unit × (E.pSat.σ.denote × (ℕ → Bool))) =>
        E.ws.cAIn.decodeOut p.1 = q.1 ∧ E.invC E.qTot E.counts p.2 q.2)
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI E.Rh.tInit
          (RAMSnapshot.empty (numRegs + 8)) (E.ws.cIn.encode ()))))
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        ((fun p => (p.1, (p.2, fun (_ : ℕ) => false))) <$>
          simulateQ E.eW.impl (wireEval E.pSat.init (.cons () .nil))))) := by
  have F := E.facts
  obtain ⟨_, hRun1I, hInitR1Eq, hShiftI⟩ := E.wrap_init_shift F
  have hReachI := hop1KeygenReach_init E.S E.ℓ E.b E.qStart E.w E.qTot E.hwWin E.qcSpec.A
  have hInitCoup1 := phaseOK_coup E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A
    E.pI1 E.B.tI1 (RAMSnapshot.empty numRegs) (E.ws.cIn.encode ())
    E.pSat.init (.cons () .nil) id _ E.B.hInitOK (E.castImpl ∘ₛ E.eW.impl) F.hCastAns
  rw [simulateQ_liftImpl, simulateQ_liftImpl, QueryImpl.simulateQ_compose,
    ← evalRAMPhase_transport E.eW E.w RAMMacros.none E.pI1 _ (RAMSnapshot.empty numRegs) (E.ws.cIn.encode ())] at hInitCoup1
  have hInitWDEq := pSatKg_init_castImpl_eq E.S E.ℓ E.b E.qStart E.w E.hw0 E.qcSpec.A
    (honestH := E.honestH) (impl₁ := E.castImpl) (fun _ => rfl) F.hCastInr F.hHonA
  have hInEnc : E.ws.cIn.encode () = BitCodec.encode () := rfl
  rw [hInEnc] at hInitCoup1 ⊢
  rw [hInitR1Eq, id_map, hInitWDEq, QueryImpl.simulateQ_compose] at hInitCoup1
  have hSuppI0 := ramPhaseHaltsStepAt_support_restrictHonest_kg F.hHonSub hRun1I
  generalize hoa_i : wireEval E.pSat.init (.cons () .nil) = oa_i at hInitCoup1 hInitWDEq hReachI ⊢
  have hInitReach : ∀ q ∈ support (simulateQ (restrictHonest E.honestH) (simulateQ E.eW.impl oa_i)),
      E.Reach E.qTot q.2 := fun q hq =>
    gsupp_reach_of_simEq_kg (impl₁ := E.castImpl ∘ₛ E.eW.impl) (impl₂ := restrictHonest E.honestH ∘ₛ E.eW.impl)
      (P := fun v => E.Reach E.qTot v.2) F.hCastAns hInitWDEq hReachI q (by rwa [QueryImpl.simulateQ_compose])
  let snapFnI := unproj8Lt E.cBase (RAMSnapshot.empty (numRegs + 8)).data.regs
    (RAMSnapshot.empty (numRegs + 8)).data.mem
    ((RAMSnapshot.empty (numRegs + 8)).touched.filter (E.cBase ≤ ·))
  have hMapped := (coup_with_both_supp_kg hInitCoup1 hSuppI0 hInitReach).map
    (R' := fun (p : List Bool × RAMSnapshot (numRegs + 8)) (q : Unit × (E.pSat.σ.denote × (ℕ → Bool))) =>
      E.ws.cAIn.decodeOut p.1 = q.1 ∧ E.invC E.qTot E.counts p.2 q.2)
    (f := fun p => (p.1, snapFnI p.2)) (g := fun q => (q.1, (q.2, fun (_ : ℕ) => false)))
    (fun a q₀ ⟨⟨hDec, hInv⟩, ⟨hT0, ⟨_, hM0⟩⟩, hR0⟩ => by
      have hProjEq : proj8Lt E.cBase (snapFnI a.2) = a.2 :=
        proj8Lt_unproj8Lt _ _ _ (fun x hx => (Finset.mem_filter.mp hx).2) a.2 hM0 hT0
      refine ⟨hDec, le_rfl, fun _ => le_rfl, fun x hx => by
        simp [snapFnI, unproj8Lt, RAMSnapshot.empty] at hx; have := hT0 x hx; have := F.hCorrAdd; omega,
        by rw [hProjEq]; exact hInv, hR0, fun k _ => by
          dsimp only [snapFnI, unproj8Lt, RAMSnapshot.empty, RAMData.zero]
          simp only [show ¬ E.cBase + k < E.cBase by omega, ↓reduceIte]; decide,
        fun _ _ => rfl⟩)
  rw [optionT_map_lift_kg, optionT_map_lift_kg, ← hShiftI, ← simulateQ_map] at hMapped
  exact hMapped

end

theorem finCoup (E : KgWrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot (numRegs + 8))
    (st : E.pSat.σ.denote × (ℕ → Bool)) (bOut : Bool) (hInv : E.invC m rem snap st) :
    Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8)) (o : Bool) => E.ws.cOut.decodeOut p.1 = o)
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF E.Rh.tFin
          snap (E.ws.cAOut.encode bOut))))
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (simulateQ E.eW.impl (wireEval E.pSat.finish (.cons st.1 (.cons bOut .nil)))))) := by
  obtain ⟨hqLe, hrem, hTch, hI, hR, _, _⟩ := hInv
  have F := E.facts
  obtain ⟨_, hFinR1Eq, hShiftF⟩ := E.wrap_fin_shift F m rem snap st.1 bOut hqLe hrem hTch hI hR
  have hFinCoup1 := phaseOKG_coup E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A
    E.pF1 E.B.tF1 (proj8Lt E.cBase snap) (E.ws.cAOut.encode bOut)
    E.pSat.finish (.cons st.1 (.cons bOut .nil)) id (fun p o => E.ws.cOut.decodeOut p.1 = o)
    (E.B.hFinOK m rem (proj8Lt E.cBase snap) st.1 bOut hqLe hrem hI hR) (E.castImpl ∘ₛ E.eW.impl) F.hCastAns
  rw [simulateQ_liftImpl, simulateQ_liftImpl, QueryImpl.simulateQ_compose,
    ← evalRAMPhase_transport E.eW E.w RAMMacros.none E.pF1 _ _ (E.ws.cAOut.encode bOut)] at hFinCoup1
  have hFinWDEq := pSatKg_finish_castImpl_eq E.S E.ℓ E.b E.qStart E.w E.hw0 E.qcSpec.A
    (honestH := E.honestH) (impl₁ := E.castImpl) (fun _ => rfl) F.hCastInr F.hHonA st.1 bOut
  have hOutEnc : E.ws.cAOut.encode bOut = BitCodec.encode bOut := rfl
  rw [hOutEnc] at hFinCoup1 ⊢
  rw [hFinR1Eq, id_map, hFinWDEq, QueryImpl.simulateQ_compose] at hFinCoup1
  let snapFnF := unproj8Lt E.cBase snap.data.regs snap.data.mem (snap.touched.filter (E.cBase ≤ ·))
  have hMapped := hFinCoup1.map
    (R' := fun (p : List Bool × RAMSnapshot (numRegs + 8)) (o : Bool) => E.ws.cOut.decodeOut p.1 = o)
    (f := fun p => (p.1, snapFnF p.2)) (g := id) (fun _ _ hab => hab)
  rw [optionT_map_lift_kg, ← hShiftF, id_map] at hMapped
  exact hMapped

theorem stepCoup_special (E : KgWrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (gq : (BhCliGA E.S E.ℓ).Domain)
    (snap : RAMSnapshot (numRegs + 8)) (st : E.pSat.σ.denote × (ℕ → Bool))
    (hm : m < E.qTot) (hpos : 0 < rem (bhQueryKind gq)) (hlen : (BitCodec.encode gq).length ≤ E.nH)
    (hInv : E.invC (m + 1) rem snap st)
    (hSpecial : gq = .inl (.inl .revealDhSecrets) ∨ ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ st.2 i = true) :
    Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8))
          (q : (BhCliGA E.S E.ℓ).Range gq × (E.pSat.σ.denote × (ℕ → Bool))) =>
        E.ws.game.decR gq p.1 = q.1 ∧ E.invC m (E.rem' rem gq) p.2 q.2)
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH (E.tH gq) snap (E.ws.game.encQ gq))))
      (OptionT.lift (simulateQ (restrictHonest E.honestH) ((E.wGuard (.inr gq)).run st))) := by
  obtain ⟨hqLe, hrem, hTch, hI, hR, hCorrSync, hCorrGe⟩ := hInv
  have F := E.facts
  have hFD0 := F.hFuelDeltaAll gq
  generalize E.tH gq = tH_v at hFD0 ⊢
  obtain ⟨P⟩ := E.mkHandleProl F m rem snap st.1 gq hm hpos hrem hTch hI hR hlen tH_v hFD0
  clear hFD0
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · subst hRev
    let revQ : E.W.Domain := .inr (.inl (.inl .revealDhSecrets))
    have hExec := E.wrap_revDh_exec F P
      (post := fun out snap' => (∀ ans : KeyIndResponse, out = BitCodec.encode (clampDhSecretsResp ans) →
          E.ws.game.decR (.inl (.inl .revealDhSecrets)) out = clampDhSecretsResp ans) ∧
          E.invC m (E.rem' rem _) snap' st)
      (fun ans c' _ hMemHi hRegsC hTchC => by
        have hDecAns : ∀ ans' : KeyIndResponse,
            BitCodec.encode (clampDhSecretsResp ans) = BitCodec.encode (clampDhSecretsResp ans') →
            E.ws.game.decR (.inl (.inl .revealDhSecrets)) (BitCodec.encode (clampDhSecretsResp ans)) =
              clampDhSecretsResp ans' := fun ans' hEq => by
          have h1 : BitCodec.decode (α := KeyIndResponse) (BitCodec.encode (clampDhSecretsResp ans)) =
              some (clampDhSecretsResp ans, []) := by simpa using lawful_keyIndResponse (clampDhSecretsResp ans) []
          have h2 : BitCodec.decode (α := KeyIndResponse) (BitCodec.encode (clampDhSecretsResp ans')) =
              some (clampDhSecretsResp ans', []) := by simpa using lawful_keyIndResponse (clampDhSecretsResp ans') []
          rw [hEq, h2] at h1
          have hCl : clampDhSecretsResp ans' = clampDhSecretsResp ans := (Prod.mk.inj (Option.some.inj h1)).1
          rw [hCl]
          change _root_.MainSecurity.decodeOrDefault (Out := KeyIndResponse) _
            (BitCodec.encode (clampDhSecretsResp ans)) = _
          unfold _root_.MainSecurity.decodeOrDefault
          have h1' : BitCodec.decode (α := KeyIndResponse) (BitCodec.encode (clampDhSecretsResp ans)) =
              some (clampDhSecretsResp ans, []) := by simpa using lawful_keyIndResponse (clampDhSecretsResp ans) []
          rw [h1']
        obtain ⟨hI', hR'⟩ := E.lowMem_invN_preserved F P hrem hpos hlen hI hR c' hRegsC hMemHi
        exact ⟨hDecAns, Nat.le_of_succ_le hqLe, F.hRemUpd rem _ hrem,
          fun a ha => Finset.mem_range.mp (hTchC ha), hI', hR', P.corrSync_of_memHi F hCorrSync hMemHi, hCorrGe⟩)
    obtain ⟨snapOf, hSnapPost, hEqOnAns⟩ := hExec.2.2.2
    have hEvalL : simulateQ (restrictHonest E.honestH)
          (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH tH_v snap (E.ws.game.encQ (.inl (.inl .revealDhSecrets)))) =
        (fun z => (BitCodec.encode (clampDhSecretsResp z.val), snapOf z.val)) <$>
          query (spec := unifSpec + specHonest E.W E.honestH) (.inr revQ) := by
      have hLH0' : ramLoad E.w snap (E.ws.game.encQ (.inl (.inl .revealDhSecrets))) = some P.c_h0 := P.hLH0
      rw [evalRAMPhase_eq_of_ramLoad_pureExec_kg hLH0' P.eProl hExec.1, simulateQ_map,
        eqOnAnsAt_to_restrictHonest F.hHonSub hEqOnAns]
      simp [restrictHonest, map_eq_bind_pure_comp, Function.comp, bind_assoc, pure_bind, revQ]; rfl
    have hEvalR : simulateQ (restrictHonest E.honestH) ((E.wGuard (.inr (.inl (.inl .revealDhSecrets)))).run st) =
        (fun z => (clampDhSecretsResp z.val, st)) <$>
          query (spec := unifSpec + specHonest E.W E.honestH) (.inr revQ) := by
      dsimp only [wGuard, wImplFsGuardClampOf, StateT.run_mk]
      rw [simulateQ_map, simulateQ_spec_q_kg]
      simp only [restrictHonest, Functor.map_map]; rfl
    rw [hEvalL, hEvalR]
    exact Coup.lift (query (spec := unifSpec + specHonest E.W E.honestH) (.inr revQ))
      (fun z => (BitCodec.encode (clampDhSecretsResp z.val), snapOf z.val))
      (fun z => (clampDhSecretsResp z.val, st)) fun z _ =>
      let ⟨hD, hI⟩ := hSnapPost z.val (F.hHonSub revQ z.val z.property); ⟨hD z.val rfl, hI⟩
  · by_cases hRef : ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ st.2 i = true
    · obtain ⟨i, sqL, rfl, hStTrue⟩ := hRef
      have hiLt : i < E.qStart := by
        by_contra hGe; exact Bool.noConfusion ((hCorrGe i (Nat.le_of_not_lt hGe)).symm.trans hStTrue)
      have hNZ : P.c_h0.data.mem (E.cBase + i) ≠ 0 := by rw [P.hMemCorr0 i]; exact (hCorrSync i hiLt).2 hStTrue
      have hExec := E.wrap_corr_exec F P hlen hiLt hNZ (post := fun _ snap' => E.invC m (E.rem' rem _) snap' st)
        (fun c' _ hMemHi hRegsC hTchC => by
          obtain ⟨hI', hR'⟩ := E.lowMem_invN_preserved F P hrem hpos hlen hI hR c' hRegsC hMemHi
          exact ⟨Nat.le_of_succ_le hqLe, F.hRemUpd rem _ hrem,
            hTchC ▸ F.hMemMono _ _ P.hTchPSub F.hBaseMem, hI', hR', P.corrSync_of_memHi F hCorrSync hMemHi, hCorrGe⟩)
      obtain ⟨cEnd, _, _, _, hRunCorr⟩ := hExec.2.2.2
      have hEvalL : simulateQ (restrictHonest E.honestH)
            (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH tH_v snap (E.ws.game.encQ (.inr ⟨i, .inl sqL⟩))) =
          pure ([false], (⟨cEnd.data, cEnd.touched⟩ : RAMSnapshot (numRegs + 8))) := by
        have hLH0' : ramLoad E.w snap (E.ws.game.encQ (.inr ⟨i, .inl sqL⟩)) = some P.c_h0 := P.hLH0
        rw [evalRAMPhase_eq_of_ramLoad_pureExec_kg hLH0' P.eProl hExec.1, hRunCorr]; simp
      have hEvalR : simulateQ (restrictHonest E.honestH) ((E.wGuard (.inr (.inr ⟨i, .inl sqL⟩))).run st) =
          pure (bhSmDefaultWithSpqr (.inl sqL), st) := by simp [wGuard, wImplFsGuardClampOf, hStTrue]
      have hSuppC := ramPhaseHaltsStepAt_support_restrictHonest_kg F.hHonSub
        (mk_ramPhaseHaltsStepAt_of_pureExec_kg P.hLH0 P.eProl (by rw [P.hc0q]; exact Nat.zero_le 1) hExec.2.1 hExec.1)
      have hPostC : E.invC m (E.rem' rem (.inr ⟨i, .inl sqL⟩)) ⟨cEnd.data, cEnd.touched⟩ st :=
        (hSuppC ([false], ⟨cEnd.data, cEnd.touched⟩) (by
          change _ ∈ support (simulateQ (restrictHonest E.honestH)
            (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH tH_v snap (E.ws.game.encQ (.inr ⟨i, .inl sqL⟩))))
          rw [hEvalL]; simp)).2
      rw [hEvalL, hEvalR]; exact Coup.pure ⟨(sm_nonCorr_decR_false_kg i sqL).1, hPostC⟩
    · exact False.elim (hSpecial.elim hRev hRef)

theorem stepCoup_else (E : KgWrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (gq : (BhCliGA E.S E.ℓ).Domain)
    (snap : RAMSnapshot (numRegs + 8)) (st : E.pSat.σ.denote × (ℕ → Bool))
    (hm : m < E.qTot) (hpos : 0 < rem (bhQueryKind gq)) (hlen : (BitCodec.encode gq).length ≤ E.nH)
    (hInv : E.invC (m + 1) rem snap st) (hRev : gq ≠ .inl (.inl .revealDhSecrets))
    (hNotRef : ∀ i sqL, gq = .inr ⟨i, .inl sqL⟩ → st.2 i = false) :
    Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8))
          (q : (BhCliGA E.S E.ℓ).Range gq × (E.pSat.σ.denote × (ℕ → Bool))) =>
        E.ws.game.decR gq p.1 = q.1 ∧ E.invC m (E.rem' rem gq) p.2 q.2)
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH (E.tH gq) snap (E.ws.game.encQ gq))))
      (OptionT.lift (simulateQ (restrictHonest E.honestH) ((E.wGuard (.inr gq)).run st))) := by
  obtain ⟨hqLe, hrem, hTch, hI, hR, hCorrSync, hCorrGe⟩ := hInv
  have F := E.facts
  have hFD0 := F.hFuelDeltaAll gq
  generalize E.tH gq = tH_v at hFD0 ⊢
  obtain ⟨P⟩ := E.mkHandleProl F m rem snap st.1 gq hm hpos hrem hTch hI hR hlen tH_v hFD0
  clear hFD0
  have hFallP : P.cP.pc = 112 ∧
      (∀ i P', gq = .inr ⟨i, .inr P'⟩ → (i < E.qStart → P.cP.data.regs s7 = i) ∧ (E.qStart ≤ i → E.qStart ≤ P.cP.data.regs s7)) ∧
      ((∀ i P', gq ≠ .inr ⟨i, .inr P'⟩) → E.qStart ≤ P.cP.data.regs s7) := by
    have hD := P.hDispP
    rcases gq with (kq | _) | ⟨i, sqL | P'⟩
    · rw [handleProlDispPKg_of_ne_revDh (fun h => hRev (by subst h; rfl))] at hD
      exact ⟨hD.1, (fun _ _ h => nomatch h), fun _ => hD.2⟩
    · dsimp only [handleProlDispPKg] at hD; exact ⟨hD.1, (fun _ _ h => nomatch h), fun _ => hD.2⟩
    · dsimp only [handleProlDispPKg] at hD
      simp only [show ¬ (i < E.qStart ∧ P.c_h0.data.mem (E.cBase + i) ≠ 0) from
        fun ⟨hiLt, hNZ⟩ => Bool.noConfusion (((hCorrSync i hiLt).1 (P.hMemCorr0 i ▸ hNZ)).symm.trans (hNotRef i sqL rfl)),
        ↓reduceIte] at hD
      exact ⟨hD.1, (fun _ _ h => nomatch h), fun _ => hD.2⟩
    · dsimp only [handleProlDispPKg] at hD
      exact ⟨hD.1, fun _ _ hEq => by cases hEq; exact hD.2, fun hNe => absurd rfl (hNe i P')⟩
  have hS7Lt : P.cP.data.regs s7 < E.qStart → ∃ i P', gq = .inr ⟨i, .inr P'⟩ ∧ i < E.qStart ∧ P.cP.data.regs s7 = i := by
    intro hlt; rcases gq with (_ | _) | ⟨i, _ | P'⟩
    · exact absurd (hFallP.2.2 (fun _ _ h => nomatch h)) (by omega)
    · exact absurd (hFallP.2.2 (fun _ _ h => nomatch h)) (by omega)
    · exact absurd (hFallP.2.2 (fun _ _ h => nomatch h)) (by omega)
    · by_cases hi : i < E.qStart
      · exact ⟨i, P', rfl, hi, (hFallP.2.1 i P' rfl).1 hi⟩
      · exact absurd ((hFallP.2.1 i P' rfl).2 (Nat.le_of_not_lt hi)) (by omega)
  obtain ⟨hHiTchP, _, hStepM, hRun10M, hPhaseCastEq, hShiftH⟩ :=
    E.wrap_fall_shift F P hm hpos hrem hI hR hlen hRev hFallP.1 hS7Lt
  let hiTchP := P.cP.touched.filter (E.cBase ≤ ·)
  let snapFnH := corrEpilogueSnap E.cBase E.qStart (P.cP.data.regs s7) P.cP.data.regs P.cP.data.mem hiTchP
  have hCoupR1 := phaseOKG_coup E.w RAMMacros.none (aEnc E.ℓ X25519Pt) E.qcSpec.A
    E.pH1 (E.tH1 gq) (proj8Lt E.cBase snap) (E.ws.game.encQ gq) E.pSat.handle
    (.cons st.1 (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil)) id
    (fun p v => E.ws.game.decR gq p.1 = (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq v.1 ∧
      E.B.InvN m (E.rem' rem gq) p.2 v.2)
    hStepM (E.castImpl ∘ₛ E.eW.impl) F.hCastAns
  rw [simulateQ_liftImpl, simulateQ_liftImpl, QueryImpl.simulateQ_compose,
    ← evalRAMPhase_transport E.eW E.w RAMMacros.none E.pH1 (E.tH1 gq) _ (E.ws.game.encQ gq)] at hCoupR1
  have hWireCastEq := pSatKg_handle_castImpl_eq E.S E.ℓ E.b E.qStart E.w E.hw0 E.qcSpec.A
    (honestH := E.honestH) (impl₁ := E.castImpl) (fun _ => rfl) F.hCastInr F.hHonA st.1 gq hRev
  have hQEnc : E.ws.game.encQ gq = BitCodec.encode gq := rfl
  rw [hQEnc] at hCoupR1 ⊢
  rw [hPhaseCastEq, id_map, hWireCastEq, QueryImpl.simulateQ_compose] at hCoupR1
  have hSupp10 := ramPhaseHaltsStepAt_support_restrictHonest_kg F.hHonSub hRun10M
  have hRS : ∀ v ∈ gsupp (adapterCompileIfaceR E.S E.ℓ E.w E.hw0) E.qcSpec.A
      (wireEval E.pSat.handle (.cons st.1 (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil))),
      E.Reach m v.2 :=
    hop1KeygenReach_step E.S E.ℓ E.qep E.b E.qStart E.qDR E.w E.nH E.hwWin E.hS E.hℓ
      (hop1WidthCore_of_ramWidthOK E.hwWin E.hW) (cliHop1AnsPred_bounds E.S E.ℓ E.w E.hw0)
      m st.1 hm hR gq hlen
  have hSmGe_opt : ∀ i P', gq = .inr ⟨i, .inr P'⟩ → E.qStart ≤ i →
      (fun (v : (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).R.denote × E.pSat.σ.denote) =>
        ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec (.inr ⟨i, .inr P'⟩) v.1, v.2)) <$>
        simulateQ E.eW.impl (wireEval E.pSat.handle (.cons st.1 (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil))) =
      pure (none, st.1) := fun i P' hEqG hiGe => by
    subst hEqG
    have h := pSatKg_handle_smGe_eq E.S E.ℓ E.b E.qStart E.w E.hw0 F.hqSub2 st.1 i hiGe (.inr P')
    dsimp only [wireHandlerImpl, StateT.run_mk] at h; rwa [simulateQ_map] at h
  have hRHS_w : ((E.wGuard (.inr gq)).run st) =
      (fun (v : (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).R.denote × E.pSat.σ.denote) =>
        let r := (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq v.1; (r, (v.2, updCorrKg st.2 gq r))) <$>
        simulateQ E.eW.impl (wireEval E.pSat.handle (.cons st.1 (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil))) := by
    rw [wGuard, wImplFsGuardClampOf_run_of_else E.eW E.pSat.handle gq st hRev hNotRef]
    dsimp only [wireHandlerImpl, StateT.run_mk]; rw [simulateQ_map, Functor.map_map]
  let oa_w := wireEval E.pSat.handle (.cons st.1 (.cons ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).qenc gq) .nil))
  have hStepReach : ∀ z ∈ support (simulateQ (restrictHonest E.honestH) (simulateQ E.eW.impl oa_w)), E.Reach m z.2 :=
    fun z hz => gsupp_reach_of_simEq_kg (impl₁ := E.castImpl ∘ₛ E.eW.impl) (impl₂ := restrictHonest E.honestH ∘ₛ E.eW.impl)
      (P := fun v => E.Reach m v.2) F.hCastAns hWireCastEq hRS z (by rwa [QueryImpl.simulateQ_compose])
  have hMapped := (coup_with_both_supp_kg
      (Q₂ := fun z => E.Reach m z.2 ∧ z ∈ support (simulateQ (restrictHonest E.honestH) (simulateQ E.eW.impl oa_w)))
      hCoupR1 hSupp10 (fun z hz => ⟨hStepReach z hz, hz⟩)).map
    (R' := fun (p : List Bool × RAMSnapshot (numRegs + 8)) (q : (BhCliGA E.S E.ℓ).Range gq × (E.pSat.σ.denote × (ℕ → Bool))) =>
      E.ws.game.decR gq p.1 = q.1 ∧ E.invC m (E.rem' rem gq) p.2 q.2)
    (f := fun p => (p.1, snapFnH p.1 p.2))
    (g := fun v => let r := (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq v.1; (r, (v.2, updCorrKg st.2 gq r)))
    (fun a q₀ ⟨⟨hRdec, hInvM⟩, ⟨hT0, ⟨⟨_, hEnc, _⟩, hM0⟩⟩, ⟨hR0, hBSupp⟩⟩ => by
      have hProjEq : proj8Lt E.cBase (snapFnH a.1 a.2) = a.2 :=
        proj8Lt_corrEpilogueSnap _ _ _ (fun x hx => (hHiTchP x hx).1) a.1 a.2 hM0 hT0
      have hTchNew : E.memOK (snapFnH a.1 a.2).touched := fun x hx => by
        dsimp only [snapFnH, corrEpilogueSnap, corrEpilogueTouched] at hx; have := F.hCorrAdd
        split_ifs at hx with hcond
        · rw [Finset.mem_insert, Finset.mem_union] at hx
          rcases hx with rfl | hx | hx
          · omega
          · have := hT0 x hx; omega
          · have := (hHiTchP x hx).2; omega
        · rw [Finset.mem_union] at hx
          rcases hx with hx | hx
          · have := hT0 x hx; omega
          · have := (hHiTchP x hx).2; omega
      have hMemAt : ∀ k, (snapFnH a.1 a.2).data.mem (E.cBase + k) =
          if P.cP.data.regs s7 < E.qStart ∧ a.1.getD 0 false = true ∧ E.cBase + k = E.cBase + P.cP.data.regs s7
          then 1 else snap.data.mem (E.cBase + k) := fun k => by
        dsimp only [snapFnH, corrEpilogueSnap, corrEpilogueMem]
        simp only [show ¬ E.cBase + k < E.cBase by omega, ↓reduceIte]
        rw [congrFun P.hMemP _, P.hMemCorr0 k]
      have hNoWr : E.qStart ≤ P.cP.data.regs s7 → ∀ k < E.qStart,
          ((snapFnH a.1 a.2).data.mem (E.cBase + k) ≠ 0) ↔ st.2 k = true := fun hGeS7 k hk => by
        rw [hMemAt k]
        simp only [show ¬ (P.cP.data.regs s7 < E.qStart ∧ a.1.getD 0 false = true ∧
          E.cBase + k = E.cBase + P.cP.data.regs s7) by omega, ↓reduceIte]
        exact hCorrSync k hk
      have hCorrSyncAndGe :
          (∀ k < E.qStart, ((snapFnH a.1 a.2).data.mem (E.cBase + k) ≠ 0) ↔
            updCorrKg st.2 gq ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq q₀.1) k = true) ∧
          (∀ k, E.qStart ≤ k → updCorrKg st.2 gq ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec gq q₀.1) k = false) := by
        cases gq with
        | inl _ => exact ⟨hNoWr (hFallP.2.2 (fun _ _ h => nomatch h)), hCorrGe⟩
        | inr sm =>
            rcases sm with ⟨i, _ | P'⟩
            · exact ⟨hNoWr (hFallP.2.2 (fun _ _ h => nomatch h)), hCorrGe⟩
            · by_cases hi : i < E.qStart
              · have hs7Eq := (hFallP.2.1 i P' rfl).1 hi
                have hHead : a.1.getD 0 false =
                    ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec (.inr ⟨i, .inr P'⟩) q₀.1).isSome := by
                  rw [(out_head_eq_isSome_of_encEq_kg i P' a.1 hEnc).2, hRdec]
                dsimp only [updCorrKg]
                refine ⟨fun k hk => ?_, fun k hk => by
                  split_ifs
                  · rw [Function.update_of_ne (by omega)]; exact hCorrGe k hk
                  · exact hCorrGe k hk⟩
                rw [hMemAt k, hs7Eq, hHead]
                by_cases hIs : ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec (.inr ⟨i, .inr P'⟩) q₀.1).isSome = true
                · simp only [hIs, ↓reduceIte]
                  by_cases hki : k = i
                  · subst hki; simp [hi]
                  · simp only [show ¬ (i < E.qStart ∧ True ∧ E.cBase + k = E.cBase + i) by omega,
                      ↓reduceIte, Function.update_of_ne hki]; exact hCorrSync k hk
                · simp only [hIs, Bool.false_eq_true, false_and, and_false, ↓reduceIte]; exact hCorrSync k hk
              · have hiGe : E.qStart ≤ i := Nat.le_of_not_lt hi
                have hNone : (e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec (.inr ⟨i, .inr P'⟩) q₀.1 = none :=
                  mem_support_map_eq_fst_of_pure_kg (restrictHonest E.honestH)
                    (fun v => ((e2eBhAdapterCodecSat E.S E.ℓ X25519Pt E.w).rdec (.inr ⟨i, .inr P'⟩) v.1, v.2))
                    (simulateQ E.eW.impl oa_w) none st.1 (hSmGe_opt i P' rfl hiGe) hBSupp
                dsimp only [updCorrKg]; rw [hNone]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                exact ⟨hNoWr ((hFallP.2.1 i P' rfl).2 hiGe), hCorrGe⟩
      exact ⟨hRdec, Nat.le_of_succ_le hqLe, F.hRemUpd rem gq hrem, hTchNew,
        by change E.B.InvN m (E.rem' rem gq) (proj8Lt E.cBase (snapFnH a.1 a.2)) q₀.2; rw [hProjEq]; exact hInvM,
        hR0, hCorrSyncAndGe.1, hCorrSyncAndGe.2⟩)
  rw [optionT_map_lift_kg, optionT_map_lift_kg, ← hShiftH, ← simulateQ_map, ← hRHS_w] at hMapped
  exact hMapped

theorem stepCoup (E : KgWrapEnv) (m : ℕ) (rem : Fin 2 → ℕ) (gq : (BhCliGA E.S E.ℓ).Domain)
    (snap : RAMSnapshot (numRegs + 8)) (st : E.pSat.σ.denote × (ℕ → Bool))
    (hm : m < E.qTot) (hpos : 0 < rem (bhQueryKind gq)) (hlen : (BitCodec.encode gq).length ≤ E.nH)
    (hInv : E.invC (m + 1) rem snap st) :
    Coup (fun (p : List Bool × RAMSnapshot (numRegs + 8))
          (q : (BhCliGA E.S E.ℓ).Range gq × (E.pSat.σ.denote × (ℕ → Bool))) =>
        E.ws.game.decR gq p.1 = q.1 ∧ E.invC m (E.rem' rem gq) p.2 q.2)
      (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pH (E.tH gq) snap (E.ws.game.encQ gq))))
      (OptionT.lift (simulateQ (restrictHonest E.honestH) ((E.wGuard (.inr gq)).run st))) := by
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · exact E.stepCoup_special m rem gq snap st hm hpos hlen hInv (Or.inl hRev)
  · by_cases hRef : ∃ i sqL, gq = .inr ⟨i, .inl sqL⟩ ∧ st.2 i = true
    · exact E.stepCoup_special m rem gq snap st hm hpos hlen hInv (Or.inr hRef)
    · refine E.stepCoup_else m rem gq snap st hm hpos hlen hInv hRev fun i sqL hEq => ?_
      cases hB : st.2 i
      · rfl
      · exact absurd ⟨i, sqL, hEq, hB⟩ hRef

theorem coupling_closed (E : KgWrapEnv) (A : CliGameAdversary E.S E.ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A E.b E.qStart E.qs)
    (hFitA : AllQueriesFit E.nH (cliGameAdversaryReassoc A)) :
    IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr _ => true) = true) E.qTot ∧
    (∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
      (E.counts k)) ∧
    ∀ (P : Primitives),
      CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      let MP := cliModelPrimsA E.ℓ P
      eqOnAnsPred (spec := BhG E.S E.ℓ) (hndlBhGoodAns E.w E.S E.ℓ E.b E.qStart)
        (cliDslBA_hop1KeygenHndl E.S E.ℓ E.b E.qStart E.w E.hw0 A)
        (simulateQ (simMPrimAdv E.ℓ X25519Pt MP (BhGA E.S E.ℓ))
          (E.Rh.evalKernel E.w RAMMacros.none E.ws (fun _ => cliGameAdversaryReassoc A) () E.qTot)) := by
  obtain ⟨hQTotA_l, hKindA_l⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts E.S E.ℓ E.b E.qStart E.qs A hA
  have hQTotA : IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr _ => true) = true) E.qTot :=
    isQueryBoundP_mono_pred hQTotA_l (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl
  have hKindA : ∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
      (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true) (E.counts k) := fun k =>
    isQueryBoundP_mono_pred (hKindA_l k) (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl
  refine ⟨hQTotA, hKindA, fun P hP hSpqr => ?_⟩
  intro MP
  let idealW := wireRed ((fun p => (p.1, (p.2, fun (_ : ℕ) => false))) <$>
      simulateQ E.eW.impl (wireEval E.pSat.init (.cons () .nil)))
    E.wGuard
    (fun st bOut => simulateQ E.eW.impl (wireEval E.pSat.finish (.cons st.1 (.cons bOut .nil))))
    (fun _ => cliGameAdversaryReassoc A)
  have hHonestEq :
      simulateQ (restrictHonest E.honestH) idealW =
      simulateQ (restrictHonest E.honestH)
        (E.Rh.evalKernel E.w RAMMacros.none E.ws (fun _ => cliGameAdversaryReassoc A) () E.qTot) := by
    have hLoopCoup : ∀ (oa : OracleComp (unifSpec + BhCliG E.S E.ℓ) Bool) (m : ℕ) (rem : Fin 2 → ℕ)
        (snap : RAMSnapshot (numRegs + 8)) (st : E.pSat.σ.denote × (ℕ → Bool)),
        IsQueryBoundP oa (fun t => (match t with | .inl _ => false | .inr _ => true) = true) m →
        (∀ k : Fin 2, IsQueryBoundP oa (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true) (rem k)) →
        AllQueriesFit E.nH oa → E.invC m rem snap st →
        Coup (fun (p : Bool × RAMSnapshot (numRegs + 8)) (q : Bool × (E.pSat.σ.denote × (ℕ → Bool))) =>
            p.1 = q.1 ∧ ∃ m' rem', E.invC m' rem' p.2 q.2)
          (OptionT.lift (simulateQ (restrictHonest E.honestH)
            (_root_.MainSecurity.runRAMHandleLoop (W_chal := E.W) E.w RAMMacros.none E.pH
              (stepFuel E.w E.Rh.tStep E.Rh.tStepK E.ws.game) E.ws.game E.ws.cAOut oa m snap)))
          (OptionT.lift (simulateQ (restrictHonest E.honestH) ((simulateQ E.wGuard oa).run st))) := by
      intro oa
      induction oa using OracleComp.inductionOn with
      | pure _ =>
          intro m rem snap st _ _ _ hInv
          simp only [runRAMHandleLoop_pure, simulateQ_pure, StateT.run_pure]; exact Coup.pure ⟨rfl, m, rem, hInv⟩
      | query_bind q mx ih =>
          intro m rem snap st hQ hK hF hInv
          rcases q with u | gq
          · rw [runRAMHandleLoop_inl]; rw [isQueryBoundP_query_bind_iff] at hQ
            rw [AllQueriesFit, OracleComp.construct_query_bind] at hF
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
              id_map, StateT.run_bind, wGuard, wImplFsGuardClampOf, StateT.run_lift,
              OptionT.lift_bind, bind_assoc, pure_bind]
            exact (Coup.refl _).bind fun a _ hab => by
              subst hab
              exact ih a m rem snap st (hQ.2 a) (fun k => ((isQueryBoundP_query_bind_iff ..).mp (hK k)).2 a) (hF a) hInv
          · rw [isQueryBoundP_query_bind_iff] at hQ
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hQ; omega⟩
            have hpos : 0 < rem (bhQueryKind gq) := by
              have hk := (isQueryBoundP_query_bind_iff ..).mp (hK (bhQueryKind gq)); simp at hk; omega
            rw [AllQueriesFit, OracleComp.construct_query_bind] at hF
            have hK' : ∀ a (k : Fin 2), IsQueryBoundP (mx a)
                (fun t => (match t with | .inl _ => false | .inr gq' => decide (bhQueryKind gq' = k)) = true)
                (E.rem' rem gq k) := fun a k => by
              have hk := ((isQueryBoundP_query_bind_iff ..).mp (hK k)).2 a
              by_cases heq : bhQueryKind gq = k
              · subst heq; rw [rem', Function.update_self]; simpa using hk
              · rw [rem', Function.update_of_ne (Ne.symm heq)]; simpa [heq] using hk
            rw [runRAMHandleLoop_inr]
            simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, OptionT.lift_bind]
            refine (E.stepCoup m' rem gq snap st (by have := hInv.1; omega) hpos hF.1 hInv).bind fun p q hpq => ?_
            rw [hpq.1]; exact ih q.1 m' _ p.2 q.2 (by simpa using hQ.2 q.1) (hK' q.1) (hF.2 q.1) hpq.2
    have hWholeCoup :
        Coup (· = ·)
          (OptionT.lift (simulateQ (restrictHonest E.honestH)
            (E.Rh.evalKernel E.w RAMMacros.none E.ws (fun _ => cliGameAdversaryReassoc A) () E.qTot)))
          (OptionT.lift (simulateQ (restrictHonest E.honestH) idealW)) := by
      change Coup (· = ·) (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pI E.Rh.tInit
            (RAMSnapshot.empty (numRegs + 8)) (E.ws.cIn.encode ()) >>= fun p₀ =>
          _root_.MainSecurity.runRAMHandleLoop (W_chal := E.W) E.w RAMMacros.none E.pH
            (stepFuel E.w E.Rh.tStep E.Rh.tStepK E.ws.game) E.ws.game E.ws.cAOut (cliGameAdversaryReassoc A) E.qTot p₀.2 >>= fun p₁ =>
          evalRAMPhase (spec := E.W) E.w RAMMacros.none E.pF E.Rh.tFin p₁.2
            (E.ws.cAOut.encode p₁.1) >>= fun p₂ => pure (E.ws.cOut.decodeOut p₂.1)))) _
      dsimp only [idealW, wireRed]
      simp only [simulateQ_bind, OptionT.lift_bind]
      refine E.initCoup.bind fun p₀ q₀ hp₀ => ?_
      refine (hLoopCoup (cliGameAdversaryReassoc A) E.qTot E.counts p₀.2 q₀.2 hQTotA hKindA hFitA hp₀.2).bind fun p₁ q₁ hp₁ => ?_
      rw [hp₁.1]; obtain ⟨m₁, rem₁, hInv₁⟩ := hp₁.2
      simp only [simulateQ_pure, OptionT.lift_pure]
      rw [← bind_pure (OptionT.lift (simulateQ (restrictHonest E.honestH)
        (simulateQ E.eW.impl (wireEval E.pSat.finish (.cons q₁.2.1 (.cons q₁.1 .nil))))))]
      exact (E.finCoup m₁ rem₁ p₁.2 q₁.2 q₁.1 hInv₁).bind fun _ _ ho => Coup.pure ho
    exact (optionT_lift_inj false hWholeCoup.eq).symm
  have hTreeEq := eqOnAnsPred_simMPrimAdv_of_restrictHonest_hndl E.S E.ℓ E.b E.qStart P hP hSpqr hHonestEq
  have hEval := simulateQ_simMPrimAdv_wGuardClamp_eq_hndl E.S E.ℓ E.b E.qStart E.w E.hw0 E.facts.hqSub2 MP A
  exact (congrArg (simulateQ (restrictAnsPred (hndlBhGoodAns E.w E.S E.ℓ E.b E.qStart))) hEval).symm.trans hTreeEq

end KgWrapEnv

end KgWrapEngine

/-! ## §4. Public Stage-1 Bundle (`hndlKeygenHop1_flatStage1_bundle`) -/

public section

/-- **Public Stage-1 Keygen HNDL Hop-1 Phase & Coupling Bundle:**
direct `keygen` companion to `HndlHop1Wrap.hndlHop1_flatStage1_bundle`, exposing:
* `R_h.r ≤ 256`, `relocTransducer1BitsTight R_h ≤ 165_000_000`, phase length caps `340 / 155_500 / 114`;
* `R_h.tInit + ∑ k, counts k * hndlKeygenHop1StepMax ... k + R_h.tFin ≤ ramTime c1_exec qTot nIO`
  and `stepFuel ≤ hndlKeygenHop1StepMax ... (bhQueryKind gq)`;
* Per-phase `RAMPhaseHaltsStepAt` (`qInit = 0, qStep = 1, qFin = 0`, `out.length ≤ nAns` on
  `handleP`, `S_mem = ramTime c1_exec qTot nIO`) + `RAMPhaseCanonQueriesWhere` at `hndlBhAnsBudget`;
* Adversary per-kind query counts and honest `BhG` coupling `eqOnAnsPred (hndlBhGoodAns ...)`
  against `cliDslBA_hop1KeygenHndl S ℓ b qStart w (hwPos hwWin) A` for every well-formed `P`. -/
theorem hndlKeygenHop1_flatStage1_bundle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nAns := sessionGameAnsBound ℓ qep n_h
    let nIO := sessionIOBound ℓ qep n_h
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let stepMax := hndlKeygenHop1StepMax w S ℓ b qStart nIO
    let ramT := ramTime c1_exec qTot nIO
    let R_h := hndlKeygenHop1Transducer S ℓ qep b qStart qs w n_h hwWin hS hℓ hW
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (hndlBhAnsBudget S ℓ b qStart)
    let ws := adapterWire S ℓ
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramT
    R_h.r ≤ 256 ∧
    relocTransducer1BitsTight R_h ≤ 165000000 ∧
    R_h.initP.length ≤ 340 ∧
    R_h.handleP.length ≤ 155500 ∧
    R_h.finishP.length ≤ 114 ∧
    R_h.tInit + (∑ k : Fin 2, counts k * stepMax k) + R_h.tFin ≤ ramT ∧
    (∀ gq : (BhCliGA S ℓ).Domain,
      (BitCodec.encode gq).length ≤ n_h →
      stepFuel w R_h.tStep R_h.tStepK ws.game gq ≤ stepMax (bhQueryKind gq)) ∧
    (∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R_h.r → Prop),
      (RAMPhaseHaltsStepAt W w R_h.initP R_h.tInit 0 ramT ansW memOK
        (fun _ snap₀ => InvL qTot counts snap₀)
        (RAMSnapshot.empty R_h.r) (BitCodec.encode ()) ∧
       RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R_h.initP R_h.tInit ansW
        (RAMSnapshot.empty R_h.r) (BitCodec.encode ())) ∧
      (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R_h.r) (gq : (BhCliGA S ℓ).Domain),
        InvL (m + 1) rem snap →
        0 < rem (bhQueryKind gq) →
        (BitCodec.encode gq).length ≤ n_h →
        let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
        let tH := stepFuel w R_h.tStep R_h.tStepK ws.game gq
        RAMPhaseHaltsStepAt W w R_h.handleP tH 1 ramT ansW memOK
          (fun out snap' =>
            out.length ≤ nAns ∧
            BitCodec.encode gq ++ out =
              BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
            InvL m rem' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
          R_h.handleP tH ansW snap (BitCodec.encode gq)) ∧
      (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R_h.r) (bOut : Bool),
        InvL m rem snap →
        RAMPhaseHaltsStepAt W w R_h.finishP R_h.tFin 0 ramT ansW memOK
          (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
          snap (BitCodec.encode bOut) ∧
        RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R_h.finishP R_h.tFin ansW
          snap (BitCodec.encode bOut))) ∧
    ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
      CliGameAdversaryPerInstanceBounded A b qStart qs →
      AllQueriesFit n_h (cliGameAdversaryReassoc A) →
      IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr _ => true) = true) qTot ∧
      (∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
        (counts k)) ∧
      ∀ (P : Primitives),
        CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
        let MP := cliModelPrimsA ℓ P
        eqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)
          (cliDslBA_hop1KeygenHndl S ℓ b qStart w (hwPos hwWin) A)
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (R_h.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  let E : KgWrapEnv := ⟨S, ℓ, qep, b, qStart, qs, w, n, hwWin, hS, hℓ, hW⟩
  obtain ⟨hrH, hRelocH, hLI, hLH, hLF, hTimeH, hStepLe⟩ :=
    hndlKeygenHop1Transducer_static_bounds S ℓ qep b qStart qs w E.nH hwWin hS hℓ hW
  exact ⟨hrH, hRelocH, hLI, hLH, hLF, hTimeH, hStepLe, ⟨E.invL, E.phases_closed⟩,
    fun A hA hFitA => by
      have hC := E.coupling_closed A hA hFitA
      dsimp only [KgWrapEnv.qTot, KgWrapEnv.qDR, KgWrapEnv.counts, E] at hC
      exact ⟨isQueryBoundP_mono_pred hC.1 (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl,
        fun k => isQueryBoundP_mono_pred (hC.2.1 k) (fun t ht => by rcases t with _ | _ <;> exact ht) le_rfl,
        fun P hP hSpqr => hC.2.2 P hP hSpqr⟩⟩

end

end Computational.Proofs.Hndl.WordRAM.CompCli.KeygenHndlHop1Wrap
