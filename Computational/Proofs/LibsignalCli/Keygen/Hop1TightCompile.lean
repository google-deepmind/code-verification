/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
-- proof-setup: allow-public-import (cliDslBA_hop1Keygen in exported Stage-1 bundle)
public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA
-- proof-setup: allow-public-import (cliAdapterHop1KeygenPureSat, hop1KeygenKFuel0 in exported Stage-1 bundle)
public import Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift
-- proof-setup: allow-public-import (hop1KindMatchQBufOK, hop1KindMatchDomPred, cliNatTSS in exported Stage-1 bundle)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
-- proof-setup: allow-public-import (bhGoodAns, RAMPhaseHaltsStepAt in exported Stage-1 bundle)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
-- proof-setup: allow-public-import (relocTransducer1BitsTight in exported Stage-1 bundle)
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
-- proof-setup: allow-public-import (bhQueryTD in exported Stage-1 bundle)
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
-- proof-setup: allow-public-import (PhaseOKG in Hop1KeygenHndlBaseBundle)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (PhaseOK in Hop1KeygenHndlBaseBundle)
public import Computational.Proofs.WordRAM.Compile.Transducer
-- proof-setup: allow-public-import (compNatHB in Hop1KeygenHndlBaseBundle)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
-- proof-setup: allow-public-import (aEnc in Hop1KeygenHndlBaseBundle)
public import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.Auto.PostTouched
import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBeConvOps
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineConvOps
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkTwoKind
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Ring

/-!
# Tight Compilation & Unified Flat-Link Stage-1 Bundle for the `keygen` Hop-1 Adapter

**Not trusted.** Untrusted proof-side module (`Computational/Proofs/`), strictly disjoint from
`CliElfLib`.

Compiles `Hop1FixA.cliAdapterHop1KeygenProg` (including its `Comp.sample E2EUnifBase.bv256` draw
via macro-free `UnifSampRandAtomic`) and discharges the exact Stage-1 flat-link contract consumed by
all three flat-link closers (`FlatCliModelInstBank3.flatLink_cli_clause1_of_stage1`,
`FlatCliModelInstAdapt.kiInner_hop1_adapt_of_stage1` + `FlatCliModelInst.flatLink_cli_clause2_of_stage1`,
and `FlatSessionPrologueCliInst.cli_sessLeafMPrimBoundFlat_tight33_of_stage1`):

1. **§1. Tight Per-Op Bounds (`hop1KeygenOpLen`, `hop1KeygenOpW`)**: extends `CliHop1TightDesc` on
   the 15 additional `AtomicPureOp`s used by `Hop1FixA`.
2. **§2. `.sample`-Aware Tight Lengths, `N = 2 ^ 27` Wide-Bit Bounds, & Static Evaluation**:
   generalizes `tightCompLen` and `compileComp_genW_op` to allow `.sample` nodes (`+75` instrs,
   `+29,250` wide bits at `N = 2 ^ 27`), proving tight length, `descBits`, and `relocTransducer1BitsTight`
   bounds on `cliAdapterHop1KeygenProg`.
-/

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1TightCompile

open scoped BigOperators
open OracleComp (IsQueryBoundP)
open _root_.MainSecurity (AllQueriesFit BitCodec Fits OracleRAMTransducer OracleRangeCodec RAMCfg RAMCond RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt ansBudgetSum natFieldBits ramKindIO
  ramProgramBits ramQueryIOK ramQueryPreOK ramRunHaltsAt ramRunPhase ramTime ramTime0 ramTimeK
  runnerIOK stepFuel supportAnsAt)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.SignalSession (realPEParams stdinCapBytes)
open CryptoVerification.E2E (BHDRCtlQuery CliGameAdversary CliGameAdversaryPerInstanceBounded
  UnreachedPqxdhPrimitives bhKindCounts bhQueryKind cliGameAdversaryReassoc e2eBhAdapterIface
  modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA cliAdapterStepCostMin
  cliGameAnsBudget cliModelPrimsA mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.Costed (e2eAdapterIface e2eAdapterOps e2eSig)
open CryptoVerification.E2E.RAM (BhCliG BhG adapterWire cliBhGame)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction E2ESessionTag Env Expr Iface Ops Sig
  SigCodec Ty Var atomicCurveCheckOps atomicPureOps atomicSig bits)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (adapterCodecHom adapterIfaceHom adapterOpsHom
  mapComp mapCostedReduction mapTy ιPureOp ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (CliToModelAdapterProgHonest)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (cliAdapterHop1KeygenHandle_queries_eq_one
  cliAdapterHop1KeygenProg cliDslBA_hop1Keygen)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift (SimpleCompWithSamp
  cliAdapterHop1KeygenPureSat cliAdapterHop1KeygenPureSat_exact_metrics
  cliAdapterHop1KeygenPureSat_queriesIn_active cliAdapterHop1KeygenPureSat_static_bounds
  compOps_cliAdapterHop1KeygenProg deqOnAnsPred_cliDslBA_hop1Keygen_pureSat
  fullLiftC_queries_of_simple hop1KeygenKFuel0 hop1Keygen_split_cost_le_two_stepCostMin
  hop1Keygen_stepMax_and_time_bounds pSatKeygen_finish_eq_fullLiftC
  pSatKeygen_handle_eq_fullLiftC pSatKeygen_init_eq_fullLiftC
  redOps_isInl_cliAdapterHop1KeygenAtomic simpleCompWithSamp_cliAdapterHop1KeygenProg
  simpleCompWithSamp_fullLiftC simpleCompWithSamp_totalGenOKCF)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl TEmbed liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_reSampC
  astExprM astExprM_qWeightSpec_zero astExprM_sqWeightSpec_zero qWeightSpec sqWeightSpec
  tightLenSpec)
open Computational.Proofs.WordRAM.Compile.Auto.PostTouched (compFitsW_congr_enc compXB_congr_EC
  desSerOKG_congr_pc_prog desSerOKG_mono_rel desSerOK_congr_pc_prog genCanonCF_congr_EC
  touched_where_congr_pc_prog)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (liftE_eq_ret_of_exprOps
  qFree_of_exprOps)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteCompileComp_canonOn_on
  concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom asmCompileComp_canonAtOn_on
  ramPhaseCanonQueriesWhere_mono ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso
  ramPhaseCanonQueriesWhere_of_desSerOK_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes fmax wideBits wideBits_le
  wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_let offs_cons sp_copyFin
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps compOpW
  compileExpr_genW_op genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (consumeFirstMLen consumeFirstMLen_le)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitAllTbl compLitK compMFTbl compMFTbl0
  compMFTbl0_bnd compMFTblX compSz compSz_bytes_ge)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length phaseFuel phaseProg phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInOpt DesSerOKG
  PhaseOKG answersInOpt_liftImpl compileRedB desSerOKG_of_desSerOK phaseOKG_coup
  phaseOKG_of_genOKC transducer_eval_eq_opt_of_kernel)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono natFieldBits_two_pow)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW SampCode SampL SampW
  anyMLen asmExtCodeC compReq_concreteExtCodeC_le_nodes concreteCompMapCfmCode concreteExtCodeC
  concreteExtCodeC_extWC findMLen mkCompListHoles)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (atomicBeConvTbl_bnd16)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (atomicBytesTbl_bnd
  bytesCatSpec bytesDropSpec bytesTakeKSpec capK catOp dropOp genW_cat genW_drop genW_take takeOp)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (atomicConvTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (atomicEncodeSessionRecordTbl)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble (atomicSpqrPreambleTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl_genW atomicWordTbl_len_le)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicScalarTbl_genW atomicScalarTbl_len_le)
open Computational.Proofs.WordRAM.Compile.Interface (FrameDiscipline Slots gsupp numRegs regFp
  regHp wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navSteps rN)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK regX stStoreCode)
open Computational.Proofs.WordRAM.Compile.PhaseSim (ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (bits_capK_le_w ramProgramBits16_le)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_stable storeSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (regD)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  simulateQ_liftImpl wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
  ramRunHaltsAt_mono_post)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK mkTransducer phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_R
  atomicSampCodeR_W atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (astCompM_compLitWSpec
  astCompM_compOpWSpec astCompM_compUnInl astCompM_inlR astCompM_mapComp astExprM_pullWithOpQ
  castCompCtx_eq_self compLitWSpec compOpWSpec compOps_mono pullSpecHom pullSpecInlOp pullSpecInlR
  pullSpecWithOpQ)
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalGenOKCF compFinishPC_desSerOKG_at
  compFinishPC_touched_where_at compInitPC_desSerOK_at compInitPC_touched_where_at
  desSerOKG_totalGenOKCF_halts_wireIso)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (Hop1WidthCore IsPureLeftOp cliNatTSS
  hop1ActiveAns_finite hop1DomPred hop1KindMatchDomPred hop1WidthCore_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (encode_bhCli_sigma_eq
  hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (Hop1StepRelCanon adapterBridgeCompatJR
  adapterCompileIfaceR adapterSampCodeR adapterWireIsoR e2eBhAdapterCodecSat e2eBhAdapterIfaceR
  hop1ActiveTag hop1EMF hop1EMF_extBounds_193 hop1EMF_extOKOn hop1ExtraTbl hop1KFuel1
  hop1OnlyBhQBufOK hop1PureOpOK pureAdapterRedOf withAdapterCodecSat)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhGoodAns
  eqOnAnsPred_simMPrimAdv_of_restrictHonest hop1HonestW isQueryBoundP_cliGameAdversaryReassoc_counts)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1AnsPred_bounds
  cliHop1QueryCodeTotal cliHop1QueryCodeTotal_canonOn_inst cliHop1QueryCodeTotal_okOnHT_inst
  cliHop1QueryCodeTotal_totalOn_inst cliHop1QueryCodecSpecTotal ctlClampDesCode rrAcceptedArm0
  rrCheckBody0 rrChkNat0 rrClampDesCode rrInnerIte0 rrSomeArm0)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc (cliHop1QueryCodeTotal_lQ_eq
  cliHop1QueryCodeTotal_queryW_27 e2eTagL hop1E2ETagLen hop1EMF_extWOp_27 hop1EMF_opLen_le
  hop1OpLen hop1OpW hop1TagLen)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (cliHandlePC
  cliHandlePC_touched_where_at cliHandle_dsStep_strong_at cliRespPairSer cliRespPairSer_tS_le
  cliSessIdxSer compileComp_hop1_okAt_onOHT compileComp_hop1_okOnHT
  compilePhase_compOKGHT_of_genOKCFHT compilePhase_compOKGHT_of_genOKCHT hop1WireShortAns
  shortAnsNonemptyAt_hop1_uncond touched_wireIso)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (M_id_on M_opk_on M_send_on M_spk_on)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryDesCode_length
  bhQueryDesLen bhQueryTD bhQueryTD_mono bhRespPairSer_len_le boolLayA boolLayA_layEnc
  boolLayA_layMaxK boolLayA_layOK
  boolLayA_noList boolLayA_phaseDesLen boolSerA boolSerA_bits boolSerA_time compFinishPC
  compHandlePC compHandlePC_size_wide compInitPC natSerSufS_length pairQLoadCode_length
  sp_boolSerA sp_unitSerA supportAnsAt_eq_supportWhere unitLayA unitLayA_layMaxK unitLayA_noList
  unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (PlainExt QueryCountsOK
  compilePhase_counts_le plainExt_compFullEMFInst plainExt_loopBase plainGen_atomicSampCodeR
  plainProg_compFinishPC plainProg_compHandlePC plainProg_compInitPC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS codeQueryNS keyIndChalSer
  keyIndRespDesCode nsersProd nwSerCodeS optBaseTailDesCode qSeg1S sLayKDesCode sidChalSer
  zeroLenGuardBlk)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg plainProg_append
  plainProg_cons plainProg_counts_zero progHaltCount progHaltCount_append progMacroCount
  progMacroCount_append progQueryCount progQueryCount_append)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (compQW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (atomicLitTbl_opSize_bounds
  concreteCompileComp_okAtOn_on gen_of_concreteOn_ops)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (answersIn_restrictHonest_comp phaseOKG_mono_rel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compExtraTblInst
  compExtraTblInst_eq_orElse compFullEMFInst compXB_exactX_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNat_inOK compNat_layoutOK_of_req_le two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compBaseMFTbl compFullEMF
  compFullTbl compOpSizeCap compUnInl)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkTwoKind (allGameQueries_of_allQueriesFit
  runRAMHandleLoop_coup_twoKind simulateQ_unifBridge_id)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
  (advHaltSitesAux_length_eq_progHaltCount advQuerySitesAux_length_eq_progQueryCount
  relocTransducer1BitsTight_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel phaseOKG_mono stepFuel_cons
  withKindFuels)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (phase3_sim_halts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (wideSum_le_of_smallP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff
  supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere supportWhere
  supportWhere_eq_support_simulateQ)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Native.Code (rdBase)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesComb (ndesOpt ndesOptCode ndesProd ndesSum ndesSumCode)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwCode)
open Computational.Proofs.WordRAM.Native.DesI (ndesBase)
open Computational.Proofs.WordRAM.Native.DesList (ndesList ndesListCode)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.DesTag (ndesTag ndesTagCode ntagCons ntagConsCode)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natFinishPC_size_wide natInitPC_size_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatWidthAt hp2Kind
  hp2Kind_mono hp2Kind_step_nonzero hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserBranch)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nserNat nserPrefixed wrConstSeq)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer regQ_ge13 sEnc_eq_aEnc tyFlat)
open Computational.Proofs.WordRAM.RamLib.Spec (blockAt_append)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.WireTransport (eval_transport ramRunPhase_transport)

/-! ## §1. Tight Per-Op Instruction Lengths & `N = 2 ^ 27` Wide-Bit Bounds for Keygen Ops -/

section TightKeygenOpBounds

private def hop1KeygenOpLen : AtomicPureOp → ℕ
  | .pbytesToBytes _ | .bytesToPbytes _ | .bytesWiden _ _ => 13
  | .pu32ToU32 | .u32ToPu32 => 16
  | .u32Add | .u32Sub | .u8ToNat => 48
  | .u32BeBytes => 51
  | .bv256ToBytes32 => 71
  | .spqrParsePreamble => 274
  | .bytesTakeK _ _ | .bytesDrop _ | .bytesCat _ _ => 87
  | .bytesLit m v => 14 + (AtomicPureOp.bytesLit m v).opSize
  | o => hop1OpLen o

private def hop1KeygenOpW : AtomicPureOp → ℕ
  | .pbytesToBytes _ | .bytesToPbytes _ | .bytesWiden _ _ => 0
  | .pu32ToU32 | .u32ToPu32 | .u32Add | .u32Sub | .u8ToNat | .u32BeBytes => 16
  | .bv256ToBytes32 => 88
  | .spqrParsePreamble => 0
  | .bytesTakeK _ _ | .bytesDrop _ | .bytesCat _ _ => 386
  | .bytesLit m v => 10 + 54 * (AtomicPureOp.bytesLit m v).opSize
  | o => hop1OpW o

private theorem hop1EMF_keygen_opLen_and_extWOp_27 (ℓ w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) :
    (∀ o la, (hop1EMF ℓ w).opLen o la ≤ la + hop1KeygenOpLen o) ∧
    ExtWOp (2 ^ 27) hop1KeygenOpW (hop1EMF ℓ w) := by
  have hN15 : 15 ≤ (2 : ℕ) ^ 27 := by norm_num
  have hwN : w ≤ 2 ^ 27 := hw192.trans (by norm_num)
  have hEW27 := hop1EMF_extWOp_27 ℓ w hw hw192 hℓ
  have hLoopW := loopBase_extWOp (atomicPureOps ℓ X25519Pt) (N := 2 ^ 27) hN15 hop1KeygenOpW
  let GoalOf (o : AtomicPureOp) : Prop :=
    (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1KeygenOpLen o) ∧
    (∀ ga la ra La, GenW (2 ^ 27) ga la ra La →
      GenW (2 ^ 27) ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
        ((hop1EMF ℓ w).opReq o ra) (hop1KeygenOpW o + La))
  have hSub : ∀ o, GoalOf o := by
    intro o
    have hAtFull : ∀ (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ X25519Pt) o),
        compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io →
        (∀ la, io.len la ≤ la + hop1KeygenOpLen o) →
        (∀ ga la ra La, GenW (2 ^ 27) ga la ra La →
          GenW (2 ^ 27) (io.code ga la) (io.len la) (io.req ra) (hop1KeygenOpW o + La)) → GoalOf o :=
      fun _ _ hFull hL hW => by
        dsimp only [GoalOf, hop1EMF, compFullEMF, inlineE, withInlineE]
        rw [hFull]
        exact ⟨hL, hW⟩
    have hMFTbl : ∀ (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ X25519Pt) o),
        compMFTbl ℓ X25519Pt w o = some io → compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io :=
      fun _ _ h => by simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, h]
    have hMFTbl0 : ∀ (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ X25519Pt) o),
        compMFTbl0 ℓ X25519Pt w o = some io → compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io :=
      fun o io h => hMFTbl o io (by simp only [compMFTbl, InlineTbl.orElse, h])
    have hBnd : ∀ {K L : ℕ} (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ X25519Pt) o),
        compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io →
        (∀ la, io.len la ≤ la + K) →
        (∀ ga la ra La, GenW (2 ^ 27) ga la ra La →
          GenW (2 ^ 27) (io.code ga la) (io.len la) (io.req ra) (L + La)) →
        K ≤ hop1KeygenOpLen o → L ≤ hop1KeygenOpW o → GoalOf o := fun _ _ hFull hL hW _ _ =>
      hAtFull _ _ hFull (fun la => (hL la).trans (by omega))
        (fun ga la ra La hA => genW_mono_L (hW ga la ra La hA) (by omega))
    have hBndR : ∀ {K L : ℕ} (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ X25519Pt) o),
        compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io →
        (∀ la, io.len la ≤ la + K) →
        (∀ ga la ra La, GenW (2 ^ 27) ga la ra La →
          GenW (2 ^ 27) (io.code ga la) (io.len la) (io.req ra) (La + L)) →
        K ≤ hop1KeygenOpLen o → L ≤ hop1KeygenOpW o → GoalOf o := fun _ _ hFull hL hW hK hWle =>
      hBnd _ _ hFull hL (fun ga la ra La hA => Nat.add_comm La _ ▸ hW ga la ra La hA) hK hWle
    have hBytesBnd := atomicBytesTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (compSz_bytes_ge ℓ X25519Pt w)
    cases o with
    | pbytesToBytes _ | bytesToPbytes _ | bytesWiden _ _ =>
        exact hBndR (L := 0) _ _ (hMFTbl0 _ _ rfl) (atomicWordTbl_len_le ℓ X25519Pt w _ _ rfl)
          (atomicWordTbl_genW ℓ X25519Pt w hN15 _ _ rfl) le_rfl (Nat.zero_le _)
    | pu32ToU32 | u32ToPu32 =>
        exact hBndR _ _ (hMFTbl0 _ _ rfl) (atomicScalarTbl_len_le ℓ X25519Pt _ _ rfl)
          (atomicScalarTbl_genW ℓ X25519Pt hN15 _ _ rfl) (by decide) (by decide)
    | u32Add | u32Sub | u8ToNat =>
        have hb := compMFTbl0_bnd ℓ X25519Pt w hw hN15 hwN
        exact hBnd _ _ (hMFTbl0 _ _ rfl) (hb.len_le _ _ rfl) (hb.genW _ _ rfl) le_rfl le_rfl
    | u32BeBytes =>
        have hb := atomicBeConvTbl_bnd16 ℓ X25519Pt w hN15 (compSz ℓ X25519Pt w)
        exact hBnd _ _ (hMFTbl _ _ rfl) (hb.len_le _ _ rfl) (hb.genW _ _ rfl) le_rfl le_rfl
    | bv256ToBytes32 =>
        have hb := atomicConvTbl_bnd ℓ X25519Pt w (by omega) hN15 hwN (compSz ℓ X25519Pt w)
        exact hBnd _ _ (hMFTbl _ _ rfl) (hb.len_le _ _ rfl) (hb.genW _ _ rfl) le_rfl le_rfl
    | spqrParsePreamble =>
        have hb := atomicSpqrPreambleTbl_bnd0 ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (fun _ => le_rfl)
        exact hBnd _ _ (hMFTbl _ _ rfl) (hb.len_le _ _ rfl) (hb.genW _ _ rfl) le_rfl le_rfl
    | bytesTakeK n k =>
        have hbk : bits (capK w (k : ℕ)) ≤ 192 := (bits_capK_le_w (by omega)).trans hw192
        exact hBndR _ (takeOp w (bytesTakeKSpec ℓ X25519Pt n k)) (hMFTbl _ _ rfl)
          (hBytesBnd.len_le _ _ rfl) (genW_take hN15 hwN k) le_rfl (by
            dsimp only [hop1KeygenOpW]
            omega)
    | bytesDrop n =>
        exact hBndR _ (dropOp w (bytesDropSpec ℓ X25519Pt n)) (hMFTbl _ _ rfl)
          (hBytesBnd.len_le _ _ rfl) (genW_drop hN15 hwN) le_rfl (Nat.zero_le _)
    | bytesCat m n =>
        exact hBndR _ (catOp w (bytesCatSpec ℓ X25519Pt m n)) (hMFTbl _ _ rfl)
          (hBytesBnd.len_le _ _ rfl) (genW_cat hN15 hwN) le_rfl (Nat.zero_le _)
    | bytesLit m v =>
        have hLit : ∀ cap (io : InlineOp (atomicPureOps ℓ X25519Pt) (.bytesLit m v)),
            atomicLitTbl ℓ X25519Pt w cap (.bytesLit m v) = some io →
            compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesLit m v) = some io → GoalOf (.bytesLit m v) :=
          fun cap io hSub hFull =>
            let hb := atomicLitTbl_opSize_bounds ℓ X25519Pt w cap hw hN15 (.bytesLit m v) io hSub
            hAtFull _ io hFull (fun la => (hb.2.1 la).trans (by
              change la + 14 + (AtomicPureOp.bytesLit m v).opSize ≤ la + (14 + (AtomicPureOp.bytesLit m v).opSize)
              omega)) (fun ga la ra La hA => genW_mono_L (hb.2.2 ga la ra La hA) (by
              dsimp only [hop1KeygenOpW]
              omega))
        have h0 : compMFTbl0 ℓ X25519Pt w (.bytesLit m v) = none := rfl
        cases h1 : atomicLitTbl ℓ X25519Pt w compLitK (.bytesLit m v) with
        | some io =>
            exact hLit compLitK io h1 (hMFTbl _ _ (by simp only [compMFTbl, compLitAllTbl, InlineTbl.orElse, h0, h1]))
        | none =>
            have hMF : compMFTbl ℓ X25519Pt w (.bytesLit m v) = none := by
              simp only [compMFTbl, compLitAllTbl, compMFTblX, InlineTbl.orElse, h0, h1]
              rfl
            cases h2 : atomicLitTbl ℓ X25519Pt w compOpSizeCap (.bytesLit m v) with
            | some io =>
                exact hLit compOpSizeCap io h2 (by simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, hMF, h2])
            | none =>
                have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesLit m v) = none := by
                  simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, hMF, h2, hop1ExtraTbl, reduceCtorEq,
                    ↓reduceDIte]
                dsimp only [GoalOf, hop1EMF, compFullEMF, inlineE, withInlineE]
                rw [hFull]
                exact ⟨fun la => Nat.le_add_right la _, hLoopW.op (.bytesLit m v)⟩
    | _ => exact ⟨hop1EMF_opLen_le ℓ w hw hw192 (by omega) _, hEW27.op _⟩
  exact ⟨fun o la => (hSub o).1 la, ⟨hLoopW.findB, hLoopW.anyB, hLoopW.mapB, hLoopW.foldrB, fun o => (hSub o).2⟩⟩

end TightKeygenOpBounds

/-! ## §2. `.sample`-Aware Tight Lengths, `N = 2 ^ 27` Wide-Bit Bounds, & Static Evaluation -/

section TightSampAndEval

private abbrev compSampCountSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I :=
  sqWeightSpec I (fun _ => 1) (fun _ => 0)

private theorem astExprM_compSampCountSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    astExprM (compSampCountSpec (O := O) I) e = 0 :=
  Nat.eq_zero_of_le_zero (astExprM_sqWeightSpec_zero (fun _ => 1) (fun _ => 0) e)

private theorem astCompM_qWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (qWeightSpec (O := O) I qW) c = compQW qW c := by
  have hE : ∀ {Γ t} (e : Expr O Γ t), astExprM (qWeightSpec (O := O) I qW) e = 0 :=
    fun e => Nat.eq_zero_of_le_zero (astExprM_qWeightSpec_zero qW e)
  intro Γ t c
  induction c with
  | ret _ | sample _ _ =>
    simp only [astCompM, compQW, hE]
    rfl
  | _ =>
    simp only [astCompM, compQW, *]
    dsimp only [qWeightSpec]
    omega

private theorem exprLen_hop1EMF_keygen_le {ℓ w : ℕ} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ X25519Pt) T} (tagL : I.Tag → ℕ) (sampL : ℕ)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) :
    ∀ {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
      (e : Expr (atomicPureOps ℓ X25519Pt) Γ t),
      exprLen (hop1EMF ℓ w) e ≤ astExprM (tightLenSpec I hop1KeygenOpLen (fun _ => sampL) tagL) e := by
  have hop := (hop1EMF_keygen_opLen_and_extWOp_27 ℓ w hw hw192 hℓ).1
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a ih =>
      have := hop o (exprLen (hop1EMF ℓ w) a)
      dsimp only [exprLen, astExprM, tightLenSpec] at *
      omega
  | _ =>
      try change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 49 ≤ _
      try change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 52 ≤ _
      try change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 38 ≤ _
      dsimp only [exprLen, astExprM, tightLenSpec] at *
      omega

local macro "kg_cl_fin" : tactic =>
  `(tactic| (
    dsimp only [compLen, compileComp.compLen, astCompM, tightLenSpec, concreteExtCodeC,
      asmExtCodeC, concreteCompMapCfmCode, mkExtCodeC, mkCompListHoles, findMLen, anyMLen] at *
    omega))

private theorem compLen_hop1Keygen_le {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) :
    let hw0 := hwPos hwWin
    let sc := adapterSampCodeR S ℓ w hw0
    let qc := cliHop1QueryCodeTotal S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26)
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qc
    ∀ {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
      (cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) Γ t),
      QueriesIn (@hop1ActiveTag S ℓ w hw0) cm →
      compLen E EC cm ≤
        astCompM (tightLenSpec (adapterCompileIfaceR S ℓ w hw0) hop1KeygenOpLen (fun _ => 81) hop1TagLen) cm := by
  intro hw0 sc qc E EC
  have hE : ∀ {Γ' t'} (e : Expr (atomicPureOps ℓ X25519Pt) Γ' t'),
      exprLen E e ≤
        astExprM (tightLenSpec (adapterCompileIfaceR S ℓ w hw0) hop1KeygenOpLen (fun _ => 81) hop1TagLen) e :=
    fun e => exprLen_hop1EMF_keygen_le (I := adapterCompileIfaceR S ℓ w hw0) hop1TagLen 81 hwWin.1 hwWin.2 hℓ e
  have hscL : SampL 75 sc := atomicSampCodeR_L (le_trans (by decide) hwWin.1) le_rfl rfl
  intro Γ t cm hQ
  dsimp only [EC]
  induction cm with
  | ret e =>
      have := hE e
      kg_cl_fin
  | bind _ _ ih1 ih2 =>
      have := ih1 hQ.1
      have := ih2 hQ.2
      kg_cl_fin
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      have := hE b
      have := ih1 hQ.1
      have := ih2 hQ.2
      kg_cl_fin
  | sample s e =>
      have := hE e
      have := hscL.len_le s
      kg_cl_fin
  | query g e =>
      have := hE e
      have hq : qc.lQ g + 6 = hop1TagLen g :=
        cliHop1QueryCodeTotal_lQ_eq S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26) g hQ
      kg_cl_fin
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have := hE e
      have := ih hQ
      try change exprLen E e + compLen E (concreteExtCodeC sc qc) _ + 52 ≤ _
      kg_cl_fin
  | consumeFirstM K l c mk ih =>
      have := hE l
      have := hE mk
      have := ih hQ
      have := consumeFirstMLen_le (C := 104) (by decide) K (exprLen E l) (compLen E (concreteExtCodeC sc qc) c)
        (exprLen E mk)
      change consumeFirstMLen K (exprLen E l) (compLen E (concreteExtCodeC sc qc) c) (exprLen E mk) ≤ _
      kg_cl_fin
  | foldM _ l z _ ih =>
      have := hE l
      have := hE z
      have := ih hQ
      change exprLen E l + exprLen E z + compLen E (concreteExtCodeC sc qc) _ + 47 ≤ _
      kg_cl_fin

local macro "kg_gw_fin" : tactic =>
  `(tactic| (
    simp only [compLitW, compOpW, astCompM, astExprM_compSampCountSpec, Nat.mul_add,
      Nat.zero_add, Nat.add_zero]
    dsimp only [compSampCountSpec, sqWeightSpec]
    omega))

private theorem genW_codePrim_L {N : ℕ} (hN : 15 ≤ N) {gE gP : Gen} {lE rE La lP rP Lp : ℕ}
    (hE : GenW N gE lE rE La) (hP : GenW N gP lP rP Lp) :
    GenW N (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) (La + Lp) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hE offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hP ((dst + 1) :: offs) (dst + 2) (o + lE)
    (offs_cons (by omega) ho) (by omega) (by omega)
  have eF := wideSum_of_smallP hN
    (sp_copyFin (N := N) (k := dst + 2) (dst := dst) (by omega) (by omega))
  simp only [codePrim, List.length_append, wideSum_append, eF, copyFin_length]
  exact ⟨by omega, by omega⟩

private theorem compileComp_genW_op_samp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N w sampW : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hE : ExtWOp N opW E) (hQ : QueryW N qc)
    (hSW : ∀ s, GenW N (sc.gS s) (sc.lS s) (sc.rS s) sampW) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      GenW N (compileComp w E (concreteExtCodeC sc qc) cm)
        (compLen E (concreteExtCodeC sc qc) cm)
        (compReq E (concreteExtCodeC sc qc) cm)
        (compLitW cm + compOpW opW cm + sampW * astCompM (compSampCountSpec I) cm) := by
  let dummySc : SampCode I :=
    { gS := fun _ _ dst _ => storeSlot regX regD dst
      lS := fun _ => 3
      rS := fun _ => 1
      XS := fun _ _ => 0 }
  have hDummyW : SampW N dummySc := ⟨fun _ _ _ _ _ hd _ => ⟨rfl, sp_storeSlot_regX (by omega)⟩⟩
  have hC := concreteExtCodeC_extWC (O := O) dummySc qc hN hDummyW hQ
  have hEx := fun {Γ t} (e : Expr O Γ t) => compileExpr_genW_op E hN hw hE e
  intro Γ t cm
  induction cm with
  | ret e => exact genW_mono_L (hEx e) (by kg_gw_fin)
  | bind _ _ ihc ihk => exact genW_mono_L (genW_let hN ihc ihk) (by kg_gw_fin)
  | ite b _ _ ihc ihd => exact genW_mono_L (hC.ite _ _ _ _ _ _ _ _ _ _ _ _ (hEx b) ihc ihd) (by kg_gw_fin)
  | caseOpt e _ _ ihn ihs => exact genW_mono_L (hC.caseOpt _ _ _ _ _ _ _ _ _ _ _ _ (hEx e) ihn ihs) (by kg_gw_fin)
  | caseSum e _ _ ihl ihr => exact genW_mono_L (hC.caseSum _ _ _ _ _ _ _ _ _ _ _ _ (hEx e) ihl ihr) (by kg_gw_fin)
  | sample s e => exact genW_mono_L (genW_codePrim_L hN (hEx e) (hSW s)) (by kg_gw_fin)
  | query g e => exact genW_mono_L (hC.query g _ _ _ _ (hEx e)) (by kg_gw_fin)
  | iter n e _ ih => exact genW_mono_L (hC.iter n _ _ _ _ _ _ _ _ (hEx e) ih) (by kg_gw_fin)
  | findM K l _ ih => exact genW_mono_L (hC.findM K _ _ _ _ _ _ _ _ (hEx l) ih) (by kg_gw_fin)
  | anyM K l _ ih => exact genW_mono_L (hC.anyM K _ _ _ _ _ _ _ _ (hEx l) ih) (by kg_gw_fin)
  | mapM K l _ ih => exact genW_mono_L (hC.mapM K _ _ _ _ _ _ _ _ (hEx l) ih) (by kg_gw_fin)
  | consumeFirstM K l _ mk ih =>
      exact genW_mono_L (hC.consumeFirstM K _ _ _ _ _ _ _ _ _ _ _ _ (hEx l) ih (hEx mk)) (by kg_gw_fin)
  | foldM K l z _ ih =>
      exact genW_mono_L (hC.foldM K _ _ _ _ _ _ _ _ _ _ _ _ (hEx l) (hEx z) ih) (by kg_gw_fin)

private theorem genW_adapterSampCodeR_27 (S : Setup) {ℓ w : ℕ} (hwWin : RAMWordWindow w) :
    let hw0 := hwPos hwWin
    let sc := adapterSampCodeR S ℓ w hw0
    ∀ s, GenW (2 ^ 27) (sc.gS s) (sc.lS s) (sc.rS s) 29250 := by
  intro hw0 sc s offs dst o ho hd hl
  have hCap : wordCap w ≤ 2 ^ 193 := by
    unfold wordCap
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hwWin.2
    have : (2 : ℕ) ^ 192 ≤ 2 ^ 193 := by norm_num
    omega
  have hW193 : SampW (2 ^ 193) sc := atomicSampCodeR_W hw0 (by norm_num) hCap (by norm_num) rfl
  have hL75 : SampL 75 sc := atomicSampCodeR_L (le_trans (by decide) hwWin.1) le_rfl rfl
  have h27_193 : (2 : ℕ) ^ 27 ≤ 2 ^ 193 := by norm_num
  obtain ⟨hlen, hsp⟩ := hW193.primW s offs dst o (fun k hk => (ho k hk).trans h27_193)
    (hd.trans h27_193) (hl.trans h27_193)
  have hws := wideSum_le_of_smallP (N₀ := 2 ^ 27) (by norm_num : 15 ≤ (2 : ℕ) ^ 193) hsp
  have h193 : natFieldBits (2 ^ 193) = 390 := by simpa using natFieldBits_two_pow 193
  have hsl := hL75.len_le s
  rw [hlen, h193] at hws
  exact ⟨hlen, by omega⟩

private def e2eKeygenOpL (ℓ : ℕ) : (e2eAdapterOps ℓ x25519DecT x25519EncT).Op → ℕ
  | .inl o => hop1KeygenOpLen (ιPureOp o)
  | .inr _ => 0

private def e2eKeygenOpW (ℓ : ℕ) : (e2eAdapterOps ℓ x25519DecT x25519EncT).Op → ℕ
  | .inl o => hop1KeygenOpW (ιPureOp o)
  | .inr _ => 0

private theorem astExprM_rename_kg {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (sp : AstCostSpec S₀ O I)
    {Γ Δ : List (Ty S₀)} (ρ : ∀ {t}, Var Γ t → Var Δ t) {t : Ty S₀} (e : Expr O Γ t) :
    astExprM sp (e.rename ρ) = astExprM sp e := by
  revert ρ
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil =>
      intro _
      rfl
  | _ =>
      intro ρ
      dsimp only [Expr.rename, astExprM]
      simp only [*]

private theorem e2eTagL_bounds_local (S : Setup) (ℓ : ℕ) :
    e2eTagL S ℓ .ki = 10800 ∧ e2eTagL S ℓ .ctl = 862 ∧ e2eTagL S ℓ .tr = 393 ∧
    e2eTagL S ℓ .ch = 433 ∧ e2eTagL S ℓ .dl ≤ 594 ∧ e2eTagL S ℓ .ij ≤ 594 ∧
    e2eTagL S ℓ .cr = 196 := by
  have hRel : ∀ (R : ℕ → ℕ → Prop) (g : (e2eAdapterIface S ℓ BHDRCtlQuery.startDR).Tag) (v : ℕ),
      (∀ t, (e2eBhAdapterIface S ℓ X25519Pt).cod t =
          mapTy ιSort ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) →
        (e2eBhAdapterIface S ℓ X25519Pt).dom t =
          mapTy ιSort ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dom g) →
        R (hop1E2ETagLen t) v) →
      R (e2eTagL S ℓ g) v := fun _ g _ h => h _ ((adapterIfaceHom S ℓ X25519Pt).qCod_eq g).symm
        ((adapterIfaceHom S ℓ X25519Pt).qDom_eq g).symm
  refine ⟨hRel Eq .ki 10800 ?_, hRel Eq .ctl 862 ?_, hRel Eq .tr 393 ?_, hRel Eq .ch 433 ?_,
    hRel LE.le .dl 594 ?_, hRel LE.le .ij 594 ?_, hRel Eq .cr 196 ?_⟩
  all_goals rintro (_ | _ | _ | _ | _ | _ | _) hc hd
  all_goals first | decide | simp [mapTy, ιSort] at hc hd

private abbrev kgLenSpec (S : Setup) (ℓ : ℕ) :=
  tightLenSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
    (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (e2eKeygenOpL ℓ) (fun _ => 81) (e2eTagL S ℓ)

private abbrev kgOpWSpec (S : Setup) (ℓ : ℕ) :=
  compOpWSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
    (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (e2eKeygenOpW ℓ)

private abbrev kgLitWSpec (S : Setup) (ℓ : ℕ) :=
  compLitWSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
    (e2eAdapterIface S ℓ BHDRCtlQuery.startDR)

private abbrev kgSampSpec (S : Setup) (ℓ : ℕ) :=
  compSampCountSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
    (e2eAdapterIface S ℓ BHDRCtlQuery.startDR)

private theorem cliAdapterHop1KeygenProg_tight_bounds {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) {qStart : ℕ} (hq192 : qStart < 2 ^ 192) :
    let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    astCompM (kgLenSpec S ℓ) R_prog.init ≤ 300 ∧
    astCompM (kgLenSpec S ℓ) R_prog.handle ≤ 140000 ∧
    astCompM (kgLenSpec S ℓ) R_prog.finish ≤ 50 ∧
    astCompM (kgOpWSpec S ℓ) R_prog.init + astCompM (kgOpWSpec S ℓ) R_prog.handle +
      astCompM (kgOpWSpec S ℓ) R_prog.finish ≤ 220000 ∧
    astCompM (kgLitWSpec S ℓ) R_prog.init + astCompM (kgLitWSpec S ℓ) R_prog.handle +
      astCompM (kgLitWSpec S ℓ) R_prog.finish ≤ 15000 ∧
    astCompM (kgSampSpec S ℓ) R_prog.init = 0 ∧
    astCompM (kgSampSpec S ℓ) R_prog.handle ≤ 1 ∧
    astCompM (kgSampSpec S ℓ) R_prog.finish = 0 ∧
    astCompM (qWeightSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (fun _ => 1)) R_prog.handle ≤ 50 := by
  intro R_prog
  obtain ⟨htKi, htCtl, htTr, htCh, htDl, htIj, htCr⟩ := e2eTagL_bounds_local S ℓ
  dsimp only [e2eTagL, Function.comp_apply, hop1E2ETagLen] at htKi htCtl htTr htCh htDl htIj htCr
  obtain ⟨hId, hRecv, hOpk, _, hSOpk, hSNo⟩ := hS
  have hSpkTot : S.N_spk_tot ≤ 2 ^ 64 :=
    le_trans (Nat.mul_le_mul hId hRecv) (by norm_num)
  have hOpkTot : S.N_opk_tot ≤ 2 ^ 96 :=
    le_trans (Nat.mul_le_mul hSpkTot hOpk) (by norm_num)
  have hSendTot : S.N_send_tot ≤ 2 ^ 65 := by
    unfold Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
    rw [← Nat.mul_add]
    exact le_trans (Nat.mul_le_mul hId (Nat.add_le_add hSOpk hSNo)) (by norm_num)
  have hbMin : ∀ {a x k : ℕ}, x ≤ 2 ^ k → bits (min a x) ≤ k + 1 := fun {a x k} hx =>
    (bits_mono ((Nat.min_le_right a x).trans hx)).trans (by rw [bits, Nat.log_pow (by decide : 1 < 2)])
  have hbId : bits (M_id_on S b) ≤ 33 := hbMin hId
  have hbSpk : bits (M_spk_on S b) ≤ 65 := hbMin hSpkTot
  have hbOpk : bits (M_opk_on S b) ≤ 97 := hbMin hOpkTot
  have hbSend : bits (M_send_on S b) ≤ 66 := hbMin hSendTot
  have hbq : bits qStart ≤ 192 := by
    rcases Nat.eq_zero_or_pos qStart with rfl | hpos
    · decide
    · unfold bits
      have := (Nat.log_lt_iff_lt_pow (by decide) hpos.ne').mpr hq192
      omega
  have hb0 : bits 0 = 1 := by decide
  have hbCap : bits stdinCapBytes = 21 := by
    unfold stdinCapBytes bits
    rw [show (1 <<< 20 : ℕ) = 2 ^ 20 by norm_num, Nat.log_pow (by decide : 1 < 2)]
  have _ := fun {Γ Δ} ρ {t} e => astExprM_rename_kg (kgLenSpec S ℓ) (Γ := Γ) (Δ := Δ) ρ (t := t) e
  have _ := fun {Γ Δ} ρ {t} e => astExprM_rename_kg (kgOpWSpec S ℓ) (Γ := Γ) (Δ := Δ) ρ (t := t) e
  have _ := fun {Γ Δ} ρ {t} e => astExprM_rename_kg (kgLitWSpec S ℓ) (Γ := Γ) (Δ := Δ) ρ (t := t) e
  have _ := fun {Γ Δ} ρ {t} e => astExprM_rename_kg (kgSampSpec S ℓ) (Γ := Γ) (Δ := Δ) ρ (t := t) e
  have _ := fun {Γ Δ} ρ {t} e => astExprM_rename_kg (qWeightSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
    (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (fun _ => 1)) (Γ := Γ) (Δ := Δ) ρ (t := t) e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals auto_ast

end TightSampAndEval

/-! ## §2b. Universal `.sample`-Aware `AstCostSpec` Transport, `PlainProg`, & Tight `compQW` -/

section TightTransportAndReloc

private theorem astExprM_with_opSQ {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O.Op → Prop} (sp : AstCostSpec S O I)
    (cOp' : O.Op → ℕ) (cS' : I.smp.Samp → ℕ) (cQ' : I.Tag → ℕ)
    (hOp : ∀ o, P o → cOp' o = sp.cOp o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e →
      astExprM { sp with cOp := cOp', cSample := cS', cQuery := cQ' } e = astExprM sp e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact fun _ => rfl
  | op o _ ih =>
      intro he
      dsimp only [astExprM]
      rw [hOp o he.1, ih he.2]
  | _ =>
      intro he
      dsimp only [astExprM, ExprOps] at he ⊢
      simp only [*]

private def pullSpecWithOpQNoStbl {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {To : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T To)
    (tbl : OpQTbl O To) (sp : AstCostSpec S O (withOpQ I Emb tbl (noStbl I))) :
    AstCostSpec S O I :=
  { sp with cSample := sp.cSample, cQuery := fun g => sp.cQuery (.inr (.inr g)) }

private abbrev unReSampSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (sp : AstCostSpec S O (reSampI I f)) :
    AstCostSpec S O I :=
  { sp with cSample := sp.cSample, cQuery := sp.cQuery }

private theorem astCompM_liftC_of_untabled_noStbl {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {To : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T To)
    (tbl : OpQTbl O To) (sp : AstCostSpec S O (withOpQ I Emb tbl (noStbl I))) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps (fun o => tbl o = none) c →
      astCompM sp (liftC I Emb tbl (noStbl I) c) =
        astCompM (pullSpecWithOpQNoStbl I Emb tbl sp) c := by
  have he : ∀ {Γ t} (e : Expr O Γ t), ExprOps (fun o => tbl o = none) e →
      astExprM sp e = astExprM (pullSpecWithOpQNoStbl I Emb tbl sp) e :=
    fun e ho => (astExprM_pullWithOpQ I Emb tbl (noStbl I) sp e).trans
      (astExprM_with_opSQ (pullSpecWithOpQ I Emb tbl (noStbl I) sp) sp.cOp sp.cSample
        (fun g => sp.cQuery (.inr (.inr g))) (fun _ _ => rfl) e ho).symm
  intro Γ t c
  induction c with
  | ret e =>
      intro ho
      simp only [liftC, liftE_eq_ret_of_exprOps Emb tbl (noStbl I) e ho, astCompM, he e ho]
      rfl
  | sample s e =>
      intro ho
      have hs : (noStbl (T' := To) I s).isSome = false := rfl
      simp only [liftC, hs, qFree_of_exprOps tbl e ho, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      exact congrArg (sp.cSample s + ·) (he e ho)
  | query g e =>
      intro ho
      simp only [liftC, qFree_of_exprOps tbl e ho, ↓reduceIte, astCompM]
      exact congrArg (sp.cQuery (.inr (.inr g)) + ·) (he e ho)
  | _ =>
      intro ho
      dsimp only [CompOps] at ho
      simp only [liftC, astCompM, qFree_of_exprOps, Bool.and_self, ↓reduceIte, *]
      rfl

private theorem adapterChainKeygen_astCompM_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (R_prog : CliToModelAdapterProgHonest S ℓ x25519DecT x25519EncT)
    (hOp : RedOps IsInlOp (mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) (adapterCodecHom S ℓ X25519Pt) R_prog))
    (hOpP :
      CompOps (IsPureLeftOp ℓ) R_prog.init ∧ CompOps (IsPureLeftOp ℓ) R_prog.handle ∧
      CompOps (IsPureLeftOp ℓ) R_prog.finish)
    (sp : AstCostSpec (atomicSig ℓ X25519Pt) (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w hw0))
    (sp0 : AstCostSpec (e2eSig ℓ) (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR))
    (hRest :
      let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
      let spInl := pullSpecInlR
        (withOpQ I_r (modelE ℓ X25519Pt (BhG S ℓ))
          (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)) (noStbl I_r))
        (adapterRest ℓ X25519Pt (BhG S ℓ))
        (pullSpecInlOp (O₂ := atomicCurveCheckOps ℓ x25519DecT x25519EncT) sp)
      let spAt := unReSampSpec (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
        (pullSpecWithOpQNoStbl I_r (modelE ℓ X25519Pt (BhG S ℓ))
          (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)) spInl)
      sp0 =
        { pullSpecHom (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) spAt with
          cOp := sp0.cOp, cSample := sp0.cSample, cQuery := sp0.cQuery })
    (hOpEq : ∀ o, sp0.cOp (.inl o) = sp.cOp (ιPureOp o))
    (hSEq : ∀ s, sp0.cSample s = sp.cSample ((adapterIfaceHom S ℓ X25519Pt).fSamp s))
    (hQEq : ∀ g, sp0.cQuery g = sp.cQuery (.inl (.inr (.inr ((adapterIfaceHom S ℓ X25519Pt).fTag g))))) :
    let R_at := mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) (adapterCodecHom S ℓ X25519Pt) R_prog
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0 R_at)
    astCompM sp P_sat.init = astCompM sp0 R_prog.init ∧
    astCompM sp P_sat.handle = astCompM sp0 R_prog.handle ∧
    astCompM sp P_sat.finish = astCompM sp0 R_prog.finish := by
  intro R_at P_sat
  let oh := adapterOpsHom ℓ x25519DecT x25519EncT
  let ih := adapterIfaceHom S ℓ X25519Pt
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ)
  let Tbl := modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)
  let spInl := pullSpecInlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
    (pullSpecInlOp (O₂ := atomicCurveCheckOps ℓ x25519DecT x25519EncT) sp)
  let spAt := unReSampSpec (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
    (pullSpecWithOpQNoStbl I_r Emb Tbl spInl)
  have hStep : ∀ {Γ t} (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t)
      (hInl : CompOps IsInlOp (mapComp oh ih c)) (hOpProg : CompOps (IsPureLeftOp ℓ) c)
      (hUn : CompOps IsInlOp (Comp.inlR (withOpQ I_r Emb Tbl (noStbl I_r))
        (adapterRest ℓ X25519Pt (BhG S ℓ))
        (liftC I_r Emb Tbl (noStbl I_r) (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt)
          (atomicSampFn ℓ X25519Pt w hw0) (mapComp oh ih c))))),
      astCompM sp (compUnInl _ hUn) = astCompM sp0 c := by
    intro Γ t c hInl hOpProg hUn
    let c1 := mapComp oh ih c
    let c2 := reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) c1
    let c3 := liftC I_r Emb Tbl (noStbl I_r) c2
    have hNone : CompOps (fun o => Tbl o = none) c2 :=
      compOps_mono (fun o ho => by
        rcases o with _ | _
        · rfl
        · exact nomatch ho) _ ((compOps_reSampC _ _ _).2 hInl)
    have h6 : astCompM (pullSpecHom oh ih spAt) c = astCompM sp0 c := by
      have he := fun {Γ' t'} (e : Expr _ Γ' t') ho =>
        astExprM_with_opSQ (P := IsPureLeftOp ℓ) (pullSpecHom oh ih spAt) sp0.cOp sp0.cSample sp0.cQuery
          (fun o ho => by
            rcases o with o₁ | _
            · exact hOpEq o₁
            · exact False.elim ho) e ho
      have hC : ∀ {Γ' t'} (c' : Comp _ _ Γ' t'), CompOps (IsPureLeftOp ℓ) c' →
          astCompM sp0 c' = astCompM (pullSpecHom oh ih spAt) c' := by
        rw [hRest]
        intro Γ' t' c'
        induction c' with
        | ret e =>
            intro ho
            dsimp only [astCompM]
            rw [he e ho]
        | sample s e =>
            intro ho
            dsimp only [astCompM]
            rw [hSEq s, he e ho]
            rfl
        | query g e =>
            intro ho
            dsimp only [astCompM]
            rw [hQEq g, he e ho]
            rfl
        | bind _ _ ih1 ih2 =>
            intro ho
            dsimp only [astCompM]
            rw [ih1 ho.1, ih2 ho.2]
        | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
            intro ho
            dsimp only [astCompM]
            rw [he b ho.1, ih1 ho.2.1, ih2 ho.2.2]
        | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
            intro ho
            dsimp only [astCompM]
            rw [he e ho.1, ih ho.2]
        | consumeFirstM _ l _ mk ih =>
            intro ho
            dsimp only [astCompM]
            rw [he l ho.1, ih ho.2.1, he mk ho.2.2]
        | foldM _ l z _ ih =>
            intro ho
            dsimp only [astCompM]
            rw [he l ho.1, he z ho.2.1, ih ho.2.2]
      exact (hC c hOpProg).symm
    exact (astCompM_compUnInl sp _ hUn).trans
      ((astCompM_inlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
          (pullSpecInlOp (O₂ := atomicCurveCheckOps ℓ x25519DecT x25519EncT) sp) c3).trans
        ((astCompM_liftC_of_untabled_noStbl I_r Emb Tbl spInl c2 hNone).trans
          ((astCompM_reSampC spAt (atomicSampFn ℓ X25519Pt w hw0) c1).trans
            ((astCompM_mapComp oh ih spAt c).trans h6))))
  have hAtH : R_at.handle = mapComp oh ih R_prog.handle := by
    dsimp only [R_at, mapCostedReduction]
    exact castCompCtx_eq_self _ _ _
  refine ⟨hStep R_prog.init hOp.1 hOpP.1 _, ?_, hStep R_prog.finish hOp.2.2 hOpP.2.2 _⟩
  show astCompM sp (compUnInl _ _) = astCompM sp0 R_prog.handle
  dsimp only [liftRestRed, reSampR]
  generalize_proofs hUnH
  revert hUnH
  rw [hAtH]
  intro hUnH
  exact hStep R_prog.handle (hAtH ▸ hOp.2.1) hOpP.2.1 hUnH

/-! ### Exact per-tag query/halt weights (`hop1TagQ_kg`) and `QueryCountsOK` -/

local macro "pp_step" : tactic =>
  `(tactic| repeat' (first
    | exact rfl
    | refine plainProg_append.mpr ⟨?_, ?_⟩
    | refine plainProg_cons.mpr ⟨rfl, ?_⟩
    | (unfold iteC
       refine plainProg_cons.mpr ⟨rfl, plainProg_append.mpr ⟨?_, plainProg_cons.mpr ⟨rfl, ?_⟩⟩⟩)))

private theorem plainProg_navCode_kg (π : List Bool) : PlainProg (navCode π) := by
  unfold navCode navSteps
  refine plainProg_cons.mpr ⟨rfl, ?_⟩
  induction π with
  | nil => rfl
  | cons b _ ih =>
      rw [List.flatMap_cons]
      refine plainProg_append.mpr ⟨?_, ih⟩
      cases b
      all_goals rfl

private theorem plainProg_sessFlatSer_kg {S : Sig} [SigCodec S] {w : ℕ}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool) (o : ℕ),
      PlainProg ((flatSer (w := w) h13 t ht π).code o)
  | .unit, _, _, _ => rfl
  | .base _, _, π, _ | .bool, _, π, _ | .nat, _, π, _ =>
      plainProg_append.mpr ⟨plainProg_navCode_kg π, plainProg_cons.mpr ⟨rfl, rfl⟩⟩
  | .opt t, ht, π, _ => by
      dsimp only [flatSer]
      pp_step
      · exact plainProg_navCode_kg π
      · exact plainProg_sessFlatSer_kg h13 t ht (π ++ [false]) _
  | .prod t u, ht, π, o =>
      plainProg_append.mpr ⟨plainProg_sessFlatSer_kg h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [false]) o,
        plainProg_sessFlatSer_kg h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _⟩
  | .sum t u, ht, π, _ => by
      dsimp only [flatSer]
      pp_step
      · exact plainProg_navCode_kg π
      · exact plainProg_sessFlatSer_kg h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _
      · exact plainProg_sessFlatSer_kg h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [true]) _
  | .list _, ht, _, _ | .tbl _, ht, _, _ => Bool.noConfusion ht

mutual
private theorem plainProg_ndes_kg {S : Sig} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (L : Lay t) (hL : LayW w L) (o : ℕ), PlainProg ((ndes w enc hw L hL).code o)
  | _, .unit, _, _ | _, .bool, _, _ | _, .nat, _, _ | _, .natFix _, _, _ => rfl
  | _, .base _ fr, hL, o => by
      dsimp only [ndes, ndesBase, rdBase]
      clear hL
      pp_step
      generalize o + 1 = o'
      induction fr generalizing o' with
      | fixed _ | listFixed _ => rfl
      | seq _ _ ihf ihg => exact plainProg_append.mpr ⟨ihf o', ihg _⟩
  | _, .opt L, hL, _ => by
      dsimp only [ndes, ndesOpt, ndesOptCode]
      pp_step
      exact plainProg_ndes_kg w enc hw L hL _
  | _, .sum L M, hLM, _ => by
      dsimp only [ndes, ndesSum, ndesSumCode]
      pp_step
      · exact plainProg_ndes_kg w enc hw M hLM.2 _
      · exact plainProg_ndes_kg w enc hw L hLM.1 _
  | _, .prod L M, hLM, _ => by
      dsimp only [ndes, ndesProd]
      pp_step
      · exact plainProg_ndes_kg w enc hw L hLM.1 _
      · exact plainProg_ndes_kg w enc hw M hLM.2 _
  | _, .list L, hL, _ => by
      dsimp only [ndes, ndesList, ndesListCode]
      pp_step
      exact plainProg_ndes_kg w enc hw L hL _
  | _, .tag T, hT, _ => by
      dsimp only [ndes, ndesTag, ndesTagCode]
      pp_step
      exact plainProg_ntag_kg w enc hw T hT.2 _

private theorem plainProg_ntag_kg {S : Sig} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : ℕ), PlainProg ((ntag w enc hw T hT).code o)
  | _, .one L, hL, o => plainProg_ndes_kg w enc hw L hL o
  | _, .cons L T, hLT, _ => by
      dsimp only [ntag, ntagCons, ntagConsCode]
      pp_step
      · exact plainProg_ntag_kg w enc hw T hLT.2 _
      · exact plainProg_ndes_kg w enc hw L hLT.1 _
end

private def hop1TagQ_kg {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} :
    (adapterCompileIfaceR S ℓ w hw0).Tag → ℕ
  | .inl (.inr (.inr _)) => 1
  | _ => 0

private theorem queryCountsOK_cliHop1QueryCodeTotal_tight_kg (S : Setup) (ℓ w : ℕ)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (capS : ℕ) :
    QueryCountsOK (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS)
      (@hop1TagQ_kg S ℓ w hw0) (@hop1TagQ_kg S ℓ w hw0) (@hop1TagQ_kg S ℓ w hw0) := by
  have hPref : ∀ {t : Ty (atomicSig ℓ X25519Pt)} {π : List Bool} (pre : List Bool)
      (A : NSerI w (aEnc ℓ X25519Pt) _ t π), (∀ o, PlainProg (A.code o)) →
      ∀ o, PlainProg ((nserPrefixed regQ_ge13 pre A).code o) := fun pre _ hA o => by
    refine plainProg_append.mpr ⟨?_, hA _⟩
    induction pre generalizing o with
    | nil => rfl
    | cons b _ ih =>
        unfold wrConstSeq
        refine plainProg_append.mpr ⟨?_, ih _⟩
        cases b
        all_goals rfl
  have hBr : ∀ {t u : Ty (atomicSig ℓ X25519Pt)} {π : List Bool}
      (A : NSerI w (aEnc ℓ X25519Pt) _ t (π ++ [true]))
      (B : NSerI w (aEnc ℓ X25519Pt) _ u (π ++ [true])),
      (∀ o, PlainProg (A.code o)) → (∀ o, PlainProg (B.code o)) →
      ∀ o, PlainProg ((nserBranch regQ_ge13 A B).code o) := fun _ _ hA hB _ => by
    dsimp only [nserBranch]
    pp_step
    · exact plainProg_navCode_kg _
    · exact hB _
    · exact hA _
  have hFlat : ∀ {t} (ht : tyFlat t = true) (pre π : List Bool),
      ∀ o, PlainProg ((nserPrefixed regQ_ge13 pre (flatSer (w := w) regQ_ge13 t ht π)).code o) :=
    fun ht pre π => hPref pre _ (plainProg_sessFlatSer_kg (S := atomicSig ℓ X25519Pt) (w := w) regQ_ge13 _ ht π)
  have hSid : ∀ (pre π : List Bool) (o : ℕ),
      PlainProg ((sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 pre π).code o) := fun pre π o => by
    unfold sidChalSer
    repeat refine hBr _ _ (hFlat rfl _ _) (fun _ => ?_) _
    exact hFlat rfl _ _ _
  have hKiSer : ∀ (pre : List Bool) (o : ℕ),
      PlainProg ((keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 pre).code o) := fun pre o => by
    unfold keyIndChalSer
    repeat (
      refine hBr _ _ (fun _ => ?_) (fun _ => ?_) _
      · first | exact hFlat rfl _ _ _ | exact hSid _ _ _)
    exact hFlat rfl _ _ _
  have hSessSer : ∀ (gS : E2ESessionTag) (o : ℕ),
      PlainProg ((cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w gS).code o) := fun gS o => by
    unfold cliSessIdxSer nsersProd
    refine plainProg_append.mpr ⟨hPref _ _ (fun _ => ?_) _, ?_⟩
    · unfold nserNat
      exact plainProg_append.mpr ⟨plainProg_navCode_kg _, plainProg_cons.mpr ⟨rfl, rfl⟩⟩
    · cases gS
      all_goals exact hFlat rfl _ _ _
  have hCQ : ∀ {stk lS lG cap : ℕ} {serC desC : ℕ → List (RAMInstr numRegs)}
      (hS : ∀ o, PlainProg (serC o)) (hD : ∀ o, PlainProg (desC o)) {offs : Slots} {dst o : ℕ},
      progQueryCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
      progHaltCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
      progMacroCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 :=
    fun {stk lS lG cap serC desC} hS hD {offs dst o} => by
      have s0 := plainProg_counts_zero (hS (o + 6))
      have d0 := plainProg_counts_zero (hD (o + 6 + lS + 1 + lG + 4))
      have p0 := plainProg_counts_zero (p := qSeg1S stk (offs.headD 0)) rfl
      have q0 := plainProg_counts_zero (p := qSeg3N) rfl
      have r0 := plainProg_counts_zero (p := storeSlot regX regD dst) rfl
      have hG : progQueryCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 ∧
          progHaltCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 1 ∧
          progMacroCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 := ⟨rfl, rfl, rfl⟩
      simp only [codeQueryNS, progQueryCount_append, progHaltCount_append, progMacroCount_append,
        show ∀ a b c d : Fin numRegs, progQueryCount [RAMInstr.query (r := numRegs) a b c d] = 1 ∧
          progHaltCount [RAMInstr.query (r := numRegs) a b c d] = 0 ∧
          progMacroCount [RAMInstr.query (r := numRegs) a b c d] = 0 from fun _ _ _ _ => ⟨rfl, rfl, rfl⟩]
      omega
  have hOfI : ∀ {lenR : Fin numRegs} {t : Ty (atomicSig ℓ X25519Pt)}
      (A : NSerI w (aEnc ℓ X25519Pt) lenR t []),
      (∀ o, PlainProg (A.code o)) → ∀ o, PlainProg ((NSerS.ofNSerI A).code o) := fun _ hA o => hA o
  have hNwSer : ∀ {lenR src : Fin numRegs} {stk : ℕ} {t : Ty (atomicSig ℓ X25519Pt)}
      (S0 : NSerS w (aEnc ℓ X25519Pt) lenR stk t []),
      (∀ o, PlainProg (S0.code o)) → ∀ o, PlainProg (nwSerCodeS S0 src o) := fun _ hS _ => by
    unfold nwSerCodeS
    exact plainProg_append.mpr ⟨rfl, plainProg_append.mpr ⟨hS _, rfl⟩⟩
  have hSLay : ∀ {kPt} (t : Ty (atomicSig ℓ X25519Pt)) (h : t.NoTbl) (o : ℕ),
      PlainProg (sLayKDesCode ℓ kPt w X25519Pt hw0 t h o) := fun _ _ _ => by
    unfold sLayKDesCode nwCode
    exact plainProg_append.mpr ⟨rfl, plainProg_append.mpr ⟨plainProg_ndes_kg w _ hw0 _ _ _, rfl⟩⟩
  have hIte : ∀ {c : RAMCond numRegs} {a b : ℕ → List (RAMInstr numRegs)},
      (∀ o, PlainProg (a o)) → (∀ o, PlainProg (b o)) → ∀ o, PlainProg (iteC c o a b) := fun ha hb _ => by
    unfold iteC
    exact plainProg_cons.mpr ⟨rfl, plainProg_append.mpr ⟨ha _, plainProg_cons.mpr ⟨rfl, hb _⟩⟩⟩
  have hAll : ∀ g offs dst o,
      progQueryCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ_kg g ∧
      progHaltCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ_kg g ∧
      progMacroCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ_kg g := by
    intro g offs dst o
    have hSt := plainProg_counts_zero (p := storeSlot regX regD dst) rfl
    rcases g with (⟨_, _⟩ | (s | g0)) | _
    · dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
      omega
    · exact nomatch s
    · dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
      cases g0 with
      | ki =>
          refine hCQ (hNwSer _ (hOfI _ (hKiSer _))) fun _ => by
            unfold keyIndRespDesCode nwCode
            exact plainProg_append.mpr ⟨rfl, plainProg_append.mpr ⟨plainProg_ndes_kg w _ (by omega) _ _ _, rfl⟩⟩
      | ctl =>
          refine hCQ (hNwSer _ (hOfI _ (hSid _ _))) fun _ => by
            unfold ctlClampDesCode sLayKDesCode nwCode
            pp_step
      | tr | ch => exact hCQ (hNwSer _ (hSessSer _)) (hSLay _ _)
      | dl | ij =>
          refine hCQ (hNwSer _ (hSessSer _)) fun _ => by
            unfold rrClampDesCode rrCheckBody0 rrSomeArm0 rrAcceptedArm0 rrInnerIte0 rrChkNat0
            repeat' (first
              | with_reducible exact hSLay _ _ _
              | with_reducible refine plainProg_append.mpr ⟨?_, ?_⟩
              | with_reducible refine hIte (fun _ => ?_) (fun _ => ?_) _
              | exact rfl)
      | cr =>
          refine hCQ (hNwSer _ (hSessSer _)) fun _ => by
            unfold optBaseTailDesCode
            pp_step
    · dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
      omega
  exact ⟨fun g offs dst o => (hAll g offs dst o).1,
    fun g offs dst o => (hAll g offs dst o).2.1,
    fun g offs dst o => (hAll g offs dst o).2.2⟩

private theorem plainExt_hop1EMF_kg (ℓ w : ℕ) (hWin : RAMWordWindow w) :
    PlainExt (hop1EMF ℓ w) := by
  have hFull := plainExt_compFullEMFInst ℓ X25519Pt w hWin
  refine ⟨hFull.findB, hFull.anyB, hFull.mapB, hFull.foldrB, fun o ga la hga => ?_⟩
  have hF := hFull.op o ga la hga
  dsimp only [hop1EMF, compFullEMFInst, compFullEMF, inlineE, withInlineE, compFullTbl, InlineTbl.orElse] at hF ⊢
  by_cases ho : o = .spqrStateSplit
  · subst ho
    cases hB : (compBaseMFTbl ℓ X25519Pt w) .spqrStateSplit with
    | none =>
        simp only [hop1ExtraTbl, reduceCtorEq, ↓reduceDIte]
        exact (plainExt_loopBase (atomicPureOps ℓ X25519Pt)).op .spqrStateSplit ga la hga
    | some io => rwa [hB] at hF
  · have hEqOp : hop1ExtraTbl ℓ X25519Pt w o = compExtraTblInst ℓ X25519Pt w hWin o := by
      rw [compExtraTblInst_eq_orElse]
      cases o with
      | spqrStateSplit => exact absurd rfl ho
      | _ => simp [hop1ExtraTbl, InlineTbl.orElse, atomicSpqrStateSplitTbl, atomicEncodeSessionRecordTbl]
    rwa [hEqOp]

private theorem compilePhase_len_and_bits16_le_27_samp {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {w sampW : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hw : w ≤ 2 ^ 27) (hEW : ExtWOp (2 ^ 27) opW E) (hQW : QueryW (2 ^ 27) qc)
    (hSW : ∀ s, GenW (2 ^ 27) (sc.gS s) (sc.lS s) (sc.rS s) sampW)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    {cP cL Wpc : ℕ}
    (hLenP : pc.pre.length + pc.suf.length ≤ cP)
    (hWideP : wideSum (2 ^ 27) pc.pre + wideSum (2 ^ 27) pc.suf ≤ Wpc)
    (hOffs : ∀ k ∈ pc.offs, k ≤ 2 ^ 27)
    (hd : pc.dst + compReq E (concreteExtCodeC sc qc) cm ≤ 2 ^ 27)
    (hcL : compLen E (concreteExtCodeC sc qc) cm ≤ cL)
    (hl : cP + cL + 1 ≤ 2 ^ 27) :
    (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ cP + cL + 1 ∧
    ramProgramBits (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤
      70 + 102 * (cP + cL + 1) + Wpc + compLitW cm + compOpW opW cm +
        sampW * astCompM (compSampCountSpec I) cm := by
  have h15 : 15 ≤ (2 : ℕ) ^ 27 := by norm_num
  obtain ⟨h1, h2⟩ := compileComp_genW_op_samp E sc qc h15 hw hEW hQW hSW cm
    pc.offs pc.dst pc.pre.length hOffs hd (by omega)
  have hlen : (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ cP + cL + 1 := by
    rw [compilePhase_length, h1]
    omega
  have hh : wideBits (2 ^ 27) (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp := pc.ptr.isLt
    have hq := pc.len.isLt
    dsimp only [numRegs] at hp hq
    dsimp only [wideBits, fmax]
    exact ite_eq_left_iff.2 fun h => absurd (max_le (by omega) (by omega)) h
  have hwide : wideSum (2 ^ 27) (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤
      Wpc + compLitW cm + compOpW opW cm + sampW * astCompM (compSampCountSpec I) cm := by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh,
      show wideSum (2 ^ 27) ([] : List (RAMInstr numRegs)) = 0 from rfl]
    omega
  have hprog := ramProgramBits16_le h15 (hlen.trans hl)
  have h27 : natFieldBits (2 ^ 27) = 58 := by simpa using natFieldBits_two_pow 27
  rw [h27] at hprog
  have hmul := Nat.mul_le_mul_left 102 hlen
  exact ⟨hlen, by omega⟩

end TightTransportAndReloc

/-! ## §3. `.sample`-Aware Abstract Stage-1 Compiler & Flat-Link Bundle (`AbstractKeygenStage1`) -/

section AbstractKeygenStage1

private abbrev KgPSatTy (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) :=
  CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
    (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool

private structure KgCtx where
  S : Setup
  ℓ : ℕ
  qep : ℕ
  b : QueryBudget
  qStart : ℕ
  qs : ℕ → ℕ
  kFuel0 : ℕ
  w : ℕ
  n : ℕ
  hwWin : RAMWordWindow w
  hℓ : ℓ < 10 ^ 6
  P_sat : KgPSatTy S ℓ w hwWin

private abbrev KgCtx.hw0 (c : KgCtx) : 0 < c.w := hwPos c.hwWin
private abbrev KgCtx.hw4 (c : KgCtx) : 4 ≤ c.w := hwFour c.hwWin
private abbrev KgCtx.qDR (c : KgCtx) : ℕ := ∑ k ∈ Finset.range c.qStart, c.qs k
private abbrev KgCtx.qTot (c : KgCtx) : ℕ := c.b.q_total + c.qStart + c.qDR
private abbrev KgCtx.counts (c : KgCtx) : Fin 2 → ℕ := bhKindCounts c.b c.qStart c.qDR
private abbrev KgCtx.nIO (c : KgCtx) : ℕ := sessionIOBound c.ℓ c.qep c.n
private noncomputable abbrev KgCtx.E (c : KgCtx) := hop1EMF c.ℓ c.w
private noncomputable abbrev KgCtx.qcSpec (c : KgCtx) := cliHop1QueryCodecSpecTotal c.S c.ℓ c.w c.hwWin c.hℓ
private noncomputable abbrev KgCtx.J (c : KgCtx) := adapterCompileIfaceR c.S c.ℓ c.w c.hw0
private noncomputable abbrev KgCtx.eW (c : KgCtx) := adapterWireIsoR c.S c.ℓ c.w c.hw0
private noncomputable abbrev KgCtx.sc (c : KgCtx) := adapterSampCodeR c.S c.ℓ c.w c.hw0
private noncomputable abbrev KgCtx.EC (c : KgCtx) :=
  concreteExtCodeC (O := atomicPureOps c.ℓ X25519Pt) c.sc c.qcSpec.qc
private abbrev KgCtx.ansW (c : KgCtx) :=
  ansBudgetSum (W₁ := MPrimGA c.ℓ X25519Pt) (W₂ := BhGA c.S c.ℓ)
    (mprimAnsBudget c.ℓ) (bhAnsBudgetTight c.S c.ℓ)
private abbrev KgCtx.W (c : KgCtx) := MPrimGA c.ℓ X25519Pt + BhGA c.S c.ℓ
private abbrev KgCtx.ws (c : KgCtx) := adapterWire c.S c.ℓ
private abbrev KgCtx.ramT (c : KgCtx) : ℕ :=
  ramTime (cliAdapterStepCostMin c.S c.ℓ c.b c.qStart c.qDR) c.qTot c.nIO

private noncomputable def KgCtx.rc (c : KgCtx) : RedCode where
  init := compInitPC c.ℓ c.w X25519Pt c.hw0 (compNatFB c.nIO) (compNatHB c.nIO)
    (3 + compReq c.E c.EC c.P_sat.init) 50000 (compLen c.E c.EC c.P_sat.init) (c.w + 25) 10 3
  step := cliHandlePC c.S c.ℓ c.w X25519Pt c.hw4 (compNatFB c.nIO)
    (3 + compReq c.E c.EC c.P_sat.handle) (c.kFuel0 + hop1KFuel1 c.nIO)
    (compLen c.E c.EC c.P_sat.handle) (bhQueryTD c.w c.n) (cliNatTSS c.ℓ) 3
  fin := compFinishPC c.ℓ c.w X25519Pt c.hw0 (compNatFB c.nIO)
    (3 + compReq c.E c.EC c.P_sat.finish) 5000 (compLen c.E c.EC c.P_sat.finish) (c.w + 50) 23 3

private noncomputable abbrev KgCtx.R (c : KgCtx) : OracleRAMTransducer :=
  withKindFuels (compileRedB 35 c.w c.E c.EC c.P_sat c.rc) [c.kFuel0, hop1KFuel1 c.nIO]

private noncomputable abbrev KgCtx.Δ_init (c : KgCtx) : ℕ := (c.w + 25) + (35 * c.P_sat.init.cost + 50000)
private noncomputable abbrev KgCtx.Δ_fin (c : KgCtx) : ℕ := (c.w + 50) + (35 * c.P_sat.finish.cost + 5000)
private noncomputable abbrev KgCtx.hp (c : KgCtx) (rem : Fin 2 → ℕ) : ℕ :=
  hp2Kind (compNatHB c.nIO) c.Δ_init c.kFuel0 (hop1KFuel1 c.nIO) (c.counts 0 - rem 0) (c.counts 1 - rem 1)

private noncomputable abbrev KgCtx.Hm (c : KgCtx) : ℕ :=
  hp2Kind (compNatHB c.nIO) c.Δ_init c.kFuel0 (hop1KFuel1 c.nIO) (c.counts 0) (c.counts 1) + c.Δ_fin

private abbrev KgCtx.InvN (c : KgCtx) :
    ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → c.P_sat.σ.denote → Prop :=
  fun _m rem snap s =>
    NatInv2Kind c.w (aEnc c.ℓ X25519Pt) (compNatHB c.nIO) c.Δ_init c.kFuel0 (hop1KFuel1 c.nIO)
      (c.counts 0 - rem 0) (c.counts 1 - rem 1) c.Hm c.P_sat.σ snap s

private def KgCtx.fs (c : KgCtx) (gq : (BhCliGA c.S c.ℓ).Domain) : ℕ :=
  if (bhQueryKind gq).val = 0 then c.kFuel0 else hop1KFuel1 c.nIO

private noncomputable abbrev KgCtx.tH (c : KgCtx) (gq : (BhCliGA c.S c.ℓ).Domain) : ℕ :=
  stepFuel c.w (phaseFuel 35 c.rc.step c.P_sat.handle) [c.kFuel0, hop1KFuel1 c.nIO] c.ws.game gq

private structure Hop1KeygenTightMetrics (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    (P_sat : KgPSatTy S ℓ w hwWin) : Prop where
  tlI : astCompM (tightLenSpec (adapterCompileIfaceR S ℓ w (hwPos hwWin))
    hop1KeygenOpLen (fun _ => 81) hop1TagLen) P_sat.init ≤ 300
  tlH : astCompM (tightLenSpec (adapterCompileIfaceR S ℓ w (hwPos hwWin))
    hop1KeygenOpLen (fun _ => 81) hop1TagLen) P_sat.handle ≤ 140000
  tlF : astCompM (tightLenSpec (adapterCompileIfaceR S ℓ w (hwPos hwWin))
    hop1KeygenOpLen (fun _ => 81) hop1TagLen) P_sat.finish ≤ 50
  opW : compOpW (O := atomicPureOps ℓ X25519Pt) hop1KeygenOpW P_sat.init +
    compOpW (O := atomicPureOps ℓ X25519Pt) hop1KeygenOpW P_sat.handle +
    compOpW (O := atomicPureOps ℓ X25519Pt) hop1KeygenOpW P_sat.finish ≤ 220000
  litW : compLitW P_sat.init + compLitW P_sat.handle + compLitW P_sat.finish ≤ 15000
  sampI : astCompM (compSampCountSpec (adapterCompileIfaceR S ℓ w (hwPos hwWin))) P_sat.init = 0
  sampH : astCompM (compSampCountSpec (adapterCompileIfaceR S ℓ w (hwPos hwWin))) P_sat.handle ≤ 1
  sampF : astCompM (compSampCountSpec (adapterCompileIfaceR S ℓ w (hwPos hwWin))) P_sat.finish = 0
  qwI : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.init = 0
  qwH : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.handle ≤ 50
  qwF : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.finish = 0

private theorem kg_req_and_layout (c : KgCtx)
    (hNodes : compNodes c.P_sat.init + compNodes c.P_sat.handle + compNodes c.P_sat.finish ≤ 100000) :
    compReq c.E c.EC c.P_sat.init ≤ 7 * compNodes c.P_sat.init ∧
    compReq c.E c.EC c.P_sat.handle ≤ 7 * compNodes c.P_sat.handle ∧
    compReq c.E c.EC c.P_sat.finish ≤ 7 * compNodes c.P_sat.finish ∧
    LayoutOK (compNatFB c.nIO) (compNatHB c.nIO) 3 c.rc.init.room ∧
    LayoutOK (compNatFB c.nIO) (compNatHB c.nIO) 3 c.rc.step.room ∧
    LayoutOK (compNatFB c.nIO) (compNatHB c.nIO) 3 c.rc.fin.room := by
  have h9ell : 9 * c.ℓ + 2 ≤ 2 ^ 193 := by
    have := c.hℓ
    have : 9 * 10 ^ 6 + 2 ≤ (2 : ℕ) ^ 193 := by norm_num
    omega
  obtain ⟨hER, _, _⟩ := hop1EMF_extBounds_193 c.ℓ c.w c.hwWin.1 c.hwWin.2 h9ell
  have hReq : ∀ {Γ t} (cm : Comp (atomicPureOps c.ℓ X25519Pt) c.J Γ t),
      compReq c.E c.EC cm ≤ 7 * compNodes cm :=
    compReq_concreteExtCodeC_le_nodes c.E c.sc c.qcSpec.qc (le_refl 7) hER
      (atomicSampCodeR_R c.hw0 (by decide) rfl) c.qcSpec.qc_r
  have rI := hReq c.P_sat.init
  have rS := hReq c.P_sat.handle
  have rF := hReq c.P_sat.finish
  have hLay : ∀ {r : ℕ}, r ≤ 700000 → LayoutOK (compNatFB c.nIO) (compNatHB c.nIO) 3 (3 + r) :=
    fun hr => compNat_layoutOK_of_req_le c.nIO 3 _ (by decide) (by decide) (by omega)
  exact ⟨rI, rS, rF, hLay (rI.trans (by omega)), hLay (rS.trans (by omega)), hLay (rF.trans (by omega))⟩

private theorem kg_caps27 (c : KgCtx) (hWC : Hop1WidthCore c.w c.ℓ c.qep c.n c.b.q_total c.qStart c.qDR)
    (hNodes : compNodes c.P_sat.init + compNodes c.P_sat.handle + compNodes c.P_sat.finish ≤ 100000)
    (hlI : compLen c.E c.EC c.P_sat.init ≤ 2 ^ 24)
    (hlH : compLen c.E c.EC c.P_sat.handle ≤ 2 ^ 24)
    (hlF : compLen c.E c.EC c.P_sat.finish ≤ 2 ^ 24) :
    (c.rc.init.pre.length + c.rc.init.suf.length ≤ 39 ∧
      wideSum (2 ^ 27) c.rc.init.pre + wideSum (2 ^ 27) c.rc.init.suf ≤ 780 ∧
      (∀ k ∈ c.rc.init.offs, k ≤ 2 ^ 27) ∧ c.rc.init.dst + compReq c.E c.EC c.P_sat.init ≤ 2 ^ 27) ∧
    (c.rc.step.pre.length + c.rc.step.suf.length ≤ 15266 ∧
      wideSum (2 ^ 27) c.rc.step.pre + wideSum (2 ^ 27) c.rc.step.suf ≤ 390 ∧
      (∀ k ∈ c.rc.step.offs, k ≤ 2 ^ 27) ∧ c.rc.step.dst + compReq c.E c.EC c.P_sat.handle ≤ 2 ^ 27) ∧
    (c.rc.fin.pre.length + c.rc.fin.suf.length ≤ 63 ∧
      wideSum (2 ^ 27) c.rc.fin.pre + wideSum (2 ^ 27) c.rc.fin.suf ≤ 390 ∧
      (∀ k ∈ c.rc.fin.offs, k ≤ 2 ^ 27) ∧ c.rc.fin.dst + compReq c.E c.EC c.P_sat.finish ≤ 2 ^ 27) := by
  have hw27 : c.w ≤ 2 ^ 27 := c.hwWin.2.trans (by norm_num)
  have nIO_lt : c.nIO < 2 ^ 192 :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) ((Nat.sub_le c.w 20).trans c.hwWin.2))
  have hFB193 : compNatFB c.nIO ≤ 2 ^ 193 ∧ compNatHB c.nIO ≤ 2 ^ 193 := by
    dsimp only [compNatFB, compNatHB]
    have : (756000016 : ℕ) < 2 ^ 192 ∧ (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
    omega
  have hsL := bhRespPairSer_len_le c.S c.ℓ c.w X25519Pt (π := []) (by simp)
  obtain ⟨rI, rS, rF, _, _, _⟩ := kg_req_and_layout c hNodes
  have hUL : (unitSerA (ℓ := c.ℓ) (Pt := X25519Pt) c.w []).len = 0 := rfl
  have hBL : (boolSerA (ℓ := c.ℓ) (Pt := X25519Pt) c.w []).len = 13 := rfl
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hInitPC := natInitPC_size_wide (S := atomicSig c.ℓ X25519Pt) (N₀ := 2 ^ 27)
    (enc := aEnc c.ℓ X25519Pt) c.hw0 (by norm_num) hw27 (compNatFB c.nIO) (compNatHB c.nIO)
    (3 + compReq c.E c.EC c.P_sat.init) 50000 (compLen c.E c.EC c.P_sat.init) (c.w + 25) 10
    (unitLayA (ℓ := c.ℓ) (Pt := X25519Pt)) trivial unitLayA_noList
    (unitLayA_layMaxK.symm ▸ Nat.zero_le _) (unitSerA (ℓ := c.ℓ) (Pt := X25519Pt) c.w [])
    (dst := 3) (by norm_num) (fun o _ => sp_unitSerA [] o) (by
      rw [unitLayA_phaseDesLen, hUL]
      omega)
  rw [unitLayA_phaseDesLen, hUL] at hInitPC
  have hFinPC := natFinishPC_size_wide (S := atomicSig c.ℓ X25519Pt) (N₀ := 2 ^ 27)
    (enc := aEnc c.ℓ X25519Pt) c.hw0 (by norm_num) hw27 (compNatFB c.nIO)
    (3 + compReq c.E c.EC c.P_sat.finish) 5000 (compLen c.E c.EC c.P_sat.finish) (c.w + 50) 23
    (boolLayA (ℓ := c.ℓ) (Pt := X25519Pt)) trivial boolLayA_noList (by
      rw [boolLayA_layMaxK]
      norm_num)
    (boolSerA (ℓ := c.ℓ) (Pt := X25519Pt) c.w []) (dst := 3) (by norm_num) (fun o ho => sp_boolSerA [] o ho) (by
      rw [boolLayA_phaseDesLen, hBL]
      omega)
  rw [boolLayA_phaseDesLen, hBL] at hFinPC
  have hStepPC := compHandlePC_size_wide c.S c.ℓ c.w (2 ^ 27) X25519Pt c.hw4 (by norm_num) hw27
    (compNatFB c.nIO) (3 + compReq c.E c.EC c.P_sat.handle) (c.kFuel0 + hop1KFuel1 c.nIO)
    (compLen c.E c.EC c.P_sat.handle) (bhQueryTD c.w c.n) (cliNatTSS c.ℓ) (dst := 3) (by norm_num) (by
      rw [hbhLen]
      omega)
  have hStepLen : c.rc.step.pre.length + c.rc.step.suf.length ≤ 15266 := by
    rw [show c.rc.step = compHandlePC c.S c.ℓ c.w X25519Pt c.hw4 (compNatFB c.nIO)
        (3 + compReq c.E c.EC c.P_sat.handle) (c.kFuel0 + hop1KFuel1 c.nIO)
        (compLen c.E c.EC c.P_sat.handle) (bhQueryTD c.w c.n) (cliNatTSS c.ℓ) 3 from rfl]
    simp only [compHandlePC, List.length_append, bhQueryDesCode_length, stStoreCode,
      pairQLoadCode_length, natSerSufS_length, List.length_cons, List.length_nil]
    omega
  have hConst390 : ∀ (r : Fin numRegs) {v : ℕ}, v ≤ 2 ^ 193 →
      wideBits (2 ^ 27) (RAMInstr.const r v) ≤ 390 := fun r v hv => by
    have hr : r.val < 16 := r.isLt
    have h193 : natFieldBits (2 ^ 193) = 390 := by simpa using natFieldBits_two_pow 193
    exact (wideBits_le _ _).trans ((natFieldBits_mono (n' := 2 ^ 193) (by
      dsimp only [fmax]
      have : 16 ≤ (2 : ℕ) ^ 193 := by norm_num
      omega)).trans (by omega))
  have hHBw := hConst390 regHp hFB193.2
  have hFBw := hConst390 regFp hFB193.1
  have h8ell : wideBits (2 ^ 27) (RAMInstr.const rN (8 * c.ℓ)) = 0 := by
    have hr := rN.isLt
    have hℓ := c.hℓ
    dsimp only [wideBits, fmax]
    exact ite_eq_left_iff.2 fun h => absurd (max_le (by omega) (by omega)) h
  have hdst : c.rc.init.dst = 3 ∧ c.rc.step.dst = 3 ∧ c.rc.fin.dst = 3 := ⟨rfl, rfl, rfl⟩
  refine ⟨⟨hInitPC.1.le.trans (by decide), hInitPC.2.1.le.trans (by omega),
      fun k hk => (hInitPC.2.2 k hk).trans (by norm_num), by omega⟩,
    ⟨hStepLen, hStepPC.2.1.le.trans (by omega),
      fun k hk => (hStepPC.2.2.1 k hk).trans (by norm_num), by omega⟩,
    ⟨hFinPC.1.le.trans (by decide), hFinPC.2.1.le.trans (by omega),
      fun k hk => (hFinPC.2.2 k hk).trans (by norm_num), by omega⟩⟩

private theorem kg_reloc_and_lens_le (c : KgCtx)
    (hWC : Hop1WidthCore c.w c.ℓ c.qep c.n c.b.q_total c.qStart c.qDR)
    (hNodes : compNodes c.P_sat.init + compNodes c.P_sat.handle + compNodes c.P_sat.finish ≤ 100000)
    (hU : RedQueriesIn (@hop1ActiveTag c.S c.ℓ c.w c.hw0) c.P_sat)
    (hM : Hop1KeygenTightMetrics c.S c.ℓ c.w c.hwWin c.P_sat) :
    relocTransducer1BitsTight c.R ≤ 162000000 ∧
    c.R.initP.length ≤ 340 ∧ c.R.handleP.length ≤ 155267 ∧ c.R.finishP.length ≤ 114 := by
  have hLenI := (compLen_hop1Keygen_le c.hwWin c.hℓ c.P_sat.init hU.init).trans hM.tlI
  have hLenH := (compLen_hop1Keygen_le c.hwWin c.hℓ c.P_sat.handle hU.handle).trans hM.tlH
  have hLenF := (compLen_hop1Keygen_le c.hwWin c.hℓ c.P_sat.finish hU.finish).trans hM.tlF
  obtain ⟨⟨hILP, hIWP, hIO, hID⟩, ⟨hSLP, hSWP, hSO, hSD⟩, ⟨hFLP, hFWP, hFO, hFD⟩⟩ :=
    kg_caps27 c hWC hNodes (hLenI.trans (by norm_num)) (hLenH.trans (by norm_num)) (hLenF.trans (by norm_num))
  have hPh := fun {Γ t cP cL Wpc} (pc : PhaseCode) (cm : Comp (atomicPureOps c.ℓ X25519Pt) c.J Γ t)
      hLP hWP hO hD hCL hLim (hPP : PlainProg pc.pre ∧ PlainProg pc.suf) =>
    let ⟨hL, hB⟩ := compilePhase_len_and_bits16_le_27_samp c.E c.sc c.qcSpec.qc
      (c.hwWin.2.trans (by norm_num)) (hop1EMF_keygen_opLen_and_extWOp_27 c.ℓ c.w c.hwWin.1 c.hwWin.2 c.hℓ).2
      (cliHop1QueryCodeTotal_queryW_27 c.S c.hwWin c.hℓ) (genW_adapterSampCodeR_27 (S := c.S) (ℓ := c.ℓ) c.hwWin)
      pc cm (cP := cP) (cL := cL) (Wpc := Wpc) hLP hWP hO hD hCL hLim
    let ⟨cQ, cH, _⟩ := compilePhase_counts_le c.w c.E (plainExt_hop1EMF_kg c.ℓ c.w c.hwWin) c.sc
      (fun s => plainGen_atomicSampCodeR c.hw0 rfl s) c.qcSpec.qc _ _ _
      (queryCountsOK_cliHop1QueryCodeTotal_tight_kg c.S c.ℓ c.w c.hw0 c.hw4 (18 * c.ℓ + 2 ^ 26)) pc hPP.1 hPP.2 cm
    (⟨hL, hB, cQ, cH⟩ : _ ∧ _ ∧ _ ∧ _)
  obtain ⟨hLI, hBI, cQI, cHI⟩ := hPh c.rc.init c.P_sat.init hILP hIWP hIO hID hLenI (by norm_num)
    (plainProg_compInitPC c.ℓ c.w X25519Pt c.hw0 (compNatFB c.nIO) (compNatHB c.nIO)
      (3 + compReq c.E c.EC c.P_sat.init) 50000 (compLen c.E c.EC c.P_sat.init) (c.w + 25) 10 3)
  obtain ⟨hLH, hBH, cQH, cHH⟩ := hPh c.rc.step c.P_sat.handle hSLP hSWP hSO hSD hLenH (by norm_num)
    (plainProg_compHandlePC c.S c.ℓ c.w X25519Pt c.hw4 (compNatFB c.nIO)
      (3 + compReq c.E c.EC c.P_sat.handle) (c.kFuel0 + hop1KFuel1 c.nIO)
      (compLen c.E c.EC c.P_sat.handle) (bhQueryTD c.w c.n) (cliNatTSS c.ℓ) 3)
  obtain ⟨hLF, hBF, cQF, cHF⟩ := hPh c.rc.fin c.P_sat.finish hFLP hFWP hFO hFD hLenF (by norm_num)
    (plainProg_compFinishPC c.ℓ c.w X25519Pt c.hw0 (compNatFB c.nIO)
      (3 + compReq c.E c.EC c.P_sat.finish) 5000 (compLen c.E c.EC c.P_sat.finish) (c.w + 50) 23 3)
  have hRel := relocTransducer1BitsTight_eq c.R
  simp only [advQuerySitesAux_length_eq_progQueryCount, advHaltSitesAux_length_eq_progHaltCount] at hRel
  have hDescEq : c.R.descBits =
      ramProgramBits c.R.initP + ramProgramBits c.R.handleP + ramProgramBits c.R.finishP := rfl
  obtain ⟨_, _, _, hOpW, hLitW, hSI, hSH, hSF, hQWI, hQWH, hQWF⟩ := hM
  dsimp only [KgCtx.R, KgCtx.J, KgCtx.EC, withKindFuels, compileRedB, mkTransducer] at hRel hDescEq ⊢
  exact ⟨by omega, hLI, hLH, hLF⟩

private theorem kg_Hm_add_tSS_le (c : KgCtx) {cI cH cF : ℕ}
    (cIEq : c.P_sat.init.cost = cI) (cFEq : c.P_sat.finish.cost = cF) (hcI24 : cI ≤ 24) (hcF4 : cF ≤ 4)
    (hk0Eq : c.kFuel0 = 16384 * cH + 600 * (c.nIO + 1))
    (hSplit : (cI + cF) + c.counts 0 * cH + c.counts 1 * 200 ≤
      2 * cliAdapterStepCostMin c.S c.ℓ c.b c.qStart c.qDR) :
    c.Hm + cliNatTSS c.ℓ ≤ c.ramT - c.qStart := by
  have htss : cliNatTSS c.ℓ < 6000000000 := by
    have := c.hℓ
    unfold cliNatTSS
    omega
  have hnIO : 276824064 ≤ c.nIO := two_pow_28_le_sessionIOBound c.ℓ c.qep c.n
  have hcs : c.counts 0 ≤ c.qTot ∧ c.counts 1 ≤ c.qTot := by
    dsimp only [KgCtx.counts, KgCtx.qTot, bhKindCounts]
    omega
  have hSlackMul : c.qStart ≤ c.qTot * (c.nIO + 1) :=
    (show c.qStart ≤ c.qTot * 1 by
      dsimp only [KgCtx.qTot]
      omega).trans (Nat.mul_le_mul_left c.qTot (Nat.succ_pos c.nIO))
  have hIO : (c.counts 0 * 600 + c.counts 1 * 380) * (c.nIO + 1) + c.qStart ≤ 1024 * (c.qTot * (c.nIO + 1)) :=
    (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega : _ ≤ 980 * c.qTot)) hSlackMul).trans (by
      rw [show 980 * c.qTot * (c.nIO + 1) + c.qTot * (c.nIO + 1) = 981 * (c.qTot * (c.nIO + 1)) by ring]
      exact Nat.mul_le_mul_right _ (by decide))
  have hSum : c.counts 0 * (16384 * cH + 600 * (c.nIO + 1)) + c.counts 1 * (16384 * 200 + 380 * (c.nIO + 1)) =
      16384 * (c.counts 0 * cH + c.counts 1 * 200) + (c.counts 0 * 600 + c.counts 1 * 380) * (c.nIO + 1) := by ring
  have hQ : (c.qTot + 1) * (c.nIO + 1) = c.qTot * (c.nIO + 1) + (c.nIO + 1) := by ring
  dsimp only [KgCtx.Hm, hp2Kind, compNatHB, KgCtx.Δ_init, hop1KFuel1, KgCtx.Δ_fin, KgCtx.ramT,
    ramTime, ramTimeK, ramQueryIOK, ramTime0]
  rw [hk0Eq, cIEq, cFEq]
  have := c.hwWin.2
  omega

private theorem list_getD_two_0 {α : Type} (a b d : α) : [a, b].getD (0 : Fin 2).val d = a := rfl
private theorem list_getD_two_1 {α : Type} (a b d : α) : [a, b].getD (1 : Fin 2).val d = b := rfl

private theorem kg_fs_le_tH (c : KgCtx) (gq : (BhCliGA c.S c.ℓ).Domain) : c.fs gq ≤ c.tH gq := by
  have hx : ∀ tPre cH tSuf : ℕ,
      c.kFuel0 + hop1KFuel1 c.nIO ≤ tPre + (35 * cH + (c.kFuel0 + hop1KFuel1 c.nIO)) + tSuf + 1 :=
    fun _ _ _ => by omega
  have hfs : c.fs gq ≤ c.kFuel0 + hop1KFuel1 c.nIO := by
    unfold KgCtx.fs
    split_ifs
    all_goals omega
  refine le_stepFuel (hfs.trans (hx c.rc.step.tPre c.P_sat.handle.cost c.rc.step.tSuf)) ?_
  rw [show c.ws.game.kind gq = (bhQueryKind gq).val from rfl]
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  · unfold KgCtx.fs
    rw [hk, list_getD_two_0]
    exact Nat.le_add_right _ _
  · unfold KgCtx.fs
    rw [hk, list_getD_two_1]
    exact Nat.le_add_right _ _

private theorem kg_haltsStepAt_of_desSerOKG (c : KgCtx) (pc : PhaseCode) {Γ : List (Ty (atomicSig c.ℓ X25519Pt))}
    {t : Ty (atomicSig c.ℓ X25519Pt)} (cm : Comp (atomicPureOps c.ℓ X25519Pt) c.J Γ t)
    {Q : ℕ} {F_time : Env Γ → ℕ}
    (hTot : TotalGenOKCF (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)) c.w (@sEnc (atomicSig c.ℓ X25519Pt) _)
      c.qcSpec.A (compileComp c.w c.E c.EC cm) (compLen c.E c.EC cm) (compReq c.E c.EC cm) F_time cm Q)
    (hroom : compReq c.E c.EC cm ≤ pc.room) (tB fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (hFB : F_time ρ ≤ tB) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hfits : compFitsW c.w (@sEnc (atomicSig c.ℓ X25519Pt) _) c.qcSpec.A cm ρ)
    (hDS : DesSerOKG c.J c.w RAMMacros.none (@sEnc (atomicSig c.ℓ X25519Pt) _) c.qcSpec.A pc
      (compilePhase c.w c.E c.EC pc cm) (compLen c.E c.EC cm) tB snap bs cm ρ m Rel)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ))
        (ramRunPhase (spec := wireSpec c.J) c.w RAMMacros.none (compilePhase c.w c.E c.EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < c.ramT - c.qStart)
    (Post : List Bool → RAMSnapshot numRegs → Prop)
    (hPost : ∀ out sn v, v ∈ gsupp c.J c.qcSpec.A (wireEval cm ρ) → Rel (out, sn) (m v) → Post out sn) :
    RAMPhaseHaltsStepAt c.W c.w (compilePhase c.w c.E c.EC pc cm) fuel Q c.ramT c.ansW
      (fun s => ∀ a ∈ s, a < c.ramT - c.qStart) Post snap bs := by
  have hHalt := desSerOKG_totalGenOKCF_halts_wireIso c.eW c.ansW c.w (@sEnc (atomicSig c.ℓ X25519Pt) _)
    c.qcSpec.A pc cm hTot hroom tB fuel snap bs ρ hFB hFuel (Nat.sub_le _ _) m Rel hfits hDS hTch Post hPost
  obtain ⟨c₀, hload₀, hrun₀⟩ := ramPhaseHaltsAt_to_ramPhaseHaltsStepAt c.W c.hw0
    (shortAnsNonemptyAt_hop1_uncond c.S c.ℓ) (le_refl _) hHalt
    (fun h => touched_wireIso c.eW c.ansW (fun hW0 => hTch hW0) h)
  exact ⟨c₀, hload₀, ramRunHaltsAt_mono_post c.W (fun _ _ ⟨⟨_, hpost⟩, _⟩ => hpost) hrun₀⟩

private theorem desSerOKG_totalGenOKCF_haltPc_wireIso_kg (c : KgCtx)
    (pc : PhaseCode) {Γ : List (Ty (atomicSig c.ℓ X25519Pt))} {t : Ty (atomicSig c.ℓ X25519Pt)}
    (cm : Comp (atomicPureOps c.ℓ X25519Pt) c.J Γ t) {Q : ℕ} {F_time : Env Γ → ℕ}
    (hTot : TotalGenOKCF (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)) c.w (@sEnc (atomicSig c.ℓ X25519Pt) _)
      c.qcSpec.A (compileComp c.w c.E c.EC cm) (compLen c.E c.EC cm) (compReq c.E c.EC cm) F_time cm Q)
    (hroom : compReq c.E c.EC cm ≤ pc.room) (tB fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (hFB : F_time ρ ≤ tB) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hfits : compFitsW c.w (@sEnc (atomicSig c.ℓ X25519Pt) _) c.qcSpec.A cm ρ)
    (hDS : DesSerOKG c.J c.w RAMMacros.none (@sEnc (atomicSig c.ℓ X25519Pt) _) c.qcSpec.A pc
      (compilePhase c.w c.E c.EC pc cm) (compLen c.E c.EC cm) tB snap bs cm ρ m Rel) :
    let p := compilePhase c.w c.E c.EC pc cm
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportAnsAt (spec := c.W) c.ansW
        (ramRunPhase (spec := c.W) c.w RAMMacros.none p fuel snap bs) →
      c_end.pc = p.length - 1 := by
  intro p out c_end hmem
  rw [supportAnsAt_eq_supportWhere, ramRunPhase_transport c.eW] at hmem
  have ho_sim : some (out, c_end) ∈ support
      (simulateQ (implWhere (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)))
        (ramRunPhase (spec := wireSpec c.J) c.w RAMMacros.none p fuel snap bs)) := by
    rw [← supportWhere_eq_support_simulateQ]
    exact supportWhere_wireIso_subset c.eW _ (ShortAnsAt c.W c.ansW)
      (fun q a => (shortAnsAt_wireIso_iff c.eW c.ansW q a).1) _ hmem
  obtain ⟨hl, time, htb, ok⟩ := hTot
  have hlen : (compileComp c.w c.E c.EC cm pc.offs pc.dst pc.pre.length).length = compLen c.E c.EC cm := hl _ _ _
  have ht : time ρ ≤ tB := (htb ρ).trans hFB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hDS
  obtain ⟨Fz, ⟨_, hJ⟩, hnn0, _⟩ := ok p pc.offs pc.dst pc.room pc.pre.length hroom
    (blockAt_append pc.pre (compileComp c.w c.E c.EC cm pc.offs pc.dst pc.pre.length)
      (pc.suf ++ [.halt pc.ptr pc.len])) ρ hb
  have hexit : ∀ z, some z ∈ support (Fz (gP c0)) → z.2.pc = pc.pre.length + compLen c.E c.EC cm ∧
      FrameDiscipline c.w (@sEnc (atomicSig c.ℓ X25519Pt) _) t hb pc.dst pc.room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp c.J c.qcSpec.A (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) (by simpa using (hP.post c0 ⟨ramLoad_pc hload, rfl⟩ (gP c0) (by simp)).1.1)
      ⟨FramePre.mono_head hpre ht, hfits⟩ z.1 z.2 hz
    ⟨hp.1, hp.2.2⟩
  have hsufz := fun z (hz : some z ∈ support (Fz (gP c0))) =>
    hsuf (time ρ) ht z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hhalt : p[pc.pre.length + compLen c.E c.EC cm + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    dsimp only [p, compilePhase, phaseProg]
    rw [← List.append_assoc, List.getElem?_append_right (by simp only [List.length_append, hlen, le_rfl])]
    simp only [List.length_append, hlen, Nat.add_assoc, Nat.sub_self, List.getElem?_cons_zero]
  obtain ⟨z, hz, hEq, _⟩ := phase3_sim_halts (implWhere (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)))
    c.w RAMMacros.none p fuel snap bs hload hP (Fz (gP c0))
    ((hJ.toBlockSpec.mono (fun cfg (hc : cfg.pc = pc.pre.length ∧ cfg = gP c0) =>
      ⟨hc.1, hc.2.symm ▸ ⟨FramePre.mono_head hpre ht, hfits⟩⟩) (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f
      fun _ hc => by rw [hc.2])
    PreS (fun z hz _ => (hsufz z hz).1) hS pc.ptr pc.len hhalt (by omega) (hnn0 (gP c0))
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) (some (out, c_end)) ho_sim
  have hSpost := (hS.post z.2 ⟨(hexit z (OracleComp.support_simulateQ_subset _ _ hz)).1,
    (hsufz z (OracleComp.support_simulateQ_subset _ _ hz)).1⟩ (gS z.2) (by simp)).1.1
  rw [(Prod.mk.inj (Option.some.inj hEq)).2]
  dsimp only [haltCfg]
  simp only [p, compilePhase, phaseProg, List.length_append, List.length_singleton, hlen]
  omega

private theorem kg_step_hp2Kind_bounds (c : KgCtx) {tB : ℕ} {rem : Fin 2 → ℕ}
    {gq : (BhCliGA c.S c.ℓ).Domain} (hremPos : 0 < rem (bhQueryKind gq))
    (hremLe : ∀ k, rem k ≤ c.counts k) (htB : tB ≤ c.fs gq) :
    let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
    c.hp rem + tB ≤ c.hp rem' ∧ c.hp rem' ≤ c.Hm := by
  intro rem'
  refine ⟨?_, le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _)⟩
  have hle0 := hremLe 0
  have hle1 := hremLe 1
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  all_goals
    have hpos := hk ▸ hremPos
    simp only [KgCtx.fs, hk, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at htB
    dsimp only [KgCtx.hp, rem']
    rw [hk]
    try rw [Function.update_self, Function.update_of_ne (by decide),
      show c.counts 0 - (rem 0 - 1) = (c.counts 0 - rem 0) + 1 by omega, ← hp2Kind_step_zero]
    try rw [Function.update_self, Function.update_of_ne (by decide),
      show c.counts 1 - (rem 1 - 1) = (c.counts 1 - rem 1) + 1 by omega, ← hp2Kind_step_nonzero]
    omega

private theorem ramPhaseHaltsStepAt_mono_mem_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S_mem : ℕ} {ansB : W.Domain → ℕ} {p : RAMProgram r}
    {memOK₁ memOK₂ : Finset ℕ → Prop} {Post₁ Post₂ : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {inp : List Bool}
    (hMem : ∀ t, memOK₁ t → memOK₂ t)
    (hImp : ∀ out sn, memOK₁ sn.touched → Post₁ out sn → Post₂ out sn)
    (h : RAMPhaseHaltsStepAt W w p T Q S_mem ansB memOK₁ Post₁ snap inp) :
    RAMPhaseHaltsStepAt W w p T Q S_mem ansB memOK₂ Post₂ snap inp := by
  obtain ⟨c₀, hLoad, hRun⟩ := h
  refine ⟨c₀, hLoad, ?_⟩
  have go : ∀ (fuel : ℕ) {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S_mem ansB memOK₁ Post₁ fuel c →
      ramRunHaltsAt W w p T Q S_mem ansB memOK₂ Post₂ fuel c := by
    intro fuel
    induction fuel with
    | zero => exact fun hf => nomatch hf
    | succ fuel ih =>
        intro c ⟨ht, hq, hs, hm, hpre, hnext⟩
        refine ⟨ht, hq, hs, hMem _ hm, ?_, fun st hst => ?_⟩
        · unfold ramQueryPreOK at hpre ⊢
          cases hpc : p[c.pc]? with
          | none => trivial
          | some instr =>
              rw [hpc] at hpre
              cases instr with
              | query _ _ _ _ => exact ⟨hpre.1, hpre.2.1, hMem _ hpre.2.2⟩
              | _ => trivial
        · cases st with
          | fault => exact hnext .fault hst
          | halt out c' =>
              obtain ⟨ht', hq', hs', hm', hp'⟩ := hnext (.halt out c') hst
              exact ⟨ht', hq', hs', hMem _ hm', hImp out _ hm' hp'⟩
          | next c' => exact ih (hnext (.next c') hst)
  exact go T hRun

private theorem stepFuel_bounds_of_twoKind_core
    {S : Setup} {ℓ w n nIO a b : ℕ} (hn : n ≤ nIO) (R₁ : OracleRAMTransducer)
    (hTK : R₁.tStepK = [a, b]) :
    let stepMax : Fin 2 → ℕ := ![a + ramKindIO w nIO, b + ramKindIO w nIO]
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq ≤
        R₁.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n) ∧
    (∀ k : Fin 2, R₁.tStepK.getD k.val 0 + ramKindIO w n ≤ stepMax k) ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq)) := by
  intro stepMax
  have hv0 : ![a + ramKindIO w nIO, b + ramKindIO w nIO] (0 : Fin 2) = a + ramKindIO w nIO := rfl
  have hv1 : ![a + ramKindIO w nIO, b + ramKindIO w nIO] (1 : Fin 2) = b + ramKindIO w nIO := rfl
  have h1 : ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq ≤
        R₁.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n := fun gq hlen => by
    rw [hTK, stepFuel_cons]
    refine Nat.le_trans (Nat.min_le_right _ _) ?_
    have hio : runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ ramKindIO w n :=
      Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right hlen) 1)
    have hKind : (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val := rfl
    have hEnc : (adapterWire S ℓ).game.encQ gq = BitCodec.encode gq := rfl
    rw [hKind, hEnc]
    rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
    · rw [hk, list_getD_two_0, list_getD_two_0]
      exact Nat.add_le_add_left hio a
    · rw [hk, list_getD_two_1, list_getD_two_1]
      exact Nat.add_le_add_left hio b
  have h2 : ∀ k : Fin 2, R₁.tStepK.getD k.val 0 + ramKindIO w n ≤ stepMax k := fun k => by
    rw [hTK]
    have hio : ramKindIO w n ≤ ramKindIO w nIO :=
      Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right hn) 1)
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · rw [list_getD_two_0, show stepMax 0 = a + ramKindIO w nIO from hv0]
      exact Nat.add_le_add_left hio a
    · rw [list_getD_two_1, show stepMax 1 = b + ramKindIO w nIO from hv1]
      exact Nat.add_le_add_left hio b
  exact ⟨h1, h2, fun gq hlen => Nat.le_trans (h1 gq hlen) (h2 _)⟩

private theorem stepFuel_bounds_of_twoKind_kg (c : KgCtx) (R₁ : OracleRAMTransducer)
    (hTK : R₁.tStepK = [c.kFuel0, hop1KFuel1 c.nIO]) :
    let stepMax : Fin 2 → ℕ := ![c.kFuel0 + ramKindIO c.w c.nIO, hop1KFuel1 c.nIO + ramKindIO c.w c.nIO]
    (∀ gq : (BhCliGA c.S c.ℓ).Domain, (BitCodec.encode gq).length ≤ c.n →
      stepFuel c.w R₁.tStep R₁.tStepK c.ws.game gq ≤ R₁.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO c.w c.n) ∧
    (∀ k : Fin 2, R₁.tStepK.getD k.val 0 + ramKindIO c.w c.n ≤ stepMax k) ∧
    (∀ gq : (BhCliGA c.S c.ℓ).Domain, (BitCodec.encode gq).length ≤ c.n →
      stepFuel c.w R₁.tStep R₁.tStepK c.ws.game gq ≤ stepMax (bhQueryKind gq)) :=
  stepFuel_bounds_of_twoKind_core (Nat.le_trans (Nat.le_add_right c.n _) (Nat.le_add_right _ _)) R₁ hTK

private theorem kg_handle_bundle (c : KgCtx) (hFitsRam : Fits c.w c.ramT)
    (Reach : ℕ → c.P_sat.σ.denote → Prop)
    (hOpsH : CompOps (hop1PureOpOK c.ℓ) c.P_sat.handle)
    (hUH : QueriesIn (@hop1ActiveTag c.S c.ℓ c.w c.hw0) c.P_sat.handle)
    (hHmB : c.Hm + cliNatTSS c.ℓ ≤ c.ramT - c.qStart)
    (hwB : 23 * c.w + 30 ≤ 128 * 35) (hFitsNIO : Fits c.w c.nIO)
    (hLayS : LayoutOK (compNatFB c.nIO) (compNatHB c.nIO) 3 c.rc.step.room)
    (hTotS : TotalGenOKCF (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ))
      c.w (@sEnc (atomicSig c.ℓ X25519Pt) _) c.qcSpec.A
      (compileComp c.w c.E c.EC c.P_sat.handle) (compLen c.E c.EC c.P_sat.handle)
      (compReq c.E c.EC c.P_sat.handle)
      (fun ρ => 35 * costAtS c.P_sat.handle ρ + exactX c.qcSpec.A c.E c.EC c.P_sat.handle ρ)
      c.P_sat.handle 1)
    (hXbS : CompXB c.qcSpec.A c.E c.EC c.P_sat.handle (exactX c.qcSpec.A c.E c.EC c.P_sat.handle))
    {m : ℕ} {rem : Fin 2 → ℕ} {snap : RAMSnapshot numRegs} {s : c.P_sat.σ.denote}
    {gq : (BhCliGA c.S c.ℓ).Domain}
    (hremPos : 0 < rem (bhQueryKind gq)) (hremLe : ∀ k, rem k ≤ c.counts k)
    (hInv : c.InvN (m + 1) rem snap s) (hlen : (BitCodec.encode gq).length ≤ c.n)
    (hReachS : ∀ v ∈ gsupp c.J c.qcSpec.A
        (wireEval c.P_sat.handle (.cons s (.cons ((e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).qenc gq) .nil))),
      Reach m v.2)
    (hFitsS : compFitsW c.w (@sEnc (atomicSig c.ℓ X25519Pt) _) c.qcSpec.A c.P_sat.handle
      (.cons s (.cons ((e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).qenc gq) .nil)))
    (hQDomS : WireQDom c.J c.qcSpec.A (hop1KindMatchDomPred c.S c.ℓ c.w c.nIO c.hw0 (bhQueryKind gq))
      (wireEval c.P_sat.handle (.cons s (.cons ((e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).qenc gq) .nil))))
    (hRespBits : ∀ v ∈ gsupp c.J c.qcSpec.A
        (wireEval c.P_sat.handle (.cons s (.cons ((e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).qenc gq) .nil))),
      (@BitCodec.encode ((BhCliGA c.S c.ℓ).Range gq) (OracleRangeCodec.codec gq)
        ((e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).rdec gq v.1)).length ≤ 18 * c.ℓ + 2 ^ 26 + 2 ^ 23)
    (hRespAns : ∀ v ∈ gsupp c.J c.qcSpec.A
        (wireEval c.P_sat.handle (.cons s (.cons ((e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).qenc gq) .nil))),
      (@BitCodec.encode ((BhCliGA c.S c.ℓ).Range gq) (OracleRangeCodec.codec gq)
        ((e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).rdec gq v.1)).length ≤ cliGameAnsBudget c.S c.ℓ c.qep gq)
    (hBud : let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).qenc gq) .nil)
      c.rc.step.tPre + (35 * costAtS c.P_sat.handle ρ +
        exactX c.qcSpec.A c.E c.EC c.P_sat.handle ρ) + c.rc.step.tSuf + 1 ≤ c.fs gq) :
    let pH := compilePhase c.w c.E c.EC c.rc.step c.P_sat.handle
    let XS := exactX c.qcSpec.A c.E c.EC c.P_sat.handle
    let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).qenc gq) .nil)
    let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
    DesSerOKG c.J c.w RAMMacros.none (@sEnc (atomicSig c.ℓ X25519Pt) _) c.qcSpec.A
      c.rc.step pH (compLen c.E c.EC c.P_sat.handle) (35 * costAtS c.P_sat.handle ρ + XS ρ) snap (c.ws.game.encQ gq)
      c.P_sat.handle ρ id (Hop1StepRelCanon c.S c.ℓ c.w (cliGameAnsBudget c.S c.ℓ c.qep gq) c.hw0 c.P_sat gq
        (c.InvN m rem')) ∧
    ((∀ a ∈ snap.touched, a < c.ramT - c.qStart) →
      RAMPhaseHaltsStepAt c.W c.w pH (c.tH gq) 1 c.ramT c.ansW
        (fun touched => ∀ a ∈ touched, a < c.ramT - c.qStart)
        (fun out snap' => out.length ≤ cliGameAnsBudget c.S c.ℓ c.qep gq ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, c.ws.game.decR gq out⟩ : Σ q', (BhCliGA c.S c.ℓ).Range q') ∧
          ∃ s', c.InvN m rem' snap' s' ∧ Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere c.W c.w (hop1KindMatchQBufOK c.S c.ℓ c.nIO (bhQueryKind gq)) pH (c.tH gq)
        c.ansW snap (BitCodec.encode gq)) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportAnsAt (spec := c.W) c.ansW
        (ramRunPhase (spec := c.W) c.w RAMMacros.none pH (c.tH gq) snap (BitCodec.encode gq)) →
      c_end.pc = pH.length - 1) := by
  intro pH XS ρ rem'
  let Rel := Hop1StepRelCanon c.S c.ℓ c.w (cliGameAnsBudget c.S c.ℓ c.qep gq) c.hw0 c.P_sat gq (c.InvN m rem')
  let qPred := hop1KindMatchDomPred c.S c.ℓ c.w c.nIO c.hw0 (bhQueryKind gq)
  let qBuf := hop1KindMatchQBufOK c.S c.ℓ c.nIO (bhQueryKind gq)
  have hW_SS : NatWidthAt c.w c.Hm (cliNatTSS c.ℓ) := ⟨c.hw0, fits_mono hFitsRam (hHmB.trans (Nat.sub_le _ _))⟩
  have hStepHp := kg_step_hp2Kind_bounds c (tB := bhQueryTD c.w c.n + (35 * costAtS c.P_sat.handle ρ + XS ρ))
    hremPos hremLe (by
      change (bhQueryTD c.w c.n + 5) + (35 * costAtS c.P_sat.handle ρ + XS ρ) +
        (14 + (3 + 2 * cliNatTSS c.ℓ)) + 1 ≤ c.fs gq at hBud
      omega)
  have hRespTS : ∀ v ∈ gsupp c.J c.qcSpec.A (wireEval c.P_sat.handle ρ),
      2 + 3 + (5 + (cliRespPairSer c.S c.ℓ c.w X25519Pt []).time
        ((e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).qenc gq, v.1) + 5) ≤ cliNatTSS c.ℓ := fun v hv =>
    (cliRespPairSer_tS_le c.S c.ℓ c.w X25519Pt gq v.1).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 64 (hRespBits v hv)) (by decide))
  have hinGq : InOK c.w (compNatHB c.nIO) ((cliBhGame c.S c.ℓ).encQ gq) :=
    compNat_inOK c.hw0 hFitsNIO (hlen.trans
      (Nat.le_trans (Nat.le_add_right c.n _) (Nat.le_add_right _ _)))
  have hDsS := desSerOKG_mono_rel (Rel₂ := Rel)
    (desSerOKG_congr_pc_prog c.P_sat.handle (sEnc_eq_aEnc c.ℓ X25519Pt).symm rfl
      (cliHandle_dsStep_strong_at c.hw4 RAMMacros.none c.qcSpec.A (compNatFB c.nIO) (compNatHB c.nIO) 3
        (3 + compReq c.E c.EC c.P_sat.handle) (c.hp rem) (c.hp rem') c.Hm (c.kFuel0 + hop1KFuel1 c.nIO)
        (compLen c.E c.EC c.P_sat.handle) (35 * costAtS c.P_sat.handle ρ + XS ρ) (bhQueryTD c.w c.n)
        (cliNatTSS c.ℓ) _ (hTotS.1 c.rc.step.offs c.rc.step.dst c.rc.step.pre.length) c.P_sat.handle
        hRespTS hW_SS hLayS hStepHp.1 hStepHp.2 hInv hinGq (bhQueryTD_mono hlen)))
    fun p v hv ⟨⟨hBitsEq, hDecEq⟩, hInv'⟩ =>
      ⟨by
        rw [show c.ws.game.decR gq p.1 = (e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).rdec gq v.1 from hDecEq,
          show p.1 = _ from hBitsEq]
        exact encode_bhCli_sigma_eq gq ((e2eBhAdapterCodecSat c.S c.ℓ X25519Pt c.w).rdec gq v.1),
      hDecEq, hBitsEq.symm ▸ hRespAns v hv, hInv'⟩
  have hFuelS := hBud.trans (kg_fs_le_tH c gq)
  have hroomS : compReq c.E c.EC c.P_sat.handle ≤ c.rc.step.room := Nat.le_add_left _ 3
  refine ⟨hDsS, fun hsnapTch => ?_, fun hmem =>
    desSerOKG_totalGenOKCF_haltPc_wireIso_kg c c.rc.step c.P_sat.handle hTotS hroomS
      (35 * costAtS c.P_sat.handle ρ + XS ρ) (c.tH gq) snap (BitCodec.encode gq) ρ le_rfl hFuelS id
      Rel hFitsS hDsS hmem⟩
  obtain ⟨hlBS, _, htimeS, hokS⟩ := compilePhase_compOKGHT_of_genOKCFHT c.rc.step
    (compileComp_hop1_okAt_onOHT c.hwWin RAMMacros.none (hop1WireShortAns c.S c.ℓ c.w c.hw0) c.qcSpec.A c.qcSpec.qc
      (cliHop1QueryCodeTotal_okOnHT_inst c.S c.ℓ c.w c.hwWin c.hℓ (B_cost := 35)) hXbS hOpsH hUH) hroomS
  have hTchS_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ))
        (ramRunPhase (spec := wireSpec c.J) c.w RAMMacros.none pH (c.tH gq) snap (BitCodec.encode gq)) →
      ∀ a ∈ c_end.touched, a < c.ramT - c.qStart :=
    touched_where_congr_pc_prog c.P_sat.handle rfl
      (cliHandlePC_touched_where_at (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)) c.hw4 RAMMacros.none
        c.qcSpec.A (compNatFB c.nIO) (compNatHB c.nIO) 3 (3 + compReq c.E c.EC c.P_sat.handle)
        (c.hp rem) (c.hp rem') c.Hm (c.kFuel0 + hop1KFuel1 c.nIO) (compLen c.E c.EC c.P_sat.handle)
        (35 * costAtS c.P_sat.handle ρ + XS ρ) (bhQueryTD c.w c.n) (cliNatTSS c.ℓ) hHmB _ hlBS c.P_sat.handle gq
        hRespTS hW_SS hLayS hStepHp.1 hStepHp.2 snap hsnapTch hInv hinGq (bhQueryTD_mono hlen) (htimeS ρ)
        (compFitsW_congr_enc c.P_sat.handle (sEnc_eq_aEnc c.ℓ X25519Pt) hFitsS) hokS (c.tH gq))
  have hCanSK := genCanonCF_congr_EC c.P_sat.handle rfl
    (asmCompileComp_canonAtOn_on c.E c.sc c.qcSpec.qc concreteCompMapCfmCode
      (hop1EMF_extOKOn c.ℓ c.w 35 c.hwWin.1 (by norm_num))
      (atomicSampCodeR_ok35' (O := atomicPureOps c.ℓ X25519Pt) (I := c.J)
        (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) c.qcSpec.A c.hwWin.1 rfl)
      (cliHop1QueryCodeTotal_canonOn_inst c.S c.ℓ c.w c.hwWin c.hℓ (B_cost := 35) qPred qBuf
        fun _ _ _ ⟨hlenX, bq, hkq, hbs⟩ => by
          rw [hbs, List.length_cons] at hlenX
          exact ⟨bq, hkq, by omega, by rw [hbs, List.length_cons], hbs⟩)
      (concreteLoopCanonOK c.sc c.qcSpec.qc (le_refl 35)) (by decide)
      hwB (compXB_congr_EC c.P_sat.handle rfl hXbS) hOpsH hUH)
  refine ⟨kg_haltsStepAt_of_desSerOKG c c.rc.step c.P_sat.handle hTotS hroomS
      (35 * costAtS c.P_sat.handle ρ + XS ρ) (c.tH gq) snap (BitCodec.encode gq) ρ le_rfl hFuelS id
      Rel hFitsS hDsS hTchS_wire _
      (fun _ _ v hv hRel => ⟨hRel.2.2.1, hRel.1, v.2, hRel.2.2.2, hReachS v hv⟩), ?_⟩
  generalize (c.tH gq : ℕ) = fuelH
  exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso c.eW c.ansW c.w (@sEnc (atomicSig c.ℓ X25519Pt) _)
    c.qcSpec.A qPred qBuf c.rc.step c.P_sat.handle hCanSK hroomS _ fuelH snap
    (BitCodec.encode gq) _ le_rfl id _ hFitsS hQDomS hDsS

end AbstractKeygenStage1

/-! ## §4. Concrete `cliAdapterHop1KeygenPureSat` Stage-1 Flat-Link Bundle (`ConcreteKeygenStage1`) -/

private structure KgStatic (c : KgCtx) : Prop where
  hOps : RedOps (hop1PureOpOK c.ℓ) c.P_sat
  hNodes : compNodes c.P_sat.init + compNodes c.P_sat.handle + compNodes c.P_sat.finish ≤ 100000
  hU : RedQueriesIn (@hop1ActiveTag c.S c.ℓ c.w c.hw0) c.P_sat
  cIEq : c.P_sat.init.cost = (cliAdapterHop1KeygenProg c.S c.ℓ c.b c.qStart x25519DecT x25519EncT).init.cost
  cFEq : c.P_sat.finish.cost = (cliAdapterHop1KeygenProg c.S c.ℓ c.b c.qStart x25519DecT x25519EncT).finish.cost
  hcI24 : (cliAdapterHop1KeygenProg c.S c.ℓ c.b c.qStart x25519DecT x25519EncT).init.cost ≤ 24
  hcF4 : (cliAdapterHop1KeygenProg c.S c.ℓ c.b c.qStart x25519DecT x25519EncT).finish.cost ≤ 4
  hTotI : TotalGenOKCF (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)) c.w (@sEnc (atomicSig c.ℓ X25519Pt) _)
    c.qcSpec.A (compileComp c.w c.E c.EC c.P_sat.init) (compLen c.E c.EC c.P_sat.init)
    (compReq c.E c.EC c.P_sat.init) (fun ρ => 35 * c.P_sat.init.cost + exactX c.qcSpec.A c.E c.EC c.P_sat.init ρ)
    c.P_sat.init 0
  hTotH : TotalGenOKCF (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)) c.w (@sEnc (atomicSig c.ℓ X25519Pt) _)
    c.qcSpec.A (compileComp c.w c.E c.EC c.P_sat.handle) (compLen c.E c.EC c.P_sat.handle)
    (compReq c.E c.EC c.P_sat.handle)
    (fun ρ => 35 * costAtS c.P_sat.handle ρ + exactX c.qcSpec.A c.E c.EC c.P_sat.handle ρ) c.P_sat.handle 1
  hTotF : TotalGenOKCF (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)) c.w (@sEnc (atomicSig c.ℓ X25519Pt) _)
    c.qcSpec.A (compileComp c.w c.E c.EC c.P_sat.finish) (compLen c.E c.EC c.P_sat.finish)
    (compReq c.E c.EC c.P_sat.finish) (fun ρ => 35 * c.P_sat.finish.cost + exactX c.qcSpec.A c.E c.EC c.P_sat.finish ρ)
    c.P_sat.finish 0
  hXbI : CompXB c.qcSpec.A c.E c.EC c.P_sat.init (exactX c.qcSpec.A c.E c.EC c.P_sat.init)
  hXbS : CompXB c.qcSpec.A c.E c.EC c.P_sat.handle (exactX c.qcSpec.A c.E c.EC c.P_sat.handle)
  hXbF : CompXB c.qcSpec.A c.E c.EC c.P_sat.finish (exactX c.qcSpec.A c.E c.EC c.P_sat.finish)
  hM : Hop1KeygenTightMetrics c.S c.ℓ c.w c.hwWin c.P_sat

private noncomputable abbrev kgCtxOf (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) : KgCtx :=
  { S := S, ℓ := ℓ, qep := qep, b := b, qStart := qStart, qs := qs,
    kFuel0 := hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n), w := w, n := n,
    hwWin := hwWin, hℓ := hℓ, P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin) }

private theorem kg_five_metrics_of_tight {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ) (b : QueryBudget)
    {qStart : ℕ} (hq192 : qStart < 2 ^ 192) (w : ℕ) (hwWin : RAMWordWindow w) :
    Hop1KeygenTightMetrics S ℓ w hwWin (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)) := by
  let J := adapterCompileIfaceR S ℓ w (hwPos hwWin)
  let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
  have hTr := adapterChainKeygen_astCompM_eq S ℓ w (hwPos hwWin) R_prog
    (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart) (compOps_cliAdapterHop1KeygenProg S ℓ b qStart)
  have hTL := hTr (tightLenSpec J hop1KeygenOpLen (fun _ => 81) hop1TagLen) (kgLenSpec S ℓ)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hOW := hTr (compOpWSpec J hop1KeygenOpW) (kgOpWSpec S ℓ) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hLW := hTr (compLitWSpec J) (kgLitWSpec S ℓ) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hSC := hTr (compSampCountSpec J) (kgSampSpec S ℓ) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hQW := hTr (qWeightSpec J (@hop1TagQ_kg S ℓ w (hwPos hwWin)))
    (qWeightSpec (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (fun _ => 1))
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hbI, hbH, hbF, hbOpW, hbLitW, hbSI, hbSH, hbSF, hbQWH⟩ := cliAdapterHop1KeygenProg_tight_bounds hS ℓ b hq192
  dsimp only [J] at hTL hOW hLW hSC hQW
  dsimp only [kgOpWSpec, kgLitWSpec] at hbOpW hbLitW
  simp only [astCompM_compOpWSpec, astCompM_compLitWSpec, astCompM_qWeightSpec] at hOW hLW hQW hbOpW hbLitW hbQWH
  exact ⟨hTL.1.trans_le hbI, hTL.2.1.trans_le hbH, hTL.2.2.trans_le hbF,
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) hOW.1 hOW.2.1) hOW.2.2).trans_le hbOpW,
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) hLW.1 hLW.2.1) hLW.2.2).trans_le hbLitW,
    hSC.1.trans hbSI, hSC.2.1.trans_le hbSH, hSC.2.2.trans hbSF,
    hQW.1.trans rfl, hQW.2.1.trans_le hbQWH, hQW.2.2.trans rfl⟩

private theorem kg_totalGenOKCF_one (c : KgCtx) {Γ t q} (cm : Comp (atomicPureOps c.ℓ X25519Pt) c.J Γ t)
    (hSm : SimpleCompWithSamp cm) (hOp : CompOps (hop1PureOpOK c.ℓ) cm)
    (hQu : QueriesIn (@hop1ActiveTag c.S c.ℓ c.w c.hw0) cm) (hq : cm.queries (fun _ => 1) (fun _ => 0) = q) :
    CompXB c.qcSpec.A c.E c.EC cm (exactX c.qcSpec.A c.E c.EC cm) ∧
    TotalGenOKCF (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)) c.w (@sEnc (atomicSig c.ℓ X25519Pt) _)
      c.qcSpec.A (compileComp c.w c.E c.EC cm) (compLen c.E c.EC cm) (compReq c.E c.EC cm)
      (fun ρ => 35 * cm.cost + exactX c.qcSpec.A c.E c.EC cm ρ) cm q ∧
    TotalGenOKCF (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)) c.w (@sEnc (atomicSig c.ℓ X25519Pt) _)
      c.qcSpec.A (compileComp c.w c.E c.EC cm) (compLen c.E c.EC cm) (compReq c.E c.EC cm)
      (fun ρ => 35 * costAtS cm ρ + exactX c.qcSpec.A c.E c.EC cm ρ) cm q := by
  subst hq
  have hwB : 23 * c.w + 30 ≤ 128 * 35 := by
    have := c.hwWin.2
    omega
  have hEC : asmExtCodeC (O := atomicPureOps c.ℓ X25519Pt) c.sc c.qcSpec.qc concreteCompMapCfmCode = c.EC := rfl
  have hXb := compXB_exactX_on c.qcSpec.A c.E c.EC
    (hop1ActiveAns_finite c.hwWin (cliHop1AnsPred_bounds c.S c.ℓ c.w c.hw0)) cm hQu
  exact ⟨hXb, simpleCompWithSamp_totalGenOKCF (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ))
    (@hop1ActiveTag c.S c.ℓ c.w c.hw0) c.E c.sc c.qcSpec.qc (hop1EMF_extOKOn c.ℓ c.w 35 c.hwWin.1 (by norm_num))
    (by decide) hwB (atomicSampCodeR_ok35' (O := atomicPureOps c.ℓ X25519Pt) (I := c.J)
      (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) c.qcSpec.A c.hwWin.1 rfl)
    (cliHop1QueryCodeTotal_totalOn_inst c.S c.ℓ c.w c.hwWin c.hℓ (B_cost := 35))
    hSm (compXB_congr_EC cm hEC.symm hXb) hOp hQu⟩

private theorem kg_simp_and_queries (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    let P := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    SimpleCompWithSamp P.init ∧ SimpleCompWithSamp P.handle ∧ SimpleCompWithSamp P.finish ∧
    P.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ P.handle.queries (fun _ => 1) (fun _ => 0) = 1 ∧
    P.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
  let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
  have hSimpP := simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart
  have hOpsP := compOps_cliAdapterHop1KeygenProg S ℓ b qStart
  have hLift : ∀ {Γ t} {cm c1 : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) Γ t} {q : ℕ},
      cm = c1 → SimpleCompWithSamp c1 → c1.queries (fun _ => 1) (fun _ => 0) = q →
      SimpleCompWithSamp cm ∧ cm.queries (fun _ => 1) (fun _ => 0) = q :=
    fun heq hs hq => ⟨heq ▸ hs, heq ▸ hq⟩
  have hLI := hLift (pSatKeygen_init_eq_fullLiftC S ℓ b qStart w hw0)
    (simpleCompWithSamp_fullLiftC S ℓ w hw0 _ hSimpP.1 hOpsP.1)
    ((fullLiftC_queries_of_simple S ℓ w hw0 R_prog.init hSimpP.1 hOpsP.1).trans rfl)
  have hLH := hLift (pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w hw0)
    (simpleCompWithSamp_fullLiftC S ℓ w hw0 _ hSimpP.2.1 hOpsP.2.1)
    ((fullLiftC_queries_of_simple S ℓ w hw0 R_prog.handle hSimpP.2.1 hOpsP.2.1).trans
      (cliAdapterHop1KeygenHandle_queries_eq_one b qStart x25519DecT x25519EncT))
  have hLF := hLift (pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w hw0)
    (simpleCompWithSamp_fullLiftC S ℓ w hw0 _ hSimpP.2.2 hOpsP.2.2)
    ((fullLiftC_queries_of_simple S ℓ w hw0 R_prog.finish hSimpP.2.2 hOpsP.2.2).trans rfl)
  exact ⟨hLI.1, hLH.1, hLF.1, hLI.2, hLH.2, hLF.2⟩

section
attribute [local irreducible] cliAdapterHop1KeygenPureSat

private theorem pSatKeygen_tight_qw_and_static_kg (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hS : SetupFits32 S)
    (hq192 : qStart < 2 ^ 192) :
    KgStatic (kgCtxOf S ℓ qep b qStart qs w n hwWin hℓ) := by
  let c := kgCtxOf S ℓ qep b qStart qs w n hwWin hℓ
  let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
  obtain ⟨hOps, hNodes, _⟩ := cliAdapterHop1KeygenPureSat_static_bounds hS ℓ b (hwPos hwWin) hq192
  have hU := cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)
  obtain ⟨cIEq, _, cFEq, _, _, _, _⟩ := cliAdapterHop1KeygenPureSat_exact_metrics S ℓ b qStart w (hwPos hwWin)
  have hcI24 : R_prog.init.cost ≤ 24 := by
    simp only [R_prog, cliAdapterHop1KeygenProg, Comp.cost, Expr.cost]
    decide
  have hcF4 : R_prog.finish.cost ≤ 4 := by
    simp only [R_prog, cliAdapterHop1KeygenProg, Comp.cost, Expr.cost]
    decide
  obtain ⟨hSI, hSH, hSF, hQI, hQH, hQF⟩ := kg_simp_and_queries S ℓ b qStart w (hwPos hwWin)
  have rI := kg_totalGenOKCF_one c c.P_sat.init hSI hOps.1 hU.init hQI
  have rH := kg_totalGenOKCF_one c c.P_sat.handle hSH hOps.2.1 hU.handle hQH
  have rF := kg_totalGenOKCF_one c c.P_sat.finish hSF hOps.2.2 hU.finish hQF
  exact ⟨hOps, hNodes, hU, cIEq, cFEq, hcI24, hcF4, rI.2.1, rH.2.2, rF.2.1, rI.1, rH.1, rF.1,
    kg_five_metrics_of_tight hS ℓ b hq192 w hwWin⟩

end

public section

section ConcreteKeygenStage1

/-- Weaken kind-preserving `hop1KindMatchQBufOK` canonical query-buffer validity to
`hop1OnlyBhQBufOK` for Clause-1 (`FlatCliModelInstBank3`) and Clause-2 (`FlatCliModelInstAdapt`). -/
theorem hop1KindMatchQBufOK_to_onlyBh (S : Setup) (ℓ nIO : ℕ) (k : Fin 2)
    {r w T : ℕ} {p : RAMProgram r}
    {ansBudget : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → ℕ}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1KindMatchQBufOK S ℓ nIO k) p T ansBudget snap bs) :
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1OnlyBhQBufOK S ℓ nIO) p T ansBudget snap bs :=
  ramPhaseCanonQueriesWhere_mono (MPrimGA ℓ X25519Pt + BhGA S ℓ)
    (fun _ _ ⟨bq, _, hlen, hraw, hbs⟩ => ⟨by omega, bq, hbs⟩) h

section

attribute [local irreducible] cliAdapterHop1KeygenPureSat

/-- **Base Residual Bundle for HNDL Keygen Hop-1 Wrapping (`Hop1KeygenHndlBaseBundle`):**
exposes the tightened `< ramTime - qStart` halting/canonicality, exact final-PC halt, low-memory
`InvN` preservation, and `PhaseOK`/`PhaseOKG` couplings of the compiled `cliAdapterHop1KeygenPureSat`
phases so `KeygenHndlHop1Wrap` can wrap them with the FS-guard + RFC 7748 `.revealDhSecrets` clamp
without duplicating compilation. -/
structure Hop1KeygenHndlBaseBundle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (Reach : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop) where
  pI1 : RAMProgram numRegs
  pH1 : RAMProgram numRegs
  pF1 : RAMProgram numRegs
  tI1 : ℕ
  tS1 : ℕ
  tF1 : ℕ
  InvN : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs →
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop
  hReloc : relocPhaseBitsTight pI1 + relocPhaseBitsTight pH1 + relocPhaseBitsTight pF1 ≤ 162000000
  hLI : pI1.length ≤ 340
  hLH : pH1.length ≤ 155267
  hLF : pF1.length ≤ 114
  hHandleLast : 0 < pH1.length ∧
    pH1[pH1.length - 1]? = some (.halt ⟨13, by unfold numRegs; omega⟩ ⟨14, by unfold numRegs; omega⟩)
  hTStepGe : hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) +
      hop1KFuel1 (sessionIOBound ℓ qep n) ≤ tS1
  hFixFuel :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    tI1 + tF1 ≤ 16384 * (R_prog.init.cost + R_prog.finish.cost) + ((qTot + 1) * (nIO + 1) + 1024)
  hInvLowMem :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let counts := bhKindCounts b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    ∀ {m : ℕ} {rem : Fin 2 → ℕ} {snap snap' : RAMSnapshot numRegs}
      {s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote}
      (gq : (BhCliGA S ℓ).Domain),
      (∀ k, rem k ≤ counts k) → 0 < rem (bhQueryKind gq) →
      InvN (m + 1) rem snap s →
      snap'.data.regs = snap.data.regs →
      (∀ a ≥ compNatHB nIO, snap'.data.mem a = snap.data.mem a) →
      InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s
  hInitHaltsLt :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    let ramT := ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansT := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    RAMPhaseHaltsStepAt W w pI1 tI1 0 ramT ansT (fun t => ∀ a ∈ t, a < ramT - qStart)
      (fun _ snap₀ => ∃ s₀, InvN qTot counts snap₀ s₀ ∧ Reach qTot s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pI1 tI1 ansT
      (RAMSnapshot.empty numRegs) (BitCodec.encode ())
  hHandleHaltsLt :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    let ramT := ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansT := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramT - qStart) →
      InvN (m + 1) rem snap s → Reach (m + 1) s → (BitCodec.encode gq).length ≤ n →
      let tH := stepFuel w tS1 [hop1KeygenKFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO] ws.game gq
      RAMPhaseHaltsStepAt W w pH1 tH 1 ramT ansT (fun t => ∀ a ∈ t, a < ramT - qStart)
        (fun out snap' => out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧ Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pH1 tH ansT
        snap (BitCodec.encode gq)
  hHandleHaltLast :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansT := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      InvN (m + 1) rem snap s → Reach (m + 1) s → (BitCodec.encode gq).length ≤ n →
      let tH := stepFuel w tS1 [hop1KeygenKFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO] ws.game gq
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ _root_.MainSecurity.supportAnsAt (spec := W) ansT
          (ramRunPhase (spec := W) w RAMMacros.none pH1 tH snap (BitCodec.encode gq)) →
        c_end.pc = pH1.length - 1
  hFinHaltsLt :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    let ramT := ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansT := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    ∀ m rem snap s (bOut : Bool),
      m ≤ qTot → (∀ k, rem k ≤ counts k) → (∀ a ∈ snap.touched, a < ramT - qStart) →
      InvN m rem snap s → Reach m s →
      RAMPhaseHaltsStepAt W w pF1 tF1 0 ramT ansT (fun t => ∀ a ∈ t, a < ramT - qStart)
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
        snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pF1 tF1 ansT
        snap (BitCodec.encode bOut)
  hInitOK :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let ws := adapterWire S ℓ
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)
    PhaseOK w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A pI1 tI1
      (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) P_sat.init (.cons () .nil) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qTot counts p.2 q.2)
  hStepOK :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let ws := adapterWire S ℓ
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)
    ∀ m rem gq snap s,
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (BitCodec.encode gq).length ≤ n → InvN (m + 1) rem snap s → Reach (m + 1) s →
      let tH := stepFuel w tS1 [hop1KeygenKFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO] ws.game gq
      PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A pH1 tH snap (ws.game.encQ gq)
        P_sat.handle (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
        (fun p v => ws.game.decR gq p.1 = (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1 ∧
          InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) p.2 v.2)
  hFinOK :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let ws := adapterWire S ℓ
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)
    ∀ m rem snap s (bOut : Bool),
      m ≤ qTot → (∀ k, rem k ≤ counts k) → InvN m rem snap s → Reach m s →
      PhaseOKG w RAMMacros.none (aEnc ℓ X25519Pt) qcSpec.A pF1 tF1 snap (ws.cAOut.encode bOut)
        P_sat.finish (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o)

private theorem kg_rem_update_le {counts rem : Fin 2 → ℕ} (k₀ : Fin 2) (hrem : ∀ k, rem k ≤ counts k) :
    ∀ k, Function.update rem k₀ (rem k₀ - 1) k ≤ counts k := fun k => by
  by_cases heq : k₀ = k
  · subst heq
    rw [Function.update_self]
    exact le_trans (Nat.sub_le _ _) (hrem _)
  · rw [Function.update_of_ne (Ne.symm heq)]
    exact hrem k

private theorem kg_evalKernel_eq_twoKind {S : Setup} {ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ}
    {qs : ℕ → ℕ} {w n : ℕ} {hwWin : RAMWordWindow w} {hℓ : ℓ < 10 ^ 6}
    {Reach : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop}
    (B : Hop1KeygenHndlBaseBundle S ℓ qep b qStart qs w n hwWin hℓ Reach)
    (hRinit : ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
      (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil)),
      Reach (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) v.2)
    (hRstep : ∀ m s, m < b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach (m + 1) s →
      ∀ t : (BhCliGA S ℓ).Domain, (BitCodec.encode t).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc t) .nil))), Reach m v.2)
    (Adv : Unit → OracleComp (unifSpec + BhCliG S ℓ) Bool)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k))
    (hK : ∀ a (k : Fin 2), IsQueryBoundP (Adv a)
      (fun q => liftPred (fun t => decide (bhQueryKind t = k)) q = true)
      (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) k))
    (hG : ∀ a, AllGameQueries (fun t => (BitCodec.encode t).length ≤ n) (Adv a)) :
    let c := kgCtxOf S ℓ qep b qStart qs w n hwWin hℓ
    let Rram : OracleRAMTransducer :=
      { r := numRegs, initP := B.pI1, handleP := B.pH1, finishP := B.pF1, tInit := B.tI1, tStep := B.tS1,
        tFin := B.tF1, tStepK := [c.kFuel0, hop1KFuel1 c.nIO] }
    simulateQ (implA c.J c.qcSpec.A)
        (Rram.evalKernel w RAMMacros.none (c.ws.withBridge (wireBridgeT c.J)) Adv () c.qTot) =
      simulateQ (implA c.J c.qcSpec.A) (wireRedR c.P_sat Adv ()) := by
  intro c Rram
  let impl := implA c.J c.qcSpec.A
  have hA := fun g => answersIn_implA c.qcSpec.A g
  let gd := liftImpl impl
  let wsB := c.ws.withBridge (wireBridgeT c.J)
  have hEq : simulateQ gd (Rram.evalKernel w RAMMacros.none wsB Adv () c.qTot) =
      simulateQ gd (wireRed (wireEval c.P_sat.init (.cons () .nil)) (wireHandlerImpl c.P_sat.handle)
        (fun s b => wireEval c.P_sat.finish (.cons s (.cons b .nil))) Adv) := by
    apply Coup.eq
    simp only [OracleRAMTransducer.evalKernel, wireRed, simulateQ_bind, simulateQ_pure]
    have hCInit := coup_restrict_map impl c.qcSpec.A hA _ _ id (fun q : Unit × c.P_sat.σ.denote => Reach c.qTot q.2)
      hRinit (phaseOK_coup w RAMMacros.none (aEnc ℓ X25519Pt) c.qcSpec.A _ _ _ _ _ _ _ _ B.hInitOK impl hA)
    rw [id_map] at hCInit
    refine (hCInit.mono (R' := fun p q => wsB.cAIn.decodeOut p.1 = q.1 ∧ c.qTot ≤ c.qTot ∧
      (∀ k, c.counts k ≤ c.counts k) ∧ B.InvN c.qTot c.counts p.2 q.2 ∧ Reach c.qTot q.2)
      fun _ _ h => ⟨h.1.1, le_rfl, fun _ => le_rfl, h.1.2, h.2⟩).bind fun p q hpq => ?_
    rw [hpq.1]
    refine (runRAMHandleLoop_coup_twoKind w RAMMacros.none Rram.handleP (stepFuel w Rram.tStep Rram.tStepK wsB.game)
      wsB.game wsB.cAOut gd (wireHandlerImpl c.P_sat.handle) bhQueryKind (fun t => (BitCodec.encode t).length ≤ n)
      (fun m rem snap s => m ≤ c.qTot ∧ (∀ k, rem k ≤ c.counts k) ∧ B.InvN m rem snap s ∧ Reach m s)
      (fun _ => rfl) (fun m rem t snap s ht hpos ⟨hmLe, hremLe, hinv, hR⟩ => ?_)
      (Adv q.1) c.qTot c.counts p.2 q.2 (hQ q.1) (hK q.1) (hG q.1) hpq.2).bind fun p' q' hpq' => ?_
    · have hm := Nat.lt_of_succ_le hmLe
      have hC1 := coup_restrict_map impl c.qcSpec.A hA _
        (wireEval c.P_sat.handle (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc t) .nil))) id
        (fun v : (e2eBhAdapterCodecSat S ℓ X25519Pt w).R.denote × c.P_sat.σ.denote => Reach m v.2)
        (hRstep m s hm hR t ht) (phaseOKG_coup w RAMMacros.none (aEnc ℓ X25519Pt) c.qcSpec.A _ _ _ _ _ _ _ _
          (B.hStepOK m rem t snap s hm hpos hremLe ht hinv hR) impl hA)
      rw [id_map] at hC1
      have hC2 := hC1.map (f := id)
        (g := fun (v : (e2eBhAdapterCodecSat S ℓ X25519Pt w).R.denote × c.P_sat.σ.denote) =>
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec t v.1, v.2))
        (R' := fun (p : List Bool × RAMSnapshot numRegs) (q : (BhCliGA S ℓ).Range t × c.P_sat.σ.denote) =>
          wsB.game.decR t p.1 = q.1 ∧ m ≤ c.qTot ∧
          (∀ k, Function.update rem (bhQueryKind t) (rem (bhQueryKind t) - 1) k ≤ c.counts k) ∧
          B.InvN m (Function.update rem (bhQueryKind t) (rem (bhQueryKind t) - 1)) p.2 q.2 ∧ Reach m q.2)
        fun _ _ h => ⟨h.1.1, Nat.le_of_lt hm, kg_rem_update_le (bhQueryKind t) hremLe, h.1.2, h.2⟩
      rwa [id_map, ← simulateQ_map] at hC2
    · rw [hpq'.1, ← bind_pure (simulateQ gd (wireEval c.P_sat.finish (.cons q'.2 (.cons q'.1 .nil))))]
      obtain ⟨m, rem', _, _, hm, hrem, hI, hR⟩ := hpq'.2
      have hCF := phaseOKG_coup w RAMMacros.none (aEnc ℓ X25519Pt) c.qcSpec.A _ _ _ _ _ _ _ _
        (B.hFinOK m rem' p'.2 q'.2 q'.1 hm hrem hI hR) impl hA
      rw [id_map] at hCF
      exact hCF.bind fun _ _ h'' => Coup.pure h''
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hEq
  exact optionT_lift_inj wsB.cOut.defaultVal hEq

private theorem kg_fixFuel_le (c : KgCtx) {cI cF : ℕ}
    (hCI : c.P_sat.init.cost = cI) (hCF : c.P_sat.finish.cost = cF) :
    phaseFuel 35 c.rc.init c.P_sat.init + phaseFuel 35 c.rc.fin c.P_sat.finish ≤
      16384 * (cI + cF) + ((c.qTot + 1) * (c.nIO + 1) + 1024) := by
  have hnIO : 276824064 ≤ c.nIO := by
    have := two_pow_28_le_sessionIOBound c.ℓ c.qep c.n
    norm_num at this
    exact this
  have hqn : c.nIO + 1 ≤ (c.qTot + 1) * (c.nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hw2 := c.hwWin.2
  have h1 : c.rc.init.tPre = 1 + (c.w + 25 + 5) ∧ c.rc.init.tSuf = 7 + (2 + 2 * 10) ∧ c.rc.init.xMax = 50000 ∧
      c.rc.fin.tPre = c.w + 50 + 5 ∧ c.rc.fin.tSuf = 3 + (2 + 2 * 23) ∧ c.rc.fin.xMax = 5000 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold phaseFuel
  rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, hCI, hCF]
  have hL : 1 + (c.w + 25 + 5) + (35 * cI + 50000) + (7 + (2 + 2 * 10)) + 1 +
      (c.w + 50 + 5 + (35 * cF + 5000) + (3 + (2 + 2 * 23)) + 1) =
      35 * (cI + cF) + (2 * c.w + 55168) := by ring
  rw [hL]
  exact Nat.add_le_add (Nat.mul_le_mul_right (cI + cF) (by norm_num : 35 ≤ 16384))
    ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hw2) 55168).trans
      ((by norm_num : 2 * 192 + 55168 ≤ 276824064 + 1).trans
        ((Nat.add_le_add_right hnIO 1).trans (hqn.trans (Nat.le_add_right _ 1024)))))

/-- Constructive `Hop1KeygenHndlBaseBundle` for `cliAdapterHop1KeygenPureSat` given the same
`Hop1PureReach` + `Hop1PureWireStep` witnesses as `hop1Keygen_flatStage1_bundle_of_reach_wire`. -/
noncomputable def hop1Keygen_hndlBase_bundle_of_reach_wire (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    (Reach : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop)
    (hXbILe :
      exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil) ≤ 50000)
    (hXbFLe :
      ∀ s bOut, exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
        (.cons s (.cons bOut .nil)) ≤ 5000)
    (hReachI :
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil)),
        Reach (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) v.2)
    (hReachS :
      ∀ m s, m < b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach (m + 1) s →
        ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
          ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
              (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
              (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
                (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
            Reach m v.2)
    (hFitsI :
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil))
    (hFitsS :
      ∀ m s (gq : (BhCliGA S ℓ).Domain),
        m < b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach (m + 1) s →
        (BitCodec.encode gq).length ≤ n →
        compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))
    (hFitsF :
      ∀ m s bOut, m ≤ b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach m s →
        compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
          (.cons s (.cons bOut .nil)))
    (hQDomI :
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil)))
    (hQDomS :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
          (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))))
    (hQDomF :
      ∀ s bOut, WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
          (.cons s (.cons bOut .nil))))
    (hRespBits :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
            (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
            (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
            18 * ℓ + 2 ^ 26 + 2 ^ 23)
    (hRespAns :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
            (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
            (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
            cliGameAnsBudget S ℓ qep gq)
    (hKind0 :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → bhQueryKind gq = 0 →
        (BitCodec.encode gq).length ≤ n →
        let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
        (bhQueryTD w n + 5) +
          (35 * costAtS (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ +
            exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
              (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
                (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
              (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
          hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n))
    (hKind1 :
      ∀ s (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 →
        (BitCodec.encode gq).length ≤ n →
        let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
        (bhQueryTD w n + 5) +
          (35 * costAtS (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ +
            exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
              (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
                (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
              (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
          hop1KFuel1 (sessionIOBound ℓ qep n)) :
    Hop1KeygenHndlBaseBundle S ℓ qep b qStart qs w n hwWin hℓ Reach :=
  let c := kgCtxOf S ℓ qep b qStart qs w n hwWin hℓ
  let pI1 := compilePhase c.w c.E c.EC c.rc.init c.P_sat.init
  let pH1 := compilePhase c.w c.E c.EC c.rc.step c.P_sat.handle
  let pF1 := compilePhase c.w c.E c.EC c.rc.fin c.P_sat.finish
  let tI1 := phaseFuel 35 c.rc.init c.P_sat.init
  let tS1 := phaseFuel 35 c.rc.step c.P_sat.handle
  let tF1 := phaseFuel 35 c.rc.fin c.P_sat.finish
  have hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  have hFitsRam : Fits w c.ramT := by
    have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).mp
      (Nat.lt_of_succ_le hW)
    exact lt_of_le_of_lt (le_trans (by omega : c.ramT ≤ 16 * c.ramT + c.nIO + 1)
      (Nat.le_mul_of_pos_right _ (by omega))) hlt
  have hq192 : qStart < 2 ^ 192 :=
    lt_of_le_of_lt hWC.1 (Nat.pow_lt_pow_right (by decide) (by
      have := hwWin.2
      omega))
  have hStatic : KgStatic c := pSatKeygen_tight_qw_and_static_kg S ℓ qep b qStart qs w n hwWin hℓ hS hq192
  have hRel := kg_reloc_and_lens_le c hWC hStatic.hNodes hStatic.hU hStatic.hM
  have hLay := kg_req_and_layout c hStatic.hNodes
  have hHmB : c.Hm + cliNatTSS ℓ ≤ c.ramT - qStart :=
    kg_Hm_add_tSS_le c hStatic.cIEq hStatic.cFEq hStatic.hcI24 hStatic.hcF4 rfl
      (hop1Keygen_split_cost_le_two_stepCostMin S ℓ b qStart c.qDR)
  have hFitsNIO : Fits w c.nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  have hwB : 23 * w + 30 ≤ 128 * 35 := by
    have := hwWin.2
    omega
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := c.J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) c.qcSpec.A hwWin.1 rfl
  have hQcCanOnly := cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
    (hop1DomPred S ℓ w c.nIO c.hw0) (hop1OnlyBhQBufOK S ℓ c.nIO) (fun _ _ _ h => h)
  have hQcOkHT := cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)
  have hBudOf : ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      c.rc.step.tPre + (35 * costAtS c.P_sat.handle ρ +
        exactX c.qcSpec.A c.E c.EC c.P_sat.handle ρ) + c.rc.step.tSuf + 1 ≤ c.fs gq := fun m s gq hR hlen => by
    rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
    all_goals
      dsimp only [KgCtx.fs]
      rw [hk]
    · exact hKind0 m s gq hR hk hlen
    · exact hKind1 s gq hk hlen
  have hStepB := fun m rem snap s gq hm hpos hrem hInv hR hlen =>
    kg_handle_bundle c hFitsRam Reach hStatic.hOps.2.1 hStatic.hU.handle hHmB hwB hFitsNIO hLay.2.2.2.2.1
      hStatic.hTotH hStatic.hXbS hpos hrem hInv hlen (hReachS m s hm hR gq hlen) (hFitsS m s gq hm hR hlen)
      (hQDomS (m + 1) s gq hR hlen) (hRespBits (m + 1) s gq hR hlen) (hRespAns (m + 1) s gq hR hlen)
      (hBudOf (m + 1) s gq hR hlen)
  have hHmAdd : ∀ k ≤ 23, c.Hm + k ≤ c.ramT - qStart := fun _ _ =>
    (Nat.add_le_add_left (by
      unfold cliNatTSS
      omega) c.Hm).trans hHmB
  have hW_S : ∀ k ≤ 23, NatWidthAt w c.Hm k := fun k hk =>
    ⟨c.hw0, fits_mono hFitsRam ((hHmAdd k hk).trans (Nat.sub_le _ _))⟩
  have hOkHT := fun {Γ t} (pc : PhaseCode) (cm : Comp (atomicPureOps ℓ X25519Pt) c.J Γ t)
      {xB} (hXb : CompXB c.qcSpec.A c.E c.EC cm xB) hOp hQu (hroom : compReq c.E c.EC cm ≤ pc.room) =>
    compilePhase_compOKGHT_of_genOKCHT pc
      (compileComp_hop1_okOnHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w c.hw0) c.qcSpec.A c.qcSpec.qc
        hQcOkHT hXb hOp hQu) hroom
  have hHp0 : hp2Kind (compNatHB c.nIO) c.Δ_init c.kFuel0 (hop1KFuel1 c.nIO) 0 0 = compNatHB c.nIO + c.Δ_init ∧
      hp2Kind (compNatHB c.nIO) c.Δ_init c.kFuel0 (hop1KFuel1 c.nIO) 0 0 ≤ c.Hm :=
    ⟨hp2Kind_zero _ _ _ _, (hp2Kind_mono (Nat.zero_le _) (Nat.zero_le _)).trans (Nat.le_add_right _ _)⟩
  have hDsI := desSerOK_congr_pc_prog c.P_sat.init (sEnc_eq_aEnc ℓ X25519Pt).symm rfl
    (compInitPC_desSerOK_at c.hw0 RAMMacros.none (compNatFB c.nIO) (compNatHB c.nIO) 3 _ _ c.Hm 50000
      (compLen c.E c.EC c.P_sat.init) (35 * c.P_sat.init.cost + 50000) (w + 25) 10 _
      (hStatic.hTotI.1 c.rc.init.offs c.rc.init.dst c.rc.init.pre.length) c.ws.cIn c.ws.cAIn rfl rfl
      (hW_S 10 (by decide)) hLay.2.2.2.1 (by simpa only [Nat.sub_self] using hHp0.1.ge)
      (by simpa only [Nat.sub_self] using hHp0.2) le_rfl le_rfl)
  have hCanI := concreteCompileComp_canonOn_on c.E c.sc c.qcSpec.qc hExtOn hSampOK hQcCanOnly
    (le_refl 35) hwB hStatic.hXbI hStatic.hOps.1 hStatic.hU.init
  have hTchI_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ))
        (ramRunPhase (spec := wireSpec c.J) w RAMMacros.none pI1 tI1 (RAMSnapshot.empty numRegs) (BitCodec.encode ())) →
      ∀ a ∈ c_end.touched, a < c.ramT - qStart := by
    obtain ⟨hlBI, _, htimeI, hokI⟩ := hOkHT c.rc.init c.P_sat.init hStatic.hXbI hStatic.hOps.1 hStatic.hU.init
      (Nat.le_add_left _ 3)
    exact touched_where_congr_pc_prog c.P_sat.init rfl
      (compInitPC_touched_where_at (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)) c.hw0 RAMMacros.none
        c.qcSpec.A (compNatFB c.nIO) (compNatHB c.nIO) 3 _
        (hp2Kind (compNatHB c.nIO) c.Δ_init c.kFuel0 (hop1KFuel1 c.nIO) 0 0) c.Hm 50000
        (compLen c.E c.EC c.P_sat.init) (35 * c.P_sat.init.cost + 50000) (w + 25) 10 (hHmAdd 10 (by decide))
        _ hlBI c.P_sat.init (hW_S 10 (by decide)) hLay.2.2.2.1 hHp0.1.ge hHp0.2 le_rfl le_rfl
        (BitCodec.encode ()) rfl (le_trans (htimeI (.cons () .nil)) (Nat.add_le_add_left hXbILe _))
        (compFitsW_congr_enc c.P_sat.init (sEnc_eq_aEnc ℓ X25519Pt) hFitsI) hokI tI1)
  have hCanF := concreteCompileComp_canonOn_on c.E c.sc c.qcSpec.qc hExtOn hSampOK hQcCanOnly
    (le_refl 35) hwB hStatic.hXbF hStatic.hOps.2.2 hStatic.hU.finish
  have hFinB : ∀ m rem snap s (bOut : Bool), m ≤ c.qTot → (∀ k, rem k ≤ c.counts k) →
      c.InvN m rem snap s → Reach m s →
      DesSerOKG c.J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) c.qcSpec.A c.rc.fin
        pF1 (compLen c.E c.EC c.P_sat.finish) (35 * c.P_sat.finish.cost + c.rc.fin.xMax) snap
        (c.ws.cAOut.encode bOut) c.P_sat.finish (.cons s (.cons bOut .nil)) id
        (fun p o => c.ws.cOut.decodeOut p.1 = o) ∧
      ((∀ a ∈ snap.touched, a < c.ramT - qStart) →
        RAMPhaseHaltsStepAt c.W w pF1 tF1 0 c.ramT c.ansW
          (fun touched => ∀ a ∈ touched, a < c.ramT - qStart)
          (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
          snap (BitCodec.encode bOut) ∧
        RAMPhaseCanonQueriesWhere c.W w (hop1OnlyBhQBufOK S ℓ c.nIO) pF1 tF1 c.ansW snap (BitCodec.encode bOut)) := by
    intro m rem snap s bOut hm hremLe hInv hReach
    have hHpFin : c.hp rem + c.Δ_fin ≤ c.Hm :=
      Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) c.Δ_fin
    have hinB : InOK w (compNatHB c.nIO) (c.ws.cAOut.encode bOut) := compNat_inOK c.hw0 hFitsNIO
      ((le_of_eq (by
        cases bOut
        all_goals rfl)).trans
        ((by norm_num : 1 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound ℓ qep n)))
    have hDsF := desSerOKG_congr_pc_prog c.P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm rfl
      (compFinishPC_desSerOKG_at c.hw0 RAMMacros.none c.qcSpec.A (compNatFB c.nIO) (compNatHB c.nIO) 3 _ _ c.Hm 5000
        (compLen c.E c.EC c.P_sat.finish) (35 * c.P_sat.finish.cost + 5000) (w + 50) 23 _
        (hStatic.hTotF.1 c.rc.fin.offs c.rc.fin.dst c.rc.fin.pre.length) c.P_sat.finish c.ws.cAOut c.ws.cOut rfl rfl
        (hW_S 23 le_rfl) hLay.2.2.2.2.2 hHpFin le_rfl le_rfl hInv hinB)
    refine ⟨hDsF, fun hsnapTch => ?_⟩
    obtain ⟨hlBF, _, htimeF, hokF⟩ := hOkHT c.rc.fin c.P_sat.finish hStatic.hXbF hStatic.hOps.2.2 hStatic.hU.finish
      (Nat.le_add_left _ 3)
    have hFitsF_s := hFitsF m s bOut hm hReach
    have hTchF_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ))
          (ramRunPhase (spec := wireSpec c.J) w RAMMacros.none pF1 tF1 snap (BitCodec.encode bOut)) →
        ∀ a ∈ c_end.touched, a < c.ramT - qStart :=
      touched_where_congr_pc_prog c.P_sat.finish rfl
        (compFinishPC_touched_where_at (ShortAnsAt (wireSpec c.J) (c.ansW ∘ c.eW.toQ)) c.hw0 RAMMacros.none
          c.qcSpec.A (compNatFB c.nIO) (compNatHB c.nIO) 3 (3 + compReq c.E c.EC c.P_sat.finish) (c.hp rem)
          c.Hm 5000 (compLen c.E c.EC c.P_sat.finish) (35 * c.P_sat.finish.cost + 5000) (w + 50) 23
          (hHmAdd 23 le_rfl) _ hlBF c.P_sat.finish (hW_S 23 le_rfl) hLay.2.2.2.2.2 hHpFin le_rfl le_rfl snap
          hsnapTch hInv (BitCodec.encode bOut) rfl hinB
          (le_trans (htimeF (.cons s (.cons bOut .nil))) (Nat.add_le_add_left (hXbFLe s bOut) _))
          (compFitsW_congr_enc c.P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt) hFitsF_s) hokF tF1)
    exact ⟨kg_haltsStepAt_of_desSerOKG c c.rc.fin c.P_sat.finish hStatic.hTotF (Nat.le_add_left _ 3)
        (35 * c.P_sat.finish.cost + c.rc.fin.xMax) tF1 snap (BitCodec.encode bOut) (.cons s (.cons bOut .nil))
        (Nat.add_le_add_left (hXbFLe s bOut) _) le_rfl id (fun p o => p.1 = BitCodec.encode o) hFitsF_s
        (desSerOKG_congr_pc_prog c.P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm rfl
          (desSerOKG_of_V (natDesSerOK_finishVR_at c.hw0 RAMMacros.none (aEnc ℓ X25519Pt) (compNatFB c.nIO)
            (compNatHB c.nIO) 3 c.rc.fin.room (c.hp rem) c.Hm 5000 (compLen c.E c.EC c.P_sat.finish)
            (35 * c.P_sat.finish.cost + 5000) (w + 50) 23 (boolLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial rfl
            (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []) _ hlBF (fun bs' o => bs' = BitCodec.encode o)
            (fun _ => True) _ (fun _ _ => trivial) (hW_S 23 le_rfl) hLay.2.2.2.2.2 hHpFin
            (fun o _ => by rw [boolSerA_time]) (fun o _ => boolSerA_bits w [] o) snap s hInv _ hinB
            (boolLayA_layEnc bOut).symm (boolLayA_layOK bOut) trivial (by
              have hbs1 : (BitCodec.encode bOut).length = 1 := by
                cases bOut
                all_goals rfl
              have hcw : c.w = w := rfl
              rw [hbs1]
              simp [boolLayA, ndesSlopeTD, laySlope, layConst]
              omega))))
        hTchF_wire
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
        (fun out _ v _ hRel => ⟨v, [], by
          change out = BitCodec.encode v at hRel
          rw [hRel]
          cases v
          all_goals rfl⟩),
      ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso c.eW c.ansW w (@sEnc (atomicSig ℓ X25519Pt) _)
        c.qcSpec.A (hop1DomPred S ℓ w c.nIO c.hw0) (hop1OnlyBhQBufOK S ℓ c.nIO) c.rc.fin c.P_sat.finish hCanF
        (Nat.le_add_left _ 3) (35 * c.P_sat.finish.cost + c.rc.fin.xMax) tF1 snap (BitCodec.encode bOut)
        (.cons s (.cons bOut .nil)) (Nat.add_le_add_left (hXbFLe s bOut) _) id
        (fun p o => c.ws.cOut.decodeOut p.1 = o) hFitsF_s (hQDomF s bOut) hDsF⟩
  have hGen := gen_of_concreteOn_ops c.E c.sc c.qcSpec.qc (@hop1ActiveTag S ℓ w c.hw0) c.P_sat
    hExtOn hSampOK c.qcSpec.qc_ok hStatic.hOps hStatic.hU (le_refl 35) hwB
  have genStep := concreteCompileComp_okAtOn_on c.E c.sc c.qcSpec.qc (@hop1ActiveTag S ℓ w c.hw0)
    hExtOn hSampOK c.qcSpec.qc_ok (le_refl 35) hwB hStatic.hXbS hStatic.hOps.2.1 hStatic.hU.handle
  { pI1 := pI1
    pH1 := pH1
    pF1 := pF1
    tI1 := tI1
    tS1 := tS1
    tF1 := tF1
    InvN := c.InvN
    hReloc := hRel.1
    hLI := hRel.2.1
    hLH := hRel.2.2.1
    hLF := hRel.2.2.2
    hHandleLast := by
      rw [show pH1 = phaseProg c.rc.step _ from rfl, phaseProg, ← List.append_assoc, List.length_append,
        List.length_singleton, Nat.add_sub_cancel, List.getElem?_append_right le_rfl, Nat.sub_self]
      exact ⟨Nat.succ_pos _, rfl⟩
    hTStepGe := by
      change c.kFuel0 + hop1KFuel1 c.nIO ≤
        c.rc.step.tPre + (35 * c.P_sat.handle.cost + (c.kFuel0 + hop1KFuel1 c.nIO)) + c.rc.step.tSuf + 1
      omega
    hFixFuel := kg_fixFuel_le c hStatic.cIEq hStatic.cFEq
    hInvLowMem := fun {_ rem _ _ _} gq hrem _ ⟨hLo, hHi, _, hRepr⟩ hRegs hMemHi =>
      have hSubLe : ∀ k : Fin 2, c.counts k - rem k ≤
          c.counts k - Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) k := fun k => by
        by_cases hk : bhQueryKind gq = k
        · subst hk
          rw [Function.update_self]
          exact Nat.sub_le_sub_left (Nat.sub_le _ _) _
        · rw [Function.update_of_ne (Ne.symm hk)]
      ⟨hRegs ▸ hLo, le_trans (hRegs ▸ hHi) (hp2Kind_mono (hSubLe 0) (hSubLe 1)),
        le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _),
        hRegs ▸ Repr_stable w (aEnc ℓ X25519Pt) (fun a ha _ => hMemHi a ha) _ _ _ hRepr⟩
    hInitHaltsLt := ⟨kg_haltsStepAt_of_desSerOKG c c.rc.init c.P_sat.init hStatic.hTotI
        (Nat.le_add_left _ 3) (35 * c.P_sat.init.cost + c.rc.init.xMax) tI1 (RAMSnapshot.empty numRegs)
        (BitCodec.encode ()) (.cons () .nil) (Nat.add_le_add_left hXbILe _) le_rfl id
        (fun p q => c.ws.cAIn.decodeOut p.1 = q.1 ∧ c.InvN c.qTot c.counts p.2 q.2)
        hFitsI (desSerOKG_of_desSerOK hDsI) hTchI_wire
        (fun _ snap₀ => ∃ s₀, c.InvN c.qTot c.counts snap₀ s₀ ∧ Reach c.qTot s₀)
        (fun _ _ v hv hRel => ⟨v.2, hRel.2, hReachI v hv⟩),
      ramPhaseCanonQueriesWhere_of_desSerOK_wireIso c.eW c.ansW w (@sEnc (atomicSig ℓ X25519Pt) _)
        c.qcSpec.A (hop1DomPred S ℓ w c.nIO c.hw0) (hop1OnlyBhQBufOK S ℓ c.nIO) c.rc.init c.P_sat.init hCanI
        (Nat.le_add_left _ 3) (35 * c.P_sat.init.cost + c.rc.init.xMax) tI1 (RAMSnapshot.empty numRegs)
        (BitCodec.encode ()) (.cons () .nil) (Nat.add_le_add_left hXbILe _) id
        (fun p q => c.ws.cAIn.decodeOut p.1 = q.1 ∧ c.InvN c.qTot c.counts p.2 q.2) hFitsI hQDomI hDsI⟩
    hHandleHaltsLt := fun m rem snap s gq hm hpos hrem hTch hI hR hlen =>
      (hStepB m rem snap s gq hm hpos hrem hI hR hlen).2.1 hTch
    hHandleHaltLast := fun m rem snap s gq hm hpos hrem hI hR hlen =>
      (hStepB m rem snap s gq hm hpos hrem hI hR hlen).2.2
    hFinHaltsLt := fun m rem snap s bOut hm hrem hTch hI hR =>
      (hFinB m rem snap s bOut hm hrem hI hR).2 hTch
    hInitOK := by
      rw [← sEnc_eq_aEnc ℓ X25519Pt]
      exact phaseOK_of_genOKC (hGen.init hStatic.hXbI) c.rc.init (Nat.le_add_left _ 3) _ _ _ hXbILe _ _ hDsI hFitsI
    hStepOK := fun m rem gq snap s hm hpos hrem hgq hI hR => by
      have hds := (hStepB m rem snap s gq hm hpos hrem hI hR hgq).1
      rw [← sEnc_eq_aEnc ℓ X25519Pt]
      exact phaseOKG_mono_rel (fun _ _ h => ⟨h.2.1, h.2.2.2⟩)
        (phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) c.qcSpec.A _
          ((hBudOf (m + 1) s gq hR hgq).trans (kg_fs_le_tH c gq)) _ _ _ _ _ _
          (phaseOKG_of_genOKCF genStep c.rc.step (Nat.le_add_left _ 3) snap (c.ws.game.encQ gq)
            _ _ le_rfl id _ hds (hFitsS m s gq hm hR hgq)))
    hFinOK := fun m rem snap s bOut hm hrem hI hR => by
      rw [← sEnc_eq_aEnc ℓ X25519Pt]
      exact phaseOKG_of_genOKC (hGen.finish hStatic.hXbF) c.rc.fin (Nat.le_add_left _ 3) _ _ _
        (hXbFLe s bOut) _ _ (hFinB m rem snap s bOut hm hrem hI hR).1 (hFitsF m s bOut hm hR) }

/-- **Concrete Stage-1 flat-link bundle for `cliAdapterHop1KeygenProg` (`P05d`)**, discharging all
`Hop1PureLift` + tight `N = 2 ^ 27` compilation / relocation (`≤ 162M` bits, `init ≤ 340`,
`handle ≤ 155,267`, `finish ≤ 114`) + time-budget + `deqOnAnsPred` obligations and taking only the
`Hop1PureReach` (`P05b`) and `Hop1PureWireStep` (`P05c`) witnesses as arguments so `P05b`/`P05c`/`P05d`
build in parallel above `Hop1PureLift`. -/
theorem hop1Keygen_flatStage1_bundle_of_reach_wire (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    (Reach : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop)
    (hXbILe :
      exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil) ≤ 50000)
    (hXbFLe :
      ∀ s bOut, exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
        (.cons s (.cons bOut .nil)) ≤ 5000)
    (hReachI :
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil)),
        Reach (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) v.2)
    (hReachS :
      ∀ m s, m < b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach (m + 1) s →
        ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
          ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
              (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
              (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
                (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
            Reach m v.2)
    (hFitsI :
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil))
    (hFitsS :
      ∀ m s (gq : (BhCliGA S ℓ).Domain),
        m < b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach (m + 1) s →
        (BitCodec.encode gq).length ≤ n →
        compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))
    (hFitsF :
      ∀ m s bOut, m ≤ b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach m s →
        compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
          (.cons s (.cons bOut .nil)))
    (hQDomI :
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil)))
    (hQDomS :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
          (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))))
    (hQDomF :
      ∀ s bOut, WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
          (.cons s (.cons bOut .nil))))
    (hRespBits :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
            (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
            (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
            18 * ℓ + 2 ^ 26 + 2 ^ 23)
    (hRespAns :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
            (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
            (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
            cliGameAnsBudget S ℓ qep gq)
    (hKind0 :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → bhQueryKind gq = 0 →
        (BitCodec.encode gq).length ≤ n →
        let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
        (bhQueryTD w n + 5) +
          (35 * costAtS (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ +
            exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
              (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
                (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
              (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
          hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n))
    (hKind1 :
      ∀ s (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 →
        (BitCodec.encode gq).length ≤ n →
        let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
        (bhQueryTD w n + 5) +
          (35 * costAtS (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ +
            exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
              (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
                (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
              (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
          hop1KFuel1 (sessionIOBound ℓ qep n)) :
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
    ∃ (R₁ : OracleRAMTransducer) (S_mem : ℕ) (stepMax : Fin 2 → ℕ),
      R₁.r ≤ 256 ∧
      relocTransducer1BitsTight R₁ ≤ 162000000 ∧
      R₁.initP.length ≤ 340 ∧
      R₁.handleP.length ≤ 155267 ∧
      R₁.finishP.length ≤ 114 ∧
      R₁.tInit + (∑ k : Fin 2, counts k * stepMax k) + R₁.tFin ≤ ramTime c1_exec qTot nIO ∧
      (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤
          R₁.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n) ∧
      (∀ k : Fin 2, R₁.tStepK.getD k.val 0 + ramKindIO w n ≤ stepMax k) ∧
      (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤ stepMax (bhQueryKind gq)) ∧
      (∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop),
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
            snap (BitCodec.encode bOut))) ∧
      ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
        CliGameAdversaryPerInstanceBounded A b qStart qs →
        AllQueriesFit n (cliGameAdversaryReassoc A) →
        ∀ (X : UnreachedPqxdhPrimitives),
          CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
          let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
          deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (cliDslBA_hop1Keygen S ℓ b qStart A)
            (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
              (R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  intro qDR qTot nIO c1_exec counts W ansW ws memOK
  let c := kgCtxOf S ℓ qep b qStart qs w n hwWin hℓ
  have B := hop1Keygen_hndlBase_bundle_of_reach_wire S ℓ qep b qStart qs w n hwWin hS hℓ hW Reach
    hXbILe hXbFLe hReachI hReachS hFitsI hFitsS hFitsF hQDomI hQDomS hQDomF hRespBits hRespAns hKind0 hKind1
  let R₁ : OracleRAMTransducer :=
    { r := numRegs, initP := B.pI1, handleP := B.pH1, finishP := B.pF1,
      tInit := B.tI1, tStep := B.tS1, tFin := B.tF1, tStepK := [hop1KeygenKFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO] }
  let stepMax : Fin 2 → ℕ := ![hop1KeygenKFuel0 S ℓ b qStart nIO + ramKindIO w nIO, hop1KFuel1 nIO + ramKindIO w nIO]
  have hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  have hTimeLe := (hop1Keygen_stepMax_and_time_bounds S ℓ qep b qStart qDR w n hwWin.1 { R₁ with tStepK := [] }
    B.hFixFuel).1
  obtain ⟨hSF1, hSF2, hSF3⟩ := stepFuel_bounds_of_twoKind_kg c R₁ rfl
  let memOKLt : Finset ℕ → Prop := fun t => ∀ a ∈ t, a < ramTime c1_exec qTot nIO - qStart
  have hMemWeaken : ∀ t, memOKLt t → memOK t := fun _ h a ha => lt_of_lt_of_le (h a ha) (Nat.sub_le _ _)
  let InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop :=
    fun m rem snap => m ≤ qTot ∧ (∀ k, rem k ≤ counts k) ∧ memOKLt snap.touched ∧
      ∃ s, B.InvN m rem snap s ∧ Reach m s
  refine ⟨R₁, ramTime c1_exec qTot nIO, stepMax, show numRegs ≤ 256 by decide,
    B.hReloc, B.hLI, B.hLH, B.hLF, hTimeLe, hSF1, hSF2, hSF3, ⟨InvL, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨ramPhaseHaltsStepAt_mono_mem_kg hMemWeaken
        (fun _ _ hm hp => ⟨le_rfl, fun _ => le_rfl, hm, hp⟩) B.hInitHaltsLt.1, B.hInitHaltsLt.2⟩
  · rintro m rem snap gq ⟨hqLe, hrem, hTch, s, hI, hR⟩ hpos hlen
    obtain ⟨hSH, hCH⟩ := B.hHandleHaltsLt m rem snap s gq (Nat.lt_of_succ_le hqLe) hpos hrem hTch hI hR hlen
    exact ⟨ramPhaseHaltsStepAt_mono_mem_kg hMemWeaken
        (fun _ _ hm h => ⟨h.1, h.2.1, Nat.le_of_succ_le hqLe, kg_rem_update_le (bhQueryKind gq) hrem, hm, h.2.2⟩) hSH,
      hCH⟩
  · rintro m rem snap bOut ⟨hqLe, hrem, hTch, s, hI, hR⟩
    obtain ⟨hFH, hCF⟩ := B.hFinHaltsLt m rem snap s bOut hqLe hrem hTch hI hR
    exact ⟨ramPhaseHaltsStepAt_mono_mem_kg hMemWeaken (fun _ _ _ hp => hp) hFH, hCF⟩
  · intro A hA hFitA X hP
    obtain ⟨hQTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA
    have hK := kg_evalKernel_eq_twoKind B hReachI hReachS (fun _ => cliGameAdversaryReassoc A)
      (fun _ => by
        convert hQTotA using 2
        rename_i q
        rcases q with _ | _
        all_goals rfl)
      (fun _ => hKindA) (fun _ => allGameQueries_of_allQueriesFit hFitA)
    let honestW' := fun (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) a =>
      hop1HonestW w S ℓ q a ∧ ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) c.ansW q a
    have hImplBridge : c.eW.impl = wireBridge c.J := QueryImpl.ext fun q => by
      have hbc := adapterBridgeCompatJR S ℓ w c.hw0 q
      dsimp only [ws, adapterWire] at hbc
      rwa [simulateQ_unifBridge_id] at hbc
    have hAnsOpt : AnswersInOpt (liftImpl (restrictHonest honestW') ∘ₛ wireBridge c.J) c.qcSpec.A := by
      rw [show liftImpl (restrictHonest honestW') ∘ₛ wireBridge c.J = liftImpl (restrictHonest honestW' ∘ₛ c.eW.impl) by
        rw [← hImplBridge]
        exact QueryImpl.ext fun q => simulateQ_liftImpl (restrictHonest honestW') (c.eW.impl q)]
      exact answersInOpt_liftImpl _ c.qcSpec.A
        (answersIn_restrictHonest_comp c.eW honestW' c.qcSpec.A fun g x a ha => c.qcSpec.honest_to_A g x a ha.1)
    have hOptEq := transducer_eval_eq_opt_of_kernel c.P_sat R₁ w RAMMacros.none
      (ws.withBridge (wireBridgeT c.J)) (wireBridgeT_toQueryImpl c.J) c.qcSpec.A
      (fun _ => cliGameAdversaryReassoc A) () qTot hK (liftImpl (restrictHonest honestW')) hAnsOpt
    have hEvalEq :
        R₁.eval w RAMMacros.none (ws.withBridge (wireBridgeT c.J)) (fun _ => cliGameAdversaryReassoc A) () qTot =
        R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot := by
      rw [← eval_transport c.eW R₁ w RAMMacros.none ws (wireBridgeT c.J) (fun _ => cliGameAdversaryReassoc A) () qTot
        fun q => by rw [adapterBridgeCompatJR S ℓ w c.hw0 q, wireBridgeT_toQueryImpl]]
      exact simulateQ_unifBridge_id _ _
    rw [hEvalEq, simulateQ_liftImpl, simulateQ_liftImpl] at hOptEq
    exact (deqOnAnsPred_cliDslBA_hop1Keygen_pureSat S ℓ b c.hw0 hWC.1 _ A (bhGoodAns w S ℓ)).trans
      (deqOnAnsPred.of_eqOnAnsPred (eqOnAnsPred_simMPrimAdv_of_restrictHonest S ℓ (modelPrims X realPEParams) hP
        (modelPrims_spqrOutBounded X realPEParams) (optionT_lift_inj false hOptEq).symm))

end

end ConcreteKeygenStage1

end

end Computational.Proofs.LibsignalCli.Keygen.Hop1TightCompile
