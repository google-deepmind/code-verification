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
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.CliAdapterTblByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBeConvOps
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineConvOps
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.WireTransport
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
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
   the 14 additional `AtomicPureOp`s used by `Hop1FixA` (`pbytesToBytes`, `bytesToPbytes`,
   `bytesWiden`, `pu32ToU32`, `u32ToPu32`, `u32Add`, `u32Sub`, `u8ToNat`, `u32BeBytes`,
   `bv256ToBytes32`, `spqrParsePreamble`, `bytesTakeK`, `bytesDrop`, `bytesCat`, `bytesLit`).
2. **§2. `.sample`-Aware Tight Lengths, `N = 2 ^ 27` Wide-Bit Bounds, & Static Evaluation**:
   generalizes `tightCompLen` and `compileComp_genW_op` to allow `.sample` nodes (`+75` instrs,
   `+29,250` wide bits at `N = 2 ^ 27`), proving tight length, `descBits`, and `relocTransducer1BitsTight`
   bounds on `cliAdapterHop1KeygenProg` (`init ≤ 500`, `handle ≤ 159,000`, `finish ≤ 200`,
   `totPhaseLen ≤ 160,000`, `relocTransducer1BitsTight ≤ 160,000,000 ≤ 206,000,000`).
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1TightCompile

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameWireCodec OracleRAMTransducer RAMCfg
  RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot
  RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec WireCodec ansBudgetSum evalRAMPhase
  natFieldBits nativeWire ramInstrBits ramKindIO ramProgramBits ramQueryIOK ramRunHaltsAt
  ramRunPhase ramTime ramTime0 ramTimeK runnerIOK runRAMHandleLoop stepFuel)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.SignalSession (realPEParams stdinCapBytes)
open CryptoVerification.E2E (BHDRCtlQuery CliGameAdversary CliGameAdversaryPerInstanceBounded
  UnreachedPqxdhPrimitives bhCtlUnStart bhKindCounts bhQueryKind cliGameAdversaryReassoc
  cliGameSmSpec e2eBhAdapterCodec e2eBhAdapterIface modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  cliGameAnsBudget cliModelPrimsA mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.Costed (e2eAdapterIface e2eAdapterOps e2eSig)
open CryptoVerification.E2E.RAM (BhCliG BhG adapterWire cliBhGame)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty
  atomicAdapterOps atomicPureOps atomicSig bits)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (IfaceHom OpsHom adapterIfaceHom adapterOpsHom
  castComp castCompCtx castExpr mapComp mapCostedReduction mapExpr ιPureOp)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (opkOkPredExpr sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (byte1ToNatE capOkBytesExpr cliQuery
  initRegIdExpr isEmptyBytesExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterNoneSmRespExpr adapterPureOp)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (bv256LowU32Expr byteAt32ToNatExpr
  clampScalar25519Expr cliAdapterChArmKeygen cliAdapterDlArmKeygen cliAdapterHop1KeygenAtomic
  cliAdapterHop1KeygenHandle cliAdapterHop1KeygenHandle_queries_eq_one cliAdapterHop1KeygenProg
  cliAdapterIjArmKeygen cliAdapterKiOrCtlArmHop1Keygen cliAdapterSmDispatchKeygen
  cliAdapterTrArmKeygen cliAliceUpdateStateKeygenExpr cliBobUpdateStateKeygenExpr
  cliDslBA_hop1Keygen drvMirrorKeygenTy guardPromoteKeygenExpr isUninitGenOpkExpr natToByte1Expr
  shiftBundleDownExpr shiftBundleUpExpr shiftHdrDownExpr shiftHdrUpExpr shiftPu32DownExpr
  shiftPu32UpExpr sidInitPrinExpr stepBaseMirrorKeygenNonInitExpr translateKeyIndQDownExpr
  translateKeyIndRUpExpr)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift (cliAdapterHop1KeygenPureSat
  cliAdapterHop1KeygenPureSat_exact_metrics cliAdapterHop1KeygenPureSat_queriesIn_active
  cliAdapterHop1KeygenPureSat_static_bounds compOps_cliAdapterHop1KeygenProg
  deqOnAnsPred_cliDslBA_hop1Keygen_pureSat fullLiftC_queries_of_simple hop1KeygenKFuel0
  hop1Keygen_split_cost_le_two_stepCostMin hop1Keygen_stepMax_and_time_bounds
  pSatKeygen_finish_eq_fullLiftC pSatKeygen_handle_eq_fullLiftC pSatKeygen_init_eq_fullLiftC
  redOps_isInl_cliAdapterHop1KeygenAtomic simpleCompWithSamp_cliAdapterHop1KeygenProg
  simpleCompWithSamp_fullLiftC simpleCompWithSamp_totalGenOKCF)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl RestQ TEmbed liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteCompileComp_canonOn_on
  concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonCF WireQDom
  asmCompileComp_canonAtOn_on ramPhaseCanonQueriesWhere_mono
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes fmax
  wideBits wideBits_le wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW SmallF SmallP genW_let offs_cons
  sp_copyFin wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps compOpW
  compileExpr_genW_op exprOpW genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (consumeFirstMLen_le)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compBlobEqTbl compLitAllTbl compLitK
  compMFTbl compMFTbl0 compMFTbl0_bnd compMFTblX compSz compSz_bytes_ge)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  compilePhase_length phaseFuel phaseProg phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInOpt DesSerOKG
  PhaseOKG answersInOpt_liftImpl compileRedB desSerOKG_of_desSerOK phaseOKG_coup
  phaseOKG_of_genOKC transducer_eval_eq_opt_of_kernel)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono natFieldBits_two_pow)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW SampCode SampL SampR SampW
  anyMLen asmExtCodeC compReq_concreteExtCodeC_le_nodes concreteCompMapCfmCode concreteExtCodeC
  concreteExtCodeC_extWC findMLen)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (atomicBeConvTbl atomicBeConvTbl_bnd16)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (atomicBytesTbl atomicBytesTbl_bnd capK
  genW_cat genW_cons genW_drop genW_take genW_takeN)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (atomicConvTbl atomicConvTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble (atomicSpqrPreambleTbl
  atomicSpqrPreambleTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl atomicWordTbl_genW
  atomicWordTbl_len_le)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicScalarTbl
  atomicScalarTbl_genW atomicScalarTbl_len_le)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireBridge wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (bits_capK_le_w ramProgramBits16_le)
open Computational.Proofs.WordRAM.Compile.Prims (storeSlot)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  runRAMHandleLoop_inl runRAMHandleLoop_inr runRAMHandleLoop_pure simulateQ_liftImpl
  wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
  ramRunHaltsAt_mono_post)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_R
  atomicSampCodeR_W atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalGenOKCF compFinishPC_desSerOKG_at
  compFinishPC_touched_where_at compInitPC_desSerOK_at compInitPC_touched_where_at
  desSerOKG_totalGenOKCF_halts_wireIso)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (Hop1WidthCore cliNatTSS
  hop1ActiveAns_finite hop1DomPred hop1KindMatchDomPred hop1WidthCore_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseWitness Hop1StepRelCanon
  adapterBridgeCompatJR adapterCompileIfaceR adapterSampCodeR adapterWireIsoR e2eBhAdapterCodecSat
  e2eBhAdapterIfaceR hop1ActiveTag hop1EMF hop1EMF_extBounds_193 hop1EMF_extOKOn hop1ExtraTbl
  hop1KFuel1 hop1OnlyBhQBufOK hop1PureOpOK pureAdapterRedOf withAdapterCodecSat)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhGoodAns
  eqOnAnsPred_simMPrimAdv_of_restrictHonest hop1HonestW isQueryBoundP_cliGameAdversaryReassoc_counts)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodeTotal
  cliHop1QueryCodeTotal_canonOn_inst cliHop1QueryCodeTotal_okOnHT_inst
  cliHop1QueryCodeTotal_totalOn_inst cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc (cliHop1QueryCodeTotal_lQ_eq
  cliHop1QueryCodeTotal_queryW_27 e2eTagL hop1E2ETagLen hop1EMF_extWOp_27 hop1EMF_opLen_le
  hop1OpLen hop1OpW hop1TagLen tightExprLen)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (cliHandlePC
  cliHandlePC_touched_where_at cliHandle_dsStep_strong_at cliRespPairSer cliRespPairSer_tS_le
  compileComp_hop1_okAt_onOHT compileComp_hop1_okOnHT compilePhase_compOKGHT_of_genOKCFHT
  compilePhase_compOKGHT_of_genOKCHT hop1WireShortAns shortAnsNonemptyAt_hop1_uncond
  touched_wireIso)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (M_id_on M_opk_on M_send_on M_spk_on)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryDesLen bhQueryTD
  bhQueryTD_mono bhRespPairSer_len_le boolLayA boolLayA_layEnc boolLayA_layMaxK boolLayA_layOK
  boolLayA_noList boolLayA_phaseDesLen boolSerA boolSerA_bits boolSerA_time compFinishPC
  compHandlePC compHandlePC_size_wide compInitPC pcCaps_of_bhPhase_wide sp_boolSerA sp_unitSerA
  unitLayA unitLayA_layMaxK unitLayA_noList unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (PlainExt PlainGen QueryCountsOK
  compileComp_concreteExtCodeC_counts plainExt_compFullEMFInst plainExt_loopBase
  plainGen_atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (codeQueryNS keyIndChalSer
  keyIndRespDesCode nwSerCodeS qSeg1S zeroLenGuardBlk)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg isPlainInstr
  plainProg_append plainProg_cons plainProg_counts_zero progHaltCount progHaltCount_append
  progMacroCount progMacroCount_append progQueryCount progQueryCount_append)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (compQW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
  (compLen_concreteExtCodeC_le_nodes_size_on concreteCompileComp_okAtOn_on gen_of_concreteOn_ops)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (answersIn_restrictHonest_comp phaseOKG_mono_rel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNat_inOK compNat_layoutOK_of_req_le two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compBaseMFTbl compFullEMF
  compFullTbl compOpSizeCap compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel phaseOKG_mono stepFuel_cons
  withKindFuels)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natFinishPC_size_wide natInitPC_size_wide
  pcCaps_of_init_wide pcCaps_of_step_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatInvAt NatWidthAt hp2Kind
  hp2Kind_mono hp2Kind_step_nonzero hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.WireTransport (eval_transport)

/-! ## §1. Tight Per-Op Instruction Lengths & `N = 2 ^ 27` Wide-Bit Bounds for Keygen Ops -/

section TightKeygenOpBounds

/-- Tight per-op instruction-length overhead on `hop1EMF ℓ w`, extending `hop1OpLen` with the
15 additional `AtomicPureOp` constructors used in `cliAdapterHop1KeygenProg`. -/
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

/-- Tight per-op wide-bit charge at `N = 2 ^ 27` on `hop1EMF ℓ w`, extending `hop1OpW` with the
15 additional `AtomicPureOp` constructors used in `cliAdapterHop1KeygenProg`. -/
private def hop1KeygenOpW : AtomicPureOp → ℕ
  | .pbytesToBytes _ | .bytesToPbytes _ | .bytesWiden _ _ => 0
  | .pu32ToU32 | .u32ToPu32 | .u32Add | .u32Sub | .u8ToNat => 16
  | .u32BeBytes => 16
  | .bv256ToBytes32 => 88
  | .spqrParsePreamble => 0
  | .bytesTakeK _ _ | .bytesDrop _ | .bytesCat _ _ => 386
  | .bytesLit m v => 10 + 54 * (AtomicPureOp.bytesLit m v).opSize
  | o => hop1OpW o

private theorem hop1Keygen_fullTbl_eq_compMFTbl (ℓ w : ℕ) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ X25519Pt) o)
    (h : compMFTbl ℓ X25519Pt w o = some io) :
    compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io := by
  simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, h]

private theorem hop1Keygen_orL {S₀ : Sig} {O : Ops S₀} {t₁ t₂ : InlineTbl O} {o : O.Op}
    {io : InlineOp O o} (h : t₁ o = some io) : (t₁.orElse t₂) o = some io := by
  simp only [InlineTbl.orElse, h]

private theorem hop1Keygen_orR {S₀ : Sig} {O : Ops S₀} {t₁ t₂ : InlineTbl O} {o : O.Op}
    {io : InlineOp O o} (h1 : t₁ o = none) (h2 : t₂ o = some io) :
    (t₁.orElse t₂) o = some io := by
  simp only [InlineTbl.orElse, h1, h2]

private theorem hop1Keygen_sub_len_and_genW (ℓ w N : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hN511 : 511 ≤ N) (hwN : w ≤ N)
    (hFallbackOp : ∀ o,
      (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1OpLen o) ∧
      (∀ ga la ra La, GenW N ga la ra La →
        GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
          ((hop1EMF ℓ w).opReq o ra) (hop1OpW o + La)))
    (o : AtomicPureOp) :
    (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1KeygenOpLen o) ∧
    (∀ ga la ra La, GenW N ga la ra La →
      GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
        ((hop1EMF ℓ w).opReq o ra) (hop1KeygenOpW o + La)) := by
  have hN15 : 15 ≤ N := by omega
  have hMFTbl0 : ∀ (io : InlineOp (atomicPureOps ℓ X25519Pt) o),
      compMFTbl0 ℓ X25519Pt w o = some io →
      compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io := fun io h =>
    hop1Keygen_fullTbl_eq_compMFTbl ℓ w o io (by simp only [compMFTbl, InlineTbl.orElse, h])
  have hWord : ∀ (hL : 13 ≤ hop1KeygenOpLen o)
      (hSub : ∃ io, atomicWordTbl ℓ X25519Pt w o = some io)
      (h0 : compBlobEqTbl ℓ X25519Pt w o = none),
      (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1KeygenOpLen o) ∧
      (∀ ga la ra La, GenW N ga la ra La →
        GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
          ((hop1EMF ℓ w).opReq o ra) (hop1KeygenOpW o + La)) := by
    intro hL ⟨io, hSub⟩ h0
    have hT0 : compMFTbl0 ℓ X25519Pt w o = some io := by
      simp only [compMFTbl0, atomicL1bTbl, InlineTbl.orElse, h0, hSub]
    dsimp only [hop1EMF, compFullEMF, inlineE,
      Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
    rw [hMFTbl0 io hT0]
    exact ⟨fun la => (atomicWordTbl_len_le ℓ X25519Pt w o io hSub la).trans (by omega),
      fun ga la ra La hA => genW_mono_L
        (atomicWordTbl_genW ℓ X25519Pt w hN15 o io hSub ga la ra La hA) (by omega)⟩
  have hScalar : ∀ (hL : 16 ≤ hop1KeygenOpLen o) (hW : 16 ≤ hop1KeygenOpW o)
      (hSub : ∃ io, atomicScalarTbl ℓ X25519Pt o = some io)
      (h0 : compBlobEqTbl ℓ X25519Pt w o = none)
      (h1 : atomicWordTbl ℓ X25519Pt w o = none),
      (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1KeygenOpLen o) ∧
      (∀ ga la ra La, GenW N ga la ra La →
        GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
          ((hop1EMF ℓ w).opReq o ra) (hop1KeygenOpW o + La)) := by
    intro hL hW ⟨io, hSub⟩ h0 h1
    have hT0 : compMFTbl0 ℓ X25519Pt w o = some io := by
      simp only [compMFTbl0, atomicL1bTbl, InlineTbl.orElse, h0, h1, hSub]
    dsimp only [hop1EMF, compFullEMF, inlineE,
      Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
    rw [hMFTbl0 io hT0]
    exact ⟨fun la => (atomicScalarTbl_len_le ℓ X25519Pt o io hSub la).trans (by omega),
      fun ga la ra La hA => genW_mono_L
        (atomicScalarTbl_genW ℓ X25519Pt hN15 o io hSub ga la ra La hA) (by omega)⟩
  have hTbl0 : ∀ (hL : 48 ≤ hop1KeygenOpLen o) (hW : 16 ≤ hop1KeygenOpW o)
      (hT0 : ∃ io, compMFTbl0 ℓ X25519Pt w o = some io),
      (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1KeygenOpLen o) ∧
      (∀ ga la ra La, GenW N ga la ra La →
        GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
          ((hop1EMF ℓ w).opReq o ra) (hop1KeygenOpW o + La)) := by
    intro hL hW ⟨io, hT0⟩
    dsimp only [hop1EMF, compFullEMF, inlineE,
      Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
    rw [hMFTbl0 io hT0]
    have hb := compMFTbl0_bnd ℓ X25519Pt w hw hN15 hwN
    exact ⟨fun la => (hb.len_le o io hT0 la).trans (by omega),
      fun ga la ra La hA => genW_mono_L (hb.genW o io hT0 ga la ra La hA) (by omega)⟩
  cases o with
  | pbytesToBytes m =>
      exact hWord (by simp [hop1KeygenOpLen]) ⟨_, rfl⟩ rfl
  | bytesToPbytes m =>
      exact hWord (by simp [hop1KeygenOpLen]) ⟨_, rfl⟩ rfl
  | bytesWiden m d =>
      exact hWord (by simp [hop1KeygenOpLen]) ⟨_, rfl⟩ rfl
  | pu32ToU32 =>
      exact hScalar (by simp [hop1KeygenOpLen]) (by simp [hop1KeygenOpW]) ⟨_, rfl⟩ rfl rfl
  | u32ToPu32 =>
      exact hScalar (by simp [hop1KeygenOpLen]) (by simp [hop1KeygenOpW]) ⟨_, rfl⟩ rfl rfl
  | u32Add =>
      exact hTbl0 (by simp [hop1KeygenOpLen]) (by simp [hop1KeygenOpW]) ⟨_, rfl⟩
  | u32Sub =>
      exact hTbl0 (by simp [hop1KeygenOpLen]) (by simp [hop1KeygenOpW]) ⟨_, rfl⟩
  | u8ToNat =>
      exact hTbl0 (by simp [hop1KeygenOpLen]) (by simp [hop1KeygenOpW]) ⟨_, rfl⟩
  | u32BeBytes =>
      cases hSub : atomicBeConvTbl ℓ X25519Pt w .u32BeBytes with
      | none => simp [atomicBeConvTbl] at hSub
      | some io =>
        have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) .u32BeBytes = some io :=
          hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
            (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
              (hop1Keygen_orL (hop1Keygen_orR rfl (hop1Keygen_orR rfl (hop1Keygen_orL hSub)))))
        dsimp only [hop1EMF, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicBeConvTbl_bnd16 ℓ X25519Pt w hN15 (compSz ℓ X25519Pt w)
        exact ⟨fun la => hb.len_le _ _ hSub la,
          fun ga la ra La hA => genW_mono_L (hb.genW _ _ hSub ga la ra La hA)
            (by dsimp only [hop1KeygenOpW]; omega)⟩
  | bv256ToBytes32 =>
      cases hSub : atomicConvTbl ℓ X25519Pt w .bv256ToBytes32 with
      | none => simp [atomicConvTbl] at hSub
      | some io =>
        have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) .bv256ToBytes32 = some io :=
          hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
            (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
              (hop1Keygen_orL (hop1Keygen_orR rfl (hop1Keygen_orL hSub))))
        dsimp only [hop1EMF, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicConvTbl_bnd ℓ X25519Pt w (by omega) hN15 hwN (compSz ℓ X25519Pt w)
        exact ⟨fun la => hb.len_le _ _ hSub la,
          fun ga la ra La hA => genW_mono_L (hb.genW _ _ hSub ga la ra La hA)
            (by dsimp only [hop1KeygenOpW]; omega)⟩
  | spqrParsePreamble =>
      cases hSub : atomicSpqrPreambleTbl ℓ X25519Pt w .spqrParsePreamble with
      | none => simp [atomicSpqrPreambleTbl] at hSub
      | some io =>
        have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) .spqrParsePreamble =
            some io :=
          hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
            (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
              (hop1Keygen_orL (hop1Keygen_orR rfl (hop1Keygen_orR rfl (hop1Keygen_orR rfl
                (hop1Keygen_orR rfl (hop1Keygen_orR rfl (hop1Keygen_orR rfl (hop1Keygen_orR rfl
                  (hop1Keygen_orR rfl (hop1Keygen_orR rfl (hop1Keygen_orL hSub))))))))))))
        dsimp only [hop1EMF, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicSpqrPreambleTbl_bnd0 ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w)
          (fun _ => le_rfl)
        exact ⟨fun la => hb.len_le _ _ hSub la,
          fun ga la ra La hA => genW_mono_L (hb.genW _ _ hSub ga la ra La hA)
            (by dsimp only [hop1KeygenOpW]; omega)⟩
  | bytesTakeK n k =>
      cases hSub : atomicBytesTbl ℓ X25519Pt w (.bytesTakeK n k) with
      | none => simp [atomicBytesTbl] at hSub
      | some io =>
        have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesTakeK n k) =
            some io :=
          hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
            (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
              (hop1Keygen_orR rfl (hop1Keygen_orL hSub)))
        dsimp only [hop1EMF, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicBytesTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w)
          (compSz_bytes_ge ℓ X25519Pt w)
        have hEqIo : io = Computational.Proofs.WordRAM.Compile.InlineBytesOps.takeOp w
            (Computational.Proofs.WordRAM.Compile.InlineBytesOps.bytesTakeKSpec ℓ X25519Pt n k) := by
          simp [atomicBytesTbl] at hSub; exact hSub.symm
        subst hEqIo
        have hbk : bits (capK w (k : ℕ)) ≤ 192 := (bits_capK_le_w (by omega)).trans hw192
        exact ⟨fun la => hb.len_le _ _ hSub la,
          fun ga la ra La hA => genW_mono_L (genW_take hN15 hwN _ ga la ra La hA)
            (by dsimp only [hop1KeygenOpW,
                  Computational.Proofs.WordRAM.Compile.InlineBytesOps.bytesTakeKSpec]; omega)⟩
  | bytesDrop n =>
      cases hSub : atomicBytesTbl ℓ X25519Pt w (.bytesDrop n) with
      | none => simp [atomicBytesTbl] at hSub
      | some io =>
        have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesDrop n) =
            some io :=
          hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
            (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
              (hop1Keygen_orR rfl (hop1Keygen_orL hSub)))
        dsimp only [hop1EMF, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicBytesTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w)
          (compSz_bytes_ge ℓ X25519Pt w)
        have hEqIo : io = Computational.Proofs.WordRAM.Compile.InlineBytesOps.dropOp w
            (Computational.Proofs.WordRAM.Compile.InlineBytesOps.bytesDropSpec ℓ X25519Pt n) := by
          simp [atomicBytesTbl] at hSub; exact hSub.symm
        subst hEqIo
        exact ⟨fun la => hb.len_le _ _ hSub la,
          fun ga la ra La hA => genW_mono_L (genW_drop hN15 hwN ga la ra La hA)
            (by dsimp only [hop1KeygenOpW]; omega)⟩
  | bytesCat m n =>
      cases hSub : atomicBytesTbl ℓ X25519Pt w (.bytesCat m n) with
      | none => simp [atomicBytesTbl] at hSub
      | some io =>
        have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesCat m n) =
            some io :=
          hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
            (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
              (hop1Keygen_orR rfl (hop1Keygen_orL hSub)))
        dsimp only [hop1EMF, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicBytesTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w)
          (compSz_bytes_ge ℓ X25519Pt w)
        have hEqIo : io = Computational.Proofs.WordRAM.Compile.InlineBytesOps.catOp w
            (Computational.Proofs.WordRAM.Compile.InlineBytesOps.bytesCatSpec ℓ X25519Pt m n) := by
          simp [atomicBytesTbl] at hSub; exact hSub.symm
        subst hEqIo
        exact ⟨fun la => hb.len_le _ _ hSub la,
          fun ga la ra La hA => genW_mono_L (genW_cat hN15 hwN ga la ra La hA)
            (by dsimp only [hop1KeygenOpW]; omega)⟩
  | bytesLit m v =>
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      have h0 : compMFTbl0 ℓ X25519Pt w (.bytesLit m v) = none := rfl
      cases h1 : atomicLitTbl ℓ X25519Pt w compLitK (.bytesLit m v) with
      | some io =>
        have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesLit m v) =
            some io :=
          hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
            (hop1Keygen_orL (hop1Keygen_orR h0 (hop1Keygen_orL h1)))
        rw [hFull]
        have hb := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.atomicLitTbl_opSize_bounds
          ℓ X25519Pt w compLitK hw hN15 (.bytesLit m v) io h1
        have hsz : (atomicPureOps ℓ X25519Pt).opSize (.bytesLit m v) =
            (AtomicPureOp.bytesLit m v).opSize := rfl
        exact ⟨fun la => by have := hb.2.1 la; dsimp only [hop1KeygenOpLen]; omega,
          fun ga la ra La hA => genW_mono_L (hb.2.2 ga la ra La hA)
            (by dsimp only [hop1KeygenOpW]; omega)⟩
      | none =>
        have hMF : compMFTbl ℓ X25519Pt w (.bytesLit m v) = none := by
          simp only [compMFTbl, compLitAllTbl, compMFTblX, InlineTbl.orElse, h0, h1]; rfl
        cases h2 : atomicLitTbl ℓ X25519Pt w compOpSizeCap (.bytesLit m v) with
        | some io =>
          have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesLit m v) =
              some io := by
            simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, hMF, h2]
          rw [hFull]
          have hb := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.atomicLitTbl_opSize_bounds
            ℓ X25519Pt w compOpSizeCap hw hN15 (.bytesLit m v) io h2
          have hsz : (atomicPureOps ℓ X25519Pt).opSize (.bytesLit m v) =
              (AtomicPureOp.bytesLit m v).opSize := rfl
          exact ⟨fun la => by have := hb.2.1 la; dsimp only [hop1KeygenOpLen]; omega,
            fun ga la ra La hA => genW_mono_L (hb.2.2 ga la ra La hA)
              (by dsimp only [hop1KeygenOpW]; omega)⟩
        | none =>
          have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesLit m v) =
              none := by
            simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, hMF, h2, hop1ExtraTbl,
              reduceCtorEq, ↓reduceDIte]
          rw [hFull]
          have hLoopW := loopBase_extWOp (atomicPureOps ℓ X25519Pt) (N := N) hN15 hop1KeygenOpW
          exact ⟨fun la => by show la ≤ la + (14 + (AtomicPureOp.bytesLit m v).opSize); omega,
            fun ga la ra La hA => hLoopW.op (.bytesLit m v) ga la ra La hA⟩
  | _ => exact hFallbackOp _

private theorem hop1EMF_keygen_opLen_le (ℓ w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) (o : AtomicPureOp) (la : ℕ) :
    (hop1EMF ℓ w).opLen o la ≤ la + hop1KeygenOpLen o := by
  have h9ell193 : 9 * ℓ + 2 ≤ 2 ^ 193 := by omega
  have hEW27 := hop1EMF_extWOp_27 ℓ w hw hw192 hℓ
  exact (hop1Keygen_sub_len_and_genW ℓ w (2 ^ 27) hw hw192 (by norm_num)
    (hw192.trans (by norm_num))
    (fun o' => ⟨hop1EMF_opLen_le ℓ w hw hw192 h9ell193 o', hEW27.op o'⟩) o).1 la

private theorem hop1EMF_keygen_extWOp_27 (ℓ w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) :
    ExtWOp (2 ^ 27) hop1KeygenOpW (hop1EMF ℓ w) := by
  have h9ell193 : 9 * ℓ + 2 ≤ 2 ^ 193 := by omega
  have hLoopW := loopBase_extWOp (atomicPureOps ℓ X25519Pt) (N := 2 ^ 27) (by norm_num) hop1KeygenOpW
  have hEW27 := hop1EMF_extWOp_27 ℓ w hw hw192 hℓ
  refine ⟨hLoopW.findB, hLoopW.anyB, hLoopW.mapB, hLoopW.foldrB, fun o ga la ra La hA => ?_⟩
  exact (hop1Keygen_sub_len_and_genW ℓ w (2 ^ 27) hw hw192 (by norm_num)
    (hw192.trans (by norm_num))
    (fun o' => ⟨hop1EMF_opLen_le ℓ w hw hw192 h9ell193 o', hEW27.op o'⟩) o).2 ga la ra La hA

end TightKeygenOpBounds

/-! ## §2. `.sample`-Aware Tight Lengths, `N = 2 ^ 27` Wide-Bit Bounds, & Static Evaluation -/

section TightSampAndEval

/-- `.sample`-aware tight upper bound on `compLen` parameterized by `(opL, tagL, sampL)` where
`sampL` bounds `sc.lS s + 6`. -/
private def tightCompLenSamp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) (sampL : ℕ) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → ℕ
  | _, _, .ret e => tightExprLen opL e
  | _, _, .bind c k =>
      tightCompLenSamp opL tagL sampL c + tightCompLenSamp opL tagL sampL k + 6
  | _, _, .ite b c d =>
      tightExprLen opL b + tightCompLenSamp opL tagL sampL c +
        tightCompLenSamp opL tagL sampL d + 6
  | _, _, .caseOpt e n s =>
      tightExprLen opL e + tightCompLenSamp opL tagL sampL n +
        tightCompLenSamp opL tagL sampL s + 21
  | _, _, .caseSum e l r =>
      tightExprLen opL e + tightCompLenSamp opL tagL sampL l +
        tightCompLenSamp opL tagL sampL r + 39
  | _, _, .sample _ e => tightExprLen opL e + sampL
  | _, _, .query g e => tightExprLen opL e + tagL g
  | _, _, .iter _ e b => tightExprLen opL e + tightCompLenSamp opL tagL sampL b + 28
  | _, _, .findM _ e b => tightExprLen opL e + tightCompLenSamp opL tagL sampL b + 52
  | _, _, .anyM _ e b => tightExprLen opL e + tightCompLenSamp opL tagL sampL b + 52
  | _, _, .mapM _ e b => tightExprLen opL e + tightCompLenSamp opL tagL sampL b + 52
  | _, _, .consumeFirstM _ l p mk =>
      tightExprLen opL l + tightCompLenSamp opL tagL sampL p + tightExprLen opL mk + 104
  | _, _, .foldM _ l z f =>
      tightExprLen opL l + tightExprLen opL z + tightCompLenSamp opL tagL sampL f + 47

/-- Static count of `.sample` nodes in a `Comp`. -/
private def compSampCount {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} : {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → ℕ
  | _, _, .ret _ => 0
  | _, _, .query _ _ => 0
  | _, _, .sample _ _ => 1
  | _, _, .bind c k => compSampCount c + compSampCount k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      compSampCount c + compSampCount d
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b
  | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compSampCount b

private theorem exprLen_hop1EMF_keygen_le {ℓ w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) :
    ∀ {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
      (e : Expr (atomicPureOps ℓ X25519Pt) Γ t),
      exprLen (hop1EMF ℓ w) e ≤ tightExprLen hop1KeygenOpLen e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a ih =>
    have ho := hop1EMF_keygen_opLen_le ℓ w hw hw192 hℓ o (exprLen (hop1EMF ℓ w) a)
    dsimp only [exprLen, tightExprLen]; omega
  | findB _ _ _ ih1 ih2 =>
    dsimp only [tightExprLen]
    change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 49 ≤ _; omega
  | anyB _ _ _ ih1 ih2 =>
    dsimp only [tightExprLen]
    change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 52 ≤ _; omega
  | mapB _ _ _ ih1 ih2 =>
    dsimp only [tightExprLen]
    change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 52 ≤ _; omega
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
    dsimp only [tightExprLen]
    change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 38 ≤ _
    omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    dsimp only [exprLen, tightExprLen]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    dsimp only [exprLen, tightExprLen]; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 =>
    dsimp only [exprLen, tightExprLen]; omega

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
      compLen E EC cm ≤ tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 cm := by
  intro hw0 sc qc E EC
  have hE : ∀ {Γ' : List (Ty (atomicSig ℓ X25519Pt))} {t' : Ty (atomicSig ℓ X25519Pt)}
      (e : Expr (atomicPureOps ℓ X25519Pt) Γ' t'),
      exprLen E e ≤ tightExprLen hop1KeygenOpLen e :=
    fun e => exprLen_hop1EMF_keygen_le hwWin.1 hwWin.2 hℓ e
  have hscL : SampL 75 sc := atomicSampCodeR_L (by have := hwWin.1; omega) le_rfl rfl
  intro Γ t cm hQ
  induction cm with
  | ret e => exact hE e
  | bind c k ihc ihk =>
    have hc := ihc hQ.1; have hk := ihk hQ.2
    change compLen E EC c + compLen E EC k + 6 ≤ _; dsimp only [tightCompLenSamp]; omega
  | ite b c d ihc ihd =>
    have hb := hE b; have hc := ihc hQ.1; have hd := ihd hQ.2
    change exprLen E b + 4 + (compLen E EC d + 2 + compLen E EC c) ≤ _
    dsimp only [tightCompLenSamp]; omega
  | caseOpt e n s ihn ihs =>
    have he := hE e; have hn := ihn hQ.1; have hs := ihs hQ.2
    change exprLen E e + 4 + (compLen E EC n + 2 + (9 + compLen E EC s + 6)) ≤ _
    dsimp only [tightCompLenSamp]; omega
  | caseSum e l r ihl ihr =>
    have he := hE e; have hl := ihl hQ.1; have hr := ihr hQ.2
    change exprLen E e + 7 + (9 + compLen E EC l + 6 + 2 + (9 + compLen E EC r + 6)) ≤ _
    dsimp only [tightCompLenSamp]; omega
  | sample s e =>
    have he := hE e
    have hs : sc.lS s + 6 ≤ 81 := by have := hscL.len_le s; omega
    change exprLen E e + sc.lS s + 6 ≤ tightExprLen hop1KeygenOpLen e + 81
    omega
  | query g e =>
    have he := hE e
    have hq : qc.lQ g + 6 = hop1TagLen g :=
      cliHop1QueryCodeTotal_lQ_eq S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26) g hQ
    change exprLen E e + qc.lQ g + 6 ≤ tightExprLen hop1KeygenOpLen e + hop1TagLen g
    omega
  | iter _ e b ih =>
    have he := hE e; have hb := ih hQ
    change exprLen E e + compLen E EC b + 28 ≤ _; dsimp only [tightCompLenSamp]; omega
  | findM K e b ih =>
    have he := hE e; have hb := ih hQ
    show findMLen K (exprLen E e) (compLen E EC b) ≤ _
    unfold findMLen
    dsimp only [tightCompLenSamp]; omega
  | anyM K e b ih =>
    have he := hE e; have hb := ih hQ
    show anyMLen K (exprLen E e) (compLen E EC b) ≤ _
    unfold anyMLen
    dsimp only [tightCompLenSamp]; omega
  | mapM _ e b ih =>
    have he := hE e; have hb := ih hQ
    change exprLen E e + compLen E EC b + 52 ≤ _; dsimp only [tightCompLenSamp]; omega
  | consumeFirstM K l p mk ih =>
    have hl := hE l; have hm := hE mk; have hp := ih hQ
    have hc := consumeFirstMLen_le (C := 104) (by decide) K (exprLen E l) (compLen E EC p) (exprLen E mk)
    change Computational.Proofs.WordRAM.Compile.CompConsumeFirst.consumeFirstMLen K
        (exprLen E l) (compLen E EC p) (exprLen E mk) ≤ _
    dsimp only [tightCompLenSamp]; omega
  | foldM _ l z f ih =>
    have hl := hE l; have hz := hE z; have hf := ih hQ
    change exprLen E l + exprLen E z + compLen E EC f + 47 ≤ _
    dsimp only [tightCompLenSamp]; omega

private theorem fmax_le_of_smallF {N : ℕ} (h15 : 15 ≤ N) :
    ∀ (i : RAMInstr numRegs), SmallF N i → fmax i ≤ N := by
  intro i h
  cases i with
  | const r v =>
      have hr : r.val < 16 := by simpa [numRegs] using r.isLt
      dsimp only [fmax, SmallF] at h ⊢; omega
  | copy a b =>
      have ha : a.val < 16 := by simpa [numRegs] using a.isLt
      have hb : b.val < 16 := by simpa [numRegs] using b.isLt
      dsimp only [fmax]; omega
  | bin _ a b c =>
      have ha : a.val < 16 := by simpa [numRegs] using a.isLt
      have hb : b.val < 16 := by simpa [numRegs] using b.isLt
      have hc : c.val < 16 := by simpa [numRegs] using c.isLt
      dsimp only [fmax]; omega
  | load a b | store a b | rand a b | halt a b =>
      have ha : a.val < 16 := by simpa [numRegs] using a.isLt
      have hb : b.val < 16 := by simpa [numRegs] using b.isLt
      dsimp only [fmax]; omega
  | jump t => exact h
  | branch cnd t =>
      cases cnd with
      | eq a b | lt a b =>
          have ha : a.val < 16 := by simpa [numRegs] using a.isLt
          have hb : b.val < 16 := by simpa [numRegs] using b.isLt
          dsimp only [fmax, SmallF] at h ⊢; omega
  | query a b c d =>
      have ha : a.val < 16 := by simpa [numRegs] using a.isLt
      have hb : b.val < 16 := by simpa [numRegs] using b.isLt
      have hc : c.val < 16 := by simpa [numRegs] using c.isLt
      have hd : d.val < 16 := by simpa [numRegs] using d.isLt
      dsimp only [fmax]; omega
  | «macro» m a b c d =>
      have ha : a.val < 16 := by simpa [numRegs] using a.isLt
      have hb : b.val < 16 := by simpa [numRegs] using b.isLt
      have hc : c.val < 16 := by simpa [numRegs] using c.isLt
      have hd : d.val < 16 := by simpa [numRegs] using d.isLt
      dsimp only [fmax, SmallF] at h ⊢; omega

private theorem wideSum_le_390_of_smallP_193 {N : ℕ} :
    ∀ (p : List (RAMInstr numRegs)), SmallP (2 ^ 193) p → wideSum N p ≤ 390 * p.length := by
  intro p
  induction p with
  | nil => intro _; exact Nat.zero_le _
  | cons i ps ih =>
      rintro ⟨hi, hps⟩
      have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
      have hfm : fmax i ≤ 2 ^ 193 := fmax_le_of_smallF h15 i hi
      have h193 : natFieldBits (2 ^ 193) = 390 := by simpa using natFieldBits_two_pow 193
      have h1 : wideBits N i ≤ 390 :=
        (wideBits_le N i).trans ((natFieldBits_mono hfm).trans (by omega))
      have h2 := ih hps
      simp only [wideSum_cons, List.length_cons]
      omega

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

private def dummySampCodeKeygen {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    SampCode I where
  gS _ _ dst _ := storeSlot Computational.Proofs.WordRAM.Compile.Phase.regX
    Computational.Proofs.WordRAM.Compile.QueryG.regD dst
  lS _ := 3
  rS _ := 1
  XS _ _ := 0

private theorem dummySampCodeKeygen_W {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    {N : ℕ} : SampW N (dummySampCodeKeygen I) where
  primW _ _ _ _ _ hd _ := ⟨rfl, sp_storeSlot_regX (by omega)⟩

/-- `.sample`-aware `compileComp_genW_op` at arbitrary `N ≥ 15`: charges `sampW` wide bits per
`.sample` node without requiring `SampW N sc`. -/
private theorem compileComp_genW_op_samp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N w sampW : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hE : ExtWOp N opW E) (hQ : QueryW N qc)
    (hSW : ∀ s, GenW N (sc.gS s) (sc.lS s) (sc.rS s) sampW) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      GenW N (compileComp w E (concreteExtCodeC sc qc) cm)
        (compLen E (concreteExtCodeC sc qc) cm)
        (compReq E (concreteExtCodeC sc qc) cm)
        (compLitW cm + compOpW opW cm + sampW * compSampCount cm) := by
  have hC := concreteExtCodeC_extWC (O := O) (dummySampCodeKeygen I) qc hN
    (dummySampCodeKeygen_W I) hQ
  intro Γ t cm
  induction cm with
  | ret e =>
      exact genW_mono_L (compileExpr_genW_op E hN hw hE e)
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | bind c k ihc ihk =>
      exact genW_mono_L (genW_let hN ihc ihk)
        (by simp only [compLitW, compOpW, compSampCount, Nat.mul_add]; omega)
  | ite b c d ihc ihd =>
      exact genW_mono_L (hC.ite _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE b) ihc ihd)
        (by simp only [compLitW, compOpW, compSampCount, Nat.mul_add]; omega)
  | caseOpt e n s ihn ihs =>
      exact genW_mono_L
        (hC.caseOpt _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE e) ihn ihs)
        (by simp only [compLitW, compOpW, compSampCount, Nat.mul_add]; omega)
  | caseSum e l r ihl ihr =>
      exact genW_mono_L
        (hC.caseSum _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE e) ihl ihr)
        (by simp only [compLitW, compOpW, compSampCount, Nat.mul_add]; omega)
  | sample s e =>
      exact genW_mono_L (genW_codePrim_L hN (compileExpr_genW_op E hN hw hE e) (hSW s))
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | query g e =>
      exact genW_mono_L (hC.query g _ _ _ _ (compileExpr_genW_op E hN hw hE e))
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | iter n e body ih =>
      exact genW_mono_L (hC.iter n _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE e) ih)
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | findM K l p ih =>
      exact genW_mono_L (hC.findM K _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE l) ih)
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | anyM K l p ih =>
      exact genW_mono_L (hC.anyM K _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE l) ih)
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | mapM K l f ih =>
      exact genW_mono_L (hC.mapM K _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE l) ih)
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | consumeFirstM K l p mk ih =>
      exact genW_mono_L (hC.consumeFirstM K _ _ _ _ _ _ _ _ _ _ _ _
        (compileExpr_genW_op E hN hw hE l) ih (compileExpr_genW_op E hN hw hE mk))
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | foldM K l z f ih =>
      exact genW_mono_L (hC.foldM K _ _ _ _ _ _ _ _ _ _ _ _
        (compileExpr_genW_op E hN hw hE l) (compileExpr_genW_op E hN hw hE z) ih)
        (by simp only [compLitW, compOpW, compSampCount]; omega)

private theorem genW_adapterSampCodeR_27 (S : Setup) {ℓ w : ℕ} (hwWin : RAMWordWindow w) :
    let hw0 := hwPos hwWin
    let sc := adapterSampCodeR S ℓ w hw0
    ∀ s, GenW (2 ^ 27) (sc.gS s) (sc.lS s) (sc.rS s) 29250 := by
  intro hw0 sc s offs dst o ho hd hl
  have hCap : wordCap w ≤ 2 ^ 193 := by
    unfold wordCap
    have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hwWin.2
    have h193 : (2 : ℕ) ^ 192 ≤ 2 ^ 193 := by norm_num
    omega
  have hW193 : SampW (2 ^ 193) sc :=
    atomicSampCodeR_W hw0 (by norm_num) hCap (by norm_num) rfl
  have hL75 : SampL 75 sc := atomicSampCodeR_L (by have := hwWin.1; omega) le_rfl rfl
  have h27_193 : (2 : ℕ) ^ 27 ≤ 2 ^ 193 := by norm_num
  obtain ⟨hlen, hsp⟩ := hW193.primW s offs dst o (fun k hk => (ho k hk).trans h27_193)
    (hd.trans h27_193) (hl.trans h27_193)
  have hws := wideSum_le_390_of_smallP_193 (N := 2 ^ 27) _ hsp
  have hsl : sc.lS s ≤ 75 := by have := hL75.len_le s; omega
  exact ⟨hlen, hws.trans (by rw [hlen]; omega)⟩

/-- Direct pattern-matching `opLen` on `e2eAdapterOps` matching `hop1KeygenOpLen`. -/
private def e2eKeygenOpL (ℓ : ℕ) : (e2eAdapterOps ℓ x25519DecT x25519EncT).Op → ℕ
  | .inl o => hop1KeygenOpLen (ιPureOp o)
  | .inr _ => 0

/-- Direct pattern-matching `opW` on `e2eAdapterOps` matching `hop1KeygenOpW`. -/
private def e2eKeygenOpW (ℓ : ℕ) : (e2eAdapterOps ℓ x25519DecT x25519EncT).Op → ℕ
  | .inl o => hop1KeygenOpW (ιPureOp o)
  | .inr _ => 0

private theorem tightExprLen_rename {S₀ : Sig} {O : Ops S₀} (opL opW : O.Op → ℕ)
    {Γ Δ : List (Ty S₀)} (ρ : ∀ {t}, _root_.ReductionDsl.Var Γ t → _root_.ReductionDsl.Var Δ t)
    {t : Ty S₀} (e : Expr O Γ t) :
    tightExprLen opL (e.rename ρ) = tightExprLen opL e ∧
    exprOpW opW (e.rename ρ) = exprOpW opW e ∧
    exprLitW (e.rename ρ) = exprLitW e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => exact ⟨rfl, rfl, rfl⟩
  | op _ _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      obtain ⟨h1, h2, h3⟩ := ih ρ
      exact ⟨by simp [Expr.rename, tightExprLen, h1], by simp [Expr.rename, exprOpW, h2],
        by simp [Expr.rename, exprLitW, h3]⟩
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 =>
      obtain ⟨a1, a2, a3⟩ := ih1 ρ; obtain ⟨b1, b2, b3⟩ := ih2 ρ
      exact ⟨by simp only [Expr.rename, tightExprLen, a1, b1],
        by simp only [Expr.rename, exprOpW, a2, b2],
        by simp only [Expr.rename, exprLitW, a3, b3]⟩
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      obtain ⟨a1, a2, a3⟩ := ih1 ρ; obtain ⟨b1, b2, b3⟩ := ih2 (_root_.ReductionDsl.Var.liftRename ρ)
      exact ⟨by simp only [Expr.rename, tightExprLen, a1, b1],
        by simp only [Expr.rename, exprOpW, a2, b2],
        by simp only [Expr.rename, exprLitW, a3, b3]⟩
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      obtain ⟨a1, a2, a3⟩ := ih1 ρ; obtain ⟨b1, b2, b3⟩ := ih2 ρ; obtain ⟨c1, c2, c3⟩ := ih3 ρ
      exact ⟨by simp only [Expr.rename, tightExprLen, a1, b1, c1],
        by simp only [Expr.rename, exprOpW, a2, b2, c2],
        by simp only [Expr.rename, exprLitW, a3, b3, c3]⟩
  | caseOpt _ _ _ ih1 ih2 ih3 =>
      obtain ⟨a1, a2, a3⟩ := ih1 ρ; obtain ⟨b1, b2, b3⟩ := ih2 ρ
      obtain ⟨c1, c2, c3⟩ := ih3 (_root_.ReductionDsl.Var.liftRename ρ)
      exact ⟨by simp only [Expr.rename, tightExprLen, a1, b1, c1],
        by simp only [Expr.rename, exprOpW, a2, b2, c2],
        by simp only [Expr.rename, exprLitW, a3, b3, c3]⟩
  | caseSum _ _ _ ih1 ih2 ih3 =>
      obtain ⟨a1, a2, a3⟩ := ih1 ρ
      obtain ⟨b1, b2, b3⟩ := ih2 (_root_.ReductionDsl.Var.liftRename ρ)
      obtain ⟨c1, c2, c3⟩ := ih3 (_root_.ReductionDsl.Var.liftRename ρ)
      exact ⟨by simp only [Expr.rename, tightExprLen, a1, b1, c1],
        by simp only [Expr.rename, exprOpW, a2, b2, c2],
        by simp only [Expr.rename, exprLitW, a3, b3, c3]⟩
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
      obtain ⟨a1, a2, a3⟩ := ih1 ρ; obtain ⟨b1, b2, b3⟩ := ih2 ρ
      obtain ⟨c1, c2, c3⟩ := ih3 (_root_.ReductionDsl.Var.liftRename (_root_.ReductionDsl.Var.liftRename ρ))
      exact ⟨by simp only [Expr.rename, tightExprLen, a1, b1, c1],
        by simp only [Expr.rename, exprOpW, a2, b2, c2],
        by simp only [Expr.rename, exprLitW, a3, b3, c3]⟩

private theorem tightExprLen_rename_eq {S₀ : Sig} {O : Ops S₀} (opL : O.Op → ℕ)
    {Γ Δ : List (Ty S₀)} (ρ : ∀ {t}, _root_.ReductionDsl.Var Γ t → _root_.ReductionDsl.Var Δ t)
    {t : Ty S₀} (e : Expr O Γ t) :
    tightExprLen opL (e.rename ρ) = tightExprLen opL e :=
  (tightExprLen_rename opL (fun _ => 0) ρ e).1

private theorem exprOpW_rename_eq {S₀ : Sig} {O : Ops S₀} (opW : O.Op → ℕ)
    {Γ Δ : List (Ty S₀)} (ρ : ∀ {t}, _root_.ReductionDsl.Var Γ t → _root_.ReductionDsl.Var Δ t)
    {t : Ty S₀} (e : Expr O Γ t) :
    exprOpW opW (e.rename ρ) = exprOpW opW e :=
  (tightExprLen_rename (fun _ => 0) opW ρ e).2.1

private theorem exprLitW_rename_eq {S₀ : Sig} {O : Ops S₀}
    {Γ Δ : List (Ty S₀)} (ρ : ∀ {t}, _root_.ReductionDsl.Var Γ t → _root_.ReductionDsl.Var Δ t)
    {t : Ty S₀} (e : Expr O Γ t) :
    exprLitW (e.rename ρ) = exprLitW e :=
  (tightExprLen_rename (fun _ => 0) (fun _ => 0) ρ e).2.2

private theorem e2eTagL_bounds_local (S : Setup) (ℓ : ℕ) :
    e2eTagL S ℓ .ki = 10800 ∧
    e2eTagL S ℓ .ctl = 862 ∧
    e2eTagL S ℓ .tr = 393 ∧
    e2eTagL S ℓ .ch = 433 ∧
    e2eTagL S ℓ .dl ≤ 594 ∧
    e2eTagL S ℓ .ij ≤ 594 ∧
    e2eTagL S ℓ .cr = 196 := by
  have hki : (adapterIfaceHom S ℓ X25519Pt).fTag .ki = .ki := by
    have h := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ki
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ki <;> rw [hg] at h
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at h
  have hctl : (adapterIfaceHom S ℓ X25519Pt).fTag .ctl = .ctl := by
    have h := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ctl
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ctl <;> rw [hg] at h
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at h
  have htr : (adapterIfaceHom S ℓ X25519Pt).fTag .tr = .tr := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .tr
    have hd := (adapterIfaceHom S ℓ X25519Pt).qDom_eq .tr
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .tr <;> rw [hg] at hc hd
    case ch => simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hd
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort] at hc
  have hch : (adapterIfaceHom S ℓ X25519Pt).fTag .ch = .ch := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ch
    have hd := (adapterIfaceHom S ℓ X25519Pt).qDom_eq .ch
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ch <;> rw [hg] at hc hd
    case tr => simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hd
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort] at hc
  have hdl : e2eTagL S ℓ .dl ≤ 594 := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .dl
    dsimp only [e2eTagL, Function.comp_apply]
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .dl <;> rw [hg] at hc
    case dl => decide
    case ij => decide
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hc
  have hij : e2eTagL S ℓ .ij ≤ 594 := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ij
    dsimp only [e2eTagL, Function.comp_apply]
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ij <;> rw [hg] at hc
    case dl => decide
    case ij => decide
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hc
  have hcr : (adapterIfaceHom S ℓ X25519Pt).fTag .cr = .cr := by
    have h := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .cr
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .cr <;> rw [hg] at h
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort] at h
  exact ⟨by simp [e2eTagL, hki, hop1E2ETagLen], by simp [e2eTagL, hctl, hop1E2ETagLen],
    by simp [e2eTagL, htr, hop1E2ETagLen], by simp [e2eTagL, hch, hop1E2ETagLen],
    hdl, hij, by simp [e2eTagL, hcr, hop1E2ETagLen]⟩

private theorem keygen_clampScalar_tight (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (sk : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.PB 32)) :
    tightExprLen (e2eKeygenOpL ℓ) (clampScalar25519Expr sk) ≤
      tightExprLen (e2eKeygenOpL ℓ) sk + 3500 ∧
    exprOpW (e2eKeygenOpW ℓ) (clampScalar25519Expr sk) ≤
      exprOpW (e2eKeygenOpW ℓ) sk + 8000 ∧
    exprLitW (clampScalar25519Expr sk) ≤ exprLitW sk + 400 := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb3 : bits 3 = 2 := by decide
  have hb8 : bits 8 = 4 := by decide
  have hb31 : bits 31 = 5 := by decide
  have hb32 : bits 32 = 6 := by decide
  have hb64 : bits 64 = 7 := by decide
  simp only [clampScalar25519Expr, byteAt32ToNatExpr, natToByte1Expr, byte1ToNatE,
    adapterPureOp, tightExprLen, exprOpW, exprLitW, e2eKeygenOpL, e2eKeygenOpW, ιPureOp,
    hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW, AtomicPureOp.opSize,
    List.length_cons, List.length_nil,
    hb0, hb1, hb3, hb8, hb31, hb32, hb64, Expr.v0, Expr.v1]
  exact ⟨by omega, by omega, by omega⟩

private theorem keygen_translateKeyIndQDown_tight (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)) :
    tightExprLen (e2eKeygenOpL ℓ) (translateKeyIndQDownExpr kq) ≤
      tightExprLen (e2eKeygenOpL ℓ) kq + 5500 ∧
    exprOpW (e2eKeygenOpW ℓ) (translateKeyIndQDownExpr kq) ≤
      exprOpW (e2eKeygenOpW ℓ) kq + 22000 ∧
    exprLitW (translateKeyIndQDownExpr kq) = exprLitW kq := by
  simp only [translateKeyIndQDownExpr, shiftBundleDownExpr, shiftHdrDownExpr, shiftPu32DownExpr,
    adapterPureOp, tightExprLen, exprOpW, exprLitW, e2eKeygenOpL, e2eKeygenOpW, ιPureOp,
    hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW, Expr.v0]
  exact ⟨by omega, by omega, by omega⟩

private theorem keygen_translateKeyIndRUp_tight (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.keyIndRT) :
    tightExprLen (e2eKeygenOpL ℓ) (translateKeyIndRUpExpr kr) ≤
      tightExprLen (e2eKeygenOpL ℓ) kr + 11500 ∧
    exprOpW (e2eKeygenOpW ℓ) (translateKeyIndRUpExpr kr) ≤
      exprOpW (e2eKeygenOpW ℓ) kr + 42000 ∧
    exprLitW (translateKeyIndRUpExpr kr) ≤ exprLitW kr + 1500 := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb3 : bits 3 = 2 := by decide
  have hb8 : bits 8 = 4 := by decide
  have hb31 : bits 31 = 5 := by decide
  have hb32 : bits 32 = 6 := by decide
  have hb64 : bits 64 = 7 := by decide
  simp only [translateKeyIndRUpExpr, clampScalar25519Expr, byteAt32ToNatExpr, natToByte1Expr,
    byte1ToNatE, shiftBundleUpExpr, shiftHdrUpExpr, shiftPu32UpExpr,
    adapterPureOp, tightExprLen, exprOpW, exprLitW, e2eKeygenOpL, e2eKeygenOpW, ιPureOp,
    hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW, AtomicPureOp.opSize,
    List.length_cons, List.length_nil,
    hb0, hb1, hb3, hb8, hb31, hb32, hb64, Expr.v0, Expr.v1]
  exact ⟨by omega, by omega, by omega⟩

private theorem keygen_stepBaseMirror_tight (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.keyIndRT) :
    tightExprLen (e2eKeygenOpL ℓ) (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) ≤
      tightExprLen (e2eKeygenOpL ℓ) drv + tightExprLen (e2eKeygenOpL ℓ) kq +
        tightExprLen (e2eKeygenOpL ℓ) kr + 4000 ∧
    exprOpW (e2eKeygenOpW ℓ) (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) =
      exprOpW (e2eKeygenOpW ℓ) drv + exprOpW (e2eKeygenOpW ℓ) kq + exprOpW (e2eKeygenOpW ℓ) kr ∧
    exprLitW (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) ≤
      exprLitW drv + exprLitW kq + exprLitW kr +
        2 * bits (M_spk_on S b) + 2 * bits (M_opk_on S b) + 4 * bits (M_send_on S b) + 20 := by
  simp only [stepBaseMirrorKeygenNonInitExpr, tightExprLen, exprOpW, exprLitW,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  exact ⟨by omega, by omega, by omega⟩

private theorem keygen_guardPromote_tight (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ₀ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (drvMirrorKeygenTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (CryptoVerification.E2E.Costed.sidT S)) :
    tightExprLen (e2eKeygenOpL ℓ) (guardPromoteKeygenExpr S b drv sid) ≤
      tightExprLen (e2eKeygenOpL ℓ) drv + tightExprLen (e2eKeygenOpL ℓ) sid + 8500 ∧
    exprOpW (e2eKeygenOpW ℓ) (guardPromoteKeygenExpr S b drv sid) ≤
      exprOpW (e2eKeygenOpW ℓ) drv + exprOpW (e2eKeygenOpW ℓ) sid + 20000 ∧
    exprLitW (guardPromoteKeygenExpr S b drv sid) ≤
      exprLitW drv + exprLitW sid +
        6 * bits (M_id_on S b) + 2 * bits (M_spk_on S b) + 2 * bits (M_opk_on S b) +
        2 * bits (M_send_on S b) + 120 := by
  simp only [guardPromoteKeygenExpr, sidEqExpr, initRegIdExpr, sidInitPrinExpr,
    shiftHdrUpExpr, shiftPu32UpExpr, adapterPureOp,
    tightExprLen_rename_eq, exprOpW_rename_eq, exprLitW_rename_eq,
    tightExprLen, exprOpW, exprLitW,
    e2eKeygenOpL, e2eKeygenOpW, ιPureOp, hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
  exact ⟨by omega, by omega, by omega⟩

/-- Concrete tight static bounds on `cliAdapterHop1KeygenProg.{init, handle, finish}` under
`SetupFits32 S` and `qStart < 2 ^ 192`. -/
private theorem cliAdapterHop1KeygenProg_tight_bounds {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) {qStart : ℕ} (hq192 : qStart < 2 ^ 192) :
    let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.init ≤ 300 ∧
    tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.handle ≤ 140000 ∧
    tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.finish ≤ 50 ∧
    compOpW (e2eKeygenOpW ℓ) R_prog.init + compOpW (e2eKeygenOpW ℓ) R_prog.handle +
      compOpW (e2eKeygenOpW ℓ) R_prog.finish ≤ 220000 ∧
    compLitW R_prog.init + compLitW R_prog.handle + compLitW R_prog.finish ≤ 15000 ∧
    compSampCount R_prog.init = 0 ∧
    compSampCount R_prog.handle = 1 ∧
    compSampCount R_prog.finish = 0 := by
  intro R_prog
  obtain ⟨htKi, htCtl, htTr, htCh, htDl, htIj, htCr⟩ := e2eTagL_bounds_local S ℓ
  obtain ⟨hId, hRecv, hOpk, _, hSOpk, hSNo⟩ := hS
  have hSpkTot : S.N_spk_tot ≤ 2 ^ 64 := by
    unfold Setup.N_spk_tot; exact le_trans (Nat.mul_le_mul hId hRecv) (by norm_num)
  have hOpkTot : S.N_opk_tot ≤ 2 ^ 96 := by
    unfold Setup.N_opk_tot; exact le_trans (Nat.mul_le_mul hSpkTot hOpk) (by norm_num)
  have hSendTot : S.N_send_tot ≤ 2 ^ 65 := by
    unfold Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
    rw [← Nat.mul_add]
    exact le_trans (Nat.mul_le_mul hId (Nat.add_le_add hSOpk hSNo)) (by norm_num)
  have hb32 : bits (2 ^ 32) = 33 := by rw [bits, Nat.log_pow (by decide : 1 < 2)]
  have hb64 : bits (2 ^ 64) = 65 := by rw [bits, Nat.log_pow (by decide : 1 < 2)]
  have hb96 : bits (2 ^ 96) = 97 := by rw [bits, Nat.log_pow (by decide : 1 < 2)]
  have hb65 : bits (2 ^ 65) = 66 := by rw [bits, Nat.log_pow (by decide : 1 < 2)]
  have hbId : bits (M_id_on S b) ≤ 33 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hId)).trans (by omega)
  have hbSpk : bits (M_spk_on S b) ≤ 65 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hSpkTot)).trans (by omega)
  have hbOpk : bits (M_opk_on S b) ≤ 97 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hOpkTot)).trans (by omega)
  have hbSend : bits (M_send_on S b) ≤ 66 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hSendTot)).trans (by omega)
  have hbq : bits qStart ≤ 192 := by
    by_cases h0 : qStart = 0
    · subst h0; decide
    · unfold bits
      have hlt : Nat.log 2 qStart < 192 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hq192
      omega
  have hb0 : bits 0 = 1 := by decide
  have hbCap : bits stdinCapBytes = 21 := by
    unfold stdinCapBytes bits
    rw [show (1 <<< 20 : ℕ) = 2 ^ 20 by norm_num, Nat.log_pow (by decide : 1 < 2)]
  have hKiCtl :
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81
        (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT) ≤ 86500 ∧
      compOpW (e2eKeygenOpW ℓ)
        (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT) ≤ 175000 ∧
      compLitW (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT) ≤ 6000 ∧
      compSampCount (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT) = 1 := by
    have hb1 : bits 1 = 1 := by decide
    have hb2 : bits 2 = 2 := by decide
    have hb3 : bits 3 = 2 := by decide
    have hb256 : bits 256 = 9 := by decide
    let krTail2 : Ty (e2eSig ℓ) :=
      .sum (CryptoVerification.E2E.Costed.PB 32)
        (.sum (.prod (CryptoVerification.E2E.Costed.PB 32) (CryptoVerification.E2E.Costed.PB 32))
          (.sum CryptoVerification.E2E.Costed.bundleT
            (.sum CryptoVerification.E2E.Costed.hdrT
              (.sum (.prod CryptoVerification.E2E.Costed.drKeyT CryptoVerification.E2E.Costed.hdrT)
                (.sum .unit
                  (.sum CryptoVerification.E2E.Costed.drKeyT
                    (.sum CryptoVerification.E2E.Costed.dhSecretsT
                      (CryptoVerification.E2E.Costed.PB 32))))))))
    let krTail1 : Ty (e2eSig ℓ) :=
      .sum (.prod (CryptoVerification.E2E.Costed.PB 32) (CryptoVerification.E2E.Costed.PB 32)) krTail2
    have hr1 := keygen_translateKeyIndRUp_tight ℓ
      (Γ := krTail2 :: krTail1 :: CryptoVerification.E2E.Costed.keyIndRT ::
        CryptoVerification.E2E.Costed.FinT S.N_id ::
        CryptoVerification.E2E.Costed.keyIndQT S ::
        .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S) ::
        Computational.Proofs.LibsignalCli.Keygen.Hop1FixA.cliAdapterKeygenStateTy S ℓ ::
        [(Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) .v2
    let kqTail1 : Ty (e2eSig ℓ) :=
      .sum (CryptoVerification.E2E.Costed.FinT S.N_id)
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv))
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv) (CryptoVerification.E2E.Costed.FinT S.N_opk)))
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_send_opk) CryptoVerification.E2E.Costed.bundleT))
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_send_no_opk) CryptoVerification.E2E.Costed.bundleT))
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_opk) CryptoVerification.E2E.Costed.hdrT)))
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_no_opk) CryptoVerification.E2E.Costed.hdrT)))
      (.sum (CryptoVerification.E2E.Costed.sidT S)
      (.sum (CryptoVerification.E2E.Costed.PB 192)
      (.sum .unit
      (.sum (CryptoVerification.E2E.Costed.sidT S)
      (.sum (CryptoVerification.E2E.Costed.PB 32)
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv)))))))))))))
    have hq1 := keygen_translateKeyIndQDown_tight S ℓ (Γ := kqTail1 ::
      CryptoVerification.E2E.Costed.keyIndQT S ::
      .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S) ::
      Computational.Proofs.LibsignalCli.Keygen.Hop1FixA.cliAdapterKeygenStateTy S ℓ ::
      [(Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) (.inr .v0)
    have hr2 := keygen_translateKeyIndRUp_tight ℓ (Γ := CryptoVerification.E2E.Costed.keyIndRT :: kqTail1 ::
      CryptoVerification.E2E.Costed.keyIndQT S ::
      .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S) ::
      Computational.Proofs.LibsignalCli.Keygen.Hop1FixA.cliAdapterKeygenStateTy S ℓ ::
      [(Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) .v0
    have hq2 := keygen_translateKeyIndQDown_tight S ℓ (Γ := CryptoVerification.E2E.Costed.keyIndRT :: kqTail1 ::
      CryptoVerification.E2E.Costed.keyIndQT S ::
      .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S) ::
      Computational.Proofs.LibsignalCli.Keygen.Hop1FixA.cliAdapterKeygenStateTy S ℓ ::
      [(Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) (.inr .v1)
    have hm := keygen_stepBaseMirror_tight S ℓ b (Γ := CryptoVerification.E2E.Costed.keyIndRT :: kqTail1 ::
      CryptoVerification.E2E.Costed.keyIndQT S ::
      .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S) ::
      Computational.Proofs.LibsignalCli.Keygen.Hop1FixA.cliAdapterKeygenStateTy S ℓ ::
      [(Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v4)) (translateKeyIndQDownExpr (.inr .v1)) .v0
    have hg := keygen_guardPromote_tight S ℓ b (Γ₀ := [.nat, .opt .nat,
      CryptoVerification.E2E.Costed.sidT S,
      .sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S),
      Computational.Proofs.LibsignalCli.Keygen.Hop1FixA.cliAdapterKeygenStateTy S ℓ,
      (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v4)) .v2
    simp only [cliAdapterKiOrCtlArmHop1Keygen, isRoQueryExpr, isUninitGenOpkExpr, cliQuery,
      bv256LowU32Expr, byteAt32ToNatExpr, byte1ToNatE,
      adapterPureOp,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, tightExprLen_rename_eq, exprOpW_rename_eq, exprLitW_rename_eq,
      tightCompLenSamp, tightExprLen, compOpW, exprOpW, compLitW, exprLitW,
      compSampCount, e2eKeygenOpL, e2eKeygenOpW, ιPureOp, hop1KeygenOpLen, hop1KeygenOpW,
      hop1OpLen, hop1OpW, AtomicPureOp.opSize, List.length_cons, List.length_nil,
      hb0, hb1, hb2, hb3, hb256, htKi, htCtl,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5] at hr1 hq1 hr2 hq2 hm hg ⊢
    exact ⟨by omega, by omega, by omega, trivial⟩
  have hTr :
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81
        (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT) ≤ 3000 ∧
      compOpW (e2eKeygenOpW ℓ) (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT) ≤ 1200 ∧
      compLitW (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT) ≤ 100 ∧
      compSampCount (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT) = 0 := by
    simp only [cliAdapterTrArmKeygen, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, adapterNoneSmRespExpr, adapterPureOp, tightCompLenSamp, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, compSampCount, e2eKeygenOpL, e2eKeygenOpW,
      ιPureOp, hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW, htTr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    exact ⟨by omega, by omega, by omega, trivial⟩
  have hCh :
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81
        (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT) ≤ 3000 ∧
      compOpW (e2eKeygenOpW ℓ) (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT) ≤ 1200 ∧
      compLitW (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT) ≤ 100 ∧
      compSampCount (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT) = 0 := by
    simp only [cliAdapterChArmKeygen, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, adapterNoneSmRespExpr, adapterPureOp, tightCompLenSamp, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, compSampCount, e2eKeygenOpL, e2eKeygenOpW,
      ιPureOp, hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW, htCh,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v5, Expr.v6]
    exact ⟨by omega, by omega, by omega, trivial⟩
  have hDl :
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81
        (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT) ≤ 15000 ∧
      compOpW (e2eKeygenOpW ℓ) (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT) ≤ 13000 ∧
      compLitW (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT) ≤ 1000 ∧
      compSampCount (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT) = 0 := by
    simp only [cliAdapterDlArmKeygen, cliBobUpdateStateKeygenExpr, cliAliceUpdateStateKeygenExpr,
      isEmptyBytesExpr, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, adapterNoneSmRespExpr, adapterPureOp, Expr.rename,
      tightCompLenSamp, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, compSampCount, e2eKeygenOpL, e2eKeygenOpW,
      ιPureOp, hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW, hb0,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by omega, by omega, by omega, trivial⟩
  have hIj :
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81
        (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT) ≤ 25000 ∧
      compOpW (e2eKeygenOpW ℓ) (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT) ≤ 12000 ∧
      compLitW (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT) ≤ 1500 ∧
      compSampCount (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT) = 0 := by
    simp only [cliAdapterIjArmKeygen, cliAliceUpdateStateKeygenExpr, isEmptyBytesExpr,
      capOkBytesExpr, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, adapterNoneSmRespExpr, adapterPureOp, tightCompLenSamp, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, compSampCount, e2eKeygenOpL, e2eKeygenOpW,
      ιPureOp, hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW, hb0, hbCap,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by omega, by omega, by omega, trivial⟩
  have hSm :
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81
        (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT) ≤ 52000 ∧
      compOpW (e2eKeygenOpW ℓ) (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT) ≤ 28000 ∧
      compLitW (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT) ≤ 3000 ∧
      compSampCount (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT) = 0 := by
    simp only [cliAdapterSmDispatchKeygen, adapterCrArm, adapterNoneSmRespExpr, adapterPureOp,
      tightCompLenSamp, tightExprLen, compOpW, exprOpW, compLitW, exprLitW, compSampCount,
      e2eKeygenOpL, e2eKeygenOpW, ιPureOp, hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW,
      htCr, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5]
    exact ⟨by omega, by omega, by omega, by omega⟩
  simp only [R_prog, cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle,
    adapterNoneSmRespExpr, tightCompLenSamp, tightExprLen, compOpW, exprOpW, compLitW, exprLitW,
    compSampCount, Expr.v0, Expr.v1]
  exact ⟨by omega, by omega, by omega, by omega, by omega, trivial, by omega, trivial⟩

end TightSampAndEval

/-! ## §2b. `.sample`-Aware Transport, Tight `compQW`, & `relocTransducer1BitsTight ≤ 162,000,000` -/

section TightTransportAndReloc

private theorem castExpr_tight_eq_kg {S : Sig} {O : Ops S} (opL opW : O.Op → ℕ)
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂) (e : Expr O Γ t₁) :
    tightExprLen opL (castExpr ht e) = tightExprLen opL e ∧
    exprOpW opW (castExpr ht e) = exprOpW opW e ∧
    exprLitW (castExpr ht e) = exprLitW e ∧
    exprNodes (castExpr ht e) = exprNodes e := by
  subst ht; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem castComp_tightSamp_eq_kg {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opL opW : O.Op → ℕ) (tagL : I.Tag → ℕ) (sampL : ℕ)
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂) (c : Comp O I Γ t₁) :
    tightCompLenSamp opL tagL sampL (castComp ht c) = tightCompLenSamp opL tagL sampL c ∧
    compOpW opW (castComp ht c) = compOpW opW c ∧
    compLitW (castComp ht c) = compLitW c ∧
    compSampCount (castComp ht c) = compSampCount c ∧
    compNodes (castComp ht c) = compNodes c := by
  subst ht; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem castCompCtx_eq_self_kg {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S}
    (hΓ : Γ = Γ) (ht : t = t) (c : Comp O I Γ t) :
    castCompCtx hΓ ht c = c := rfl

private theorem mapExpr_tight_eq_kg {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    (H : OpsHom S₁ S₂ O₁ O₂) (opL opW : O₂.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      tightExprLen opL (mapExpr H e) = tightExprLen (opL ∘ H.fOp) e ∧
      exprOpW opW (mapExpr H e) = exprOpW (opW ∘ H.fOp) e ∧
      exprLitW (mapExpr H e) = exprLitW e ∧
      exprNodes (mapExpr H e) = exprNodes e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | op o a ih =>
      obtain ⟨l1, w1, lw1, nd1⟩ := ih
      obtain ⟨cl, cw, clw, cnd⟩ := castExpr_tight_eq_kg opL opW (H.cod_eq o).symm
        (.op (H.fOp o) (castExpr (H.dom_eq o) (mapExpr H a)))
      obtain ⟨al, aw, alw, and1⟩ := castExpr_tight_eq_kg opL opW (H.dom_eq o) (mapExpr H a)
      dsimp only [mapExpr]
      rw [cl, cw, clw, cnd]
      dsimp only [tightExprLen, exprOpW, exprLitW, exprNodes]
      rw [al, aw, alw, and1, l1, w1, lw1, nd1]
      exact ⟨rfl, rfl, rfl, rfl⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      obtain ⟨l1, w1, lw1, nd1⟩ := ih
      exact ⟨by simp only [mapExpr, tightExprLen, l1], by simp only [mapExpr, exprOpW, w1],
        by simp only [mapExpr, exprLitW, lw1], by simp only [mapExpr, exprNodes, nd1]⟩
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 =>
      obtain ⟨l1, w1, lw1, nd1⟩ := ih1
      obtain ⟨l2, w2, lw2, nd2⟩ := ih2
      exact ⟨by simp only [mapExpr, tightExprLen, l1, l2], by simp only [mapExpr, exprOpW, w1, w2],
        by simp only [mapExpr, exprLitW, lw1, lw2], by simp only [mapExpr, exprNodes, nd1, nd2]⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      obtain ⟨l1, w1, lw1, nd1⟩ := ih1
      obtain ⟨l2, w2, lw2, nd2⟩ := ih2
      obtain ⟨l3, w3, lw3, nd3⟩ := ih3
      exact ⟨by simp only [mapExpr, tightExprLen, l1, l2, l3],
        by simp only [mapExpr, exprOpW, w1, w2, w3],
        by simp only [mapExpr, exprLitW, lw1, lw2, lw3],
        by simp only [mapExpr, exprNodes, nd1, nd2, nd3]⟩

private theorem mapComp_tightSamp_eq_kg {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (opL opW : O₂.Op → ℕ) (tagL : I₂.Tag → ℕ) (sampL : ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      tightCompLenSamp opL tagL sampL (mapComp H HI c) =
        tightCompLenSamp (opL ∘ H.fOp) (tagL ∘ HI.fTag) sampL c ∧
      compOpW opW (mapComp H HI c) = compOpW (opW ∘ H.fOp) c ∧
      compLitW (mapComp H HI c) = compLitW c ∧
      compSampCount (mapComp H HI c) = compSampCount c ∧
      compNodes (mapComp H HI c) = compNodes c := by
  intro Γ t c
  induction c with
  | ret e =>
      obtain ⟨l1, w1, lw1, nd1⟩ := mapExpr_tight_eq_kg H opL opW e
      exact ⟨l1, w1, lw1, rfl, by simp only [mapComp, compNodes, nd1]⟩
  | sample s e =>
      obtain ⟨l1, w1, lw1, nd1⟩ := mapExpr_tight_eq_kg H opL opW e
      obtain ⟨cl, cw, clw, cs, cnd⟩ := castComp_tightSamp_eq_kg opL opW tagL sampL (HI.sTy_eq s).symm
        (.sample (HI.fSamp s) (castExpr (HI.sDom_eq s) (mapExpr H e)))
      obtain ⟨al, aw, alw, and1⟩ := castExpr_tight_eq_kg opL opW (HI.sDom_eq s) (mapExpr H e)
      dsimp only [mapComp]
      rw [cl, cw, clw, cs, cnd]
      dsimp only [tightCompLenSamp, compOpW, compLitW, compSampCount, compNodes]
      rw [al, aw, alw, and1, l1, w1, lw1, nd1]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | query g e =>
      obtain ⟨l1, w1, lw1, nd1⟩ := mapExpr_tight_eq_kg H opL opW e
      obtain ⟨cl, cw, clw, cs, cnd⟩ := castComp_tightSamp_eq_kg opL opW tagL sampL (HI.qCod_eq g).symm
        (.query (HI.fTag g) (castExpr (HI.qDom_eq g) (mapExpr H e)))
      obtain ⟨al, aw, alw, and1⟩ := castExpr_tight_eq_kg opL opW (HI.qDom_eq g) (mapExpr H e)
      dsimp only [mapComp]
      rw [cl, cw, clw, cs, cnd]
      dsimp only [tightCompLenSamp, compOpW, compLitW, compSampCount, compNodes]
      rw [al, aw, alw, and1, l1, w1, lw1, nd1]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | bind c k ihc ihk =>
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ihc
      obtain ⟨l2, w2, lw2, s2, nd2⟩ := ihk
      exact ⟨by simp only [mapComp, tightCompLenSamp, l1, l2], by simp only [mapComp, compOpW, w1, w2],
        by simp only [mapComp, compLitW, lw1, lw2], by simp only [mapComp, compSampCount, s1, s2],
        by simp only [mapComp, compNodes, nd1, nd2]⟩
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      obtain ⟨lb, wb, lwb, ndb⟩ := mapExpr_tight_eq_kg H opL opW b
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ihc
      obtain ⟨l2, w2, lw2, s2, nd2⟩ := ihd
      exact ⟨by simp only [mapComp, tightCompLenSamp, lb, l1, l2],
        by simp only [mapComp, compOpW, wb, w1, w2],
        by simp only [mapComp, compLitW, lwb, lw1, lw2],
        by simp only [mapComp, compSampCount, s1, s2],
        by simp only [mapComp, compNodes, ndb, nd1, nd2]⟩
  | iter _ e b ih | findM _ e b ih | anyM _ e b ih | mapM _ e b ih =>
      obtain ⟨le1, we1, lwe1, nde1⟩ := mapExpr_tight_eq_kg H opL opW e
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ih
      exact ⟨by simp only [mapComp, tightCompLenSamp, le1, l1],
        by simp only [mapComp, compOpW, we1, w1],
        by simp only [mapComp, compLitW, lwe1, lw1],
        by simp only [mapComp, compSampCount, s1],
        by simp only [mapComp, compNodes, nde1, nd1]⟩
  | consumeFirstM _ l p mk ih =>
      obtain ⟨ll, wl, lwl, ndl⟩ := mapExpr_tight_eq_kg H opL opW l
      obtain ⟨lm, wm, lwm, ndm⟩ := mapExpr_tight_eq_kg H opL opW mk
      obtain ⟨lp, wp, lwp, sp, ndp⟩ := ih
      exact ⟨by simp only [mapComp, tightCompLenSamp, ll, lm, lp],
        by simp only [mapComp, compOpW, wl, wm, wp],
        by simp only [mapComp, compLitW, lwl, lwm, lwp],
        by simp only [mapComp, compSampCount, sp],
        by simp only [mapComp, compNodes, ndl, ndm, ndp]⟩
  | foldM _ l z f ih =>
      obtain ⟨ll, wl, lwl, ndl⟩ := mapExpr_tight_eq_kg H opL opW l
      obtain ⟨lz, wz, lwz, ndz⟩ := mapExpr_tight_eq_kg H opL opW z
      obtain ⟨lf, wf, lwf, sf, ndf⟩ := ih
      exact ⟨by simp only [mapComp, tightCompLenSamp, ll, lz, lf],
        by simp only [mapComp, compOpW, wl, wz, wf],
        by simp only [mapComp, compLitW, lwl, lwz, lwf],
        by simp only [mapComp, compSampCount, sf],
        by simp only [mapComp, compNodes, ndl, ndz, ndf]⟩

private theorem reSampC_tightSamp_eq_kg {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opL opW : O.Op → ℕ) (tagL : I.Tag → ℕ) (sampL : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      tightCompLenSamp (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I f)
        opL tagL sampL (reSampC f c) = tightCompLenSamp opL tagL sampL c ∧
      compOpW opW (reSampC f c) = compOpW opW c ∧
      compLitW (reSampC f c) = compLitW c ∧
      compSampCount (reSampC f c) = compSampCount c ∧
      compNodes (reSampC f c) = compNodes c := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ih1
      obtain ⟨l2, w2, lw2, s2, nd2⟩ := ih2
      exact ⟨by simp only [reSampC, tightCompLenSamp, l1, l2], by simp only [reSampC, compOpW, w1, w2],
        by simp only [reSampC, compLitW, lw1, lw2], by simp only [reSampC, compSampCount, s1, s2],
        by simp only [reSampC, compNodes, nd1, nd2]⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ih
      exact ⟨by simp only [reSampC, tightCompLenSamp, l1], by simp only [reSampC, compOpW, w1],
        by simp only [reSampC, compLitW, lw1], by simp only [reSampC, compSampCount, s1],
        by simp only [reSampC, compNodes, nd1]⟩

private theorem qFree_of_untabled_kg {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {ι' : Type} {T' : OracleSpec ι'} {tbl : OpQTbl O T'}
    (htbl : ∀ o, P o → (tbl o).isSome = false) :
    ∀ {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}, ExprOps P e → qFree tbl e = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o _ ih =>
      intro h; simp only [qFree, htbl o h.1, ih h.2, Bool.not_false, Bool.and_self]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => intro h; exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 =>
      intro h; simp only [qFree, ih1 h.1, ih2 h.2, Bool.and_self]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      intro h; simp only [qFree, ih1 h.1, ih2 h.2.1, ih3 h.2.2, Bool.and_self]

private theorem liftE_of_qFree_eq_ret_kg {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (hq : qFree tbl e = true) :
    liftE I Emb tbl (noStbl I) e = .ret e := by
  cases e with
  | op o _ =>
      cases h : tbl o
      · simp [liftE, Computational.Proofs.ReductionDsl.OpQuery.guardQ, qFree, h] at hq ⊢; exact hq
      · simp [qFree, h] at hq
  | _ => simp [liftE, Computational.Proofs.ReductionDsl.OpQuery.guardQ, hq]

private theorem liftC_tightSamp_eq_kg {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (htbl : ∀ o, P o → (tbl o).isSome = false)
    (opL opW : O.Op → ℕ) (tagL : (withOpQ I Emb tbl (noStbl I)).Tag → ℕ) (sampL : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps P c →
      tightCompLenSamp opL tagL sampL (liftC I Emb tbl (noStbl I) c) =
        tightCompLenSamp opL (fun g => tagL (.inr (.inr g))) sampL c ∧
      compOpW opW (liftC I Emb tbl (noStbl I) c) = compOpW opW c ∧
      compLitW (liftC I Emb tbl (noStbl I) c) = compLitW c ∧
      compSampCount (liftC I Emb tbl (noStbl I) c) = compSampCount c ∧
      compNodes (liftC I Emb tbl (noStbl I) c) = compNodes c := by
  intro Γ t c
  induction c with
  | ret e =>
      intro hp
      have hq := qFree_of_untabled_kg htbl hp
      simp only [liftC, liftE_of_qFree_eq_ret_kg I Emb tbl e hq]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | sample s e =>
      intro hp
      have hq := qFree_of_untabled_kg htbl hp
      have hs : (noStbl (T' := T') I s).isSome = false := rfl
      simp only [liftC, hs, hq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | query g e =>
      intro hp
      have hq := qFree_of_untabled_kg htbl hp
      simp only [liftC, hq, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | bind c k ihc ihk =>
      intro hp
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ihc hp.1
      obtain ⟨l2, w2, lw2, s2, nd2⟩ := ihk hp.2
      exact ⟨by simp only [liftC, tightCompLenSamp, l1, l2], by simp only [liftC, compOpW, w1, w2],
        by simp only [liftC, compLitW, lw1, lw2], by simp only [liftC, compSampCount, s1, s2],
        by simp only [liftC, compNodes, nd1, nd2]⟩
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      intro hp
      have hq := qFree_of_untabled_kg htbl hp.1
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ihc hp.2.1
      obtain ⟨l2, w2, lw2, s2, nd2⟩ := ihd hp.2.2
      simp only [liftC, hq, ↓reduceIte]
      exact ⟨by simp only [tightCompLenSamp, l1, l2], by simp only [compOpW, w1, w2],
        by simp only [compLitW, lw1, lw2], by simp only [compSampCount, s1, s2],
        by simp only [compNodes, nd1, nd2]⟩
  | iter _ e b ih | findM _ e b ih | anyM _ e b ih | mapM _ e b ih =>
      intro hp
      have hq := qFree_of_untabled_kg htbl hp.1
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ih hp.2
      simp only [liftC, hq, ↓reduceIte]
      exact ⟨by simp only [tightCompLenSamp, l1], by simp only [compOpW, w1],
        by simp only [compLitW, lw1], by simp only [compSampCount, s1],
        by simp only [compNodes, nd1]⟩
  | consumeFirstM _ l p mk ih =>
      intro hp
      have hq : (qFree tbl l && qFree tbl mk) = true := by
        simp only [qFree_of_untabled_kg htbl hp.1, qFree_of_untabled_kg htbl hp.2.2, Bool.and_self]
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ih hp.2.1
      simp only [liftC, hq, ↓reduceIte]
      exact ⟨by simp only [tightCompLenSamp, l1], by simp only [compOpW, w1],
        by simp only [compLitW, lw1], by simp only [compSampCount, s1],
        by simp only [compNodes, nd1]⟩
  | foldM _ l z f ih =>
      intro hp
      have hq : (qFree tbl l && qFree tbl z) = true := by
        simp only [qFree_of_untabled_kg htbl hp.1, qFree_of_untabled_kg htbl hp.2.1, Bool.and_self]
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ih hp.2.2
      simp only [liftC, hq, ↓reduceIte]
      exact ⟨by simp only [tightCompLenSamp, l1], by simp only [compOpW, w1],
        by simp only [compLitW, lw1], by simp only [compSampCount, s1],
        by simp only [compNodes, nd1]⟩

private theorem inlR_tightSamp_eq_kg {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (I' : Iface S T') (Rt : RestQ S T') (opL opW : O.Op → ℕ)
    (tagL : (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest I' Rt).Tag → ℕ) (sampL : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I' Γ t),
      tightCompLenSamp opL tagL sampL (Comp.inlR I' Rt c) =
        tightCompLenSamp opL (fun g => tagL (.inl g)) sampL c ∧
      compOpW opW (Comp.inlR I' Rt c) = compOpW opW c ∧
      compLitW (Comp.inlR I' Rt c) = compLitW c ∧
      compSampCount (Comp.inlR I' Rt c) = compSampCount c ∧
      compNodes (Comp.inlR I' Rt c) = compNodes c := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ih1
      obtain ⟨l2, w2, lw2, s2, nd2⟩ := ih2
      exact ⟨by simp only [Comp.inlR, tightCompLenSamp, l1, l2],
        by simp only [Comp.inlR, compOpW, w1, w2],
        by simp only [Comp.inlR, compLitW, lw1, lw2],
        by simp only [Comp.inlR, compSampCount, s1, s2],
        by simp only [Comp.inlR, compNodes, nd1, nd2]⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ih
      exact ⟨by simp only [Comp.inlR, tightCompLenSamp, l1], by simp only [Comp.inlR, compOpW, w1],
        by simp only [Comp.inlR, compLitW, lw1], by simp only [Comp.inlR, compSampCount, s1],
        by simp only [Comp.inlR, compNodes, nd1]⟩

private theorem exprUnInl_tight_eq_kg {S : Sig} {O₁ O₂ : Ops S} (opL opW : O₁.Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ t) (he : ExprOps IsInlOp e),
      tightExprLen opL (exprUnInl e he) = tightExprLen (Sum.elim opL (fun _ => 0)) e ∧
      exprOpW opW (exprUnInl e he) = exprOpW (Sum.elim opW (fun _ => 0)) e ∧
      exprLitW (exprUnInl e he) = exprLitW e ∧
      exprNodes (exprUnInl e he) = exprNodes e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  | op o _ ih =>
      intro he
      rcases o with o₁ | _
      · obtain ⟨l1, w1, lw1, nd1⟩ := ih he.2
        exact ⟨by dsimp only [exprUnInl, tightExprLen, Sum.elim_inl]; exact congrArg (· + opL o₁) l1,
          by dsimp only [exprUnInl, exprOpW, Sum.elim_inl]; exact congrArg (opW o₁ + ·) w1,
          by dsimp only [exprUnInl, exprLitW]; exact lw1,
          by dsimp only [exprUnInl, exprNodes]; exact congrArg (1 + ·) nd1⟩
      · exact nomatch he.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      intro he
      obtain ⟨l1, w1, lw1, nd1⟩ := ih he
      exact ⟨by simp only [exprUnInl, tightExprLen, l1], by simp only [exprUnInl, exprOpW, w1],
        by simp only [exprUnInl, exprLitW, lw1], by simp only [exprUnInl, exprNodes, nd1]⟩
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 =>
      intro he
      obtain ⟨l1, w1, lw1, nd1⟩ := ih1 he.1
      obtain ⟨l2, w2, lw2, nd2⟩ := ih2 he.2
      exact ⟨by simp only [exprUnInl, tightExprLen, l1, l2], by simp only [exprUnInl, exprOpW, w1, w2],
        by simp only [exprUnInl, exprLitW, lw1, lw2], by simp only [exprUnInl, exprNodes, nd1, nd2]⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      intro he
      obtain ⟨l1, w1, lw1, nd1⟩ := ih1 he.1
      obtain ⟨l2, w2, lw2, nd2⟩ := ih2 he.2.1
      obtain ⟨l3, w3, lw3, nd3⟩ := ih3 he.2.2
      exact ⟨by simp only [exprUnInl, tightExprLen, l1, l2, l3],
        by simp only [exprUnInl, exprOpW, w1, w2, w3],
        by simp only [exprUnInl, exprLitW, lw1, lw2, lw3],
        by simp only [exprUnInl, exprNodes, nd1, nd2, nd3]⟩

private theorem compUnInl_tightSamp_eq_kg {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opL opW : O₁.Op → ℕ) (tagL : I.Tag → ℕ) (sampL : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c),
      tightCompLenSamp opL tagL sampL (compUnInl c h) =
        tightCompLenSamp (Sum.elim opL (fun _ => 0)) tagL sampL c ∧
      compOpW opW (compUnInl c h) = compOpW (Sum.elim opW (fun _ => 0)) c ∧
      compLitW (compUnInl c h) = compLitW c ∧
      compSampCount (compUnInl c h) = compSampCount c ∧
      compNodes (compUnInl c h) = compNodes c := by
  intro Γ t c
  induction c with
  | ret e =>
      intro h
      obtain ⟨l1, w1, lw1, nd1⟩ := exprUnInl_tight_eq_kg opL opW e h
      exact ⟨l1, w1, lw1, rfl, by simp only [compUnInl, compNodes, nd1]⟩
  | sample _ e =>
      intro h
      obtain ⟨l1, w1, lw1, nd1⟩ := exprUnInl_tight_eq_kg opL opW e h
      exact ⟨by simp only [compUnInl, tightCompLenSamp, l1], by simp only [compUnInl, compOpW, w1],
        by simp only [compUnInl, compLitW, lw1], rfl, by simp only [compUnInl, compNodes, nd1]⟩
  | query _ e =>
      intro h
      obtain ⟨l1, w1, lw1, nd1⟩ := exprUnInl_tight_eq_kg opL opW e h
      exact ⟨by simp only [compUnInl, tightCompLenSamp, l1], by simp only [compUnInl, compOpW, w1],
        by simp only [compUnInl, compLitW, lw1], rfl, by simp only [compUnInl, compNodes, nd1]⟩
  | bind _ _ ih1 ih2 =>
      intro h
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ih1 h.1
      obtain ⟨l2, w2, lw2, s2, nd2⟩ := ih2 h.2
      exact ⟨by simp only [compUnInl, tightCompLenSamp, l1, l2],
        by simp only [compUnInl, compOpW, w1, w2], by simp only [compUnInl, compLitW, lw1, lw2],
        by simp only [compUnInl, compSampCount, s1, s2], by simp only [compUnInl, compNodes, nd1, nd2]⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      intro h
      obtain ⟨lb, wb, lwb, ndb⟩ := exprUnInl_tight_eq_kg opL opW b h.1
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ih1 h.2.1
      obtain ⟨l2, w2, lw2, s2, nd2⟩ := ih2 h.2.2
      exact ⟨by simp only [compUnInl, tightCompLenSamp, lb, l1, l2],
        by simp only [compUnInl, compOpW, wb, w1, w2], by simp only [compUnInl, compLitW, lwb, lw1, lw2],
        by simp only [compUnInl, compSampCount, s1, s2],
        by simp only [compUnInl, compNodes, ndb, nd1, nd2]⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      intro h
      obtain ⟨le1, we1, lwe1, nde1⟩ := exprUnInl_tight_eq_kg opL opW e h.1
      obtain ⟨l1, w1, lw1, s1, nd1⟩ := ih h.2
      exact ⟨by simp only [compUnInl, tightCompLenSamp, le1, l1],
        by simp only [compUnInl, compOpW, we1, w1], by simp only [compUnInl, compLitW, lwe1, lw1],
        by simp only [compUnInl, compSampCount, s1], by simp only [compUnInl, compNodes, nde1, nd1]⟩
  | consumeFirstM _ l _ mk ih =>
      intro h
      obtain ⟨ll, wl, lwl, ndl⟩ := exprUnInl_tight_eq_kg opL opW l h.1
      obtain ⟨lm, wm, lwm, ndm⟩ := exprUnInl_tight_eq_kg opL opW mk h.2.2
      obtain ⟨lp, wp, lwp, sp, ndp⟩ := ih h.2.1
      exact ⟨by simp only [compUnInl, tightCompLenSamp, ll, lm, lp],
        by simp only [compUnInl, compOpW, wl, wm, wp], by simp only [compUnInl, compLitW, lwl, lwm, lwp],
        by simp only [compUnInl, compSampCount, sp],
        by simp only [compUnInl, compNodes, ndl, ndm, ndp]⟩
  | foldM _ l z _ ih =>
      intro h
      obtain ⟨ll, wl, lwl, ndl⟩ := exprUnInl_tight_eq_kg opL opW l h.1
      obtain ⟨lz, wz, lwz, ndz⟩ := exprUnInl_tight_eq_kg opL opW z h.2.1
      obtain ⟨lf, wf, lwf, sf, ndf⟩ := ih h.2.2
      exact ⟨by simp only [compUnInl, tightCompLenSamp, ll, lz, lf],
        by simp only [compUnInl, compOpW, wl, wz, wf], by simp only [compUnInl, compLitW, lwl, lwz, lwf],
        by simp only [compUnInl, compSampCount, sf],
        by simp only [compUnInl, compNodes, ndl, ndz, ndf]⟩

private theorem pureAdapterRedOf_tightSamp_eq_kg (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt)
      .unit .unit .bool .bool)
    (tagL' : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.adapterIface ℓ X25519Pt (BhG S ℓ)
      MP₀ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)).Tag → ℕ)
    (hTag : ∀ g, tagL' (.inl (.inr (.inr g))) = hop1E2ETagLen g)
    (opI : CompOps IsInlOp R_orig.init) (opH : CompOps IsInlOp R_orig.handle)
    (opF : CompOps IsInlOp R_orig.finish) :
    let P_pure := withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)
    (tightCompLenSamp hop1KeygenOpLen tagL' 81 P_pure.init =
      tightCompLenSamp (Sum.elim hop1KeygenOpLen (fun _ => 0)) hop1E2ETagLen 81 R_orig.init ∧
     tightCompLenSamp hop1KeygenOpLen tagL' 81 P_pure.handle =
      tightCompLenSamp (Sum.elim hop1KeygenOpLen (fun _ => 0)) hop1E2ETagLen 81 R_orig.handle ∧
     tightCompLenSamp hop1KeygenOpLen tagL' 81 P_pure.finish =
      tightCompLenSamp (Sum.elim hop1KeygenOpLen (fun _ => 0)) hop1E2ETagLen 81 R_orig.finish) ∧
    (compOpW hop1KeygenOpW P_pure.init = compOpW (Sum.elim hop1KeygenOpW (fun _ => 0)) R_orig.init ∧
     compOpW hop1KeygenOpW P_pure.handle = compOpW (Sum.elim hop1KeygenOpW (fun _ => 0)) R_orig.handle ∧
     compOpW hop1KeygenOpW P_pure.finish = compOpW (Sum.elim hop1KeygenOpW (fun _ => 0)) R_orig.finish) ∧
    (compLitW P_pure.init = compLitW R_orig.init ∧
     compLitW P_pure.handle = compLitW R_orig.handle ∧
     compLitW P_pure.finish = compLitW R_orig.finish) ∧
    (compSampCount P_pure.init = compSampCount R_orig.init ∧
     compSampCount P_pure.handle = compSampCount R_orig.handle ∧
     compSampCount P_pure.finish = compSampCount R_orig.finish) ∧
    (compNodes P_pure.init = compNodes R_orig.init ∧
     compNodes P_pure.handle = compNodes R_orig.handle ∧
     compNodes P_pure.finish = compNodes R_orig.finish) := by
  intro P_pure
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ)
  let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  have hTbl : ∀ o, IsInlOp o → (Tbl o).isSome = false := by
    rintro (_ | _) h <;> [rfl; exact nomatch h]
  have hPhase : ∀ {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
      (c_at : Comp (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
        (e2eBhAdapterIface S ℓ X25519Pt) Γ t)
      (hOp : CompOps IsInlOp c_at)
      (hUn : CompOps IsInlOp (Comp.inlR (withOpQ I_r Emb Tbl (noStbl I_r))
        (adapterRest ℓ X25519Pt (BhG S ℓ))
        (liftC I_r Emb Tbl (noStbl I_r)
          (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt)
            (atomicSampFn ℓ X25519Pt w hw0) c_at)))),
      let c_pure := compUnInl _ hUn
      tightCompLenSamp hop1KeygenOpLen tagL' 81 c_pure =
        tightCompLenSamp (Sum.elim hop1KeygenOpLen (fun _ => 0)) hop1E2ETagLen 81 c_at ∧
      compOpW hop1KeygenOpW c_pure = compOpW (Sum.elim hop1KeygenOpW (fun _ => 0)) c_at ∧
      compLitW c_pure = compLitW c_at ∧
      compSampCount c_pure = compSampCount c_at ∧
      compNodes c_pure = compNodes c_at := by
    intro Γ t c_at hOp hUn c_pure
    have hReOp : CompOps IsInlOp (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt)
        (atomicSampFn ℓ X25519Pt w hw0) c_at) :=
      (Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC _ _ c_at).2 hOp
    obtain ⟨l1, w1, lw1, s1, nd1⟩ := reSampC_tightSamp_eq_kg
      (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
      (Sum.elim hop1KeygenOpLen (fun _ => 0)) (Sum.elim hop1KeygenOpW (fun _ => 0))
      hop1E2ETagLen 81 c_at
    have hTagEq : (fun g => tagL' (.inl (.inr (.inr g)))) = hop1E2ETagLen := funext hTag
    obtain ⟨l2, w2, lw2, s2, nd2⟩ := liftC_tightSamp_eq_kg I_r Emb Tbl hTbl
      (Sum.elim hop1KeygenOpLen (fun _ => 0)) (Sum.elim hop1KeygenOpW (fun _ => 0))
      (fun g => tagL' (.inl g)) 81 _ hReOp
    rw [hTagEq] at l2
    obtain ⟨l3, w3, lw3, s3, nd3⟩ := inlR_tightSamp_eq_kg
      (O := atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (withOpQ I_r Emb Tbl (noStbl I_r))
      (adapterRest ℓ X25519Pt (BhG S ℓ))
      (Sum.elim hop1KeygenOpLen (fun _ => 0)) (Sum.elim hop1KeygenOpW (fun _ => 0)) tagL' 81 _
    obtain ⟨l4, w4, lw4, s4, nd4⟩ :=
      compUnInl_tightSamp_eq_kg hop1KeygenOpLen hop1KeygenOpW tagL' 81 _ hUn
    exact ⟨l4.trans (l3.trans (l2.trans l1)), w4.trans (w3.trans (w2.trans w1)),
      lw4.trans (lw3.trans (lw2.trans lw1)), s4.trans (s3.trans (s2.trans s1)),
      nd4.trans (nd3.trans (nd2.trans nd1))⟩
  obtain ⟨lI', wI', lwI', sI', ndI'⟩ := hPhase R_orig.init opI _
  obtain ⟨lH', wH', lwH', sH', ndH'⟩ := hPhase R_orig.handle opH _
  obtain ⟨lF', wF', lwF', sF', ndF'⟩ := hPhase R_orig.finish opF _
  exact ⟨⟨lI', lH', lF'⟩, ⟨wI', wH', wF'⟩, ⟨lwI', lwH', lwF'⟩, ⟨sI', sH', sF'⟩, ⟨ndI', ndH', ndF'⟩⟩

private theorem mapComp_e2eKeygen_tightSamp_eq_kg (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t) :
    tightCompLenSamp (Sum.elim hop1KeygenOpLen (fun _ => 0)) hop1E2ETagLen 81
      (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c) =
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 c ∧
    compOpW (Sum.elim hop1KeygenOpW (fun _ => 0))
      (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c) =
      compOpW (e2eKeygenOpW ℓ) c ∧
    compLitW (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c) =
      compLitW c ∧
    compSampCount (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c) =
      compSampCount c ∧
    compNodes (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c) =
      compNodes c := by
  obtain ⟨ml, mw, mlw, ms, mnd⟩ := mapComp_tightSamp_eq_kg (adapterOpsHom ℓ x25519DecT x25519EncT)
    (adapterIfaceHom S ℓ X25519Pt) (Sum.elim hop1KeygenOpLen (fun _ => 0))
    (Sum.elim hop1KeygenOpW (fun _ => 0)) hop1E2ETagLen 81 c
  have hOpL : ((Sum.elim hop1KeygenOpLen (fun _ => 0) :
      (atomicAdapterOps ℓ x25519DecT x25519EncT).Op → ℕ) ∘
      (adapterOpsHom ℓ x25519DecT x25519EncT).fOp) = e2eKeygenOpL ℓ := by
    funext o; cases o <;> rfl
  have hOpW : ((Sum.elim hop1KeygenOpW (fun _ => 0) :
      (atomicAdapterOps ℓ x25519DecT x25519EncT).Op → ℕ) ∘
      (adapterOpsHom ℓ x25519DecT x25519EncT).fOp) = e2eKeygenOpW ℓ := by
    funext o; cases o <;> rfl
  exact ⟨ml.trans
      (congrArg (fun f => tightCompLenSamp f
        (hop1E2ETagLen ∘ (adapterIfaceHom S ℓ X25519Pt).fTag) 81 c) hOpL),
    mw.trans (congrArg (fun f => compOpW f c) hOpW), mlw, ms, mnd⟩

private theorem adapterChainKeygen_tightSamp_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (R_prog : Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.CliToModelAdapterProgHonest
      S ℓ x25519DecT x25519EncT)
    (hOp :
      let R_at := mapCostedReduction
        (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog
      CompOps IsInlOp R_at.init ∧ CompOps IsInlOp R_at.handle ∧ CompOps IsInlOp R_at.finish) :
    let R_at := mapCostedReduction
      (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0 R_at)
    (tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.init =
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.init ∧
     tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.handle =
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.handle ∧
     tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.finish =
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.finish) ∧
    (compOpW hop1KeygenOpW P_sat.init = compOpW (e2eKeygenOpW ℓ) R_prog.init ∧
     compOpW hop1KeygenOpW P_sat.handle = compOpW (e2eKeygenOpW ℓ) R_prog.handle ∧
     compOpW hop1KeygenOpW P_sat.finish = compOpW (e2eKeygenOpW ℓ) R_prog.finish) ∧
    (compLitW P_sat.init = compLitW R_prog.init ∧
     compLitW P_sat.handle = compLitW R_prog.handle ∧
     compLitW P_sat.finish = compLitW R_prog.finish) ∧
    (compSampCount P_sat.init = compSampCount R_prog.init ∧
     compSampCount P_sat.handle = compSampCount R_prog.handle ∧
     compSampCount P_sat.finish = compSampCount R_prog.finish) ∧
    (compNodes P_sat.init = compNodes R_prog.init ∧
     compNodes P_sat.handle = compNodes R_prog.handle ∧
     compNodes P_sat.finish = compNodes R_prog.finish) := by
  intro R_at P_sat
  obtain ⟨opI, opH, opF⟩ := hOp
  obtain ⟨⟨lI', lH', lF'⟩, ⟨wI', wH', wF'⟩, ⟨lwI', lwH', lwF'⟩, ⟨sI', sH', sF'⟩, ⟨ndI', ndH', ndF'⟩⟩ :=
    pureAdapterRedOf_tightSamp_eq_kg S ℓ (adapterBaseMP ℓ) w hw0 R_at hop1TagLen (fun _ => rfl)
      opI opH opF
  have hAtI : R_at.init = mapComp (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) R_prog.init := rfl
  have hAtH : R_at.handle = mapComp (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) R_prog.handle := by
    dsimp only [R_at, mapCostedReduction]
    exact castCompCtx_eq_self_kg _ _ _
  have hAtF : R_at.finish = mapComp (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) R_prog.finish := rfl
  obtain ⟨mlI, mwI, mlwI, msI, mndI⟩ := mapComp_e2eKeygen_tightSamp_eq_kg S ℓ R_prog.init
  obtain ⟨mlH, mwH, mlwH, msH, mndH⟩ := mapComp_e2eKeygen_tightSamp_eq_kg S ℓ R_prog.handle
  obtain ⟨mlF, mwF, mlwF, msF, mndF⟩ := mapComp_e2eKeygen_tightSamp_eq_kg S ℓ R_prog.finish
  exact ⟨⟨lI'.trans ((congrArg (tightCompLenSamp (Sum.elim hop1KeygenOpLen (fun _ => 0)) hop1E2ETagLen 81) hAtI).trans mlI),
     lH'.trans ((congrArg (tightCompLenSamp (Sum.elim hop1KeygenOpLen (fun _ => 0)) hop1E2ETagLen 81) hAtH).trans mlH),
     lF'.trans ((congrArg (tightCompLenSamp (Sum.elim hop1KeygenOpLen (fun _ => 0)) hop1E2ETagLen 81) hAtF).trans mlF)⟩,
    ⟨wI'.trans ((congrArg (compOpW (Sum.elim hop1KeygenOpW (fun _ => 0))) hAtI).trans mwI),
     wH'.trans ((congrArg (compOpW (Sum.elim hop1KeygenOpW (fun _ => 0))) hAtH).trans mwH),
     wF'.trans ((congrArg (compOpW (Sum.elim hop1KeygenOpW (fun _ => 0))) hAtF).trans mwF)⟩,
    ⟨lwI'.trans ((congrArg compLitW hAtI).trans mlwI),
     lwH'.trans ((congrArg compLitW hAtH).trans mlwH),
     lwF'.trans ((congrArg compLitW hAtF).trans mlwF)⟩,
    ⟨sI'.trans ((congrArg compSampCount hAtI).trans msI),
     sH'.trans ((congrArg compSampCount hAtH).trans msH),
     sF'.trans ((congrArg compSampCount hAtF).trans msF)⟩,
    ⟨ndI'.trans ((congrArg compNodes hAtI).trans mndI),
     ndH'.trans ((congrArg compNodes hAtH).trans mndH),
     ndF'.trans ((congrArg compNodes hAtF).trans mndF)⟩⟩

/-! ### Exact per-tag query/halt weights (`hop1TagQ_kg`) and `QueryCountsOK` -/

private theorem plainProg_app_kg {r : ℕ} {p q : RAMProgram r} (hp : PlainProg p) (hq : PlainProg q) :
    PlainProg (p ++ q) := plainProg_append.mpr ⟨hp, hq⟩

private theorem plainProg_cons_kg {r : ℕ} {i : RAMInstr r} {p : RAMProgram r}
    (hi : isPlainInstr i = true) (hp : PlainProg p) : PlainProg (i :: p) :=
  plainProg_cons.mpr ⟨hi, hp⟩

private theorem plainProg_flatMap_kg {r : ℕ} {α : Type} (l : List α) (f : α → RAMProgram r)
    (hf : ∀ x ∈ l, PlainProg (f x)) : PlainProg (l.flatMap f) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.flatMap_cons]
      exact plainProg_app_kg (hf a (by simp)) (ih fun x hx => hf x (by simp [hx]))

private theorem plainProg_iteC_kg {cnd : _root_.MainSecurity.RAMCond numRegs} {o : ℕ}
    {el th : ℕ → List (RAMInstr numRegs)}
    (hel : ∀ o', PlainProg (el o')) (hth : ∀ o', PlainProg (th o')) :
    PlainProg (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.iteC cnd o el th) := by
  unfold Computational.Proofs.WordRAM.Compile.MacroWord.Ser.iteC
  exact plainProg_cons_kg rfl (plainProg_app_kg (hel _) (plainProg_cons_kg rfl (hth _)))

private theorem plainProg_navCode_kg (π : List Bool) :
    PlainProg (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode π) := by
  unfold Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps
  refine plainProg_cons_kg rfl (plainProg_flatMap_kg π _ fun b _ => ?_)
  cases b <;> rfl

private theorem plainProg_wrConstSeq_kg (lenR : Fin numRegs) (bs : List Bool) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Native.SerI.wrConstSeq lenR bs o) := by
  induction bs generalizing o with
  | nil => rfl
  | cons b tl ih =>
      unfold Computational.Proofs.WordRAM.Native.SerI.wrConstSeq
      exact plainProg_app_kg (by cases b <;> rfl) (ih _)

private theorem plainProg_nserPrefixed_kg {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {t : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR t π)
    (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Native.SerI.nserPrefixed h13 pre A).code o) :=
  plainProg_app_kg (plainProg_wrConstSeq_kg lenR pre o) (hA _)

private theorem plainProg_nserBranch_kg {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {t u : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val)
    (A : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR t (π ++ [true]))
    (B : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, PlainProg (A.code o)) (hB : ∀ o, PlainProg (B.code o)) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserBranch h13 A B).code o) :=
  plainProg_app_kg (plainProg_navCode_kg π) (plainProg_cons_kg rfl (plainProg_iteC_kg hB hA))

private theorem plainProg_sessFlatSer_kg {S : Sig} [_root_.ReductionDsl.SigCodec S] {w : ℕ}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : Computational.Proofs.WordRAM.Native.SessQuerySer.tyFlat t = true)
      (π : List Bool) (o : ℕ),
      PlainProg ((Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (w := w) h13 t ht π).code o) := by
  intro t
  induction t with
  | base _ => intro _ π _o; exact plainProg_app_kg (plainProg_navCode_kg π) (plainProg_cons_kg rfl rfl)
  | unit => intro _ _ _; rfl
  | bool => intro _ π _o; exact plainProg_app_kg (plainProg_navCode_kg π) (plainProg_cons_kg rfl rfl)
  | nat => intro _ π _o; exact plainProg_app_kg (plainProg_navCode_kg π) (plainProg_cons_kg rfl rfl)
  | opt t iht =>
      intro ht π _o
      exact plainProg_app_kg (plainProg_navCode_kg π) (plainProg_iteC_kg
        (fun _ => plainProg_app_kg rfl (iht ht (π ++ [false]) _)) (fun _ => rfl))
  | prod t u iht ihu =>
      intro ht π o
      exact plainProg_app_kg (iht (Bool.and_eq_true_iff.1 ht).1 (π ++ [false]) o)
        (ihu (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _)
  | sum t u iht ihu =>
      intro ht π _o
      exact plainProg_app_kg (plainProg_navCode_kg π) (plainProg_cons_kg rfl (plainProg_iteC_kg
        (fun _ => plainProg_app_kg rfl (ihu (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _))
        (fun _ => plainProg_app_kg rfl (iht (Bool.and_eq_true_iff.1 ht).1 (π ++ [true]) _))))
  | list _ => intro ht _ _; exact Bool.noConfusion ht
  | tbl _ => intro ht _ _; exact Bool.noConfusion ht

private theorem plainProg_sidChalSer_kg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre π : List Bool) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sidChalSer
      (ℓ := ℓ) (Pt := Pt) S w h13 pre π).code o) := by
  unfold Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sidChalSer
  exact plainProg_nserBranch_kg h13 _ _
    (plainProg_nserPrefixed_kg h13 _ _ (plainProg_sessFlatSer_kg h13 _ _ _))
    (plainProg_nserBranch_kg h13 _ _
      (plainProg_nserPrefixed_kg h13 _ _ (plainProg_sessFlatSer_kg h13 _ _ _))
      (plainProg_nserBranch_kg h13 _ _
        (plainProg_nserPrefixed_kg h13 _ _ (plainProg_sessFlatSer_kg h13 _ _ _))
        (plainProg_nserPrefixed_kg h13 _ _ (plainProg_sessFlatSer_kg h13 _ _ _)))) o

private theorem plainProg_keyIndChalSer_kg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : ℕ) :
    PlainProg ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).code o) := by
  unfold keyIndChalSer
  repeat (
    refine plainProg_nserBranch_kg h13 _ _ (fun _ => ?_) (fun _ => ?_) _
    · first
      | exact plainProg_nserPrefixed_kg h13 _ _ (plainProg_sessFlatSer_kg h13 _ _ _) _
      | exact plainProg_sidChalSer_kg S w h13 _ _ _)
  exact plainProg_nserPrefixed_kg h13 _ _ (plainProg_sessFlatSer_kg h13 _ _ _) _

private theorem plainProg_nwSerCodeS_kg {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {stk : ℕ} {t : Ty S}
    (S0 : Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS w enc lenR stk t [])
    (src : Fin numRegs) (o : ℕ) (hS : ∀ o', PlainProg (S0.code o')) :
    PlainProg (nwSerCodeS S0 src o) :=
  plainProg_app_kg rfl (plainProg_app_kg (hS _) rfl)

private theorem plainProg_ofNSerI_kg {S₀ : Sig} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {lenR : Fin numRegs} {t : Ty S₀} {π : List Bool}
    (A : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR t π)
    (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS.ofNSerI A).code o) :=
  hA o

private theorem plainProg_nserNat_kg {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (π : List Bool) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Native.SerI.nserNat (S := S) (w := w) (enc := enc)
      h13 π).code o) := by
  unfold Computational.Proofs.WordRAM.Native.SerI.nserNat
  exact plainProg_app_kg (plainProg_navCode_kg π) (plainProg_cons_kg rfl rfl)

private theorem plainProg_cliSessIdxSer_kg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (gS : _root_.ReductionDsl.E2ESessionTag) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched.cliSessIdxSer
      (ℓ := ℓ) (Pt := Pt) w gS).code o) := by
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched.cliSessIdxSer
    Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.nsersProd
  exact plainProg_app_kg
    (plainProg_ofNSerI_kg _ (plainProg_nserPrefixed_kg _ _ _ (plainProg_nserNat_kg _ _)) _)
    (plainProg_ofNSerI_kg _ (plainProg_nserPrefixed_kg _ _ _ (plainProg_sessFlatSer_kg _ _ _ _)) _)

private theorem plainProg_cpFrame_kg (fr : Computational.Proofs.WordRAM.Native.Layout.Frame) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Native.Code.cpFrame fr o) := by
  induction fr generalizing o with
  | fixed k => rfl
  | listFixed k => rfl
  | seq f g ihf ihg =>
      unfold Computational.Proofs.WordRAM.Native.Code.cpFrame
      exact plainProg_app_kg (ihf o) (ihg _)

private theorem plainProg_ndes_and_ntag_kg {S : Sig} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    (∀ {t : Ty S} (L : Computational.Proofs.WordRAM.Native.Layout.Lay t)
      (hL : Computational.Proofs.WordRAM.Native.Des.LayW w L) (o : ℕ),
      PlainProg ((Computational.Proofs.WordRAM.Native.Des.ndes w enc hw L hL).code o)) ∧
    (∀ {t : Ty S} (T : Computational.Proofs.WordRAM.Native.Layout.TagLay t)
      (hT : Computational.Proofs.WordRAM.Native.Des.TagW w T) (o : ℕ),
      PlainProg ((Computational.Proofs.WordRAM.Native.Des.ntag w enc hw T hT).code o)) := by
  have goL : ∀ {t : Ty S} (L : Computational.Proofs.WordRAM.Native.Layout.Lay t)
      (hL : Computational.Proofs.WordRAM.Native.Des.LayW w L) (o : ℕ),
      PlainProg ((Computational.Proofs.WordRAM.Native.Des.ndes w enc hw L hL).code o) := by
    intro t L
    refine Computational.Proofs.WordRAM.Native.Layout.Lay.rec
      (motive_1 := fun _ L => ∀ hL o,
        PlainProg ((Computational.Proofs.WordRAM.Native.Des.ndes w enc hw L hL).code o))
      (motive_2 := fun _ T => ∀ hT o,
        PlainProg ((Computational.Proofs.WordRAM.Native.Des.ntag w enc hw T hT).code o))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ fr _ o => by
        dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
          Computational.Proofs.WordRAM.Native.DesI.ndesBase,
          Computational.Proofs.WordRAM.Native.Code.rdBase]
        exact plainProg_app_kg (plainProg_cons_kg rfl (plainProg_app_kg (plainProg_cpFrame_kg fr _) rfl)) rfl)
      (fun _ ih hL o => by
        dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
          Computational.Proofs.WordRAM.Native.DesComb.ndesOpt,
          Computational.Proofs.WordRAM.Native.DesComb.ndesOptCode]
        exact plainProg_app_kg rfl (plainProg_iteC_kg
          (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ih hL _) rfl)) (fun _ => rfl)))
      (fun _ _ ihL ihM hLM o => by
        dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
          Computational.Proofs.WordRAM.Native.DesComb.ndesSum,
          Computational.Proofs.WordRAM.Native.DesComb.ndesSumCode]
        exact plainProg_app_kg rfl (plainProg_iteC_kg
          (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihM hLM.2 _) rfl))
          (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihL hLM.1 _) rfl))))
      (fun _ _ ihL ihM hLM o => by
        dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
          Computational.Proofs.WordRAM.Native.DesComb.ndesProd]
        exact plainProg_app_kg rfl (plainProg_app_kg (ihL hLM.1 _)
          (plainProg_app_kg rfl (plainProg_app_kg (ihM hLM.2 _) rfl))))
      (fun _ ih hL o => by
        dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
          Computational.Proofs.WordRAM.Native.DesList.ndesList,
          Computational.Proofs.WordRAM.Native.DesList.ndesListCode]
        exact plainProg_app_kg rfl (plainProg_app_kg rfl (plainProg_cons_kg rfl
          (plainProg_app_kg rfl (plainProg_app_kg (ih hL _)
            (plainProg_app_kg rfl (plainProg_app_kg rfl (plainProg_cons_kg rfl rfl))))))))
      (fun _ ihT hT o => by
        dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
          Computational.Proofs.WordRAM.Native.DesTag.ndesTag,
          Computational.Proofs.WordRAM.Native.DesTag.ndesTagCode]
        exact plainProg_app_kg rfl (plainProg_app_kg rfl (ihT hT.2 _)))
      (fun _ ihL hL o => ihL hL o)
      (fun _ _ ihL ihT hLT o => by
        dsimp only [Computational.Proofs.WordRAM.Native.Des.ntag,
          Computational.Proofs.WordRAM.Native.DesTag.ntagCons,
          Computational.Proofs.WordRAM.Native.DesTag.ntagConsCode]
        exact plainProg_iteC_kg
          (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihT hLT.2 _) rfl))
          (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihL hLT.1 _) rfl)))
      L
  refine ⟨goL, fun {t} T hT o => ?_⟩
  exact Computational.Proofs.WordRAM.Native.Layout.TagLay.rec
    (motive_1 := fun _ L => ∀ hL o,
      PlainProg ((Computational.Proofs.WordRAM.Native.Des.ndes w enc hw L hL).code o))
    (motive_2 := fun _ T => ∀ hT o,
      PlainProg ((Computational.Proofs.WordRAM.Native.Des.ntag w enc hw T hT).code o))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ fr _ o => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesI.ndesBase,
        Computational.Proofs.WordRAM.Native.Code.rdBase]
      exact plainProg_app_kg (plainProg_cons_kg rfl (plainProg_app_kg (plainProg_cpFrame_kg fr _) rfl)) rfl)
    (fun _ ih hL o => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesComb.ndesOpt,
        Computational.Proofs.WordRAM.Native.DesComb.ndesOptCode]
      exact plainProg_app_kg rfl (plainProg_iteC_kg
        (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ih hL _) rfl)) (fun _ => rfl)))
    (fun _ _ ihL ihM hLM o => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesComb.ndesSum,
        Computational.Proofs.WordRAM.Native.DesComb.ndesSumCode]
      exact plainProg_app_kg rfl (plainProg_iteC_kg
        (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihM hLM.2 _) rfl))
        (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihL hLM.1 _) rfl))))
    (fun _ _ ihL ihM hLM o => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesComb.ndesProd]
      exact plainProg_app_kg rfl (plainProg_app_kg (ihL hLM.1 _)
        (plainProg_app_kg rfl (plainProg_app_kg (ihM hLM.2 _) rfl))))
    (fun _ ih hL o => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesList.ndesList,
        Computational.Proofs.WordRAM.Native.DesList.ndesListCode]
      exact plainProg_app_kg rfl (plainProg_app_kg rfl (plainProg_cons_kg rfl
        (plainProg_app_kg rfl (plainProg_app_kg (ih hL _)
          (plainProg_app_kg rfl (plainProg_app_kg rfl (plainProg_cons_kg rfl rfl))))))))
    (fun _ ihT hT o => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesTag.ndesTag,
        Computational.Proofs.WordRAM.Native.DesTag.ndesTagCode]
      exact plainProg_app_kg rfl (plainProg_app_kg rfl (ihT hT.2 _)))
    (fun _ ihL hL o => ihL hL o)
    (fun _ _ ihL ihT hLT o => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ntag,
        Computational.Proofs.WordRAM.Native.DesTag.ntagCons,
        Computational.Proofs.WordRAM.Native.DesTag.ntagConsCode]
      exact plainProg_iteC_kg
        (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihT hLT.2 _) rfl))
        (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihL hLT.1 _) rfl)))
    T hT o

private theorem plainProg_nwCode_kg {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {L : Computational.Proofs.WordRAM.Native.Layout.Lay t}
    (D : Computational.Proofs.WordRAM.Native.DesI.NDesI w enc L)
    (inp off dstR : Fin numRegs) (o : ℕ) (hD : ∀ o', PlainProg (D.code o')) :
    PlainProg (Computational.Proofs.WordRAM.Native.DesFOKN.nwCode D inp off dstR o) := by
  unfold Computational.Proofs.WordRAM.Native.DesFOKN.nwCode
  exact plainProg_app_kg rfl (plainProg_app_kg (hD _) rfl)

private theorem plainProg_sLayKDesCode_kg (ℓ kPt w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sLayKDesCode
      ℓ kPt w Pt hw t h o) :=
  plainProg_nwCode_kg _ _ _ _ _ ((plainProg_ndes_and_ntag_kg w _ hw).1 _ _)

private theorem plainProg_keyIndRespDesCode_kg (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (o : ℕ) : PlainProg (keyIndRespDesCode ℓ w Pt hw4 o) :=
  plainProg_nwCode_kg _ _ _ _ _ ((plainProg_ndes_and_ntag_kg w _ _).1 _ _)

private theorem plainProg_optBaseTailDesCode_kg (w o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.optBaseTailDesCode w o) := by
  unfold Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.optBaseTailDesCode
  exact plainProg_app_kg rfl (plainProg_iteC_kg (fun _ => rfl) (fun _ => rfl))

private theorem plainProg_ctlClampDesCode_kg (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.ctlClampDesCode ℓ w hw0 o) := by
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.ctlClampDesCode
  exact plainProg_app_kg rfl
    (plainProg_iteC_kg (plainProg_sLayKDesCode_kg ℓ _ w X25519Pt hw0 _ _) (fun _ => rfl))

private theorem plainProg_rrCheckBody0_kg (w o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrCheckBody0 w o) := by
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrCheckBody0
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrSomeArm0
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrAcceptedArm0
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrInnerIte0
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrChkNat0
  exact plainProg_app_kg (plainProg_app_kg (plainProg_app_kg rfl rfl)
    (plainProg_iteC_kg (fun _ => plainProg_app_kg rfl (plainProg_iteC_kg (fun _ =>
      plainProg_app_kg (plainProg_app_kg (plainProg_app_kg rfl rfl) rfl)
        (plainProg_iteC_kg (fun _ => plainProg_app_kg (plainProg_app_kg (plainProg_app_kg rfl rfl) rfl)
          (plainProg_iteC_kg (fun _ => rfl) (fun _ => rfl))) (fun _ => rfl))) (fun _ => rfl)))
      (fun _ => rfl))) rfl

private theorem plainProg_rrClampDesCode_kg (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrClampDesCode ℓ w hw0 o) := by
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrClampDesCode
  exact plainProg_app_kg (plainProg_rrCheckBody0_kg w o)
    (plainProg_iteC_kg (plainProg_sLayKDesCode_kg ℓ _ w X25519Pt hw0 _ _) (fun _ => rfl))

private theorem counts_query_kg (a b c d : Fin numRegs) :
    progQueryCount [RAMInstr.query (r := numRegs) a b c d] = 1 ∧
    progHaltCount [RAMInstr.query (r := numRegs) a b c d] = 0 ∧
    progMacroCount [RAMInstr.query (r := numRegs) a b c d] = 0 := ⟨rfl, rfl, rfl⟩

private theorem counts_codeQueryNS_zero_le_kg {stk lS lG : ℕ}
    {serC desC : ℕ → List (RAMInstr numRegs)} {cap : ℕ}
    (hS : ∀ o, PlainProg (serC o)) (hD : ∀ o, PlainProg (desC o))
    {offs : Computational.Proofs.WordRAM.Compile.Interface.Slots} {dst o : ℕ} :
    progQueryCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
    progHaltCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
    progMacroCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 0 := by
  obtain ⟨s1, s2, s3⟩ := plainProg_counts_zero (hS (o + 6))
  obtain ⟨d1, d2, d3⟩ := plainProg_counts_zero (hD (o + 6 + lS + 1 + lG + 4))
  have hG : progQueryCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 ∧
      progHaltCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 1 ∧
      progMacroCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 := ⟨rfl, rfl, rfl⟩
  obtain ⟨p1, p2, p3⟩ := plainProg_counts_zero (p := qSeg1S stk (offs.headD 0)) rfl
  obtain ⟨q1, q2, q3⟩ := plainProg_counts_zero (p := Computational.Proofs.WordRAM.Compile.QueryGN.qSeg3N) rfl
  obtain ⟨r1, r2, r3⟩ := plainProg_counts_zero (p := storeSlot
    Computational.Proofs.WordRAM.Compile.Phase.regX
    Computational.Proofs.WordRAM.Compile.QueryG.regD dst) rfl
  simp only [codeQueryNS, progQueryCount_append, progHaltCount_append, progMacroCount_append,
    counts_query_kg]
  omega

private def hop1E2ETagQ_kg : _root_.ReductionDsl.E2EAdapterTag → ℕ := fun _ => 1

private def hop1TagQ_kg {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} :
    (adapterCompileIfaceR S ℓ w hw0).Tag → ℕ
  | .inl (.inr (.inr _)) => 1
  | _ => 0

private theorem queryCountsOK_cliHop1QueryCodeTotal_tight_kg (S : Setup) (ℓ w : ℕ)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (capS : ℕ) :
    QueryCountsOK (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS)
      (@hop1TagQ_kg S ℓ w hw0) (@hop1TagQ_kg S ℓ w hw0) (@hop1TagQ_kg S ℓ w hw0) := by
  have hAll : ∀ g offs dst o,
      progQueryCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ_kg g ∧
      progHaltCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ_kg g ∧
      progMacroCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ_kg g := by
    intro g offs dst o
    rcases g with (⟨_, _⟩ | (s | g0)) | _
    · dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
      obtain ⟨h1, h2, h3⟩ := plainProg_counts_zero (p := storeSlot
        Computational.Proofs.WordRAM.Compile.Phase.regX
        Computational.Proofs.WordRAM.Compile.QueryG.regD dst) rfl
      omega
    · exact nomatch s
    · cases g0 with
      | ki =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le_kg
            (fun o' => plainProg_nwSerCodeS_kg _ _ o' (plainProg_ofNSerI_kg _
              (plainProg_keyIndChalSer_kg (ℓ := ℓ) (Pt := X25519Pt) S w
                Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true, false, false])))
            (plainProg_keyIndRespDesCode_kg ℓ w X25519Pt hw4) (offs := offs) (dst := dst) (o := o)
          exact ⟨q1, h1, m1.trans (Nat.zero_le 1)⟩
      | ctl =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le_kg
            (fun o' => plainProg_nwSerCodeS_kg _ _ o' (plainProg_ofNSerI_kg _
              (plainProg_sidChalSer_kg (ℓ := ℓ) (Pt := X25519Pt) S w
                Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true, false, true] [])))
            (plainProg_ctlClampDesCode_kg ℓ w hw0) (offs := offs) (dst := dst) (o := o)
          exact ⟨q1, h1, m1.trans (Nat.zero_le 1)⟩
      | tr | ch =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le_kg
            (fun o' => plainProg_nwSerCodeS_kg _ _ o' (plainProg_cliSessIdxSer_kg (Pt := X25519Pt) w _))
            (plainProg_sLayKDesCode_kg ℓ _ w X25519Pt hw0 _ _) (offs := offs) (dst := dst) (o := o)
          exact ⟨q1, h1, m1.trans (Nat.zero_le 1)⟩
      | dl | ij =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le_kg
            (fun o' => plainProg_nwSerCodeS_kg _ _ o' (plainProg_cliSessIdxSer_kg (Pt := X25519Pt) w _))
            (plainProg_rrClampDesCode_kg ℓ w hw0) (offs := offs) (dst := dst) (o := o)
          exact ⟨q1, h1, m1.trans (Nat.zero_le 1)⟩
      | cr =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le_kg
            (fun o' => plainProg_nwSerCodeS_kg _ _ o' (plainProg_cliSessIdxSer_kg (Pt := X25519Pt) w _))
            (plainProg_optBaseTailDesCode_kg w) (offs := offs) (dst := dst) (o := o)
          exact ⟨q1, h1, m1.trans (Nat.zero_le 1)⟩
    · dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
      obtain ⟨h1, h2, h3⟩ := plainProg_counts_zero (p := storeSlot
        Computational.Proofs.WordRAM.Compile.Phase.regX
        Computational.Proofs.WordRAM.Compile.QueryG.regD dst) rfl
      omega
  exact ⟨fun g offs dst o => (hAll g offs dst o).1,
    fun g offs dst o => (hAll g offs dst o).2.1,
    fun g offs dst o => (hAll g offs dst o).2.2⟩

private theorem plainExt_hop1EMF_kg (ℓ w : ℕ) (hWin : RAMWordWindow w) :
    PlainExt (hop1EMF ℓ w) := by
  have hFull := plainExt_compFullEMFInst ℓ X25519Pt w hWin
  have hLoop := plainExt_loopBase (atomicPureOps ℓ X25519Pt)
  have hEqOp : ∀ o : AtomicPureOp, o ≠ .spqrStateSplit →
      hop1ExtraTbl ℓ X25519Pt w o =
        Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compExtraTblInst
          ℓ X25519Pt w hWin o := by
    intro o ho
    rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compExtraTblInst_eq_orElse]
    cases o with
    | spqrStateSplit => exact absurd rfl ho
    | encodeSessionRecord =>
        simp [hop1ExtraTbl, InlineTbl.orElse,
          Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit.atomicSpqrStateSplitTbl,
          Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord.atomicEncodeSessionRecordTbl]
    | _ =>
        simp [hop1ExtraTbl, InlineTbl.orElse,
          Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit.atomicSpqrStateSplitTbl,
          Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord.atomicEncodeSessionRecordTbl]
  refine ⟨hFull.findB, hFull.anyB, hFull.mapB, hFull.foldrB, fun o ga la hga => ?_⟩
  by_cases ho : o = .spqrStateSplit
  · subst ho
    change PlainGen (Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE
      (Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase (atomicPureOps ℓ X25519Pt))
      (compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w)) |>.op .spqrStateSplit ga la)
    dsimp only [Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, compFullTbl,
      InlineTbl.orElse, hop1ExtraTbl]
    cases hB : (compBaseMFTbl ℓ X25519Pt w) .spqrStateSplit with
    | none =>
        simp only [reduceCtorEq, ↓reduceDIte]
        exact hLoop.op .spqrStateSplit ga la hga
    | some io =>
        have hF := hFull.op .spqrStateSplit ga la hga
        dsimp only [compFullEMFInst, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, compFullTbl,
          InlineTbl.orElse] at hF
        rw [hB] at hF
        exact hF
  · have hF := hFull.op o ga la hga
    dsimp only [hop1EMF, compFullEMFInst, compFullEMF, inlineE,
      Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, compFullTbl,
      InlineTbl.orElse] at hF ⊢
    rw [hEqOp o ho]
    exact hF

private theorem compQW_reSampC_kg {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compQW (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I f) qW (reSampC f cm) =
        compQW qW cm := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp [reSampC, compQW, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp [reSampC, compQW, ih]

private theorem compQW_compUnInl_kg {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp cm),
      compQW qW (compUnInl cm h) = compQW qW cm := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => intro _; rfl
  | bind _ _ ih1 ih2 => intro h; simp [compUnInl, compQW, ih1 h.1, ih2 h.2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h; simp [compUnInl, compQW, ih1 h.2.1, ih2 h.2.2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      intro h; simp [compUnInl, compQW, ih h.2]
  | consumeFirstM _ _ _ _ ih => intro h; simp [compUnInl, compQW, ih h.2.1]
  | foldM _ _ _ _ ih => intro h; simp [compUnInl, compQW, ih h.2.2]

private theorem compQW_renameM_kg {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qW : I.Tag → ℕ) :
    ∀ {Γ Γ' : List (Ty S)} {t : Ty S}
      (ρ : ∀ ⦃u⦄, _root_.ReductionDsl.Var Γ u → _root_.ReductionDsl.Var Γ' u) (cm : Comp O I Γ t),
      compQW qW (cm.renameM ρ) = compQW qW cm := by
  intro Γ Γ' t ρ cm
  induction cm generalizing Γ' with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp [_root_.ReductionDsl.Comp.renameM, compQW, ih1, ih2]
  | ite _ _ _ ih1 ih2 => simp [_root_.ReductionDsl.Comp.renameM, compQW, ih1, ih2]
  | caseOpt _ _ _ ih1 ih2 => simp [_root_.ReductionDsl.Comp.renameM, compQW, ih1, ih2]
  | caseSum _ _ _ ih1 ih2 => simp [_root_.ReductionDsl.Comp.renameM, compQW, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp [_root_.ReductionDsl.Comp.renameM, compQW, ih]

private theorem compQW_wk1_kg {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qW : I.Tag → ℕ) {Γ : List (Ty S)} {u t : Ty S} (cm : Comp O I Γ t) :
    compQW qW (cm.wk1 (a := u)) = compQW qW cm := compQW_renameM_kg qW _ cm

private theorem compQW_wk2_kg {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qW : I.Tag → ℕ) {Γ : List (Ty S)} {u v t : Ty S} (cm : Comp O I Γ t) :
    compQW qW (cm.wk2 (a := u) (b := v)) = compQW qW cm := compQW_renameM_kg qW _ cm

private theorem compQW_guardQ_kg {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I : Iface S T₁}
    (E : TEmbed T₁ T₂) (tbl : OpQTbl O T₂)
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T₂)
    (qW : (withOpQ I E tbl stbl).Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O (withOpQ I E tbl stbl) Γ t)
    (hc : compQW qW c = 0) :
    compQW qW (Computational.Proofs.ReductionDsl.OpQuery.guardQ tbl e c) = 0 := by
  unfold Computational.Proofs.ReductionDsl.OpQuery.guardQ
  split_ifs
  · rfl
  · exact hc

private theorem compQW_liftE_zero_kg {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I : Iface S T₁)
    (E : TEmbed T₁ T₂) (tbl : OpQTbl O T₂)
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T₂)
    (qW : (withOpQ I E tbl stbl).Tag → ℕ) (hZero : ∀ op, qW (.inl op) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compQW qW (liftE I E tbl stbl e) = 0 := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      dsimp only [liftE]; exact compQW_guardQ_kg E tbl stbl qW _ _ (by simp [compQW, ih])
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 =>
      dsimp only [liftE]
      exact compQW_guardQ_kg E tbl stbl qW _ _ (by simp [compQW, compQW_wk1_kg, ih1, ih2])
  | letE _ _ ih1 ih2 =>
      dsimp only [liftE]; exact compQW_guardQ_kg E tbl stbl qW _ _ (by simp [compQW, ih1, ih2])
  | ite _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftE]
      exact compQW_guardQ_kg E tbl stbl qW _ _ (by simp [compQW, compQW_wk1_kg, ih1, ih2, ih3])
  | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftE]
      exact compQW_guardQ_kg E tbl stbl qW _ _ (by simp [compQW, compQW_renameM_kg, ih1, ih2, ih3])
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      dsimp only [liftE]
      exact compQW_guardQ_kg E tbl stbl qW _ _ (by simp [compQW, compQW_renameM_kg, ih1, ih2])
  | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftE]
      exact compQW_guardQ_kg E tbl stbl qW _ _
        (by simp [compQW, compQW_wk1_kg, compQW_wk2_kg, ih1, ih2, ih3])
  | op _ _ ih =>
      dsimp only [liftE]
      split_ifs
      · simp [compQW, ih, hZero]
      · exact compQW_guardQ_kg E tbl stbl qW _ _ (by simp [compQW, ih])

private theorem compQW_liftC_kg {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I : Iface S T₁)
    (E : TEmbed T₁ T₂) (tbl : OpQTbl O T₂)
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T₂)
    (qW : (withOpQ I E tbl stbl).Tag → ℕ)
    (hZeroOp : ∀ op, qW (.inl op) = 0) (hZeroS : ∀ s, qW (.inr (.inl s)) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compQW qW (liftC I E tbl stbl cm) = compQW (fun g => qW (.inr (.inr g))) cm := by
  intro Γ t cm
  induction cm with
  | ret e => simpa [liftC, compQW] using compQW_liftE_zero_kg I E tbl stbl qW hZeroOp e
  | bind _ _ ih1 ih2 => simp [liftC, compQW, ih1, ih2]
  | ite b _ _ ih1 ih2 =>
      dsimp only [liftC]
      split_ifs <;> simp [compQW, compQW_wk1_kg, compQW_liftE_zero_kg I E tbl stbl qW hZeroOp b, ih1, ih2]
  | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
      dsimp only [liftC]
      split_ifs <;> simp [compQW, compQW_renameM_kg, compQW_liftE_zero_kg I E tbl stbl qW hZeroOp e, ih1, ih2]
  | sample s e =>
      dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true <;> by_cases hq : qFree tbl e = true
      · simp [hs, hq, compQW, hZeroS]
      · simp [hs, hq, compQW, compQW_liftE_zero_kg I E tbl stbl qW hZeroOp e, hZeroS]
      · simp [hs, hq, compQW]
      · simp [hs, hq, compQW, compQW_liftE_zero_kg I E tbl stbl qW hZeroOp e]
  | query _ e =>
      dsimp only [liftC]
      by_cases hq : qFree tbl e = true
      · simp [hq, compQW]
      · simp [hq, compQW, compQW_liftE_zero_kg I E tbl stbl qW hZeroOp e]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      dsimp only [liftC]
      split_ifs <;> simp [compQW, compQW_renameM_kg, compQW_liftE_zero_kg I E tbl stbl qW hZeroOp e, ih]
  | consumeFirstM _ l _ mk ih =>
      dsimp only [liftC]
      split_ifs <;>
        simp [compQW, compQW_renameM_kg, compQW_liftE_zero_kg I E tbl stbl qW hZeroOp l,
          compQW_liftE_zero_kg I E tbl stbl qW hZeroOp mk, ih]
  | foldM _ l z _ ih =>
      dsimp only [liftC]
      split_ifs <;>
        simp [compQW, compQW_renameM_kg, compQW_liftE_zero_kg I E tbl stbl qW hZeroOp l,
          compQW_liftE_zero_kg I E tbl stbl qW hZeroOp z, ih]

private theorem compQW_inlR_kg {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I₁ : Iface S T) (Rt : RestQ S T)
    (qW : (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest I₁ Rt).Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I₁ Γ t),
      compQW qW (Comp.inlR I₁ Rt cm) = compQW (fun g => qW (.inl g)) cm := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp [Comp.inlR, compQW, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp [Comp.inlR, compQW, ih]

private theorem compQW_castComp_kg {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (qW : I.Tag → ℕ) {Γ : List (Ty S)} {t₁ t₂ : Ty S}
    (ht : t₁ = t₂) (cm : Comp O I Γ t₁) : compQW qW (castComp ht cm) = compQW qW cm := by
  subst ht; rfl

private theorem compQW_mapComp_kg {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (hO : OpsHom S₁ S₂ O₁ O₂) (hI : IfaceHom S₁ S₂ I₁ I₂ hO.fSort hO.toDen) (qW : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t),
      compQW qW (mapComp hO hI cm) = compQW (fun g => qW (hI.fTag g)) cm := by
  intro Γ t cm
  induction cm with
  | ret _ => rfl
  | sample _ _ | query _ _ => simp [mapComp, compQW_castComp_kg, compQW]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp [mapComp, compQW, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp [mapComp, compQW, ih]

private theorem compQW_castCompCtx_kg {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (qW : I.Tag → ℕ) {Γ₁ Γ₂ : List (Ty S)} {t₁ t₂ : Ty S}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (cm : Comp O I Γ₁ t₁) :
    compQW qW (castCompCtx hΓ ht cm) = compQW qW cm := by
  subst hΓ; subst ht; rfl

private theorem compQW_pureAdapterRedOf_kg (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt)
      .unit .unit .bool .bool)
    (qW : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.adapterIface ℓ X25519Pt (BhG S ℓ)
      MP₀ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)).Tag → ℕ)
    (hZeroOp : ∀ op, qW (.inl (.inl op)) = 0)
    (hZeroS : ∀ s, qW (.inl (.inr (.inl s))) = 0) :
    let P := pureAdapterRedOf S ℓ MP₀ w hw0 R_orig
    compQW qW P.init = compQW (I := e2eBhAdapterIface S ℓ X25519Pt)
      (fun g => qW (.inl (.inr (.inr g)))) R_orig.init ∧
    compQW qW P.handle = compQW (I := e2eBhAdapterIface S ℓ X25519Pt)
      (fun g => qW (.inl (.inr (.inr g)))) R_orig.handle ∧
    compQW qW P.finish = compQW (I := e2eBhAdapterIface S ℓ X25519Pt)
      (fun g => qW (.inl (.inr (.inr g)))) R_orig.finish := by
  intro P
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ)
  let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  let Rest := adapterRest ℓ X25519Pt (BhG S ℓ)
  have hStep : ∀ {Γ t}
      (cm : Comp (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT) (e2eBhAdapterIface S ℓ X25519Pt) Γ t)
      (hOp : CompOps IsInlOp (Comp.inlR (withOpQ I_r Emb Tbl (noStbl I_r)) Rest
        (liftC I_r Emb Tbl (noStbl I_r) (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt)
          (atomicSampFn ℓ X25519Pt w hw0) cm)))),
      compQW qW (compUnInl _ hOp) =
        compQW (I := e2eBhAdapterIface S ℓ X25519Pt) (fun g => qW (.inl (.inr (.inr g)))) cm :=
    fun cm hOp =>
      (compQW_compUnInl_kg qW _ hOp).trans
        ((compQW_inlR_kg (withOpQ I_r Emb Tbl (noStbl I_r)) Rest qW _).trans
          ((compQW_liftC_kg I_r Emb Tbl (noStbl I_r) (fun g => qW (.inl g)) hZeroOp hZeroS _).trans
            (compQW_reSampC_kg (I := e2eBhAdapterIface S ℓ X25519Pt)
              (atomicSampFn ℓ X25519Pt w hw0) (fun g => qW (.inl (.inr (.inr g)))) cm)))
  exact ⟨hStep R_orig.init _, hStep R_orig.handle _, hStep R_orig.finish _⟩

private theorem compQW_hop1Keygen_of_prog (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (R_prog : Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.CliToModelAdapterProgHonest
      S ℓ x25519DecT x25519EncT) :
    let R_at := mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt)
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0 R_at)
    compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.init =
      compQW (hop1E2ETagQ_kg ∘ (adapterIfaceHom S ℓ X25519Pt).fTag) R_prog.init ∧
    compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.handle =
      compQW (hop1E2ETagQ_kg ∘ (adapterIfaceHom S ℓ X25519Pt).fTag) R_prog.handle ∧
    compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.finish =
      compQW (hop1E2ETagQ_kg ∘ (adapterIfaceHom S ℓ X25519Pt).fTag) R_prog.finish := by
  intro R_at P_sat
  obtain ⟨hP1, hP2, hP3⟩ := compQW_pureAdapterRedOf_kg S ℓ (adapterBaseMP ℓ) w hw0 R_at
    (@hop1TagQ_kg S ℓ w hw0) (fun _ => rfl) (fun _ => rfl)
  refine ⟨hP1.trans (compQW_mapComp_kg _ _ _ R_prog.init), ?_,
    hP3.trans (compQW_mapComp_kg _ _ _ R_prog.finish)⟩
  refine hP2.trans ?_
  dsimp only [R_at, mapCostedReduction]
  refine (compQW_castCompCtx_kg (I := e2eBhAdapterIface S ℓ X25519Pt)
    (fun g => @hop1TagQ_kg S ℓ w hw0 (.inl (.inr (.inr g)))) _ _ _).trans ?_
  exact compQW_mapComp_kg _ _ _ R_prog.handle

private theorem compQW_hop1Keygen_tight_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hw0 : 0 < w) :
    let R_at := mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt)
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt)
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT)
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0 R_at)
    compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.init = 0 ∧
    compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.handle ≤ 50 ∧
    compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.finish = 0 := by
  dsimp only
  obtain ⟨hI, hH, hF⟩ := compQW_hop1Keygen_of_prog S ℓ w hw0
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT)
  refine ⟨hI.trans rfl, hH.trans_le ?_, hF.trans rfl⟩
  simp only [cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle,
    cliAdapterKiOrCtlArmHop1Keygen, cliAdapterSmDispatchKeygen,
    cliAdapterTrArmKeygen, cliAdapterChArmKeygen, cliAdapterDlArmKeygen, cliAdapterIjArmKeygen,
    adapterCrArm, cliQuery,
    Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
    e2eAdapterIface, compQW, Function.comp_apply, hop1E2ETagQ_kg]
  omega

/-! ### Sharp `N = 2 ^ 27` `.sample`-aware phase length, `descBits`, and `relocTransducer1BitsTight` -/

private theorem ramProgramBits16_le_27_kg {p : RAMProgram numRegs} (hlen : p.length ≤ 2 ^ 27) :
    ramProgramBits p ≤ 70 + 102 * p.length + wideSum (2 ^ 27) p := by
  have hN : 15 ≤ (2 : ℕ) ^ 27 := by norm_num
  have h := ramProgramBits16_le hN hlen
  have h27 : natFieldBits (2 ^ 27) = 58 := by simpa using natFieldBits_two_pow 27
  rw [h27] at h
  omega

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
        sampW * compSampCount cm := by
  have h15 : 15 ≤ (2 : ℕ) ^ 27 := by norm_num
  have hPreCm : pc.pre.length + compLen E (concreteExtCodeC sc qc) cm ≤ 2 ^ 27 := by omega
  obtain ⟨h1, h2⟩ := compileComp_genW_op_samp E sc qc h15 hw hEW hQW hSW cm
    pc.offs pc.dst pc.pre.length hOffs hd hPreCm
  have hlen : (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ cP + cL + 1 := by
    rw [compilePhase_length, h1]; omega
  have hh : wideBits (2 ^ 27) (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := by simpa [numRegs] using pc.ptr.isLt
    have hq : pc.len.val < 16 := by simpa [numRegs] using pc.len.isLt
    dsimp only [wideBits, fmax]
    exact ite_eq_left_iff.2 fun h => absurd (max_le (le_trans (Nat.le_of_lt hp) (by norm_num))
      (le_trans (Nat.le_of_lt hq) (by norm_num))) h
  have h0 : wideSum (2 ^ 27) ([] : List (RAMInstr numRegs)) = 0 := rfl
  have hwide : wideSum (2 ^ 27) (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤
      Wpc + compLitW cm + compOpW opW cm + sampW * compSampCount cm := by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]
    omega
  have hprog := ramProgramBits16_le_27_kg (hlen.trans hl)
  have hmul : 102 * (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤
      102 * (cP + cL + 1) := Nat.mul_le_mul_left 102 hlen
  refine ⟨hlen, ?_⟩
  omega

private theorem abstract_keygen_raw_len_and_descBits_le (S : Setup) (ℓ qep : ℕ) (kFuel0 : ℕ)
    (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (rc : RedCode)
    (hCaps27 :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
        wideSum (2 ^ 27) rc.init.pre + wideSum (2 ^ 27) rc.init.suf ≤ 780 ∧
        (∀ k ∈ rc.init.offs, k ≤ 2 ^ 27) ∧
        rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 27) ∧
      (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
        wideSum (2 ^ 27) rc.step.pre + wideSum (2 ^ 27) rc.step.suf ≤ 390 ∧
        (∀ k ∈ rc.step.offs, k ≤ 2 ^ 27) ∧
        rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 27) ∧
      (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
        wideSum (2 ^ 27) rc.fin.pre + wideSum (2 ^ 27) rc.fin.suf ≤ 390 ∧
        (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 27) ∧
        rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 27))
    (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (hTlI : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.init ≤ 300)
    (hTlH : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.handle ≤ 140000)
    (hTlF : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.finish ≤ 50)
    (hOpW : compOpW hop1KeygenOpW P_sat.init + compOpW hop1KeygenOpW P_sat.handle +
      compOpW hop1KeygenOpW P_sat.finish ≤ 220000)
    (hLitW : compLitW P_sat.init + compLitW P_sat.handle + compLitW P_sat.finish ≤ 15000)
    (hSampI : compSampCount P_sat.init = 0)
    (hSampH : compSampCount P_sat.handle = 1)
    (hSampF : compSampCount P_sat.finish = 0) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    let R := withKindFuels (compileRedB 35 w E EC P_sat rc) [kFuel0, hop1KFuel1 nIO]
    R.r = numRegs ∧
    R.initP.length ≤ 340 ∧
    R.handleP.length ≤ 155267 ∧
    R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 155721 ∧
    R.descBits ≤ 16200000 := by
  intro hw0 qcSpec E EC nIO R
  obtain ⟨⟨hILenP, hIWideP, hIOffs, hIDst⟩, ⟨hSLenP, hSWideP, hSOffs, hSDst⟩,
    ⟨hFLenP, hFWideP, hFOffs, hFDst⟩⟩ := hCaps27
  have hLenI : compLen E EC P_sat.init ≤ 300 :=
    (compLen_hop1Keygen_le hwWin hℓ P_sat.init hU.init).trans hTlI
  have hLenH : compLen E EC P_sat.handle ≤ 140000 :=
    (compLen_hop1Keygen_le hwWin hℓ P_sat.handle hU.handle).trans hTlH
  have hLenF : compLen E EC P_sat.finish ≤ 50 :=
    (compLen_hop1Keygen_le hwWin hℓ P_sat.finish hU.finish).trans hTlF
  have hw27 : w ≤ 2 ^ 27 := hwWin.2.trans (by norm_num)
  have hEW := hop1EMF_keygen_extWOp_27 ℓ w hwWin.1 hwWin.2 hℓ
  have hQW := cliHop1QueryCodeTotal_queryW_27 S hwWin hℓ
  have hSW := genW_adapterSampCodeR_27 (S := S) (ℓ := ℓ) hwWin
  obtain ⟨pILen, pIBits⟩ := compilePhase_len_and_bits16_le_27_samp E (adapterSampCodeR S ℓ w hw0)
    qcSpec.qc hw27 hEW hQW hSW rc.init P_sat.init hILenP hIWideP hIOffs hIDst hLenI (by norm_num)
  obtain ⟨pHLen, pHBits⟩ := compilePhase_len_and_bits16_le_27_samp E (adapterSampCodeR S ℓ w hw0)
    qcSpec.qc hw27 hEW hQW hSW rc.step P_sat.handle hSLenP hSWideP hSOffs hSDst hLenH (by norm_num)
  obtain ⟨pFLen, pFBits⟩ := compilePhase_len_and_bits16_le_27_samp E (adapterSampCodeR S ℓ w hw0)
    qcSpec.qc hw27 hEW hQW hSW rc.fin P_sat.finish hFLenP hFWideP hFOffs hFDst hLenF (by norm_num)
  have pIBits' : ramProgramBits (compilePhase w E EC rc.init P_sat.init) ≤
      70 + 102 * (39 + 300 + 1) + 780 + compLitW P_sat.init + compOpW hop1KeygenOpW P_sat.init +
        29250 * compSampCount P_sat.init := pIBits
  have pHBits' : ramProgramBits (compilePhase w E EC rc.step P_sat.handle) ≤
      70 + 102 * (15266 + 140000 + 1) + 390 + compLitW P_sat.handle +
        compOpW hop1KeygenOpW P_sat.handle + 29250 * compSampCount P_sat.handle := pHBits
  have pFBits' : ramProgramBits (compilePhase w E EC rc.fin P_sat.finish) ≤
      70 + 102 * (63 + 50 + 1) + 390 + compLitW P_sat.finish + compOpW hop1KeygenOpW P_sat.finish +
        29250 * compSampCount P_sat.finish := pFBits
  have hIL : R.initP.length ≤ 340 := pILen
  have hHL : R.handleP.length ≤ 155267 := pHLen
  have hFL : R.finishP.length ≤ 114 := pFLen
  have hDescEq : R.descBits = ramProgramBits (compilePhase w E EC rc.init P_sat.init) +
      ramProgramBits (compilePhase w E EC rc.step P_sat.handle) +
      ramProgramBits (compilePhase w E EC rc.fin P_sat.finish) := rfl
  have hDescLe : R.descBits ≤ 16200000 := by rw [hDescEq]; omega
  exact ⟨rfl, hIL, hHL, hFL, by omega, hDescLe⟩

private theorem advQuerySitesAux_length_eq_progQueryCount_kg {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advQuerySitesAux pc p).length = progQueryCount p := by
  intro pc p
  induction p generalizing pc with
  | nil => rfl
  | cons i tl ih =>
      cases i <;> simp [advQuerySitesAux, progQueryCount,
        Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isQueryInstr,
        List.countP_cons, ih]

private theorem advHaltSitesAux_length_eq_progHaltCount_kg {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advHaltSitesAux pc p).length = progHaltCount p := by
  intro pc p
  induction p generalizing pc with
  | nil => rfl
  | cons i tl ih =>
      cases i <;> simp [advHaltSitesAux, progHaltCount,
        Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isHaltInstr,
        List.countP_cons, ih]

private theorem advQH_sum_le_length_kg {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r),
      (advQuerySitesAux pc p).length + (advHaltSitesAux pc p).length ≤ p.length := by
  intro pc p
  induction p generalizing pc with
  | nil => exact le_rfl
  | cons i tl ih =>
      have h := ih (pc + 1)
      cases i <;> simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons] <;> omega

private theorem relocTransducer1BitsTight_eq_kg (R : OracleRAMTransducer) :
    relocTransducer1BitsTight R =
      R.descBits + 443 * (R.initP.length + R.handleP.length + R.finishP.length) +
        4929 * ((advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handleP).length +
          (advQuerySitesAux 0 R.finishP).length) +
        1409 * ((advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handleP).length +
          (advHaltSitesAux 0 R.finishP).length) +
        1518 := by
  unfold relocTransducer1BitsTight relocPhaseBitsTight OracleRAMTransducer.descBits
  ring

private theorem abstract_keygen_relocBitsTight_le (S : Setup) (ℓ qep : ℕ) (kFuel0 : ℕ)
    (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (rc : RedCode)
    (hRaw :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      let nIO := sessionIOBound ℓ qep n
      let R := withKindFuels (compileRedB 35 w E EC P_sat rc) [kFuel0, hop1KFuel1 nIO]
      R.initP.length ≤ 340 ∧
      R.handleP.length ≤ 155267 ∧
      R.finishP.length ≤ 114 ∧
      R.initP.length + R.handleP.length + R.finishP.length ≤ 155721 ∧
      R.descBits ≤ 16200000)
    (hILenP : rc.init.pre.length + rc.init.suf.length ≤ 39)
    (hSLenP : rc.step.pre.length + rc.step.suf.length ≤ 15266)
    (hFLenP : rc.fin.pre.length + rc.fin.suf.length ≤ 63)
    (hQWI : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.init = 0)
    (hQWH : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.handle ≤ 50)
    (hQWF : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.finish = 0) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    let R := withKindFuels (compileRedB 35 w E EC P_sat rc) [kFuel0, hop1KFuel1 nIO]
    relocTransducer1BitsTight R ≤ 162000000 ∧
    R.initP.length ≤ 340 ∧
    R.handleP.length ≤ 155267 ∧
    R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 155721 := by
  intro hw0 qcSpec E EC nIO R
  change R.initP.length ≤ 340 ∧ R.handleP.length ≤ 155267 ∧ R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 155721 ∧ R.descBits ≤ 16200000 at hRaw
  obtain ⟨hLI, hLH, hLF, hLTot, hDesc⟩ := hRaw
  let sc := adapterSampCodeR S ℓ w hw0
  have hE := plainExt_hop1EMF_kg ℓ w hwWin
  have hS_gen : ∀ s, PlainGen (sc.gS s) := fun s => plainGen_atomicSampCodeR hw0 rfl s
  have hQ_ok : QueryCountsOK qcSpec.qc (@hop1TagQ_kg S ℓ w hw0) (@hop1TagQ_kg S ℓ w hw0)
      (@hop1TagQ_kg S ℓ w hw0) :=
    queryCountsOK_cliHop1QueryCodeTotal_tight_kg S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26)
  obtain ⟨cQI, cHI, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.init rc.init.offs rc.init.dst rc.init.pre.length
  obtain ⟨cQH, cHH, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.handle rc.step.offs rc.step.dst rc.step.pre.length
  obtain ⟨cQF, cHF, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.finish rc.fin.offs rc.fin.dst rc.fin.pre.length
  have hPhaseQH : ∀ {Γ t} (pc : PhaseCode)
      (cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) Γ t),
      4929 * progQueryCount (compilePhase w E EC pc cm) +
        1409 * progHaltCount (compilePhase w E EC pc cm) ≤
      4929 * (pc.pre.length + pc.suf.length) +
        4929 * progQueryCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) +
        1409 * progHaltCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) + 1409 := by
    intro Γ t pc cm
    unfold compilePhase phaseProg
    have hPre := advQH_sum_le_length_kg 0 pc.pre
    have hSuf := advQH_sum_le_length_kg 0 pc.suf
    rw [advQuerySitesAux_length_eq_progQueryCount_kg, advHaltSitesAux_length_eq_progHaltCount_kg] at hPre hSuf
    simp only [progQueryCount_append, progHaltCount_append]
    have hhq : progQueryCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 0 := rfl
    have hhh : progHaltCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 1 := rfl
    omega
  have hPI := hPhaseQH rc.init P_sat.init
  have hPH := hPhaseQH rc.step P_sat.handle
  have hPF := hPhaseQH rc.fin P_sat.finish
  have hRel := relocTransducer1BitsTight_eq_kg R
  have hQRI : (advQuerySitesAux 0 R.initP).length = progQueryCount R.initP :=
    advQuerySitesAux_length_eq_progQueryCount_kg 0 _
  have hQRH : (advQuerySitesAux 0 R.handleP).length = progQueryCount R.handleP :=
    advQuerySitesAux_length_eq_progQueryCount_kg 0 _
  have hQRF : (advQuerySitesAux 0 R.finishP).length = progQueryCount R.finishP :=
    advQuerySitesAux_length_eq_progQueryCount_kg 0 _
  have hHRI : (advHaltSitesAux 0 R.initP).length = progHaltCount R.initP :=
    advHaltSitesAux_length_eq_progHaltCount_kg 0 _
  have hHRH : (advHaltSitesAux 0 R.handleP).length = progHaltCount R.handleP :=
    advHaltSitesAux_length_eq_progHaltCount_kg 0 _
  have hHRF : (advHaltSitesAux 0 R.finishP).length = progHaltCount R.finishP :=
    advHaltSitesAux_length_eq_progHaltCount_kg 0 _
  have hRI : R.initP = compilePhase w E EC rc.init P_sat.init := rfl
  have hRH : R.handleP = compilePhase w E EC rc.step P_sat.handle := rfl
  have hRF : R.finishP = compilePhase w E EC rc.fin P_sat.finish := rfl
  have hQRI' : (advQuerySitesAux 0 R.initP).length = progQueryCount (compilePhase w E EC rc.init P_sat.init) :=
    hQRI.trans (congrArg progQueryCount hRI)
  have hQRH' : (advQuerySitesAux 0 R.handleP).length = progQueryCount (compilePhase w E EC rc.step P_sat.handle) :=
    hQRH.trans (congrArg progQueryCount hRH)
  have hQRF' : (advQuerySitesAux 0 R.finishP).length = progQueryCount (compilePhase w E EC rc.fin P_sat.finish) :=
    hQRF.trans (congrArg progQueryCount hRF)
  have hHRI' : (advHaltSitesAux 0 R.initP).length = progHaltCount (compilePhase w E EC rc.init P_sat.init) :=
    hHRI.trans (congrArg progHaltCount hRI)
  have hHRH' : (advHaltSitesAux 0 R.handleP).length = progHaltCount (compilePhase w E EC rc.step P_sat.handle) :=
    hHRH.trans (congrArg progHaltCount hRH)
  have hHRF' : (advHaltSitesAux 0 R.finishP).length = progHaltCount (compilePhase w E EC rc.fin P_sat.finish) :=
    hHRF.trans (congrArg progHaltCount hRF)
  have hECeq : concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qcSpec.qc = EC := rfl
  rw [hECeq] at cQI cHI cQH cHH cQF cHF
  refine ⟨?_, hLI, hLH, hLF, hLTot⟩
  omega

end TightTransportAndReloc

/-! ## §3. `.sample`-Aware Abstract Stage-1 Compiler & Flat-Link Bundle (`AbstractKeygenStage1`) -/

section AbstractKeygenStage1

/-- Abstract keygen Hop-1 `RedCode` framing parameterized by `(kFuel0, P_sat)`. -/
private noncomputable def cliHop1KeygenRC_of (S : Setup) (ℓ qep kFuel0 w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool) : RedCode where
  init :=
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    compInitPC ℓ w X25519Pt hw0 (compNatFB nIO) (compNatHB nIO) (3 + compReq E EC P_sat.init) 50000
      (compLen E EC P_sat.init) (w + 25) 10 3
  step :=
    let hw0 := hwPos hwWin
    let hw4 := hwFour hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    let xS := kFuel0 + hop1KFuel1 nIO
    cliHandlePC S ℓ w X25519Pt hw4 (compNatFB nIO) (3 + compReq E EC P_sat.handle) xS
      (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3
  fin :=
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    compFinishPC ℓ w X25519Pt hw0 (compNatFB nIO) (3 + compReq E EC P_sat.finish) 5000
      (compLen E EC P_sat.finish) (w + 50) 23 3

private def cliHop1KeygenFS (S : Setup) (ℓ kFuel0 nIO : ℕ) (gq : (BhCliGA S ℓ).Domain) : ℕ :=
  if (bhQueryKind gq).val = 0 then kFuel0 else hop1KFuel1 nIO

private theorem cliHandlePC_eq_compHandlePC_kg (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (FB room xMax lB tD tS dst : ℕ) :
    cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst =
      compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst := rfl

private theorem pccaps_mono_cP_kg {N₀ c₁ c₂ : ℕ} {pc : PhaseCode} (h : PCCaps N₀ c₁ pc)
    (hc : c₁ ≤ c₂) : PCCaps N₀ c₂ pc := ⟨h.1.trans hc, h.2⟩

private theorem boolSerA_len_eq_kg (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []).len = 13 := rfl

private theorem unitSerA_len_eq_kg (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []).len = 0 := rfl

private theorem compInitPC_pccaps_16384_kg {ℓ w FB HB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 100000 + 50000) :
    PCCaps (2 ^ 193) 16384 (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natInitPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB HB room xMax lB tD tS (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial unitLayA_noList
    (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, unitSerA_len_eq_kg]; omega)
  rw [unitLayA_phaseDesLen, unitSerA_len_eq_kg] at hsz
  have hlen := hsz.1
  exact pcCaps_of_init_wide hHB hFB (by dsimp only [compInitPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compFinishPC_pccaps_16384_kg {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 100000 + 50000) :
    PCCaps (2 ^ 193) 16384 (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natFinishPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB room xMax lB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolLayA_phaseDesLen, boolSerA_len_eq_kg]; omega)
  rw [boolLayA_phaseDesLen, boolSerA_len_eq_kg] at hsz
  have hlen := hsz.1
  exact pcCaps_of_step_wide hFB (by dsimp only [compFinishPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem cliHandlePC_pccaps_16384_kg (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 100000 + 50000) :
    PCCaps (2 ^ 193) 16384 (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) := by
  rw [cliHandlePC_eq_compHandlePC_kg]
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compHandlePC_size_wide S ℓ w (2 ^ 193) Pt hw4 h512 hwN FB room xMax lB tD tS hdst
    (by rw [hbhLen]; omega)
  exact pccaps_mono_cP_kg (pcCaps_of_bhPhase_wide h15 hFB h8ℓ hsz.1 hsz.2.1 hsz.2.2.1) (by decide)

private theorem len_req_bounds_arith_kg {lI lS lF rI rS rF nI nS nF sI sS sF sz : ℕ}
    (hn : nI + nS + nF ≤ 100000) (hsz : sz ≤ 50000) (heq : sI + sS + sF = sz)
    (hlI : lI ≤ 16384 * nI + sI) (hlS : lS ≤ 16384 * nS + sS) (hlF : lF ≤ 16384 * nF + sF)
    (hrI : rI ≤ 7 * nI) (hrS : rS ≤ 7 * nS) (hrF : rF ≤ 7 * nF) :
    lI ≤ 16384 * 100000 + 50000 ∧
    lS ≤ 16384 * 100000 + 50000 ∧
    lF ≤ 16384 * 100000 + 50000 ∧
    3 + rI ≤ 2 ^ 193 ∧ 3 + rI ≤ 7 * 108000000 ∧
    3 + rS ≤ 2 ^ 193 ∧ 3 + rS ≤ 7 * 108000000 ∧
    3 + rF ≤ 2 ^ 193 ∧ 3 + rF ≤ 7 * 108000000 := by
  have : 3 + 7 * 100000 ≤ (2 : ℕ) ^ 193 := by norm_num
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem cliHop1KeygenRC_of_pccaps_and_layout (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000)
    (hSz : P_sat.size ≤ 50000)
    (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    PCCaps (2 ^ 193) 16384 rc.init ∧
    PCCaps (2 ^ 193) 16384 rc.step ∧
    PCCaps (2 ^ 193) 16384 rc.fin ∧
    (rc.init.dst + compReq E EC P_sat.init ≤ rc.init.room ∧
      rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 193) ∧
    (rc.step.dst + compReq E EC P_sat.handle ≤ rc.step.room ∧
      rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 193) ∧
    (rc.fin.dst + compReq E EC P_sat.finish ≤ rc.fin.room ∧
      rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 193) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.init.room ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.step.room ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.fin.room := by
  intro hw0 qcSpec E EC nIO rc
  have hw64 : 64 ≤ w := hwWin.1
  have hw192 : w ≤ 192 := hwWin.2
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := by
    have : 9 * 10 ^ 6 + 2 ≤ (2 : ℕ) ^ 193 := by norm_num
    omega
  have h8ell : 8 * ℓ ≤ 2 ^ 193 := by omega
  have hnIO_lt : nIO < 2 ^ 192 :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (by omega))
  have hFB193 : compNatFB nIO ≤ 2 ^ 193 := by
    dsimp only [compNatFB]
    have : (8 : ℕ) < 2 ^ 192 := by norm_num
    have h2 : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
    omega
  have hHB193 : compNatHB nIO ≤ 2 ^ 193 := by
    dsimp only [compNatHB]
    have : (756000016 : ℕ) < 2 ^ 192 := by norm_num
    have h2 : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
    omega
  obtain ⟨hER, hEL, _⟩ := hop1EMF_extBounds_193 ℓ w hw64 hw192 h9ell
  have hscL : SampL 16384 (adapterSampCodeR S ℓ w hw0) :=
    atomicSampCodeR_L (by omega) (by norm_num) rfl
  have hscR : SampR 7 (adapterSampCodeR S ℓ w hw0) := atomicSampCodeR_R hw0 (by decide) rfl
  have lI := compLen_concreteExtCodeC_le_nodes_size_on E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (by norm_num : 104 ≤ 16384) hEL hscL qcSpec.qc_l P_sat.init hU.init
  have lS := compLen_concreteExtCodeC_le_nodes_size_on E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (by norm_num : 104 ≤ 16384) hEL hscL qcSpec.qc_l P_sat.handle hU.handle
  have lF := compLen_concreteExtCodeC_le_nodes_size_on E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (by norm_num : 104 ≤ 16384) hEL hscL qcSpec.qc_l P_sat.finish hU.finish
  have rI := compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (le_refl 7) hER hscR qcSpec.qc_r P_sat.init
  have rS := compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (le_refl 7) hER hscR qcSpec.qc_r P_sat.handle
  have rF := compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (le_refl 7) hER hscR qcSpec.qc_r P_sat.finish
  obtain ⟨hlBI, hlBS, hlBF, hrI193, hrILay, hrS193, hrSLay, hrF193, hrFLay⟩ :=
    len_req_bounds_arith_kg hNodes hSz rfl lI lS lF rI rS rF
  have hdst3 : (3 : ℕ) ≤ 2 ^ 193 := by norm_num
  exact ⟨compInitPC_pccaps_16384_kg X25519Pt hw0 hw192 hFB193 hHB193 hdst3 hlBI,
    cliHandlePC_pccaps_16384_kg S X25519Pt (hwFour hwWin) hw192 hFB193 h8ell hdst3 hlBS,
    compFinishPC_pccaps_16384_kg X25519Pt hw0 hw192 hFB193 hdst3 hlBF,
    ⟨le_rfl, hrI193⟩, ⟨le_rfl, hrS193⟩, ⟨le_rfl, hrF193⟩,
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) hrILay,
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) hrSLay,
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) hrFLay⟩

private theorem wideBits_const_le_390_kg {N : ℕ} (r : Fin numRegs) {v : ℕ} (hv : v ≤ 2 ^ 193) :
    wideBits N (RAMInstr.const r v) ≤ 390 := by
  have hr : r.val < 16 := by simpa [numRegs] using r.isLt
  have h16 : 16 ≤ 2 ^ 193 := by norm_num
  have hfm : fmax (RAMInstr.const r v) ≤ 2 ^ 193 := by dsimp only [fmax]; omega
  have h193 : natFieldBits (2 ^ 193) = 390 := by simpa using natFieldBits_two_pow 193
  exact (wideBits_le N _).trans ((natFieldBits_mono hfm).trans (by omega))

private theorem wideBits_const_zero_of_le_kg {N : ℕ} (h15 : 15 ≤ N) (r : Fin numRegs) {v : ℕ}
    (hv : v ≤ N) : wideBits N (RAMInstr.const r v) = 0 := by
  have hr : r.val < 16 := by simpa [numRegs] using r.isLt
  dsimp only [wideBits, fmax]
  exact ite_eq_left_iff.2 fun h => absurd (max_le (by omega) hv) h

private theorem cliHop1KeygenRC_of_caps27 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000)
    (hlI : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.init ≤ 2 ^ 24)
    (hlH : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.handle ≤ 2 ^ 24)
    (hlF : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.finish ≤ 2 ^ 24) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
      wideSum (2 ^ 27) rc.init.pre + wideSum (2 ^ 27) rc.init.suf ≤ 780 ∧
      (∀ k ∈ rc.init.offs, k ≤ 2 ^ 27) ∧
      rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 27) ∧
    (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
      wideSum (2 ^ 27) rc.step.pre + wideSum (2 ^ 27) rc.step.suf ≤ 390 ∧
      (∀ k ∈ rc.step.offs, k ≤ 2 ^ 27) ∧
      rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 27) ∧
    (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
      wideSum (2 ^ 27) rc.fin.pre + wideSum (2 ^ 27) rc.fin.suf ≤ 390 ∧
      (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 27) ∧
      rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 27) := by
  intro hw0 qcSpec E EC rc
  have hw192 : w ≤ 192 := hwWin.2
  have hlI' : compLen E EC P_sat.init ≤ 2 ^ 24 := hlI
  have hlH' : compLen E EC P_sat.handle ≤ 2 ^ 24 := hlH
  have hlF' : compLen E EC P_sat.finish ≤ 2 ^ 24 := hlF
  have h15 : 15 ≤ (2 : ℕ) ^ 27 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 27 := by norm_num
  have hw27 : w ≤ 2 ^ 27 := hw192.trans (by norm_num)
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := le_trans (by omega : 9 * ℓ + 2 ≤ 9000002) (by norm_num)
  have nIO_lt : sessionIOBound ℓ qep n < 2 ^ 192 :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (by omega))
  have hFB193 : compNatFB (sessionIOBound ℓ qep n) ≤ 2 ^ 193 := by
    dsimp only [compNatFB]
    have : (8 : ℕ) < 2 ^ 192 := by norm_num
    have h2 : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
    omega
  have hHB193 : compNatHB (sessionIOBound ℓ qep n) ≤ 2 ^ 193 := by
    dsimp only [compNatHB]
    have : (756000016 : ℕ) < 2 ^ 192 := by norm_num
    have h2 : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
    omega
  obtain ⟨hER, _, _⟩ := hop1EMF_extBounds_193 ℓ w hwWin.1 hw192 h9ell
  have hscR : SampR 7 (adapterSampCodeR S ℓ w hw0) := atomicSampCodeR_R hw0 (by decide) rfl
  have rI : compReq E EC P_sat.init ≤ 7 * compNodes P_sat.init :=
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      (le_refl 7) hER hscR qcSpec.qc_r P_sat.init
  have rS : compReq E EC P_sat.handle ≤ 7 * compNodes P_sat.handle :=
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      (le_refl 7) hER hscR qcSpec.qc_r P_sat.handle
  have rF : compReq E EC P_sat.finish ≤ 7 * compNodes P_sat.finish :=
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      (le_refl 7) hER hscR qcSpec.qc_r P_sat.finish
  have hInitPC := natInitPC_size_wide (S := atomicSig ℓ X25519Pt) (N₀ := 2 ^ 27)
    (enc := aEnc ℓ X25519Pt) hw0 h15 hw27
    (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n))
    (3 + compReq E EC P_sat.init) 50000 (compLen E EC P_sat.init) (w + 25) 10
    (unitLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial unitLayA_noList
    (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w []) (dst := 3) (by norm_num)
    (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, unitSerA_len_eq_kg]; omega)
  rw [unitLayA_phaseDesLen, unitSerA_len_eq_kg] at hInitPC
  have hFinPC := natFinishPC_size_wide (S := atomicSig ℓ X25519Pt) (N₀ := 2 ^ 27)
    (enc := aEnc ℓ X25519Pt) hw0 h15 hw27
    (compNatFB (sessionIOBound ℓ qep n))
    (3 + compReq E EC P_sat.finish) 5000 (compLen E EC P_sat.finish) (w + 50) 23
    (boolLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []) (dst := 3) (by norm_num)
    (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolLayA_phaseDesLen, boolSerA_len_eq_kg]; omega)
  rw [boolLayA_phaseDesLen, boolSerA_len_eq_kg] at hFinPC
  have hsL := bhRespPairSer_len_le S ℓ w X25519Pt (π := []) (by simp)
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hStepPC := compHandlePC_size_wide S ℓ w (2 ^ 27) X25519Pt (hwFour hwWin) h512 hw27
    (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.handle)
    (kFuel0 + hop1KFuel1 (sessionIOBound ℓ qep n))
    (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) (dst := 3) (by norm_num)
    (by rw [hbhLen]; omega)
  have hStepLen : (compHandlePC S ℓ w X25519Pt (hwFour hwWin) (compNatFB (sessionIOBound ℓ qep n))
        (3 + compReq E EC P_sat.handle) (kFuel0 + hop1KFuel1 (sessionIOBound ℓ qep n))
        (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3).pre.length +
      (compHandlePC S ℓ w X25519Pt (hwFour hwWin) (compNatFB (sessionIOBound ℓ qep n))
        (3 + compReq E EC P_sat.handle) (kFuel0 + hop1KFuel1 (sessionIOBound ℓ qep n))
        (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3).suf.length ≤ 15266 := by
    simp only [compHandlePC, List.length_append,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.bhQueryDesCode_length,
      Computational.Proofs.WordRAM.Compile.Phase.stStoreCode,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.pairQLoadCode_length,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.natSerSufS_length,
      List.length_cons, List.length_nil]
    omega
  have hHBw := wideBits_const_le_390_kg (N := 2 ^ 27)
    Computational.Proofs.WordRAM.Compile.Interface.regHp hHB193
  have hFBw := wideBits_const_le_390_kg (N := 2 ^ 27)
    Computational.Proofs.WordRAM.Compile.Interface.regFp hFB193
  have h8ell : wideBits (2 ^ 27)
      (RAMInstr.const Computational.Proofs.WordRAM.Compile.MacroWord.Nav.rN (8 * ℓ)) = 0 :=
    wideBits_const_zero_of_le_kg h15 _ (by omega)
  have hrcI : rc.init = Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC hw0
      (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n))
      (3 + compReq E EC P_sat.init) 50000 (compLen E EC P_sat.init) (w + 25) 10
      (unitLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w) 3 := rfl
  have hrcS : rc.step = compHandlePC S ℓ w X25519Pt (hwFour hwWin)
      (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.handle)
      (kFuel0 + hop1KFuel1 (sessionIOBound ℓ qep n))
      (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3 :=
    cliHandlePC_eq_compHandlePC_kg S ℓ w X25519Pt (hwFour hwWin)
      (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.handle)
      (kFuel0 + hop1KFuel1 (sessionIOBound ℓ qep n))
      (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3
  have hrcF : rc.fin = Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFinishPC hw0
      (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.finish) 5000
      (compLen E EC P_sat.finish) (w + 50) 23
      (boolLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w) 3 := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hrcI]; have := hInitPC.1; omega
  · rw [hrcI, hInitPC.2.1]; omega
  · rw [hrcI]; exact fun k hk => (hInitPC.2.2 k hk).trans (by norm_num)
  · change 3 + compReq E EC P_sat.init ≤ 2 ^ 27; omega
  · rw [hrcS]; exact hStepLen
  · rw [hrcS, hStepPC.2.1, h8ell]; omega
  · rw [hrcS]; exact fun k hk => (hStepPC.2.2.1 k hk).trans (by norm_num)
  · change 3 + compReq E EC P_sat.handle ≤ 2 ^ 27; omega
  · rw [hrcF]; have := hFinPC.1; omega
  · rw [hrcF, hFinPC.2.1]; omega
  · rw [hrcF]; exact fun k hk => (hFinPC.2.2 k hk).trans (by norm_num)
  · change 3 + compReq E EC P_sat.finish ≤ 2 ^ 27; omega

private theorem cliNatTSS_lt_6e9_kg {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) : cliNatTSS ℓ < 6000000000 :=
  calc 64 * (18 * ℓ + 2 ^ 26 + 2 ^ 23) + 50000
      ≤ 64 * (18 * 10 ^ 6 + 2 ^ 26 + 2 ^ 23) + 50000 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.mul_le_mul_left 18 (le_of_lt hℓ)) _) _)) _
    _ < 6000000000 := by norm_num

private theorem bhKindCounts_zero_le_kg (b : QueryBudget) (qStart qDR : ℕ) :
    bhKindCounts b qStart qDR 0 ≤ b.q_total + qStart + qDR := by
  dsimp [bhKindCounts]; omega

private theorem bhKindCounts_one_le_kg (b : QueryBudget) (qStart qDR : ℕ) :
    bhKindCounts b qStart qDR 1 ≤ b.q_total + qStart + qDR := by
  dsimp [bhKindCounts]; omega

private theorem hm_ramTime_arith_kg {w ci cf ci0 cf0 hc c0 c1 qTot c_exec nIO tss : ℕ}
    (hw : w ≤ 192) (hci : ci ≤ 24) (hcf : cf ≤ 4) (htss : tss < 6000000000)
    (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) (hc0 : c0 ≤ qTot) (hc1 : c1 ≤ qTot)
    (hSplit : (ci0 + cf0) + c0 * hc + c1 * 200 ≤ 2 * c_exec) :
    ((nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
      c0 * (16384 * hc + 600 * (nIO + 1)) +
      c1 * (16384 * 200 + 380 * (nIO + 1)) +
      ((w + 50) + (35 * cf + 5000))) + tss ≤
      65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
  have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [h28] at hnIO
  have hBase : (nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
      ((w + 50) + (35 * cf + 5000)) + tss ≤ 1024 * (nIO + 1) := by omega
  have hCost : 16384 * (c0 * hc + c1 * 200) ≤ 65536 * c_exec := by omega
  have hIO : (c0 * 600 + c1 * 380) * (nIO + 1) ≤ 1024 * (qTot * (nIO + 1)) := by
    have hq : c0 * 600 + c1 * 380 ≤ 1024 * qTot := by omega
    calc (c0 * 600 + c1 * 380) * (nIO + 1)
        ≤ (1024 * qTot) * (nIO + 1) := Nat.mul_le_mul_right (nIO + 1) hq
      _ = 1024 * (qTot * (nIO + 1)) := by ring
  have hLHS : ((nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
      c0 * (16384 * hc + 600 * (nIO + 1)) +
      c1 * (16384 * 200 + 380 * (nIO + 1)) +
      ((w + 50) + (35 * cf + 5000))) + tss =
      16384 * (c0 * hc + c1 * 200) +
      ((nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
        ((w + 50) + (35 * cf + 5000)) + tss) +
      (c0 * 600 + c1 * 380) * (nIO + 1) := by ring
  have hRHS : 65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 =
      65536 * c_exec + 1024 * (nIO + 1) + 1024 * (qTot * (nIO + 1)) + 1024 := by ring
  rw [hLHS, hRHS]
  omega

private theorem cliHop1KeygenHm_of_add_tSS_le_ramTime (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (cIEq : P_sat.init.cost = cI) (cFEq : P_sat.finish.cost = cF)
    (hcI24 : cI ≤ 24) (hcF4 : cF ≤ 4)
    (hk0Eq : kFuel0 = 16384 * cH + 600 * (sessionIOBound ℓ qep n + 1))
    (hSplit : (cI + cF) + bhKindCounts b qStart qDR 0 * cH + bhKindCounts b qStart qDR 1 * 200 ≤
      2 * cliAdapterStepCostMin S ℓ b qStart qDR) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let HB := compNatHB nIO
    let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
    let Δ₁ := hop1KFuel1 nIO
    let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
    let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
    Hm + cliNatTSS ℓ ≤ ramTime c_exec qTot nIO := by
  intro nIO qTot counts c_exec HB Δ_init Δ₁ Δ_fin Hm
  have hcI' : P_sat.init.cost ≤ 24 := cIEq.trans_le hcI24
  have hcF' : P_sat.finish.cost ≤ 4 := cFEq.trans_le hcF4
  dsimp only [Hm, hp2Kind, HB, compNatHB, Δ_init, Δ₁, hop1KFuel1, Δ_fin,
    ramTime, ramTimeK, ramQueryIOK, ramTime0]
  rw [hk0Eq]
  exact hm_ramTime_arith_kg hwWin.2 hcI' hcF' (cliNatTSS_lt_6e9_kg hℓ)
    (two_pow_28_le_sessionIOBound ℓ qep n) (bhKindCounts_zero_le_kg b qStart qDR)
    (bhKindCounts_one_le_kg b qStart qDR) hSplit

private theorem compInitPC_tPre_tSuf_le_kg {ℓ w FB HB room xMax lB : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192) :
    (compInitPC ℓ w Pt hw FB HB room xMax lB (w + 25) 10 3).tPre ≤ 300 ∧
    (compInitPC ℓ w Pt hw FB HB room xMax lB (w + 25) 10 3).tSuf ≤ 50 := by
  dsimp only [compInitPC, Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC]
  exact ⟨by omega, by omega⟩

private theorem compFinishPC_tPre_tSuf_le_kg {ℓ w FB room xMax lB : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192) :
    (compFinishPC ℓ w Pt hw FB room xMax lB (w + 50) 23 3).tPre ≤ 300 ∧
    (compFinishPC ℓ w Pt hw FB room xMax lB (w + 50) 23 3).tSuf ≤ 60 := by
  dsimp only [compFinishPC, Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFinishPC]
  exact ⟨by omega, by omega⟩

private theorem tInit_tFin_arith_kg {tPreI ci tSufI tPreF cf tSufF qTot nIO : ℕ}
    (htPI : tPreI ≤ 300) (htSI : tSufI ≤ 50) (htPF : tPreF ≤ 300) (htSF : tSufF ≤ 60)
    (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) :
    (tPreI + (35 * ci + 50000) + tSufI + 1) + (tPreF + (35 * cf + 5000) + tSufF + 1) ≤
      16384 * (ci + cf) + ((qTot + 1) * (nIO + 1) + 1024) := by
  have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [h28] at hnIO
  have hqn : nIO + 1 ≤ (qTot + 1) * (nIO + 1) :=
    Nat.le_mul_of_pos_left (nIO + 1) (Nat.succ_pos qTot)
  omega

private theorem cliHop1Keygen_of_tInit_add_tFin_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 cI cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (cIEq : P_sat.init.cost = cI) (cFEq : P_sat.finish.cost = cF) :
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + qDR
    phaseFuel 35 rc.init P_sat.init + phaseFuel 35 rc.fin P_sat.finish ≤
      16384 * (cI + cF) + ((qTot + 1) * (nIO + 1) + 1024) := by
  intro rc nIO qTot
  let hw0 := hwPos hwWin
  obtain ⟨htPI, htSI⟩ := compInitPC_tPre_tSuf_le_kg (ℓ := ℓ) X25519Pt hw0 hwWin.2
    (FB := compNatFB nIO) (HB := compNatHB nIO)
    (room := 3 + compReq (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.init)
    (xMax := 50000)
    (lB := compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.init)
  obtain ⟨htPF, htSF⟩ := compFinishPC_tPre_tSuf_le_kg (ℓ := ℓ) X25519Pt hw0 hwWin.2
    (FB := compNatFB nIO)
    (room := 3 + compReq (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.finish)
    (xMax := 5000)
    (lB := compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.finish)
  have hxI : rc.init.xMax = 50000 := rfl
  have hxF : rc.fin.xMax = 5000 := rfl
  unfold phaseFuel
  rw [hxI, hxF, cIEq, cFEq]
  exact tInit_tFin_arith_kg htPI htSI htPF htSF (two_pow_28_le_sessionIOBound ℓ qep n)

private theorem xMax_le_phaseFuel_arith_kg (tPre c xMax tSuf : ℕ) :
    xMax ≤ tPre + (35 * c + xMax) + tSuf + 1 := by omega

private theorem cliHop1KeygenFS_le_getD_io {S : Setup} {ℓ w kFuel0 nIO tStep : ℕ}
    (gq : (BhCliGA S ℓ).Domain) :
    cliHop1KeygenFS S ℓ kFuel0 nIO gq ≤
      [kFuel0, hop1KFuel1 nIO].getD ((adapterWire S ℓ).game.kind gq) tStep +
        runnerIOK * (((adapterWire S ℓ).game.encQ gq).length / w + 1) := by
  have hKindEq : (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val := rfl
  rw [hKindEq]
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  · have hkV : (bhQueryKind gq).val = 0 := by rw [hk]; rfl
    unfold cliHop1KeygenFS; rw [hkV]
    exact Nat.le_add_right kFuel0 _
  · have hkV : (bhQueryKind gq).val = 1 := by rw [hk]; rfl
    unfold cliHop1KeygenFS; rw [hkV]
    exact Nat.le_add_right (hop1KFuel1 nIO) _

private theorem cliHop1KeygenFS_le_tStep {S : Setup} {ℓ kFuel0 nIO tStep : ℕ}
    (gq : (BhCliGA S ℓ).Domain) (ht : kFuel0 + hop1KFuel1 nIO ≤ tStep) :
    cliHop1KeygenFS S ℓ kFuel0 nIO gq ≤ tStep := by
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  · have hkV : (bhQueryKind gq).val = 0 := by rw [hk]; rfl
    unfold cliHop1KeygenFS; rw [hkV]
    exact le_trans (Nat.le_add_right _ _) ht
  · have hkV : (bhQueryKind gq).val = 1 := by rw [hk]; rfl
    unfold cliHop1KeygenFS; rw [hkV]
    exact le_trans (Nat.le_add_left _ _) ht

private theorem cliHop1KeygenFS_le_stepFuel_of (S : Setup) (ℓ qep kFuel0 w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (gq : (BhCliGA S ℓ).Domain) :
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let ks := [kFuel0, hop1KFuel1 nIO]
    cliHop1KeygenFS S ℓ kFuel0 nIO gq ≤
      stepFuel w (phaseFuel 35 rc.step P_sat.handle) ks (adapterWire S ℓ).game gq := by
  intro rc nIO ks
  exact le_stepFuel
    (cliHop1KeygenFS_le_tStep gq
      (xMax_le_phaseFuel_arith_kg rc.step.tPre P_sat.handle.cost
        (kFuel0 + hop1KFuel1 nIO) rc.step.tSuf))
    (cliHop1KeygenFS_le_getD_io gq)

private theorem tB_le_of_phase_bud_kg {tD x tSuf f : ℕ} (h : (tD + 5) + x + tSuf + 1 ≤ f) :
    tD + x ≤ f := by omega

private theorem n_le_sessionIOBound_kg (ℓ qep n : ℕ) : n ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound; omega

private theorem hwB_35_arith_kg {w : ℕ} (hw : w ≤ 192) : 23 * w + 30 ≤ 128 * 35 := by omega

private noncomputable def cliHop1KeygenPhaseWitnessOf (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (kFuel0 w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop) :
    CliHop1PhaseWitness S ℓ P_sat.σ (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q where
  rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
  InvN :=
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let counts := bhKindCounts b qStart qDR
    let HB := compNatHB nIO
    let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
    let Δ₁ := hop1KFuel1 nIO
    let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
    let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
    fun _m rem snap s =>
      NatInv2Kind w (aEnc ℓ X25519Pt) HB Δ_init kFuel0 Δ₁
        (counts 0 - rem 0) (counts 1 - rem 1) Hm P_sat.σ snap s
  Reach := Reach
  XI :=
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    exactX qcSpec.A E EC P_sat.init
  XS :=
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    exactX qcSpec.A E EC P_sat.handle
  XF :=
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    exactX qcSpec.A E EC P_sat.finish
  fS := cliHop1KeygenFS S ℓ kFuel0 (sessionIOBound ℓ qep n)
  S_mem :=
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    ramTime c_exec qTot nIO

private def Hop1KeygenAbstractSpec (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop) : Prop :=
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  -- Sub1: Static op/size/query-tag bounds
  (RedOps (hop1PureOpOK ℓ) P_sat ∧
    compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000 ∧
    P_sat.size ≤ 50000 ∧
    RedQueriesIn (@hop1ActiveTag S ℓ w hw0) P_sat) ∧
  -- Sub2: Cost metrics & total compilation (`.sample`-aware)
  (P_sat.init.cost = cI ∧ P_sat.finish.cost = cF ∧ cI ≤ 24 ∧ cF ≤ 4 ∧
    kFuel0 = 16384 * cH + 600 * (nIO + 1) ∧
    (cI + cF) + bhKindCounts b qStart qDR 0 * cH + bhKindCounts b qStart qDR 1 * 200 ≤
      2 * cliAdapterStepCostMin S ℓ b qStart qDR ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.init) (compLen E EC P_sat.init)
      (compReq E EC P_sat.init) (fun ρ => 35 * P_sat.init.cost + exactX qcSpec.A E EC P_sat.init ρ)
      P_sat.init 0 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle)
      (compReq E EC P_sat.handle)
      (fun ρ => 35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ)
      P_sat.handle 1 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.finish) (compLen E EC P_sat.finish)
      (compReq E EC P_sat.finish)
      (fun ρ => 35 * P_sat.finish.cost + exactX qcSpec.A E EC P_sat.finish ρ)
      P_sat.finish 0) ∧
  -- Sub3: CompXB & init/finish exactX caps
  (CompXB qcSpec.A E EC P_sat.init (exactX qcSpec.A E EC P_sat.init) ∧
    exactX qcSpec.A E EC P_sat.init (.cons () .nil) ≤ 50000 ∧
    CompXB qcSpec.A E EC P_sat.handle (exactX qcSpec.A E EC P_sat.handle) ∧
    CompXB qcSpec.A E EC P_sat.finish (exactX qcSpec.A E EC P_sat.finish) ∧
    (∀ s bOut, exactX qcSpec.A E EC P_sat.finish (.cons s (.cons bOut .nil)) ≤ 5000)) ∧
  -- Sub4: Reach preservation
  ((∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.init (.cons () .nil)), Reach qTot v.2) ∧
    (∀ m s, m < qTot → Reach (m + 1) s →
      ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp J qcSpec.A
            (wireEval P_sat.handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          Reach m v.2)) ∧
  -- Sub5: compFitsW
  (compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.init (.cons () .nil) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), m < qTot → Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) ∧
    (∀ m s bOut, m ≤ qTot → Reach m s →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.finish
        (.cons s (.cons bOut .nil)))) ∧
  -- Sub6: WireQDom (kind-preserving on handle!)
  (WireQDom J qcSpec.A (hop1DomPred S ℓ w nIO hw0) (wireEval P_sat.init (.cons () .nil)) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
      WireQDom J qcSpec.A (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
        (wireEval P_sat.handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))) ∧
    (∀ s bOut, WireQDom J qcSpec.A (hop1DomPred S ℓ w nIO hw0)
      (wireEval P_sat.finish (.cons s (.cons bOut .nil))))) ∧
  -- Sub7: Response bit lengths & per-kind step budgets
  ((∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp J qcSpec.A
          (wireEval P_sat.handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          18 * ℓ + 2 ^ 26 + 2 ^ 23) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp J qcSpec.A
          (wireEval P_sat.handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          cliGameAnsBudget S ℓ qep gq) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → bhQueryKind gq = 0 →
      (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ kFuel0) ∧
    (∀ s (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 →
      (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ hop1KFuel1 nIO))

private theorem desSerOKG_mono_rel_kg {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₁)
    (hImp : ∀ pair v, v ∈ gsupp I Ans (wireEval cm ρ) → Rel₁ pair (m v) → Rel₂ pair (m v)) :
    DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := h
  refine ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS,
    fun tm htm v c' hpc hd hv => ?_⟩
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hsuf tm htm v c' hpc hd hv
  exact ⟨hp1, hp2, hp3, hImp _ v hv hp4⟩

private theorem desSerOK_congr_pc_prog_kg {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {E : ExtCode O} {EC : ExtCodeC O I}
    {w : ℕ} {M : RAMMacros} {enc₁ enc₂ : (b : S₀.Base) → S₀.den b → List Bool}
    {pc₁ pc₂ : PhaseCode} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (henc : enc₁ = enc₂) (hpc : pc₁ = pc₂)
    (h : DesSerOK I w M enc₁ pc₁
      (phaseProg pc₁ (compileComp w E EC cm pc₁.offs pc₁.dst pc₁.pre.length))
      lB tB snap bs t ρ m Rel) :
    DesSerOK I w M enc₂ pc₂ (compilePhase w E EC pc₂ cm) lB tB snap bs t ρ m Rel := by
  subst henc; subst hpc; exact h

private theorem desSerOKG_congr_pc_prog_kg {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {E : ExtCode O} {EC : ExtCodeC O I}
    {w : ℕ} {M : RAMMacros} {enc₁ enc₂ : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc₁ pc₂ : PhaseCode} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (henc : enc₁ = enc₂) (hpc : pc₁ = pc₂)
    (h : DesSerOKG I w M enc₁ Ans pc₁
      (phaseProg pc₁ (compileComp w E EC cm pc₁.offs pc₁.dst pc₁.pre.length))
      lB tB snap bs cm ρ m Rel) :
    DesSerOKG I w M enc₂ Ans pc₂ (compilePhase w E EC pc₂ cm) lB tB snap bs cm ρ m Rel := by
  subst henc; subst hpc; exact h

private theorem touched_where_congr_pc_prog_kg {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {E : ExtCode O} {EC : ExtCodeC O I}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop} {w fuel B : ℕ}
    {pc₁ pc₂ : PhaseCode} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    (hpc : pc₁ = pc₂)
    (h : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (phaseProg pc₁ (compileComp w E EC cm pc₁.offs pc₁.dst pc₁.pre.length))
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (compilePhase w E EC pc₂ cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  subst hpc; exact h

private theorem compFitsW_congr_enc_kg {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc₁ enc₂ : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {ρ : Env Γ}
    (henc : enc₁ = enc₂) (h : compFitsW w enc₁ A cm ρ) : compFitsW w enc₂ A cm ρ := by
  subst henc; exact h

private theorem compXB_congr_EC_kg {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T} {A : AnsPred I} {E : ExtCode O} {EC₁ EC₂ : ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {X : Env Γ → ℕ}
    (hEC : EC₁ = EC₂) (h : CompXB A E EC₁ cm X) : CompXB A E EC₂ cm X := by
  subst hEC; exact h

private theorem genCanonCF_congr_EC_kg {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC₁ EC₂ : ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {F_time : Env Γ → ℕ} (cm : Comp O I Γ t)
    (hEC : EC₁ = EC₂)
    (h : GenCanonCF P Q qBufOK w enc A (compileComp w E EC₁ cm) (compLen E EC₁ cm)
      (compReq E EC₁ cm) F_time cm) :
    GenCanonCF P Q qBufOK w enc A (compileComp w E EC₂ cm) (compLen E EC₂ cm)
      (compReq E EC₂ cm) F_time cm := by
  subst hEC; exact h

private theorem compFinishPC_desSerOKG_bits_at_kg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room hp_cur Hm xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool) {s : σ.denote} {b : Bool} {snap : RAMSnapshot numRegs}
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm) (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((nativeWire false).encode b)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap ((nativeWire false).encode b) cm (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => p.1 = BitCodec.encode o) := by
  have hbs1 : ((nativeWire false).encode b).length = 1 := by cases b <;> rfl
  exact desSerOKG_of_V (natDesSerOK_finishVR_at hw M (aEnc ℓ Pt) FB HB dst room hp_cur Hm xMax
    lB tB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (boolSerA (ℓ := ℓ) (Pt := Pt) w [])
    body hlB (fun bs' o => bs' = BitCodec.encode o) (fun _ => True) _ (fun _ _ => trivial) hW hL hΔ
    (fun o _ => by rw [boolSerA_time]; omega)
    (fun o _ => boolSerA_bits w [] o)
    snap s hinv _ hin (boolLayA_layEnc b).symm (boolLayA_layOK b) trivial
    (by rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega))

private theorem encode_sm_sigma_eq_kg {St Msg PQC C : Type}
    [BitCodec St] [BitCodec Msg] [BitCodec PQC] [BitCodec C]
    (sq : (_root_.CryptoGames.SM.spec St Msg PQC C).Domain)
    (r : (_root_.CryptoGames.SM.spec St Msg PQC C).Range sq) :
    BitCodec.encode sq ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec sq) r =
      BitCodec.encode (⟨sq, r⟩ :
        Σ q' : (_root_.CryptoGames.SM.spec St Msg PQC C).Domain,
          (_root_.CryptoGames.SM.spec St Msg PQC C).Range q') := by
  rcases sq with (((q1 | q2) | q3) | q4) | q5
  · change (false :: false :: false :: false :: BitCodec.encode q1) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: false :: false :: false ::
        (BitCodec.encode q1 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (false :: false :: false :: true :: BitCodec.encode q2) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: false :: false :: true ::
        (BitCodec.encode q2 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (false :: false :: true :: BitCodec.encode q3) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: false :: true ::
        (BitCodec.encode q3 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (false :: true :: BitCodec.encode q4) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: true ::
        (BitCodec.encode q4 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (true :: BitCodec.encode q5) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      true ::
        (BitCodec.encode q5 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp

private theorem encode_bhCli_sigma_eq_kg {S : Setup} {ℓ : ℕ}
    (gq : (BhCliGA S ℓ).Domain) (r : (BhCliGA S ℓ).Range gq) :
    BitCodec.encode gq ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec gq) r =
      BitCodec.encode (⟨gq, r⟩ : Σ q' : (BhCliGA S ℓ).Domain, (BhCliGA S ℓ).Range q') := by
  rcases gq with (kq | cq) | ⟨idx, sq⟩
  · change (false :: false :: BitCodec.encode kq) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: false ::
        (BitCodec.encode kq ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (false :: true :: BitCodec.encode cq) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: true ::
        (BitCodec.encode cq ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (true :: (BitCodec.encode idx ++ BitCodec.encode sq)) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec (G := cliGameSmSpec ℓ (BitVec 512)) sq) r =
      true :: (BitCodec.encode idx ++
        BitCodec.encode (⟨sq, r⟩ :
          Σ q' : (cliGameSmSpec ℓ (BitVec 512)).Domain, (cliGameSmSpec ℓ (BitVec 512)).Range q'))
    rw [← encode_sm_sigma_eq_kg sq r]
    simp [List.append_assoc]

private theorem ramPhaseHaltsStepAt_of_haltsAt_kg {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w T Q B Sp : ℕ} {ansW : spec.Domain → ℕ}
    {p p' : RAMProgram numRegs} {post : List Bool → RAMSnapshot numRegs → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    (hw : 0 < w)
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt spec ansW)
    (hp : p = p') (hB : B = Sp)
    (hHalts : Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.RAMPhaseHaltsAt
      spec w RAMMacros.none p T Q B ansW
      (fun out snap' => (∀ a ∈ snap'.touched, a < B) ∧ post out snap') snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p' T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsStepAt spec w p' T Q Sp ansW
      (fun s => ∀ a ∈ s, a < B) post snap bs := by
  subst hp; subst hB
  obtain ⟨c₀, hload₀, hrun₀⟩ :=
    ramPhaseHaltsAt_to_ramPhaseHaltsStepAt spec hw hNE le_rfl hHalts hTch
  exact ⟨c₀, hload₀, ramRunHaltsAt_mono_post spec (fun _ _ ⟨⟨_, hpost⟩, _⟩ => hpost) hrun₀⟩

private theorem step_hp2Kind_bounds_kg {S : Setup} {ℓ kFuel0 nIO tB : ℕ} {counts rem : Fin 2 → ℕ}
    {gq : (BhCliGA S ℓ).Domain}
    (HB Δ_init Δ_fin : ℕ)
    (hremPos : 0 < rem (bhQueryKind gq)) (hremLe : ∀ k, rem k ≤ counts k)
    (htB : tB ≤ cliHop1KeygenFS S ℓ kFuel0 nIO gq) :
    let Δ₁ := hop1KFuel1 nIO
    let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
    let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
    hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + tB ≤
      hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1) ∧
    hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1) ≤ Hm := by
  intro Δ₁ Hm rem'
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  · have hpos0 : 0 < rem 0 := hk ▸ hremPos
    have hle0 : rem 0 ≤ counts 0 := hremLe 0
    have hc0' : counts 0 - rem' 0 = (counts 0 - rem 0) + 1 := by
      dsimp only [rem']; rw [hk, Function.update_self]; omega
    have hc1' : counts 1 - rem' 1 = counts 1 - rem 1 := by
      dsimp only [rem']; rw [hk, Function.update_of_ne (by decide)]
    have hkV : (bhQueryKind gq).val = 0 := by rw [hk]; rfl
    have hfs0 : cliHop1KeygenFS S ℓ kFuel0 nIO gq = kFuel0 := by unfold cliHop1KeygenFS; rw [hkV]; rfl
    exact ⟨by rw [hc0', hc1', ← hp2Kind_step_zero]; omega,
      le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _)⟩
  · have hpos1 : 0 < rem 1 := hk ▸ hremPos
    have hle1 : rem 1 ≤ counts 1 := hremLe 1
    have hc0' : counts 0 - rem' 0 = counts 0 - rem 0 := by
      dsimp only [rem']; rw [hk, Function.update_of_ne (by decide)]
    have hc1' : counts 1 - rem' 1 = (counts 1 - rem 1) + 1 := by
      dsimp only [rem']; rw [hk, Function.update_self]; omega
    have hkV : (bhQueryKind gq).val = 1 := by rw [hk]; rfl
    have hfs1 : cliHop1KeygenFS S ℓ kFuel0 nIO gq = Δ₁ := by unfold cliHop1KeygenFS; rw [hkV]; rfl
    exact ⟨by rw [hc0', hc1', ← hp2Kind_step_nonzero]; omega,
      le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _)⟩

private theorem abstract_cliHop1Keygen_dsInit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1KeygenAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) kFuel0 cI cH cF
      w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let ws := adapterWire S ℓ
    DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) W0.rc.init
      (compilePhase w E EC W0.rc.init P_sat.init)
      (compLen E EC P_sat.init) (35 * P_sat.init.cost + W0.rc.init.xMax)
      (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) (.prod .unit P_sat.σ)
      (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) := by
  intro hw0 qcSpec J E EC W0 qDR qTot counts ws
  have ⟨⟨_, hNodes, hSz, hU⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, hTotI, _, _⟩, _⟩ := H
  let nIO := sessionIOBound ℓ qep n
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, _, _, _, hLayI, _, _⟩ :=
    cliHop1KeygenRC_of_pccaps_and_layout S ℓ qep b qStart qDR kFuel0 w n hwWin hℓ hWC P_sat
      hNodes hSz hU
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hTSS_ge23 : 23 ≤ cliNatTSS ℓ :=
    Nat.le_trans (by decide : 23 ≤ 50000) (Nat.le_add_left 50000 _)
  have hW_SI : NatWidthAt w Hm 10 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left (le_trans (by decide : 10 ≤ 23) hTSS_ge23) Hm).trans hHmB)⟩
  let roomI := 3 + compReq E EC P_sat.init
  let pcI := compInitPC ℓ w X25519Pt hw0 FB HB roomI 50000 (compLen E EC P_sat.init) (w + 25) 10 3
  have hpcI : pcI = W0.rc.init := rfl
  have hLayI' : LayoutOK FB HB 3 roomI := hLayI
  have hHp1 : HB + Δ_init ≤ hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - counts 0) (counts 1 - counts 1) := by
    rw [Nat.sub_self, Nat.sub_self, hp2Kind_zero]
  have hHp2 : hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - counts 0) (counts 1 - counts 1) ≤ Hm := by
    rw [Nat.sub_self, Nat.sub_self]
    exact (hp2Kind_mono (Nat.zero_le _) (Nat.zero_le _)).trans (Nat.le_add_right _ _)
  exact desSerOK_congr_pc_prog_kg P_sat.init (sEnc_eq_aEnc ℓ X25519Pt).symm hpcI
    (compInitPC_desSerOK_at hw0 RAMMacros.none FB HB 3 roomI
      (hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - counts 0) (counts 1 - counts 1)) Hm 50000
      (compLen E EC P_sat.init) (35 * P_sat.init.cost + 50000) (w + 25) 10 _
      (hTotI.1 pcI.offs pcI.dst pcI.pre.length) ws.cIn ws.cAIn
      rfl rfl hW_SI hLayI' hHp1 hHp2 le_rfl le_rfl)

private theorem abstract_cliHop1Keygen_stepCore (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1KeygenAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) kFuel0 cI cH cF
      w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let ws := adapterWire S ℓ
    ∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ counts k) → (BitCodec.encode gq).length ≤ n →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) + W0.rc.step.tSuf + 1 ≤
        W0.fS gq ∧
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.step
        (compilePhase w E EC W0.rc.step P_sat.handle) (compLen E EC P_sat.handle)
        (35 * costAtS P_sat.handle ρ + W0.XS ρ) snap (ws.game.encQ gq) P_sat.handle ρ id
        (Hop1StepRelCanon S ℓ w (cliGameAnsBudget S ℓ qep gq) hw0 P_sat gq
          (W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)))) := by
  intro hw0 qcSpec J E EC W0 qDR qTot counts ws m rem gq snap s _ hremPos hremLe hlen hInv
    hReach ρ
  have ⟨⟨_, hNodes, hSz, hU⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, _, hTotS, _⟩, _, _, _, _,
    ⟨hRespBits, hRespAns, hKind0, hKind1⟩⟩ := H
  let hw4 := hwFour hwWin
  let nIO := sessionIOBound ℓ qep n
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  have hBud0 : (bhQueryTD w n + 5) +
      (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) +
      (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ cliHop1KeygenFS S ℓ kFuel0 nIO gq := by
    rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
    · have hkV : (bhQueryKind gq).val = 0 := by rw [hk]; rfl
      unfold cliHop1KeygenFS; rw [hkV]; exact hKind0 (m + 1) s gq hReach hk hlen
    · have hkV : (bhQueryKind gq).val = 1 := by rw [hk]; rfl
      unfold cliHop1KeygenFS; rw [hkV]; exact hKind1 s gq hk hlen
  have hBud : W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) +
      W0.rc.step.tSuf + 1 ≤ W0.fS gq := hBud0
  refine ⟨hBud, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hLayS, _⟩ :=
    cliHop1KeygenRC_of_pccaps_and_layout S ℓ qep b qStart qDR kFuel0 w n hwWin hℓ hWC P_sat
      hNodes hSz hU
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hW_SS : NatWidthAt w Hm (cliNatTSS ℓ) := ⟨hw0, fits_mono hFitsRam hHmB⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  let roomS := 3 + compReq E EC P_sat.handle
  let xS := kFuel0 + Δ₁
  let pcS := cliHandlePC S ℓ w X25519Pt hw4 FB roomS xS (compLen E EC P_sat.handle)
    (bhQueryTD w n) (cliNatTSS ℓ) 3
  have hpcS : pcS = W0.rc.step := rfl
  have hLayS' : LayoutOK FB HB 3 roomS := hLayS
  let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
  let hp_cur := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)
  let hp_next := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1)
  have hStepHp := step_hp2Kind_bounds_kg HB Δ_init Δ_fin hremPos hremLe
    (tB_le_of_phase_bud_kg hBud0)
  have hRespTS : ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle ρ),
      2 + 3 + (5 + (cliRespPairSer S ℓ w X25519Pt []).time
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq, v.1) + 5) ≤ cliNatTSS ℓ := by
    intro v hv
    have h1 := cliRespPairSer_tS_le S ℓ w X25519Pt gq v.1
    have h2 := hRespBits (m + 1) s gq hReach hlen v hv
    exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_left 64 h2) (by decide : 5000 ≤ 50000))
  have hnLeIO : n ≤ nIO := n_le_sessionIOBound_kg ℓ qep n
  have hinGq : InOK w HB ((cliBhGame S ℓ).encQ gq) :=
    compNat_inOK hw0 hFitsNIO (hlen.trans hnLeIO)
  have hDs0 : DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.step
      (compilePhase w E EC W0.rc.step P_sat.handle) (compLen E EC P_sat.handle)
      (35 * costAtS P_sat.handle ρ + W0.XS ρ) snap (ws.game.encQ gq) P_sat.handle ρ id
      (fun p v =>
        (p.1 = @BitCodec.encode ((BhCliG S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1) ∧
          (cliBhGame S ℓ).decR gq p.1 = (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1) ∧
        NatInvAt w (aEnc ℓ X25519Pt) HB hp_next Hm P_sat.σ p.2 v.2) :=
    desSerOKG_congr_pc_prog_kg P_sat.handle (sEnc_eq_aEnc ℓ X25519Pt).symm hpcS
      (cliHandle_dsStep_strong_at hw4 RAMMacros.none qcSpec.A FB HB 3 roomS
        hp_cur hp_next Hm xS (compLen E EC P_sat.handle)
        (35 * costAtS P_sat.handle ρ + W0.XS ρ) (bhQueryTD w n) (cliNatTSS ℓ) _
        (hTotS.1 pcS.offs pcS.dst pcS.pre.length)
        P_sat.handle hRespTS hW_SS hLayS' hStepHp.1 hStepHp.2 hInv hinGq (bhQueryTD_mono hlen))
  refine desSerOKG_mono_rel_kg hDs0 (fun p v hv hRel => ?_)
  obtain ⟨⟨hBitsEq, hDecEq⟩, hInv'⟩ := hRel
  have hAnsLe := hRespAns (m + 1) s gq hReach hlen v hv
  have hBitsEq' : p.1 = @BitCodec.encode ((BhCliGA S ℓ).Range gq)
      (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1) := hBitsEq
  have hGameDecEq : ws.game.decR gq p.1 = (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1 := hDecEq
  refine ⟨?_, hGameDecEq, by rw [hBitsEq']; exact hAnsLe, hInv'⟩
  rw [hGameDecEq, hBitsEq']
  exact encode_bhCli_sigma_eq_kg gq ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)

private theorem abstract_cliHop1Keygen_dsFin (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1KeygenAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) kFuel0 cI cH cF
      w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let ws := adapterWire S ℓ
    ∀ m rem snap s bOut, m ≤ qTot → (∀ k, rem k ≤ counts k) →
      W0.InvN m rem snap s → W0.Reach m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.fin
        (compilePhase w E EC W0.rc.fin P_sat.finish) (compLen E EC P_sat.finish)
        (35 * P_sat.finish.cost + W0.rc.fin.xMax) snap (ws.cAOut.encode bOut)
        P_sat.finish (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o) := by
  intro hw0 qcSpec J E EC W0 qDR qTot counts ws m rem snap s bOut _ _ hInv _
  have ⟨⟨_, hNodes, hSz, hU⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, _, _, hTotF⟩, _⟩ := H
  let nIO := sessionIOBound ℓ qep n
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, _, _, _, _, _, hLayF⟩ :=
    cliHop1KeygenRC_of_pccaps_and_layout S ℓ qep b qStart qDR kFuel0 w n hwWin hℓ hWC P_sat
      hNodes hSz hU
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hTSS_ge23 : 23 ≤ cliNatTSS ℓ :=
    Nat.le_trans (by decide : 23 ≤ 50000) (Nat.le_add_left 50000 _)
  have hW_SF : NatWidthAt w Hm 23 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left hTSS_ge23 Hm).trans hHmB)⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  let roomF := 3 + compReq E EC P_sat.finish
  let pcF := compFinishPC ℓ w X25519Pt hw0 FB roomF 5000 (compLen E EC P_sat.finish) (w + 50) 23 3
  have hpcF : pcF = W0.rc.fin := rfl
  have hLayF' : LayoutOK FB HB 3 roomF := hLayF
  have hHpFin : hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + Δ_fin ≤ Hm :=
    Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) Δ_fin
  have hBoolLen : (ws.cAOut.encode bOut).length ≤ nIO := by
    have h1 : (ws.cAOut.encode bOut).length = 1 := by cases bOut <;> rfl
    have h2 := two_pow_28_le_sessionIOBound ℓ qep n
    have h3 : 1 ≤ 2 ^ 28 + 2 ^ 23 := by norm_num
    exact (le_of_eq h1).trans (h3.trans h2)
  have hinB : InOK w HB (ws.cAOut.encode bOut) := compNat_inOK hw0 hFitsNIO hBoolLen
  exact desSerOKG_congr_pc_prog_kg P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm hpcF
    (compFinishPC_desSerOKG_at hw0 RAMMacros.none qcSpec.A FB HB 3 roomF
      (hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)) Hm 5000
      (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23 _
      (hTotF.1 pcF.offs pcF.dst pcF.pre.length)
      P_sat.finish ws.cAOut ws.cOut rfl rfl hW_SF hLayF' hHpFin le_rfl le_rfl hInv hinB)

private theorem abstract_cliHop1Keygen_init_halts_canon (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1KeygenAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) kFuel0 cI cH cF
      w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let pI := compilePhase w E EC rc.init P_sat.init
    let tI := phaseFuel 35 rc.init P_sat.init
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    RAMPhaseHaltsStepAt W w pI tI 0 W0.S_mem ansW
      (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
      (fun _ snap₀ => ∃ s₀, W0.InvN qTot counts snap₀ s₀ ∧ W0.Reach qTot s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pI tI ansW
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) := by
  intro hw0 qcSpec E EC W0 rc nIO qDR qTot counts c_exec pI tI W ansW
  have ⟨⟨hOps, hNodes, hSz, hU⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, hTotI, _, _⟩,
    ⟨hXbI, hXbILe, _, _, _⟩, ⟨hReachI, _⟩, ⟨hFitsI, _, _⟩, ⟨hQDomI, _, _⟩, _⟩ := H
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let sc := adapterSampCodeR S ℓ w hw0
  let ws := adapterWire S ℓ
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, hReqI, _, _, hLayI, _, _⟩ :=
    cliHop1KeygenRC_of_pccaps_and_layout S ℓ qep b qStart qDR kFuel0 w n hwWin hℓ hWC P_sat
      hNodes hSz hU
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hTSS_ge23 : 23 ≤ cliNatTSS ℓ :=
    Nat.le_trans (by decide : 23 ≤ 50000) (Nat.le_add_left 50000 _)
  have hW_SI : NatWidthAt w Hm 10 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left (le_trans (by decide : 10 ≤ 23) hTSS_ge23) Hm).trans hHmB)⟩
  have hFitsI_aEnc : compFitsW w (aEnc ℓ X25519Pt) qcSpec.A P_sat.init (.cons () .nil) :=
    compFitsW_congr_enc_kg P_sat.init (sEnc_eq_aEnc ℓ X25519Pt) hFitsI
  have hqcHT := cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)
  have hqcCan := cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
    (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) (fun _ _ _ h => h)
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hwB : 23 * w + 30 ≤ 128 * 35 := hwB_35_arith_kg hwWin.2
  have hCanI : GenCanonCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
      (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.init) (compLen E EC P_sat.init) (compReq E EC P_sat.init)
      (fun ρ => 35 * P_sat.init.cost + exactX qcSpec.A E EC P_sat.init ρ) P_sat.init :=
    concreteCompileComp_canonOn_on E sc qcSpec.qc hExtOn hSampOK hqcCan (le_refl 35) hwB
      hXbI hOps.1 hU.init
  have hDsI := abstract_cliHop1Keygen_dsInit S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ
    hWC hFitsRam P_sat Reach H
  let roomI := 3 + compReq E EC P_sat.init
  let pcI := compInitPC ℓ w X25519Pt hw0 FB HB roomI 50000 (compLen E EC P_sat.init) (w + 25) 10 3
  have hpcI : pcI = W0.rc.init := rfl
  have hLayI' : LayoutOK FB HB 3 roomI := hLayI
  have hroomI : compReq E EC P_sat.init ≤ W0.rc.init.room :=
    (Nat.le_add_left _ W0.rc.init.dst).trans hReqI.1
  have hGenI_HT := compileComp_hop1_okOnHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0)
    qcSpec.A qcSpec.qc hqcHT hXbI hOps.1 hU.init
  obtain ⟨hlBI, _, htimeI, hokI⟩ := compilePhase_compOKGHT_of_genOKCHT pcI hGenI_HT
    (Nat.le_add_left _ 3)
  have hHp01 : HB + Δ_init ≤ hp2Kind HB Δ_init kFuel0 Δ₁ 0 0 := by rw [hp2Kind_zero]
  have hHp02 : hp2Kind HB Δ_init kFuel0 Δ₁ 0 0 ≤ Hm :=
    (hp2Kind_mono (Nat.zero_le _) (Nat.zero_le _)).trans (Nat.le_add_right _ _)
  have hTchI_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pI tI (RAMSnapshot.empty numRegs)
          (BitCodec.encode ())) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO :=
    touched_where_congr_pc_prog_kg P_sat.init hpcI
      (compInitPC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw0 RAMMacros.none
        qcSpec.A FB HB 3 roomI (hp2Kind HB Δ_init kFuel0 Δ₁ 0 0) Hm 50000
        (compLen E EC P_sat.init) (35 * P_sat.init.cost + 50000) (w + 25) 10
        (le_trans (Nat.add_le_add_left (by decide : 10 ≤ 23) Hm)
          (le_trans (Nat.add_le_add_left hTSS_ge23 Hm) hHmB))
        _ hlBI P_sat.init hW_SI hLayI' hHp01 hHp02 le_rfl le_rfl (BitCodec.encode ()) rfl
        (le_trans (htimeI (.cons () .nil)) (Nat.add_le_add_left hXbILe _))
        hFitsI_aEnc hokI tI)
  have hHaltI := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.init P_sat.init hTotI
    hroomI (35 * P_sat.init.cost + W0.rc.init.xMax) tI (RAMSnapshot.empty numRegs)
    (BitCodec.encode ()) (.cons () .nil) (Nat.add_le_add_left hXbILe _) le_rfl le_rfl id
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2)
    hFitsI (desSerOKG_of_desSerOK hDsI) hTchI_wire
    (fun _ snap₀ => ∃ s₀, W0.InvN qTot counts snap₀ s₀ ∧ W0.Reach qTot s₀)
    (fun _ snap₀ v hv hRel => ⟨v.2, hRel.2, hReachI v hv⟩)
  refine ⟨ramPhaseHaltsStepAt_of_haltsAt_kg W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ)
      rfl rfl hHaltI (fun h => touched_wireIso eW ansW (fun hW0 => hTchI_wire hW0) h),
    ?_⟩
  exact ramPhaseCanonQueriesWhere_of_desSerOK_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A (hop1DomPred S ℓ w nIO hw0)
    (hop1OnlyBhQBufOK S ℓ nIO) W0.rc.init P_sat.init hCanI hroomI
    (35 * P_sat.init.cost + W0.rc.init.xMax) tI (RAMSnapshot.empty numRegs) (BitCodec.encode ())
    (.cons () .nil) (Nat.add_le_add_left hXbILe _) id
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2)
    hFitsI hQDomI hDsI

private theorem ramPhaseCanonQueriesWhere_congr_prog_kg {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w fuel : ℕ} {qBufOK : ℕ → List Bool → Prop} {ansW : W.Domain → ℕ}
    {snap : RAMSnapshot r} {bs : List Bool} {p₁ p₂ : RAMProgram r}
    (h : RAMPhaseCanonQueriesWhere W w qBufOK p₁ fuel ansW snap bs) (hp : p₁ = p₂) :
    RAMPhaseCanonQueriesWhere W w qBufOK p₂ fuel ansW snap bs := by
  subst hp; exact h

private theorem hop1Keygen_step_canon_kindMatch_kg (S : Setup) (ℓ qep : ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin)) (BhCliG S ℓ)
      (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (pc : PhaseCode) (XS : Env [P_sat.σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] → ℕ)
    (Inv : RAMSnapshot numRegs → P_sat.σ.denote → Prop)
    (tH : ℕ) (snap : RAMSnapshot numRegs) (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain)
    (hCanS :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let J := adapterCompileIfaceR S ℓ w hw0
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      let eW := adapterWireIsoR S ℓ w hw0
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let nIO := sessionIOBound ℓ qep n
      GenCanonCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
        (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) w (@sEnc (atomicSig ℓ X25519Pt) _)
        qcSpec.A (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle)
        (compReq E EC P_sat.handle)
        (fun ρ' => 35 * costAtS P_sat.handle ρ' + exactX qcSpec.A E EC P_sat.handle ρ')
        P_sat.handle)
    (hroomS :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      compReq E EC P_sat.handle ≤ pc.room)
    (hFB :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ ≤
      35 * costAtS P_sat.handle ρ + XS ρ)
    (hFitsS_s :
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.handle ρ)
    (hQDom :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let J := adapterCompileIfaceR S ℓ w hw0
      let nIO := sessionIOBound ℓ qep n
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      WireQDom J qcSpec.A (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
        (wireEval P_sat.handle ρ))
    (hDsS :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let J := adapterCompileIfaceR S ℓ w hw0
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      let ws := adapterWire S ℓ
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A pc
        (compilePhase w E EC pc P_sat.handle) (compLen E EC P_sat.handle)
        (35 * costAtS P_sat.handle ρ + XS ρ) snap (ws.game.encQ gq) P_sat.handle ρ id
        (Hop1StepRelCanon S ℓ w (cliGameAnsBudget S ℓ qep gq) hw0 P_sat gq Inv)) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let nIO := sessionIOBound ℓ qep n
    RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
      (compilePhase w E EC pc P_sat.handle)
      tH ansW snap (BitCodec.encode gq) := by
  intro hw0 qcSpec E EC W ansW nIO
  let eW := adapterWireIsoR S ℓ w hw0
  let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
  have hCan := ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
    (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
    (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pc P_sat.handle hCanS hroomS
    (35 * costAtS P_sat.handle ρ + XS ρ) tH snap (BitCodec.encode gq) ρ hFB id
    (Hop1StepRelCanon S ℓ w (cliGameAnsBudget S ℓ qep gq) hw0 P_sat gq Inv)
    hFitsS_s hQDom hDsS
  exact ramPhaseCanonQueriesWhere_congr_prog_kg hCan rfl

private theorem abstract_cliHop1Keygen_handle_halts_canon_flat (S : Setup) (ℓ qep : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (kFuel0 cI cH cF w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1KeygenAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) kFuel0 cI cH cF
      w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let ks := [kFuel0, hop1KFuel1 nIO]
    let pH := compilePhase w E EC rc.step P_sat.handle
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      let tH := stepFuel w (phaseFuel 35 rc.step P_sat.handle) ks ws.game gq
      RAMPhaseHaltsStepAt W w pH tH 1 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out snap' =>
          out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            W0.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pH tH ansW
        snap (BitCodec.encode gq) := by
  intro hw0 qcSpec E EC W0 rc nIO qDR qTot counts c_exec ks pH W ansW ws m rem snap s gq hm
    hremPos hremLe hsnapTch hInv hReach hlen tH
  have ⟨⟨hOps, hNodes, hSz, hU⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, _, hTotS, _⟩,
    ⟨_, _, hXbS, _, _⟩, ⟨_, hReachS⟩, ⟨_, hFitsS, _⟩, ⟨_, hQDomK, _⟩, ⟨hRespBits, _, _, _⟩⟩ := H
  let hw4 := hwFour hwWin
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let sc := adapterSampCodeR S ℓ w hw0
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
  obtain ⟨_, _, _, _, hReqS, _, _, hLayS, _⟩ :=
    cliHop1KeygenRC_of_pccaps_and_layout S ℓ qep b qStart qDR kFuel0 w n hwWin hℓ hWC P_sat
      hNodes hSz hU
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hW_SS : NatWidthAt w Hm (cliNatTSS ℓ) := ⟨hw0, fits_mono hFitsRam hHmB⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  have hFitsS_s := hFitsS m s gq hm hReach hlen
  have hFitsS_aEnc : compFitsW w (aEnc ℓ X25519Pt) qcSpec.A P_sat.handle ρ :=
    compFitsW_congr_enc_kg P_sat.handle (sEnc_eq_aEnc ℓ X25519Pt) hFitsS_s
  have hqcHT := cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)
  obtain ⟨hBud, hDsS⟩ := abstract_cliHop1Keygen_stepCore S ℓ qep b qStart qs kFuel0 cI cH cF w n
    hwWin hℓ hWC hFitsRam P_sat Reach H m rem gq snap s hm hremPos hremLe hlen hInv hReach
  have hFuelS : W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) +
      W0.rc.step.tSuf + 1 ≤ tH :=
    hBud.trans (cliHop1KeygenFS_le_stepFuel_of S ℓ qep kFuel0 w n hwWin hℓ P_sat gq)
  let roomS := 3 + compReq E EC P_sat.handle
  let xS := kFuel0 + Δ₁
  let pcS := cliHandlePC S ℓ w X25519Pt hw4 FB roomS xS (compLen E EC P_sat.handle)
    (bhQueryTD w n) (cliNatTSS ℓ) 3
  have hpcS : pcS = W0.rc.step := rfl
  have hLayS' : LayoutOK FB HB 3 roomS := hLayS
  have hroomS : compReq E EC P_sat.handle ≤ W0.rc.step.room :=
    (Nat.le_add_left _ W0.rc.step.dst).trans hReqS.1
  have hGenS_HT := compileComp_hop1_okAt_onOHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0)
    qcSpec.A qcSpec.qc hqcHT hXbS hOps.2.1 hU.handle
  obtain ⟨hlBS, _, htimeS, hokS⟩ := compilePhase_compOKGHT_of_genOKCFHT pcS hGenS_HT
    (Nat.le_add_left _ 3)
  let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
  let hp_cur := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)
  let hp_next := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1)
  have hStepHp := step_hp2Kind_bounds_kg HB Δ_init Δ_fin hremPos hremLe
    (tB_le_of_phase_bud_kg hBud)
  have hRespTS : ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle ρ),
      2 + 3 + (5 + (cliRespPairSer S ℓ w X25519Pt []).time
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq, v.1) + 5) ≤ cliNatTSS ℓ := by
    intro v hv
    have h1 := cliRespPairSer_tS_le S ℓ w X25519Pt gq v.1
    have h2 := hRespBits (m + 1) s gq hReach hlen v hv
    exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_left 64 h2) (by decide : 5000 ≤ 50000))
  have hnLeIO : n ≤ nIO := n_le_sessionIOBound_kg ℓ qep n
  have hinGq : InOK w HB ((cliBhGame S ℓ).encQ gq) :=
    compNat_inOK hw0 hFitsNIO (hlen.trans hnLeIO)
  have hTchS_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pH tH snap (BitCodec.encode gq)) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO :=
    touched_where_congr_pc_prog_kg P_sat.handle hpcS
      (cliHandlePC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw4 RAMMacros.none
        qcSpec.A FB HB 3 roomS hp_cur hp_next Hm xS
        (compLen E EC P_sat.handle) (35 * costAtS P_sat.handle ρ + W0.XS ρ)
        (bhQueryTD w n) (cliNatTSS ℓ) hHmB _ hlBS P_sat.handle gq hRespTS hW_SS hLayS'
        hStepHp.1 hStepHp.2 snap hsnapTch hInv hinGq (bhQueryTD_mono hlen) (htimeS ρ)
        hFitsS_aEnc hokS tH)
  have hHaltS := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.step P_sat.handle hTotS
    hroomS (35 * costAtS P_sat.handle ρ + W0.XS ρ) tH snap (BitCodec.encode gq) ρ le_rfl hFuelS
    le_rfl id (Hop1StepRelCanon S ℓ w (cliGameAnsBudget S ℓ qep gq) hw0 P_sat gq (W0.InvN m rem'))
    hFitsS_s hDsS hTchS_wire
    (fun out snap' =>
      out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
      BitCodec.encode gq ++ out =
        BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
      ∃ s', W0.InvN m rem' snap' s' ∧ W0.Reach m s')
    (fun _ _ v hv hRel => ⟨hRel.2.2.1, hRel.1, v.2, hRel.2.2.2, hReachS m s hm hReach gq hlen v hv⟩)
  refine ⟨ramPhaseHaltsStepAt_of_haltsAt_kg W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ)
      rfl rfl hHaltS (fun h => touched_wireIso eW ansW (fun hW0 => hTchS_wire hW0) h),
    ?_⟩
  have hEC : asmExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qcSpec.qc concreteCompMapCfmCode = EC := rfl
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hwB : 23 * w + 30 ≤ 128 * 35 := hwB_35_arith_kg hwWin.2
  have hqcCanK := cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
    (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
    (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
    (fun g x _ ⟨hlenX, bq, hkq, hbs⟩ => by
      refine ⟨bq, hkq, ?_, ?_, hbs⟩
      · rw [hbs, List.length_cons] at hlenX; omega
      · rw [hbs, List.length_cons])
  have hCanSK : GenCanonCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
      (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
      (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
      w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle) (compReq E EC P_sat.handle)
      (fun ρ' => 35 * costAtS P_sat.handle ρ' + exactX qcSpec.A E EC P_sat.handle ρ')
      P_sat.handle :=
    genCanonCF_congr_EC_kg P_sat.handle hEC
      (asmCompileComp_canonAtOn_on E sc qcSpec.qc concreteCompMapCfmCode
        hExtOn hSampOK hqcCanK (concreteLoopCanonOK sc qcSpec.qc (le_refl 35))
        (by decide) hwB (compXB_congr_EC_kg P_sat.handle hEC.symm hXbS) hOps.2.1 hU.handle)
  generalize (tH : ℕ) = fuelH
  have hrcEq : rc = W0.rc := rfl
  refine ramPhaseCanonQueriesWhere_congr_prog_kg ?_
    (congrArg (fun rc' => compilePhase w E EC rc'.step P_sat.handle) hrcEq.symm)
  exact hop1Keygen_step_canon_kindMatch_kg S ℓ qep w n hwWin hℓ P_sat W0.rc.step W0.XS
    (W0.InvN m rem') fuelH snap s gq hCanSK hroomS le_rfl hFitsS_s
    (hQDomK (m + 1) s gq hReach hlen) hDsS

private theorem abstract_cliHop1Keygen_finish_halts_canon (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1KeygenAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) kFuel0 cI cH cF
      w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let pF := compilePhase w E EC rc.fin P_sat.finish
    let tF := phaseFuel 35 rc.fin P_sat.finish
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    ∀ m rem snap s (bOut : Bool),
      m ≤ qTot → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
      W0.InvN m rem snap s → W0.Reach m s →
      RAMPhaseHaltsStepAt W w pF tF 0 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
        snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pF tF ansW
        snap (BitCodec.encode bOut) := by
  intro hw0 qcSpec E EC W0 rc nIO qDR qTot counts c_exec pF tF W ansW m rem snap s bOut hm hremLe
    hsnapTch hInv hReach
  have ⟨⟨hOps, hNodes, hSz, hU⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, _, _, hTotF⟩,
    ⟨_, _, _, hXbF, hXbFLe⟩, _, ⟨_, _, hFitsF⟩, ⟨_, _, hQDomF⟩, _⟩ := H
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let sc := adapterSampCodeR S ℓ w hw0
  let ws := adapterWire S ℓ
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, _, _, hReqF, _, _, hLayF⟩ :=
    cliHop1KeygenRC_of_pccaps_and_layout S ℓ qep b qStart qDR kFuel0 w n hwWin hℓ hWC P_sat
      hNodes hSz hU
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hTSS_ge23 : 23 ≤ cliNatTSS ℓ :=
    Nat.le_trans (by decide : 23 ≤ 50000) (Nat.le_add_left 50000 _)
  have hW_SF : NatWidthAt w Hm 23 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left hTSS_ge23 Hm).trans hHmB)⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  have hFitsF_s := hFitsF m s bOut hm hReach
  have hFitsF_aEnc : compFitsW w (aEnc ℓ X25519Pt) qcSpec.A P_sat.finish
      (.cons s (.cons bOut .nil)) :=
    compFitsW_congr_enc_kg P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt) hFitsF_s
  have hqcHT := cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)
  have hqcCan := cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
    (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) (fun _ _ _ h => h)
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hwB : 23 * w + 30 ≤ 128 * 35 := hwB_35_arith_kg hwWin.2
  have hCanF : GenCanonCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
      (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.finish) (compLen E EC P_sat.finish)
      (compReq E EC P_sat.finish)
      (fun ρ => 35 * P_sat.finish.cost + exactX qcSpec.A E EC P_sat.finish ρ) P_sat.finish :=
    concreteCompileComp_canonOn_on E sc qcSpec.qc hExtOn hSampOK hqcCan (le_refl 35) hwB
      hXbF hOps.2.2 hU.finish
  have hDsF := abstract_cliHop1Keygen_dsFin S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ
    hWC hFitsRam P_sat Reach H m rem snap s bOut hm hremLe hInv hReach
  let roomF := 3 + compReq E EC P_sat.finish
  let pcF := compFinishPC ℓ w X25519Pt hw0 FB roomF 5000 (compLen E EC P_sat.finish) (w + 50) 23 3
  have hpcF : pcF = W0.rc.fin := rfl
  have hLayF' : LayoutOK FB HB 3 roomF := hLayF
  have hroomF : compReq E EC P_sat.finish ≤ W0.rc.fin.room :=
    (Nat.le_add_left _ W0.rc.fin.dst).trans hReqF.1
  have hGenF_HT := compileComp_hop1_okOnHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0)
    qcSpec.A qcSpec.qc hqcHT hXbF hOps.2.2 hU.finish
  obtain ⟨hlBF, _, htimeF, hokF⟩ := compilePhase_compOKGHT_of_genOKCHT pcF hGenF_HT
    (Nat.le_add_left _ 3)
  have hHpFin : hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + Δ_fin ≤ Hm :=
    Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) Δ_fin
  have hBoolLen : (BitCodec.encode bOut).length ≤ nIO := by
    have h1 : (BitCodec.encode bOut).length = 1 := by cases bOut <;> rfl
    have h2 := two_pow_28_le_sessionIOBound ℓ qep n
    have h3 : 1 ≤ 2 ^ 28 + 2 ^ 23 := by norm_num
    exact (le_of_eq h1).trans (h3.trans h2)
  have hinB : InOK w HB (BitCodec.encode bOut) := compNat_inOK hw0 hFitsNIO hBoolLen
  have hTchF_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pF tF snap (BitCodec.encode bOut)) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO :=
    touched_where_congr_pc_prog_kg P_sat.finish hpcF
      (compFinishPC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw0 RAMMacros.none
        qcSpec.A FB HB 3 roomF
        (hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)) Hm 5000
        (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23
        (le_trans (Nat.add_le_add_left hTSS_ge23 Hm) hHmB)
        _ hlBF P_sat.finish hW_SF hLayF' hHpFin le_rfl le_rfl snap hsnapTch hInv
        (BitCodec.encode bOut) rfl hinB
        (le_trans (htimeF (.cons s (.cons bOut .nil))) (Nat.add_le_add_left (hXbFLe s bOut) _))
        hFitsF_aEnc hokF tF)
  have hDsF_bits : DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      W0.rc.fin pF (compLen E EC P_sat.finish)
      (35 * P_sat.finish.cost + W0.rc.fin.xMax) snap (BitCodec.encode bOut)
      P_sat.finish (.cons s (.cons bOut .nil)) id (fun p o => p.1 = BitCodec.encode o) :=
    desSerOKG_congr_pc_prog_kg P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm hpcF
      (compFinishPC_desSerOKG_bits_at_kg hw0 RAMMacros.none qcSpec.A FB HB 3 roomF
        (hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)) Hm 5000
        (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23 _ hlBF
        P_sat.finish hW_SF hLayF' hHpFin le_rfl le_rfl hInv hinB)
  have hHaltF := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.fin P_sat.finish hTotF
    hroomF (35 * P_sat.finish.cost + W0.rc.fin.xMax) tF snap (BitCodec.encode bOut)
    (.cons s (.cons bOut .nil)) (Nat.add_le_add_left (hXbFLe s bOut) _) le_rfl le_rfl id
    (fun p o => p.1 = BitCodec.encode o) hFitsF_s hDsF_bits hTchF_wire
    (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
    (fun out _ v _ hRel => ⟨v, [], by change out = BitCodec.encode v at hRel; rw [hRel]; cases v <;> rfl⟩)
  refine ⟨ramPhaseHaltsStepAt_of_haltsAt_kg W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ)
      rfl rfl hHaltF (fun h => touched_wireIso eW ansW (fun hW0 => hTchF_wire hW0) h),
    ?_⟩
  exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A (hop1DomPred S ℓ w nIO hw0)
    (hop1OnlyBhQBufOK S ℓ nIO) W0.rc.fin P_sat.finish hCanF hroomF
    (35 * P_sat.finish.cost + W0.rc.fin.xMax) tF snap (BitCodec.encode bOut)
    (.cons s (.cons bOut .nil)) (Nat.add_le_add_left (hXbFLe s bOut) _) id
    (fun p o => ws.cOut.decodeOut p.1 = o) hFitsF_s (hQDomF s bOut) hDsF

private theorem ramPhaseHaltsStepAt_mono_mem_kg {ι : Type} {W : OracleSpec ι}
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

private theorem simulateQ_unifBridge_id_kg {ι : Type} (W : OracleSpec ι) {α : Type}
    (oa : OracleComp (unifSpec + W) α) :
    simulateQ (MainSecurity.unifBridge W).toQueryImpl oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map]
      cases t <;> exact bind_congr fun u => ih u

private theorem allGameQueries_of_allQueriesFit_kg {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α : Type} {oa : OracleComp (unifSpec + G) α} (h : AllQueriesFit n oa) :
    AllGameQueries (fun gq : G.Domain => (BitCodec.encode gq).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [AllQueriesFit, AllGameQueries, construct_query_bind] at h ⊢
      rcases q with u | t
      · exact fun r => ih r (h r)
      · exact ⟨h.1, fun r => ih r (h.2 r)⟩

private theorem runRAMHandleLoop_coup_twoKind_kg {ιG ιW : Type} {G' : OracleSpec ιG}
    {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {aOut' σ ιD : Type}
    {D : OracleSpec ιD} {r : ℕ}
    (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G'.Domain → ℕ)
    (game : GameWireCodec G') (cAOut : WireCodec aOut')
    (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (kindOf : G'.Domain → Fin 2)
    (Q_in : G'.Domain → Prop) (InvN : ℕ → (Fin 2 → ℕ) → RAMSnapshot r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ n rem t snap s, Q_in t → 0 < rem (kindOf t) → InvN (n + 1) rem snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G'.Range t × σ) =>
          game.decR t p.1 = q.1 ∧
          InvN n (Function.update rem (kindOf t) (rem (kindOf t) - 1)) p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) w M handleP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G') aOut') :
    ∀ (n : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot r) (s : σ),
      IsQueryBoundP oa (fun q => q.isRight = true) n →
      (∀ k : Fin 2,
        IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
      AllGameQueries Q_in oa → InvN n rem snap s →
      Coup (fun (p : aOut' × RAMSnapshot r) (q : aOut' × σ) =>
          p.1 = q.1 ∧ ∃ m rem', m ≤ n ∧ (∀ k, rem' k ≤ rem k) ∧ InvN m rem' p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut oa n snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro n rem snap s _ _ _ hInv
      simp only [runRAMHandleLoop_pure, simulateQ_pure, StateT.run_pure]
      exact Coup.pure ⟨rfl, n, rem, le_rfl, fun _ => le_rfl, hInv⟩
  | query_bind q mx ih =>
      intro n rem snap s hb hK hG hInv
      rcases q with u | t
      · rw [runRAMHandleLoop_inl]
        rw [isQueryBoundP_query_bind_iff] at hb
        have hK' : ∀ r (k : Fin 2),
            IsQueryBoundP (mx r) (fun q => liftPred (fun t' => decide (kindOf t' = k)) q = true)
              (rem k) := by
          intro r k
          have hk := hK k
          rw [isQueryBoundP_query_bind_iff] at hk
          have h0 : liftPred (fun t' => decide (kindOf t' = k)) (.inl u) = false := rfl
          have hk2 := hk.2 r
          rw [h0] at hk2
          simpa only [Bool.false_eq_true, ↓reduceIte] using hk2
        simp only [AllGameQueries, construct_query_bind] at hG
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          StateT.run_bind, hwu, StateT.run_lift, simulateQ_bind, bind_assoc, pure_bind]
        exact (Coup.refl _).bind fun a b hab => by
          subst hab; exact ih a n rem snap s (by simpa using hb.2 a) (hK' a) (hG a) hInv
      · rw [isQueryBoundP_query_bind_iff] at hb
        simp only [AllGameQueries, construct_query_bind] at hG
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
        have hkSelf := hK (kindOf t)
        rw [isQueryBoundP_query_bind_iff] at hkSelf
        have hRemPos : 0 < rem (kindOf t) := hkSelf.1.resolve_left (by simp [liftPred])
        let rem₁ := Function.update rem (kindOf t) (rem (kindOf t) - 1)
        have hRemLe : ∀ k, rem₁ k ≤ rem k := by
          intro k
          by_cases heq : kindOf t = k
          · subst heq; dsimp only [rem₁]; rw [Function.update_self]; exact Nat.sub_le _ _
          · dsimp only [rem₁]; rw [Function.update_of_ne (Ne.symm heq)]
        have hK' : ∀ r (k : Fin 2),
            IsQueryBoundP (mx r) (fun q => liftPred (fun t' => decide (kindOf t' = k)) q = true)
              (rem₁ k) := by
          intro r k
          have hk := hK k
          rw [isQueryBoundP_query_bind_iff] at hk
          have hk2 := hk.2 r
          have h1 : liftPred (fun t' => decide (kindOf t' = k)) (.inr t) = decide (kindOf t = k) := rfl
          rw [h1] at hk2
          by_cases heq : kindOf t = k
          · subst heq; dsimp only [rem₁]; rw [Function.update_self]
            simpa only [decide_true, ↓reduceIte] using hk2
          · dsimp only [rem₁]; rw [Function.update_of_ne (Ne.symm heq)]
            simpa only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] using hk2
        rw [runRAMHandleLoop_inr]
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map]
        refine (hstep n rem t snap s hG.1 hRemPos hInv).bind fun p q hpq => ?_
        rw [hpq.1]
        exact (ih q.1 n rem₁ p.2 q.2 (by simpa using hb.2 q.1) (hK' q.1) (hG.2 q.1) hpq.2).mono
          fun a b ⟨h1, m, rem', hm, hrem', h2⟩ =>
            ⟨h1, m, rem', by omega, fun k => le_trans (hrem' k) (hRemLe k), h2⟩

private theorem withKindFuels_compileRedB_kernel_eq_twoKind_kg {S₀ : Sig} {O : Ops S₀}
    {ι κ : Type} {T : OracleSpec ι} {J : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    {B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred J} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O J}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (rc : RedCode) (ks : List ℕ)
    (ws : TransducerWireSpec G (wireSpec J) T rIn.denote aIn.denote aOut.denote out.denote)
    (kindOf : G.Domain → Fin 2) (counts : Fin 2 → ℕ)
    (InvN : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : ℕ → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : ℕ) (fS : G.Domain → ℕ)
    (hfS : ∀ t : G.Domain, Q_in t → fS t ≤ stepFuel w (phaseFuel B rc.step R.handle) ks ws.game t)
    (hRinit : ∀ v ∈ gsupp J A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hinit : PhaseOK w M enc A (compilePhase w E EC rc.init R.init) (phaseFuel B rc.init R.init)
      (RAMSnapshot.empty numRegs) (ws.cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel counts p.2 q.2))
    (hstep : ∀ n rem t snap s, n < qFuel → 0 < rem (kindOf t) → (∀ k, rem k ≤ counts k) →
      Q_in t → InvN (n + 1) rem snap s → Reach (n + 1) s →
      PhaseOKG w M enc A (compilePhase w E EC rc.step R.handle) (fS t) snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧
          InvN n (Function.update rem (kindOf t) (rem (kindOf t) - 1)) p.2 v.2))
    (hfin : ∀ n rem snap s b, n ≤ qFuel → (∀ k, rem k ≤ counts k) →
      InvN n rem snap s → Reach n s →
      PhaseOKG w M enc A (compilePhase w E EC rc.fin R.finish) (phaseFuel B rc.fin R.finish)
        snap (ws.cAOut.encode b) R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hK : ∀ a (k : Fin 2),
      IsQueryBoundP (Adv a) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true)
        (counts k))
    (hG : ∀ a, AllGameQueries Q_in (Adv a)) :
    simulateQ (implA J A)
        ((withKindFuels (compileRedB B w E EC R rc) ks).evalKernel w M ws Adv x qFuel) =
      simulateQ (implA J A) (wireRedR R Adv x) := by
  let impl := implA J A
  have hA : AnswersIn impl A := fun g => answersIn_implA A g
  let Rram := withKindFuels (compileRedB B w E EC R rc) ks
  let gd := liftImpl impl
  have hEq : simulateQ gd (Rram.evalKernel w M ws Adv x qFuel) =
      simulateQ gd (wireRed (wireEval R.init (.cons x .nil)) (wireHandlerImpl R.handle)
        (fun s b => wireEval R.finish (.cons s (.cons b .nil))) Adv) := by
    apply Coup.eq
    simp only [OracleRAMTransducer.evalKernel, wireRed, simulateQ_bind, simulateQ_pure]
    have hCInit : Coup
        (fun (p : List Bool × RAMSnapshot Rram.r) (q : aIn.denote × R.σ.denote) =>
          ws.cAIn.decodeOut p.1 = q.1 ∧ qFuel ≤ qFuel ∧ (∀ k, counts k ≤ counts k) ∧
            InvN qFuel counts p.2 q.2 ∧ Reach qFuel q.2)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M Rram.initP Rram.tInit
          (RAMSnapshot.empty Rram.r) (ws.cIn.encode x)))
        (simulateQ gd (wireEval R.init (.cons x .nil))) := by
      have hC := phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hinit impl hA
      have hC' := coup_restrict_map impl A hA _ _ _
        (fun q : aIn.denote × R.σ.denote => Reach qFuel q.2) (fun v hv => hRinit v hv) hC
      have hm : (fun v : aIn.denote × R.σ.denote => v) = id := rfl
      rw [hm, id_map] at hC'
      exact hC'.mono fun _ _ h => ⟨h.1.1, le_rfl, fun _ => le_rfl, h.1.2, h.2⟩
    refine hCInit.bind fun p q hpq => ?_
    rw [hpq.1]
    refine (runRAMHandleLoop_coup_twoKind_kg w M Rram.handleP
      (stepFuel w Rram.tStep Rram.tStepK ws.game) ws.game ws.cAOut gd
      (wireHandlerImpl R.handle) kindOf Q_in
      (fun n rem snap s => n ≤ qFuel ∧ (∀ k, rem k ≤ counts k) ∧ InvN n rem snap s ∧ Reach n s)
      (fun _ => rfl)
      (fun n rem t snap s ht hpos hI => ?_)
      (Adv q.1) qFuel counts p.2 q.2 (hQ q.1) (hK q.1) (hG q.1) hpq.2).bind fun p' q' hpq' => ?_
    · obtain ⟨hnLe, hremLe, hinv, hR⟩ := hI
      have hn : n < qFuel := Nat.lt_of_succ_le hnLe
      have hP := phaseOKG_mono w M enc A Rram.handleP (hfS t ht) snap (ws.game.encQ t) R.handle
        (.cons s (.cons (Cd.qenc t) .nil)) id _ (hstep n rem t snap s hn hpos hremLe ht hinv hR)
      have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hP impl hA
      have hC1 := coup_restrict_map impl A hA _
        (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))) id
        (fun v : Cd.R.denote × R.σ.denote => Reach n v.2)
        (fun v hv => hRstep n s hn hR t ht v hv) hC0
      rw [id_map] at hC1
      have hRemLe' : ∀ k, Function.update rem (kindOf t) (rem (kindOf t) - 1) k ≤ counts k := by
        intro k
        by_cases heq : kindOf t = k
        · subst heq; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hremLe _)
        · rw [Function.update_of_ne (Ne.symm heq)]; exact hremLe k
      have hC2 := hC1.map (f := id) (g := fun v : Cd.R.denote × R.σ.denote => (Cd.rdec t v.1, v.2))
        (R' := fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ (n ≤ qFuel ∧
            (∀ k, Function.update rem (kindOf t) (rem (kindOf t) - 1) k ≤ counts k) ∧
            InvN n (Function.update rem (kindOf t) (rem (kindOf t) - 1)) p.2 q.2 ∧ Reach n q.2))
        fun _ _ h => ⟨h.1.1, Nat.le_of_lt hn, hRemLe', h.1.2, h.2⟩
      rw [id_map, ← simulateQ_map] at hC2
      simp only [wireHandlerImpl, StateT.run_mk]
      exact hC2
    · rw [hpq'.1]
      rw [← bind_pure (simulateQ gd (wireEval R.finish (.cons q'.2 (.cons q'.1 .nil))))]
      obtain ⟨m, rem', _, _, hm, hrem, hI, hR⟩ := hpq'.2
      have hCF := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _
        (hfin m rem' p'.2 q'.2 q'.1 hm hrem hI hR) impl hA
      rw [id_map] at hCF
      exact hCF.bind fun _ _ h'' => Coup.pure h''
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hEq
  exact optionT_lift_inj ws.cOut.defaultVal hEq

private noncomputable def cliHop1KeygenTransducerOf (S : Setup) (ℓ qep kFuel0 w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool) :
    OracleRAMTransducer :=
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
  let nIO := sessionIOBound ℓ qep n
  let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
  withKindFuels (compileRedB 35 w E EC P_sat rc) [kFuel0, hop1KFuel1 nIO]

private theorem abstract_cliHop1Keygen_deqOnAnsPred (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (B_A : CliGameAdversary S ℓ (BitVec 512) → OracleComp (unifSpec + BhG S ℓ) Bool)
    (H : Hop1KeygenAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) kFuel0 cI cH cF
      w n hwWin hℓ P_sat Reach)
    (hDeqSat : ∀ (MP : ModelPrimBundle ℓ X25519Pt) (A : CliGameAdversary S ℓ (BitVec 512)),
      deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (B_A A)
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (P_sat.eval (fun _ => cliGameAdversaryReassoc A) ())))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hFitA : AllQueriesFit n (cliGameAdversaryReassoc A))
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let R₁ := cliHop1KeygenTransducerOf S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
    deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (B_A A)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ) (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  intro qDR qTot R₁ MP
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
  let nIO := sessionIOBound ℓ qep n
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let sc := adapterSampCodeR S ℓ w hw0
  let ws := adapterWire S ℓ
  let counts := bhKindCounts b qStart qDR
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
  let ks := [kFuel0, hop1KFuel1 nIO]
  have ⟨⟨hOps, hNodes, hSz, hU⟩, _, ⟨hXbI, hXbILe, hXbS, hXbF, hXbFLe⟩, ⟨hReachI, hReachS⟩,
    ⟨hFitsI, hFitsS, hFitsF⟩, _, _⟩ := H
  obtain ⟨_, _, _, hReqI, hReqS, hReqF, _, _, _⟩ :=
    cliHop1KeygenRC_of_pccaps_and_layout S ℓ qep b qStart qDR kFuel0 w n hwWin hℓ hWC P_sat
      hNodes hSz hU
  have hwB : 23 * w + 30 ≤ 128 * 35 := hwB_35_arith_kg hwWin.2
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hGen := gen_of_concreteOn_ops E sc qcSpec.qc (@hop1ActiveTag S ℓ w hw0) P_sat
    hExtOn hSampOK qcSpec.qc_ok hOps hU (le_refl 35) hwB
  have genStep := concreteCompileComp_okAtOn_on E sc qcSpec.qc (@hop1ActiveTag S ℓ w hw0)
    hExtOn hSampOK qcSpec.qc_ok (le_refl 35) hwB hXbS hOps.2.1 hU.handle
  have hDsI := abstract_cliHop1Keygen_dsInit S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ
    hWC hFitsRam P_sat Reach H
  have hDsS_all := abstract_cliHop1Keygen_stepCore S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ
    hWC hFitsRam P_sat Reach H
  have hDsF_all := abstract_cliHop1Keygen_dsFin S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ
    hWC hFitsRam P_sat Reach H
  have hInitOK : PhaseOK w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A R₁.initP R₁.tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) P_sat.init
      (.cons () .nil) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) :=
    phaseOK_of_genOKC (hGen.init hXbI) W0.rc.init (le_trans (Nat.le_add_left _ _) hReqI.1)
      _ _ _ hXbILe _ _ hDsI hFitsI
  have hStepOK : ∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ counts k) → (BitCodec.encode gq).length ≤ n →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _)
        qcSpec.A R₁.handleP (W0.fS gq) snap (ws.game.encQ gq) P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
        (fun p v => ws.game.decR gq p.1 =
          (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1 ∧
          W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) p.2 v.2) := by
    intro m rem gq snap s hm hpos hrem hgq hI hR
    obtain ⟨hfle, hds⟩ := hDsS_all m rem gq snap s hm hpos hrem hgq hI hR
    exact phaseOKG_mono_rel (fun _ _ h => ⟨h.2.1, h.2.2.2⟩)
      (phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A _ hfle _ _ _ _ _ _
        (phaseOKG_of_genOKCF genStep W0.rc.step (le_trans (Nat.le_add_left _ _) hReqS.1)
          snap (ws.game.encQ gq) _ _ le_rfl id _ hds (hFitsS m s gq hm hR hgq)))
  have hFinOK : ∀ m rem snap s bOut, m ≤ qTot → (∀ k, rem k ≤ counts k) →
      W0.InvN m rem snap s → W0.Reach m s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _)
        qcSpec.A R₁.finishP R₁.tFin snap (ws.cAOut.encode bOut) P_sat.finish
        (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o) :=
    fun m rem snap s bOut hm hrem hI hR =>
      phaseOKG_of_genOKC (hGen.finish hXbF) W0.rc.fin (le_trans (Nat.le_add_left _ _) hReqF.1)
        _ _ _ (hXbFLe s bOut) _ _ (hDsF_all m rem snap s bOut hm hrem hI hR) (hFitsF m s bOut hm hR)
  obtain ⟨hQTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA
  have hIsRight : IsQueryBoundP (cliGameAdversaryReassoc A) (fun q => q.isRight = true) qTot := by
    convert hQTotA using 2
    rename_i q; rcases q with _ | _ <;> rfl
  have hAllG := allGameQueries_of_allQueriesFit_kg hFitA
  have hK : simulateQ (implA J qcSpec.A)
      (R₁.evalKernel w RAMMacros.none (ws.withBridge (wireBridgeT J))
        (fun _ => cliGameAdversaryReassoc A) () qTot) =
    simulateQ (implA J qcSpec.A) (wireRedR P_sat (fun _ => cliGameAdversaryReassoc A) ()) :=
    withKindFuels_compileRedB_kernel_eq_twoKind_kg P_sat W0.rc ks
      (ws.withBridge (wireBridgeT J)) bhQueryKind counts W0.InvN W0.Reach () qTot W0.fS
      (fun gq _ => cliHop1KeygenFS_le_stepFuel_of S ℓ qep kFuel0 w n hwWin hℓ P_sat gq)
      hReachI hReachS hInitOK hStepOK hFinOK
      (fun _ => cliGameAdversaryReassoc A) (fun _ => hIsRight) (fun _ => hKindA) (fun _ => hAllG)
  let honestW' := fun (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) a =>
    hop1HonestW w S ℓ q a ∧ ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW q a
  have hImplBridge : eW.impl = wireBridge J := by
    funext q
    have hbc := adapterBridgeCompatJR S ℓ w hw0 q
    dsimp only [ws, adapterWire] at hbc
    rwa [simulateQ_unifBridge_id_kg] at hbc
  have hAnsOpt : AnswersInOpt (liftImpl (restrictHonest honestW') ∘ₛ wireBridge J) qcSpec.A := by
    have hComp : liftImpl (restrictHonest honestW') ∘ₛ wireBridge J =
        liftImpl (restrictHonest honestW' ∘ₛ eW.impl) := by
      rw [← hImplBridge]
      funext q
      simp [QueryImpl.compose, liftImpl, simulateQ_liftImpl]
    rw [hComp]
    exact answersInOpt_liftImpl _ qcSpec.A
      (answersIn_restrictHonest_comp eW honestW' qcSpec.A fun g x a ha => qcSpec.honest_to_A g x a ha.1)
  have hOptEq := transducer_eval_eq_opt_of_kernel P_sat R₁ w RAMMacros.none
    (ws.withBridge (wireBridgeT J)) (wireBridgeT_toQueryImpl J) qcSpec.A
    (fun _ => cliGameAdversaryReassoc A) () qTot hK (liftImpl (restrictHonest honestW')) hAnsOpt
  have hEvalEq : R₁.eval w RAMMacros.none (ws.withBridge (wireBridgeT J))
        (fun _ => cliGameAdversaryReassoc A) () qTot =
      R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot := by
    rw [← eval_transport eW R₁ w RAMMacros.none ws (wireBridgeT J)
      (fun _ => cliGameAdversaryReassoc A) () qTot fun q => by
        rw [adapterBridgeCompatJR S ℓ w hw0 q, wireBridgeT_toQueryImpl]]
    unfold OracleRAMTransducer.eval
    exact simulateQ_unifBridge_id_kg (MPrimGA ℓ X25519Pt + BhGA S ℓ) _
  rw [hEvalEq, simulateQ_liftImpl, simulateQ_liftImpl] at hOptEq
  have hHonestEq :
      simulateQ (restrictHonest honestW') (P_sat.eval (fun _ => cliGameAdversaryReassoc A) ()) =
      simulateQ (restrictHonest honestW')
        (R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot) :=
    (optionT_lift_inj false hOptEq).symm
  have hTreeEq := eqOnAnsPred_simMPrimAdv_of_restrictHonest S ℓ (modelPrims X realPEParams) hP
    (modelPrims_spqrOutBounded X realPEParams) hHonestEq
  exact (hDeqSat MP A).trans (deqOnAnsPred.of_eqOnAnsPred hTreeEq)

private theorem pack_hop1Keygen_phases_kg (S : Setup) (ℓ qep w n nIO qTot c1_exec S_mem : ℕ)
    (counts : Fin 2 → ℕ)
    (R₁ : OracleRAMTransducer) (pI pH pF : RAMProgram numRegs) (tI tS tF : ℕ) (ks : List ℕ)
    (hR : R₁.r = numRegs)
    (hPI : R₁.initP = hR ▸ pI) (hTI : R₁.tInit = tI)
    (hPH : R₁.handleP = hR ▸ pH) (hTS : R₁.tStep = tS) (hTK : R₁.tStepK = ks)
    (hPF : R₁.finishP = hR ▸ pF) (hTF : R₁.tFin = tF)
    (InvS : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Prop)
    (hI :
      let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
      RAMPhaseHaltsStepAt W w pI tI 0 S_mem ansW memOK
        (fun _ snap₀ => InvS qTot counts snap₀)
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pI tI ansW
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()))
    (hS :
      let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let ws := adapterWire S ℓ
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
      ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (gq : (BhCliGA S ℓ).Domain),
        m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
        memOK snap.touched → InvS (m + 1) rem snap → (BitCodec.encode gq).length ≤ n →
        let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
        let tH := stepFuel w tS ks ws.game gq
        RAMPhaseHaltsStepAt W w pH tH 1 S_mem ansW memOK
          (fun out snap' =>
            out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
            BitCodec.encode gq ++ out =
              BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
            InvS m rem' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
          pH tH ansW snap (BitCodec.encode gq))
    (hF :
      let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
      ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (bOut : Bool),
        m ≤ qTot → (∀ k, rem k ≤ counts k) → memOK snap.touched → InvS m rem snap →
        RAMPhaseHaltsStepAt W w pF tF 0 S_mem ansW memOK
          (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
          snap (BitCodec.encode bOut) ∧
        RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pF tF ansW
          snap (BitCodec.encode bOut)) :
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
          snap (BitCodec.encode bOut)) := by
  rcases R₁ with ⟨rR, initP, handleP, finishP, tInit, tStep, tFin, tStepK⟩
  dsimp only at hR hPI hTI hPH hTS hTK hPF hTF
  subst hR hPI hTI hPH hTS hTK hPF hTF
  intro W ansW ws memOK
  have hRemUpd : ∀ (rem : Fin 2 → ℕ) (gq : (BhCliGA S ℓ).Domain),
      (∀ k, rem k ≤ counts k) →
      ∀ k, Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) k ≤ counts k := by
    intro rem gq hrem k
    by_cases heq : bhQueryKind gq = k
    · subst heq; rw [Function.update_self]; exact le_trans (Nat.sub_le _ _) (hrem _)
    · rw [Function.update_of_ne (Ne.symm heq)]; exact hrem k
  let InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Prop :=
    fun m rem snap => m ≤ qTot ∧ (∀ k, rem k ≤ counts k) ∧ memOK snap.touched ∧ InvS m rem snap
  refine ⟨InvL, ⟨?_, hI.2⟩, ?_, ?_⟩
  · exact ramPhaseHaltsStepAt_mono_mem_kg (fun _ _ hm hp => ⟨le_rfl, fun _ => le_rfl, hm, hp⟩) hI.1
  · intro m rem snap gq ⟨hqLe, hrem, hTch, hInv⟩ hpos hlen
    obtain ⟨hSH, hCH⟩ := hS m rem snap gq (Nat.lt_of_succ_le hqLe) hpos hrem hTch hInv hlen
    exact ⟨ramPhaseHaltsStepAt_mono_mem_kg
      (fun _ _ hm ⟨hLenOut, hEnc, hp⟩ =>
        ⟨hLenOut, hEnc, Nat.le_of_succ_le hqLe, hRemUpd rem gq hrem, hm, hp⟩) hSH, hCH⟩
  · intro m rem snap bOut ⟨hqLe, hrem, hTch, hInv⟩
    exact hF m rem snap bOut hqLe hrem hTch hInv

private theorem list_getD_two_zero_kg (a b d : ℕ) :
    ([a, b] : List ℕ).getD (0 : Fin 2).val d = a := rfl

private theorem list_getD_two_one_kg (a b d : ℕ) :
    ([a, b] : List ℕ).getD (1 : Fin 2).val d = b := rfl

private theorem vec2_zero_kg (a b : ℕ) : (![a, b] : Fin 2 → ℕ) 0 = a := rfl

private theorem vec2_one_kg (a b : ℕ) : (![a, b] : Fin 2 → ℕ) 1 = b := rfl

private theorem stepFuel_bounds_of_twoKind_kg (S : Setup) (ℓ qep kFuel0 w n : ℕ)
    (R₁ : OracleRAMTransducer) (hTK : R₁.tStepK = [kFuel0, hop1KFuel1 (sessionIOBound ℓ qep n)]) :
    let nIO := sessionIOBound ℓ qep n
    let ws := adapterWire S ℓ
    let stepMax : Fin 2 → ℕ := ![kFuel0 + ramKindIO w nIO, hop1KFuel1 nIO + ramKindIO w nIO]
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤
        R₁.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n) ∧
    (∀ k : Fin 2, R₁.tStepK.getD k.val 0 + ramKindIO w n ≤ stepMax k) ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤ stepMax (bhQueryKind gq)) := by
  intro nIO ws stepMax
  have h1 : ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤
        R₁.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n := by
    intro gq hlen
    rw [hTK, stepFuel_cons]
    refine (min_le_right _ _).trans ?_
    have hKindEq : ws.game.kind gq = (bhQueryKind gq).val := rfl
    have hEncEq : ws.game.encQ gq = BitCodec.encode gq := rfl
    rw [hKindEq, hEncEq]
    have hio : runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ ramKindIO w n :=
      Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right hlen) 1)
    rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
    · rw [hk, list_getD_two_zero_kg, list_getD_two_zero_kg]
      exact Nat.add_le_add_left hio kFuel0
    · rw [hk, list_getD_two_one_kg, list_getD_two_one_kg]
      exact Nat.add_le_add_left hio (hop1KFuel1 nIO)
  have h2 : ∀ k : Fin 2, R₁.tStepK.getD k.val 0 + ramKindIO w n ≤ stepMax k := by
    intro k
    rw [hTK]
    have hnLe : n ≤ nIO := n_le_sessionIOBound_kg ℓ qep n
    have hio : ramKindIO w n ≤ ramKindIO w nIO :=
      Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right hnLe) 1)
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · dsimp only [stepMax]; rw [list_getD_two_zero_kg, vec2_zero_kg]
      exact Nat.add_le_add_left hio kFuel0
    · dsimp only [stepMax]; rw [list_getD_two_one_kg, vec2_one_kg]
      exact Nat.add_le_add_left hio (hop1KFuel1 nIO)
  exact ⟨h1, h2, fun gq hlen => (h1 gq hlen).trans (h2 (bhQueryKind gq))⟩

/-- Unified abstract Stage-1 flat-link bundle for any `.sample`-bearing Hop-1 keygen adapter
`(P_sat, Reach, B_A)` satisfying `Hop1KeygenAbstractSpec`, tight static size/query bounds,
time budget, and `deqOnAnsPred (bhGoodAns w S ℓ)` equivalence against `P_sat.eval`. -/
private theorem abstract_cliHop1Keygen_flatStage1_bundle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (B_A : CliGameAdversary S ℓ (BitVec 512) → OracleComp (unifSpec + BhG S ℓ) Bool)
    (H : Hop1KeygenAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) kFuel0 cI cH cF
      w n hwWin hℓ P_sat Reach)
    (hTlI : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.init ≤ 300)
    (hTlH : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.handle ≤ 140000)
    (hTlF : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.finish ≤ 50)
    (hOpW : compOpW hop1KeygenOpW P_sat.init + compOpW hop1KeygenOpW P_sat.handle +
      compOpW hop1KeygenOpW P_sat.finish ≤ 220000)
    (hLitW : compLitW P_sat.init + compLitW P_sat.handle + compLitW P_sat.finish ≤ 15000)
    (hSampI : compSampCount P_sat.init = 0)
    (hSampH : compSampCount P_sat.handle = 1)
    (hSampF : compSampCount P_sat.finish = 0)
    (hQWI : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.init = 0)
    (hQWH : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.handle ≤ 50)
    (hQWF : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.finish = 0)
    (hTimeLe :
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qTot := b.q_total + qStart + qDR
      let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR
      let R₁ := cliHop1KeygenTransducerOf S ℓ qep kFuel0 w n hwWin hℓ P_sat
      let stepMax : Fin 2 → ℕ := ![kFuel0 + ramKindIO w nIO, hop1KFuel1 nIO + ramKindIO w nIO]
      R₁.tInit + (∑ k : Fin 2, counts k * stepMax k) + R₁.tFin ≤ ramTime c1_exec qTot nIO)
    (hDeqSat : ∀ (MP : ModelPrimBundle ℓ X25519Pt) (A : CliGameAdversary S ℓ (BitVec 512)),
      deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (B_A A)
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (P_sat.eval (fun _ => cliGameAdversaryReassoc A) ()))) :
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
          deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (B_A A)
            (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
              (R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  intro qDR qTot nIO c1_exec counts W ansW ws memOK
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
  let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
  let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
  let R₁ := cliHop1KeygenTransducerOf S ℓ qep kFuel0 w n hwWin hℓ P_sat
  let stepMax : Fin 2 → ℕ := ![kFuel0 + ramKindIO w nIO, hop1KFuel1 nIO + ramKindIO w nIO]
  have ⟨⟨_, hNodes, _, hU⟩, _, _, _, _, _, _⟩ := H
  have hrR : R₁.r ≤ 256 := by show numRegs ≤ 256; unfold numRegs; decide
  have hlI24 : compLen E EC P_sat.init ≤ 2 ^ 24 :=
    ((compLen_hop1Keygen_le hwWin hℓ P_sat.init hU.init).trans hTlI).trans (by norm_num)
  have hlH24 : compLen E EC P_sat.handle ≤ 2 ^ 24 :=
    ((compLen_hop1Keygen_le hwWin hℓ P_sat.handle hU.handle).trans hTlH).trans (by norm_num)
  have hlF24 : compLen E EC P_sat.finish ≤ 2 ^ 24 :=
    ((compLen_hop1Keygen_le hwWin hℓ P_sat.finish hU.finish).trans hTlF).trans (by norm_num)
  have hCaps27 := cliHop1KeygenRC_of_caps27 S ℓ qep b qStart qDR kFuel0 w n hwWin hℓ hWC P_sat
    hNodes hlI24 hlH24 hlF24
  obtain ⟨_, hLI, hLH, hLF, hLTot, hDesc⟩ := abstract_keygen_raw_len_and_descBits_le S ℓ qep kFuel0
    w n hwWin hℓ P_sat rc hCaps27 hU hTlI hTlH hTlF hOpW hLitW hSampI hSampH hSampF
  obtain ⟨hReloc, _, _, _, _⟩ := abstract_keygen_relocBitsTight_le S ℓ qep kFuel0 w n hwWin hℓ P_sat
    rc ⟨hLI, hLH, hLF, hLTot, hDesc⟩ hCaps27.1.1 hCaps27.2.1.1 hCaps27.2.2.1 hQWI hQWH hQWF
  obtain ⟨hStepFuelK, hKFuelLe, hStepFuel1⟩ := stepFuel_bounds_of_twoKind_kg S ℓ qep kFuel0 w n R₁ rfl
  have hHaltI := abstract_cliHop1Keygen_init_halts_canon S ℓ qep b qStart qs kFuel0 cI cH cF w n
    hwWin hℓ hWC hFitsRam P_sat Reach H
  have hHaltS := abstract_cliHop1Keygen_handle_halts_canon_flat S ℓ qep b qStart qs kFuel0 cI cH cF
    w n hwWin hℓ hWC hFitsRam P_sat Reach H
  have hHaltF := abstract_cliHop1Keygen_finish_halts_canon S ℓ qep b qStart qs kFuel0 cI cH cF w n
    hwWin hℓ hWC hFitsRam P_sat Reach H
  have hPhases := pack_hop1Keygen_phases_kg S ℓ qep w n nIO qTot c1_exec W0.S_mem counts R₁
    (compilePhase w E EC rc.init P_sat.init)
    (compilePhase w E EC rc.step P_sat.handle)
    (compilePhase w E EC rc.fin P_sat.finish)
    (phaseFuel 35 rc.init P_sat.init)
    (phaseFuel 35 rc.step P_sat.handle)
    (phaseFuel 35 rc.fin P_sat.finish)
    [kFuel0, hop1KFuel1 nIO]
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m rem snap => ∃ s, W0.InvN m rem snap s ∧ W0.Reach m s)
    hHaltI
    (fun m rem snap gq hm hpos hrem hTch ⟨s, hI, hR⟩ hlen =>
      hHaltS m rem snap s gq hm hpos hrem hTch hI hR hlen)
    (fun m rem snap bOut hm hrem hTch ⟨s, hI, hR⟩ =>
      hHaltF m rem snap s bOut hm hrem hTch hI hR)
  exact ⟨R₁, W0.S_mem, stepMax, hrR, hReloc, hLI, hLH, hLF, hTimeLe, hStepFuelK, hKFuelLe,
    hStepFuel1, hPhases,
    fun A hA hFitA X hP => abstract_cliHop1Keygen_deqOnAnsPred S ℓ qep b qStart qs kFuel0 cI cH cF
      w n hwWin hℓ hWC hFitsRam P_sat Reach B_A H hDeqSat A hA hFitA X hP⟩

end AbstractKeygenStage1

/-! ## §4. Concrete `cliAdapterHop1KeygenPureSat` Stage-1 Flat-Link Bundle (`ConcreteKeygenStage1`) -/

section ConcreteKeygenStage1

private theorem pSatKeygen_queries_kg (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hw0 : 0 < w) :
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle.queries (fun _ => 1) (fun _ => 0) = 1 ∧
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
  let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
  have hSimp := simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart
  have hOpsProg := compOps_cliAdapterHop1KeygenProg S ℓ b qStart
  refine ⟨?_, ?_, ?_⟩
  · rw [pSatKeygen_init_eq_fullLiftC]
    exact (fullLiftC_queries_of_simple S ℓ w hw0 R_prog.init hSimp.1 hOpsProg.1).trans rfl
  · rw [pSatKeygen_handle_eq_fullLiftC]
    exact (fullLiftC_queries_of_simple S ℓ w hw0 R_prog.handle hSimp.2.1 hOpsProg.2.1).trans
      (cliAdapterHop1KeygenHandle_queries_eq_one b qStart x25519DecT x25519EncT)
  · rw [pSatKeygen_finish_eq_fullLiftC]
    exact (fullLiftC_queries_of_simple S ℓ w hw0 R_prog.finish hSimp.2.2 hOpsProg.2.2).trans rfl

private theorem pureSat_metrics_congr_kg (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {R₁ R₂ : CostedReduction (atomicAdapterOps ℓ x25519DecT x25519EncT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt)
      .unit .unit .bool .bool}
    (h : R₁ = R₂)
    (P : CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool → Prop)
    (hP : P (withAdapterCodecSat w (pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0 R₂))) :
    P (withAdapterCodecSat w (pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0 R₁)) := by
  subst h; exact hP

private def Hop1KeygenTightQW (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w hw0)
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool) : Prop :=
  tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.init ≤ 300 ∧
  tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.handle ≤ 140000 ∧
  tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.finish ≤ 50 ∧
  compOpW hop1KeygenOpW P_sat.init + compOpW hop1KeygenOpW P_sat.handle +
    compOpW hop1KeygenOpW P_sat.finish ≤ 220000 ∧
  compLitW P_sat.init + compLitW P_sat.handle + compLitW P_sat.finish ≤ 15000 ∧
  compSampCount P_sat.init = 0 ∧
  compSampCount P_sat.handle = 1 ∧
  compSampCount P_sat.finish = 0 ∧
  compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.init = 0 ∧
  compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.handle ≤ 50 ∧
  compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.finish = 0

private theorem pSatKeygen_tight_and_qw_kg {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) (hq192 : qStart < 2 ^ 192) :
    Hop1KeygenTightQW S ℓ w hw0 (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0) := by
  let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
  have hAtEq : cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT =
      mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
        (adapterIfaceHom S ℓ X25519Pt)
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog := rfl
  refine pureSat_metrics_congr_kg S ℓ w hw0 hAtEq (Hop1KeygenTightQW S ℓ w hw0) ?_
  have hAtOp :
      let R_at := mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
        (adapterIfaceHom S ℓ X25519Pt)
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog
      CompOps IsInlOp R_at.init ∧ CompOps IsInlOp R_at.handle ∧ CompOps IsInlOp R_at.finish :=
    Eq.ndrec (motive := fun R => RedOps IsInlOp R)
      (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart) hAtEq
  obtain ⟨⟨htI, htH, htF⟩, ⟨hwI, hwH, hwF⟩, ⟨hlwI, hlwH, hlwF⟩, ⟨hsI, hsH, hsF⟩, _⟩ :=
    adapterChainKeygen_tightSamp_eq S ℓ w hw0 R_prog hAtOp
  obtain ⟨hbI, hbH, hbF, hbOpW, hbLitW, hbSI, hbSH, hbSF⟩ :=
    cliAdapterHop1KeygenProg_tight_bounds hS ℓ b hq192
  obtain ⟨hQWI, hQWH, hQWF⟩ := compQW_hop1Keygen_tight_le S ℓ b qStart w hw0
  exact ⟨htI.trans_le hbI, htH.trans_le hbH, htF.trans_le hbF,
    by rw [hwI, hwH, hwF]; exact hbOpW,
    by rw [hlwI, hlwH, hlwF]; exact hbLitW,
    hsI.trans hbSI, hsH.trans hbSH, hsF.trans hbSF, hQWI, hQWH, hQWF⟩

private theorem hop1Keygen_timeLe_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (cIEq : P_sat.init.cost = (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost)
    (cFEq : P_sat.finish.cost = (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let R₁ := cliHop1KeygenTransducerOf S ℓ qep
      (hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n)) w n hwWin hℓ P_sat
    let stepMax : Fin 2 → ℕ :=
      ![hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) + ramKindIO w nIO,
        hop1KFuel1 nIO + ramKindIO w nIO]
    R₁.tInit + (∑ k : Fin 2, counts k * stepMax k) + R₁.tFin ≤ ramTime c1_exec qTot nIO := by
  intro nIO qDR qTot c1_exec counts R₁ stepMax
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
  let kFuel0 := hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n)
  let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
  exact (hop1Keygen_stepMax_and_time_bounds S ℓ qep b qStart qDR w n hwWin.1
    (compileRedB 35 w E EC P_sat rc)
    (cliHop1Keygen_of_tInit_add_tFin_le S ℓ qep b qStart qDR kFuel0
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost
      w n hwWin hℓ P_sat cIEq cFEq)).1

private theorem totalGenOKCF_congr_EC_Q_kg {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC₁ EC₂ : ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {F : Env Γ → ℕ} {Q₁ Q₂ : ℕ}
    (hEC : EC₁ = EC₂) (hQ : Q₁ = Q₂)
    (h : TotalGenOKCF P w enc A (compileComp w E EC₁ cm) (compLen E EC₁ cm) (compReq E EC₁ cm)
      F cm Q₁) :
    TotalGenOKCF P w enc A (compileComp w E EC₂ cm) (compLen E EC₂ cm) (compReq E EC₂ cm)
      F cm Q₂ := by
  subst hEC; subst hQ; exact h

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

private theorem pSatKeygen_simpleCompWithSamp_kg (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp
      (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).init ∧
    Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp
      (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle ∧
    Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp
      (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).finish := by
  have hS := simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart
  have hO := compOps_cliAdapterHop1KeygenProg S ℓ b qStart
  refine ⟨?_, ?_, ?_⟩
  · rw [pSatKeygen_init_eq_fullLiftC]
    exact simpleCompWithSamp_fullLiftC S ℓ w hw0 _ hS.1 hO.1
  · rw [pSatKeygen_handle_eq_fullLiftC]
    exact simpleCompWithSamp_fullLiftC S ℓ w hw0 _ hS.2.1 hO.2.1
  · rw [pSatKeygen_finish_eq_fullLiftC]
    exact simpleCompWithSamp_fullLiftC S ℓ w hw0 _ hS.2.2 hO.2.2

private theorem hop1Keygen_totalGenOKCF_bundle_of_abstract_kg (S : Setup) (ℓ w : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (hOps : RedOps (hop1PureOpOK ℓ) P_sat)
    (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (hSimp :
      Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.init ∧
      Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.handle ∧
      Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.finish)
    (hQ :
      P_sat.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      P_sat.handle.queries (fun _ => 1) (fun _ => 0) = 1 ∧
      P_sat.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let eW := adapterWireIsoR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.init) (compLen E EC P_sat.init)
      (compReq E EC P_sat.init)
      (fun ρ => 35 * P_sat.init.cost + exactX qcSpec.A E EC P_sat.init ρ) P_sat.init 0 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle)
      (compReq E EC P_sat.handle)
      (fun ρ => 35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) P_sat.handle 1 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.finish) (compLen E EC P_sat.finish)
      (compReq E EC P_sat.finish)
      (fun ρ => 35 * P_sat.finish.cost + exactX qcSpec.A E EC P_sat.finish ρ) P_sat.finish 0 ∧
    CompXB qcSpec.A E EC P_sat.init (exactX qcSpec.A E EC P_sat.init) ∧
    CompXB qcSpec.A E EC P_sat.handle (exactX qcSpec.A E EC P_sat.handle) ∧
    CompXB qcSpec.A E EC P_sat.finish (exactX qcSpec.A E EC P_sat.finish) := by
  intro hw0 qcSpec J eW E EC ansW
  have hEC : asmExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      concreteCompMapCfmCode = EC := rfl
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hwB : 23 * w + 30 ≤ 128 * 35 := hwB_35_arith_kg hwWin.2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hQTot := cliHop1QueryCodeTotal_totalOn_inst S ℓ w hwWin hℓ (B_cost := 35)
  have hFin := hop1ActiveAns_finite
    hwWin (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.cliHop1AnsPred_bounds S ℓ w hw0)
  have hXbI : CompXB qcSpec.A E EC P_sat.init (exactX qcSpec.A E EC P_sat.init) :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compXB_exactX_on
      qcSpec.A E EC hFin P_sat.init hU.init
  have hXbS : CompXB qcSpec.A E EC P_sat.handle (exactX qcSpec.A E EC P_sat.handle) :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compXB_exactX_on
      qcSpec.A E EC hFin P_sat.handle hU.handle
  have hXbF : CompXB qcSpec.A E EC P_sat.finish (exactX qcSpec.A E EC P_sat.finish) :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compXB_exactX_on
      qcSpec.A E EC hFin P_sat.finish hU.finish
  have hI := simpleCompWithSamp_totalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
    (@hop1ActiveTag S ℓ w hw0) E (adapterSampCodeR S ℓ w hw0) qcSpec.qc hExtOn (by decide) hwB
    hSampOK hQTot hSimp.1 (compXB_congr_EC_kg P_sat.init hEC.symm hXbI) hOps.1 hU.init
  have hS := simpleCompWithSamp_totalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
    (@hop1ActiveTag S ℓ w hw0) E (adapterSampCodeR S ℓ w hw0) qcSpec.qc hExtOn (by decide) hwB
    hSampOK hQTot hSimp.2.1 (compXB_congr_EC_kg P_sat.handle hEC.symm hXbS) hOps.2.1 hU.handle
  have hF := simpleCompWithSamp_totalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
    (@hop1ActiveTag S ℓ w hw0) E (adapterSampCodeR S ℓ w hw0) qcSpec.qc hExtOn (by decide) hwB
    hSampOK hQTot hSimp.2.2 (compXB_congr_EC_kg P_sat.finish hEC.symm hXbF) hOps.2.2 hU.finish
  exact ⟨totalGenOKCF_congr_EC_Q_kg P_sat.init hEC hQ.1 hI.1,
    totalGenOKCF_congr_EC_Q_kg P_sat.handle hEC hQ.2.1 hS.2,
    totalGenOKCF_congr_EC_Q_kg P_sat.finish hEC hQ.2.2 hF.1,
    hXbI, hXbS, hXbF⟩

private def Hop1KeygenSub123 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool) : Prop :=
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  let nIO := sessionIOBound ℓ qep n
  (RedOps (hop1PureOpOK ℓ) P_sat ∧
    compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000 ∧
    P_sat.size ≤ 50000 ∧
    RedQueriesIn (@hop1ActiveTag S ℓ w hw0) P_sat) ∧
  (P_sat.init.cost = cI ∧ P_sat.finish.cost = cF ∧ cI ≤ 24 ∧ cF ≤ 4 ∧
    kFuel0 = 16384 * cH + 600 * (nIO + 1) ∧
    (cI + cF) + bhKindCounts b qStart qDR 0 * cH + bhKindCounts b qStart qDR 1 * 200 ≤
      2 * cliAdapterStepCostMin S ℓ b qStart qDR ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.init) (compLen E EC P_sat.init)
      (compReq E EC P_sat.init)
      (fun ρ => 35 * P_sat.init.cost + exactX qcSpec.A E EC P_sat.init ρ) P_sat.init 0 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle)
      (compReq E EC P_sat.handle)
      (fun ρ => 35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) P_sat.handle 1 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.finish) (compLen E EC P_sat.finish)
      (compReq E EC P_sat.finish)
      (fun ρ => 35 * P_sat.finish.cost + exactX qcSpec.A E EC P_sat.finish ρ) P_sat.finish 0) ∧
  (CompXB qcSpec.A E EC P_sat.init (exactX qcSpec.A E EC P_sat.init) ∧
    exactX qcSpec.A E EC P_sat.init (.cons () .nil) ≤ 50000 ∧
    CompXB qcSpec.A E EC P_sat.handle (exactX qcSpec.A E EC P_sat.handle) ∧
    CompXB qcSpec.A E EC P_sat.finish (exactX qcSpec.A E EC P_sat.finish) ∧
    (∀ s bOut, exactX qcSpec.A E EC P_sat.finish (.cons s (.cons bOut .nil)) ≤ 5000))

private theorem hop1Keygen_sub123_of_abstract_kg (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (hOps : RedOps (hop1PureOpOK ℓ) P_sat)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000)
    (hSz : P_sat.size ≤ 50000)
    (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (cIEq : P_sat.init.cost = cI) (cFEq : P_sat.finish.cost = cF)
    (hcI24 : cI ≤ 24) (hcF4 : cF ≤ 4)
    (hk0Eq : kFuel0 = 16384 * cH + 600 * (sessionIOBound ℓ qep n + 1))
    (hSplit : (cI + cF) + bhKindCounts b qStart qDR 0 * cH + bhKindCounts b qStart qDR 1 * 200 ≤
      2 * cliAdapterStepCostMin S ℓ b qStart qDR)
    (hSimp :
      Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.init ∧
      Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.handle ∧
      Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.finish)
    (hQ :
      P_sat.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      P_sat.handle.queries (fun _ => 1) (fun _ => 0) = 1 ∧
      P_sat.finish.queries (fun _ => 1) (fun _ => 0) = 0)
    (hXbILe :
      exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.init (.cons () .nil) ≤ 50000)
    (hXbFLe :
      ∀ s bOut, exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.finish (.cons s (.cons bOut .nil)) ≤ 5000) :
    Hop1KeygenSub123 S ℓ qep b qStart qDR kFuel0 cI cH cF w n hwWin hℓ P_sat := by
  obtain ⟨hTotI, hTotS, hTotF, hXbI, hXbS, hXbF⟩ :=
    hop1Keygen_totalGenOKCF_bundle_of_abstract_kg S ℓ w hwWin hℓ P_sat hOps hU hSimp hQ
  exact ⟨⟨hOps, hNodes, hSz, hU⟩,
    ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, hTotI, hTotS, hTotF⟩,
    ⟨hXbI, hXbILe, hXbS, hXbF, hXbFLe⟩⟩

private theorem hop1Keygen_sub123_concrete_kg (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hq192 : qStart < 2 ^ 192)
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
        (.cons s (.cons bOut .nil)) ≤ 5000) :
    Hop1KeygenSub123 S ℓ qep b qStart qDR
      (hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n))
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost
      w n hwWin hℓ (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)) := by
  obtain ⟨hOps, hNodes, hSz⟩ := cliAdapterHop1KeygenPureSat_static_bounds hS ℓ b (hwPos hwWin) hq192
  have hU := cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)
  obtain ⟨cIEq, _, cFEq, _, _, _, _⟩ :=
    cliAdapterHop1KeygenPureSat_exact_metrics S ℓ b qStart w (hwPos hwWin)
  have hcI24 : (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost ≤ 24 := by
    simp only [cliAdapterHop1KeygenProg, Comp.cost, Expr.cost]; decide
  have hcF4 : (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost ≤ 4 := by
    simp only [cliAdapterHop1KeygenProg, Comp.cost, Expr.cost]; decide
  have hSplit := hop1Keygen_split_cost_le_two_stepCostMin S ℓ b qStart qDR
  exact hop1Keygen_sub123_of_abstract_kg S ℓ qep b qStart qDR
    (hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n))
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost
    w n hwWin hℓ (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin))
    hOps hNodes hSz hU cIEq cFEq hcI24 hcF4 rfl hSplit
    (pSatKeygen_simpleCompWithSamp_kg S ℓ b qStart w (hwPos hwWin))
    (pSatKeygen_queries_kg S ℓ b qStart w (hwPos hwWin))
    hXbILe hXbFLe

private theorem hop1Keygen_mkAbstractSpec_of_sub123_kg (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (h123 : Hop1KeygenSub123 S ℓ qep b qStart qDR kFuel0 cI cH cF w n hwWin hℓ P_sat)
    (hReachI :
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (wireEval P_sat.init (.cons () .nil)),
        Reach (b.q_total + qStart + qDR) v.2)
    (hReachS :
      ∀ m s, m < b.q_total + qStart + qDR → Reach (m + 1) s →
        ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
          ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
              (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
              (wireEval P_sat.handle
                (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
            Reach m v.2)
    (hFitsI :
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A P_sat.init (.cons () .nil))
    (hFitsS :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), m < b.q_total + qStart + qDR → Reach (m + 1) s →
        (BitCodec.encode gq).length ≤ n →
        compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A P_sat.handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))
    (hFitsF :
      ∀ m s bOut, m ≤ b.q_total + qStart + qDR → Reach m s →
        compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A P_sat.finish (.cons s (.cons bOut .nil)))
    (hQDomI :
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval P_sat.init (.cons () .nil)))
    (hQDomS :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
          (wireEval P_sat.handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))))
    (hQDomF :
      ∀ s bOut, WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval P_sat.finish (.cons s (.cons bOut .nil))))
    (hRespBits :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
            (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
            (wireEval P_sat.handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
            18 * ℓ + 2 ^ 26 + 2 ^ 23)
    (hRespAns :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
            (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
            (wireEval P_sat.handle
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
          (35 * costAtS P_sat.handle ρ +
            exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
              (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
                (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.handle ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ kFuel0)
    (hKind1 :
      ∀ s (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 →
        (BitCodec.encode gq).length ≤ n →
        let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
        (bhQueryTD w n + 5) +
          (35 * costAtS P_sat.handle ρ +
            exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
              (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
                (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.handle ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
          hop1KFuel1 (sessionIOBound ℓ qep n)) :
    Hop1KeygenAbstractSpec S ℓ qep b qStart qDR kFuel0 cI cH cF w n hwWin hℓ P_sat Reach :=
  ⟨h123.1, h123.2.1, h123.2.2,
    ⟨hReachI, hReachS⟩,
    ⟨hFitsI, hFitsS, hFitsF⟩,
    ⟨hQDomI, hQDomS, hQDomF⟩,
    ⟨hRespBits, hRespAns, hKind0, hKind1⟩⟩

private theorem hop1Keygen_bundle_of_sub123_kg (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (B_A : CliGameAdversary S ℓ (BitVec 512) → OracleComp (unifSpec + BhG S ℓ) Bool)
    (h123 : Hop1KeygenSub123 S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k)
      (hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n))
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost
      w n hwWin hℓ P_sat)
    (hTight : Hop1KeygenTightQW S ℓ w (hwPos hwWin) P_sat)
    (hReachI :
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (wireEval P_sat.init (.cons () .nil)),
        Reach (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) v.2)
    (hReachS :
      ∀ m s, m < b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach (m + 1) s →
        ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
          ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
              (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
              (wireEval P_sat.handle
                (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
            Reach m v.2)
    (hFitsI :
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A P_sat.init (.cons () .nil))
    (hFitsS :
      ∀ m s (gq : (BhCliGA S ℓ).Domain),
        m < b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach (m + 1) s →
        (BitCodec.encode gq).length ≤ n →
        compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A P_sat.handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))
    (hFitsF :
      ∀ m s bOut, m ≤ b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach m s →
        compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A P_sat.finish (.cons s (.cons bOut .nil)))
    (hQDomI :
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval P_sat.init (.cons () .nil)))
    (hQDomS :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
          (wireEval P_sat.handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))))
    (hQDomF :
      ∀ s bOut, WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval P_sat.finish (.cons s (.cons bOut .nil))))
    (hRespBits :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
            (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
            (wireEval P_sat.handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
            18 * ℓ + 2 ^ 26 + 2 ^ 23)
    (hRespAns :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
            (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
            (wireEval P_sat.handle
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
          (35 * costAtS P_sat.handle ρ +
            exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
              (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
                (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.handle ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
          hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n))
    (hKind1 :
      ∀ s (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 →
        (BitCodec.encode gq).length ≤ n →
        let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
        (bhQueryTD w n + 5) +
          (35 * costAtS P_sat.handle ρ +
            exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
              (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
                (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.handle ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
          hop1KFuel1 (sessionIOBound ℓ qep n))
    (hDeqSat : ∀ (MP : ModelPrimBundle ℓ X25519Pt) (A : CliGameAdversary S ℓ (BitVec 512)),
      deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (B_A A)
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (P_sat.eval (fun _ => cliGameAdversaryReassoc A) ()))) :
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
          deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (B_A A)
            (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
              (R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  have hSpec := hop1Keygen_mkAbstractSpec_of_sub123_kg S ℓ qep b qStart
    (∑ k ∈ Finset.range qStart, qs k)
    (hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n))
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost
    w n hwWin hℓ P_sat Reach
    h123 hReachI hReachS hFitsI hFitsS hFitsF hQDomI hQDomS hQDomF
    hRespBits hRespAns hKind0 hKind1
  have hTimeLe := hop1Keygen_timeLe_of S ℓ qep b qStart qs w n hwWin hℓ P_sat
    h123.2.1.1 h123.2.1.2.1
  obtain ⟨hTlI, hTlH, hTlF, hOpW, hLitW, hSampI, hSampH, hSampF, hQWI, hQWH, hQWF⟩ := hTight
  exact abstract_cliHop1Keygen_flatStage1_bundle S ℓ qep b qStart qs
    (hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n))
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost
    w n hwWin hℓ hWC hFitsRam P_sat Reach B_A hSpec
    hTlI hTlH hTlF hOpW hLitW hSampI hSampH hSampF hQWI hQWH hQWF hTimeLe hDeqSat

section

attribute [local irreducible] cliAdapterHop1KeygenPureSat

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
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  have hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR :=
    hop1WidthCore_of_ramWidthOK hwWin hW
  have hFitsRam : Fits w (ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO) := by
    let R := ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO
    have hlog : Nat.log 2 ((16 * R + nIO + 1) * (w + 1)) < w := Nat.lt_of_succ_le hW
    have hne : (16 * R + nIO + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mp hlog
    have hle : R ≤ (16 * R + nIO + 1) * (w + 1) :=
      le_trans (by omega : R ≤ 16 * R + nIO + 1) (Nat.le_mul_of_pos_right _ (by omega))
    exact lt_of_le_of_lt hle hlt
  have hqSub2 : qStart ≤ 2 ^ (w - 2) := hWC.1
  have hq192 : qStart < 2 ^ 192 :=
    lt_of_le_of_lt hqSub2 (Nat.pow_lt_pow_right (by decide) (by have := hwWin.2; omega))
  exact hop1Keygen_bundle_of_sub123_kg S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)) Reach
    (cliDslBA_hop1Keygen S ℓ b qStart)
    (hop1Keygen_sub123_concrete_kg S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k)
      w n hwWin hS hℓ hq192 hXbILe hXbFLe)
    (pSatKeygen_tight_and_qw_kg hS ℓ b qStart w (hwPos hwWin) hq192)
    hReachI hReachS hFitsI hFitsS hFitsF hQDomI hQDomS hQDomF hRespBits hRespAns hKind0 hKind1
    (fun MP A =>
      deqOnAnsPred_cliDslBA_hop1Keygen_pureSat S ℓ b (hwPos hwWin) hqSub2 MP A (bhGoodAns w S ℓ))

end

end ConcreteKeygenStage1

end Computational.Proofs.LibsignalCli.Keygen.Hop1TightCompile
