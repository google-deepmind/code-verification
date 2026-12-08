/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted in public signatures
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import BhTargetAdvPerInstanceBounded in public signatures
public import Computational.Proofs.WordRAM.Compile.CodeSize -- proof-setup: allow-public-import compNodes in public signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble -- proof-setup: allow-public-import PCCaps in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile -- proof-setup: allow-public-import ExtCodeC in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import QueriesIn in public signatures
public import Computational.Proofs.WordRAM.Compile.CompXBExact -- proof-setup: allow-public-import exactX in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileCodec2 -- proof-setup: allow-public-import Inv1N, Inv2N, InvPN in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileRed -- proof-setup: allow-public-import DesSerOK, PhaseCode, phaseFuel in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileRed2 -- proof-setup: allow-public-import RedCode2 in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import AllGameQueries, compQFit, phaseOverhead in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim2 -- proof-setup: allow-public-import compileRed2B in public signatures
public import Computational.Proofs.WordRAM.Compile.ExprCompile -- proof-setup: allow-public-import ExtCode in public signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC -- proof-setup: allow-public-import QueryCode, concreteExtCodeC in public signatures
public import Computational.Proofs.WordRAM.Compile.InlineOps -- proof-setup: allow-public-import InlineTbl in public signatures
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import AnsPred, numRegs in public signatures
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser -- proof-setup: allow-public-import sEnc in public signatures
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import Hmax, InvN in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import reSampR2 in public signatures
public import Computational.Proofs.WordRAM.Compile.Simulation -- proof-setup: allow-public-import liftImpl in public signatures
public import Computational.Proofs.WordRAM.Compile.Spec
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat, bhAnsBudgetTight, deqOnAnsPred in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer -- proof-setup: allow-public-import DesSerOKGT, InvPQT, bhQueryTD, bhRespPairSer, compNatRC2SaveQ, compPreSumSer in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer -- proof-setup: allow-public-import prefixLiftAnsPred in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds -- proof-setup: allow-public-import compCostAtL in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import PreRelCanon, PreRelPaused in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import compFullEMFInst in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst -- proof-setup: allow-public-import e2eTargetGameCodecSat in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst -- proof-setup: allow-public-import PrefixLiftQueryCodecSpec, TwoUncoveredInlineOps, extraTblOfTwoOps in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers -- proof-setup: allow-public-import compNatFB, compNatHB, compNatTDC, compNatTDF, compNatTDI, compNatTDR, compNatTSC, compNatTSF, compNatTSI in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose -- proof-setup: allow-public-import guardedRC2Of, guardedTDS, guardedTSO, guardedTSP, guardedTSR in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt -- proof-setup: allow-public-import isPow8Tag in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem -- proof-setup: allow-public-import PrefixCanonicalInv in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit -- proof-setup: allow-public-import PausedT in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD -- proof-setup: allow-public-import PrefixExecSigmaTy, bhQueryTightTD in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsSim -- proof-setup: allow-public-import PrefixRed2SimHyp, PrefixRed2HaltHyp in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst -- proof-setup: allow-public-import prefixLiftQueryCodecSpecInst in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1 -- proof-setup: allow-public-import hwPos in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import e2eSessionReSampFn, prefixLiftIface, prefixSampCode in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import MPrimSessHonest, RAMStage1ChainHaltsOrAbortByKind, RAMStage1ChainHonestRespPred, SessHonestAns in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.PrefixChainWords -- proof-setup: allow-public-import PrefixChainWithin in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps -- proof-setup: allow-public-import compFullEMF in public signatures
public import Computational.Proofs.WordRAM.Form1.KindFuel -- proof-setup: allow-public-import withKindFuels2 in public signatures
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import AdvGameBounded in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow in public signatures
public import Computational.Proofs.WordRAM.Session.WireTransport -- proof-setup: allow-public-import WireIso in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsProps -- proof-setup: allow-public-import PrefixReachTightGenFor, PrefixFits6TightFor, PrefixTrackATightObligations, RpGAllProps in signatures
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuelSim2
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Mathlib.Tactic.Linarith

/-!
# Additive `#67 COMP-SESS-1` Track-A Obligations & `PrefixChainWithin` (`HaltedPrefixWordsChain`)

**Not trusted.** Defines `PrefixReachTightGenFor`, `PrefixFits6TightFor`, `PrefixTrackATightProps`,
`PrefixTrackATightObligations`, and discharges per-phase touched, slack-budget, and
`PrefixChainWithin` assembly for `HaltedPrefixWordsClose`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsChain

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere
  RAMProgram RAMSnapshot RAMWordWindow ShortAnsAt ansBudgetSum evalRAMPhase packBits ramRunPhase
  ramRunWithin supportAnsAt wordsFor)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty anyML atomicPureOps atomicSig
  consumeFirstML findML foldML iterM mapML)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (mprimAnsBudget)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs SessG modelWireMin)
open Computational.Proofs.WordRAM.Compile.CanonQueries (QueryCodeCanonOn WireQDom
  compQFit_of_queriesIn ramPhaseCanonQueriesWhere_mono
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso wireQDom_mono wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFoldM (foldML_append_singleton)
open Computational.Proofs.WordRAM.Compile.CompIter (iterM_succ')
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG desSerOKG_of_desSerOK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampCodeOK asmExtCodeC
  concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs regFp wireCoins wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap_le_rawExt
  e2eOpRawExt e2eOpSer e2eOpSer_bits one_zero_two_four_le_e2eOpGuardCap prefixLiftAnsPred
  prefixLiftQueryCode prefixLiftShortAns prefixLiftShortAns_of_shortAnsAt ptWidth)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (concreteCompileComp_canonAtL_on
  prefixLiftExactBuf prefixLiftQueryCode_canonOn_of_qfree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (RAMPhaseMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt (QueryCodeCleanOn
  concreteCompileComp_cleanAtL_on wCost_bind_add_where)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost
  decode_sum_head_false_isLeft ramMPrimCountAt_of_wCost wCost_mono wCost_pure wCost_query_inr_bind
  wCost_simulateQ_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords (packBits_length_le_wordsFor
  qBufWD qBufWE_imp_qBufWD ramMPrimWordsAt_of_wCost_canonD wordsFor_mono_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt (mem_gsupp_of_mem_supportWhere
  phase_clean_wCost_dom prefixLiftQueryCode_cleanOn wireAnsOk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose (prefixLiftShortAns_of_wireShortAns
  prefixLiftWireShortAns)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eActiveTag isNonHmacE2EOp
  prefixLiftIface prefixSampCode prefixWireBij)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_prefixWire_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_pure)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunWithin_transport)

@[reducible] local instance instPrefixLiftDomCodecLocal {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} :
    BitCodec (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :=
  (prefixWireBij ℓ Pt MP w hw0).domCodec

@[reducible] local instance instPrefixLiftPairCodecLocal {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} :
    BitCodec (Σ q : (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote),
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q) :=
  (prefixWireBij ℓ Pt MP w hw0).pairCodec

section ChainAssembly

open scoped BigOperators ENNReal
open _root_.MainSecurity (AllGameQueriesFit GameWireCodec OracleRangeCodec RAMPhaseHaltsStepAt
  RAMTransducerMid RAMWidthOK TwoStageRAMTransducer nativeWire ramKindIO stepFuel)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime ramQueryIOK ramTime ramTime0
  ramTimeK)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (GameCodec Mid TwoStageCostedReduction Var atomicE2EOps
  e2eSessionTargetIface keyIndQT keyIndQenc prefixCtxT runFuel)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit bhE2ECostBudgetByKindN bhIdKeyOf
  bhKindCounts bhQueryKind bhTargetGameSpec e2eTargetGameCodec stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (SessionGroupAndKemOK modelAdviceBudget modelStepCostMin
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG PrefixCtx bhGame modelCls modelRAMTime modelRAMTimeByKind
  prefixStage1 prefixStage2 prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted redsHalted_familyBounded
  redsHalted_prefixRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (bhKindCounts_one bhKindCounts_zero)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renComp_cost renExpr
  wk1Ren)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval OpQTbl SampQTbl TEmbed
  WireBij liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK phaseFuel phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries PhaseOKG compQFit
  phaseOKG_of_genOKC phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (answersInOpt_liftImpl compileRed2B
  compileRed2B_tCD compileRed2B_tFin compileRed2B_tInit compileRed2B_tRes)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryW SampL SampR SampW
  compReq_concreteExtCodeC_le_nodes)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW FrameRepr Repr ValFitsW regHp wireBridge)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (DesPre Hmax InOK InvN LayoutOK Repr_valFitsW
  desStore_facts loadCfg ramLoad_eq regLen regOut regSt stStoreCode stStoreCode_safe
  writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer execs)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA run_eq_of_implA)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (compileComp_okOnHT)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.TwoStage (simulateQ_wireEval1 simulateQ_wireEval2
  wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_R
  atomicSampCodeR_W atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight
  deqOnAnsPred isBhDlOrIj restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (DesSerOKGT InvPQT
  bhGame_decR_bhRespPairSer bhQueryDesCode bhQueryDesCode_length bhQueryDesLen bhQueryTD
  bhRespPairSer bhRespPairSer_bits bhRespPairSer_len_le bhRespPairSer_tS_le boolLayA
  boolLayA_layMaxK boolLayA_noList boolLayA_phaseDesLen boolPairLayA boolPairLayA_layMaxK
  boolPairLayA_noList boolPairLayA_phaseDesLen boolSerA compCdPC compCd_dsCD_touched compFin2PC
  compHandlePC compHandlePC_size_wide compHandle_dsPost_touched compInitPC compInit_dsInit
  compInit_dsInit_touched compNatRC2SaveQ compPreSaveQPC compPreSaveQPC_size_wide
  compPreSaveQ_dsPre_touched compPreSumSer compPreSumSer_inl_tS_le compPreSumSer_inr_tS_le
  compPreSumSer_len_le compResPairPC compResPairPC_size_wide compResPair_dsRes_strong
  compResPair_dsRes_touched emptySnap_touched_lt lawful_prefixCtx natDesSerOK_haltVS natSerSufS
  nsersBranch pcCaps_of_bhPhase_wide pcCaps_of_resPair_wide preQLoadSaveCode preQLoadSaveCode_exec
  preQLoadSaveCode_safe prefixCtxSerA prefixCtxSerA_len_le sp_boolSerA sp_prefixCtxSerA sp_unitSerA
  unitLayA unitLayA_layMaxK unitLayA_noList unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (nsersPrefixed qfree_rrGuardBlk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (ExtLSize QueryLOn
  compCostAtL_le_cost compFullEMF_extBounds_193 compLen_concreteExtCodeC_le_nodes_size_on
  concreteCompileComp_okAtL_on five12_le_sessionIOBound gen2_of_concreteOn_ops liftE_noExecOpLoop
  nine_ell_le_of_ramWidthOK noExecOpLoop)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (PreRelCanon PreRelPaused
  answersIn_restrictHonest_comp phaseOKG_mono_rel phaseOKG_support_of_answersIn
  phaseOK_support_of_answersIn ramPhaseHaltsAt_mono ramPhaseHaltsAt_of_stepAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst
  compTwoOpsInst compXB_exactX_on prefixLiftAnsPred_active_finite
  redsHalted_prefixRed_unlifted_costs_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst (eval1_prefixWire_eq_eval1Kernel
  eval2_prefixWire_eq_eval2Kernel exists_joint_run'_of_coup_implA haltedPurePrefixRed2Sat_stateDflt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl haltedPurePrefixRed2Sat nInst_succ_le_two_pow_of_ramWidthOK
  withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec
  TwoUncoveredInlineOps eight_ell_add_1024_le_sessionIOBound extraTblOfTwoOps extraTblOfTwoOps_len
  extraTblOfTwoOps_ok extraTblOfTwoOps_req extraTblOfTwoOps_w fits_and_succ_le_193_of_ramWidthOK
  nine_ell_add_23_le_sessionIOBound queryLOn_of_queryL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain (MidRelQPausedT
  eval1Kernel_coup_phases_kind_pausedT eval2Kernel_eq_phases_kind_pausedT
  pccaps2_descBits_le_two_pow_50)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (bhAnsBudgetTight_le_sessionIOBound
  compNatFB compNatHB compNatTDC compNatTDF compNatTDI compNatTDR compNatTSC compNatTSF compNatTSI
  compNat_inOK compNat_layoutOK_of_req_le compNat_sR_fits_w desSerOKG_mono_gsupp
  encode_bhG_range_le_of_shortAnsAt two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (bhAns_of_prefixHandleAnsPost
  prefixQTot two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt (mem_gsupp_of_mem_supportWhere
  phase_clean_wCost_dom wireAnsOk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit (haltedPrefixGuarded_stage1_compQFit
  haltedPrefixGuarded_stage2_compQFit)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose (guardedRC2Of guardedTDS guardedTSO guardedTSP guardedTSR guarded_XS1_XS2_roQuery_le
  guarded_handlePost_ser_time_le guarded_roQuery_compCostAtL_le
  haltedPurePrefixRed2Guarded_init_cd_res_cost_le
  haltedPurePrefixRed2Guarded_tight_size_and_nodes_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded haltedPurePrefixRed2Guarded_opSize_le_cap
  haltedPurePrefixRed2Guarded_perKind_cost_le haltedPurePrefixRed2Guarded_queriesIn_active
  haltedPurePrefixRed2Guarded_totalCost_le qEncBundle32OkPureE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit (PrefixResumeInvOKFor
  guarded_resume_reach2_and_ansPost_with_inv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (GuardedPostBhAnsFor
  GuardedPreAnsFor PrefixReach1Inv PrefixReach2Inv PrefixReachPInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb.Internal (isQueryBoundP_simulateQ_of_imp
  isQueryBoundP_single_query)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim (haltedPrefixGuardedKernel_qb_and_joint)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt (InvN_mono_Δ InvPQT_mono_Δ
  compFin2_dsFin_touched_add haltedPurePrefixRed2Sat_queriesIn_isPow8Tag isPow8Tag
  phases_halt_of_desSerOK_and_touched_gen prefixNoSessQDom prefixStage2QDom)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalInv
  PrefixCanonicalPreInv drvFlipPres_canonicalInv guardedPreAns_closed
  prefixAnsOKWithInv_and_ex_honest)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed (qStart_le_two_pow_32_add_prefixQTot_succ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PausedT prefixReachP_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  bhQueryDes_desOK_tight bhQueryTightTD bhRespPairSer_time_tight48_sm compHandle_dsPost_tight
  haltedPurePrefixRed2Sat_sigma_eq prefixRC2_stepFuel_bounds prefix_XC_le prefix_XI_eq_zero
  prefix_XR_eq_zero)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (mem_gsupp_prefixHonestAnsPred_of_support_restrictHonest
  mprimGuardOn_prefixLiftAnsPred prefixHonestAnsPred two_prefixQTot_add_two_le_144)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose (compFullEMF_twoOps_extOKOnT_cap_aEnc
  prefixLiftExtCodeC_extOKCHaltOn prefixLiftShortAns_of_wireShortAns prefixLiftWireShortAns
  extraTblOfTwoOps_twoUncoveredInlineOps97_OKT)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos modelTblOK_modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (ExtraPureMFTblOK
  bridgeCompatJ_prefixLift₁ bridgeCompatJ_prefixLift₂ e2eSessionReSampFn e2eSessionTargetIfaceR
  liftPureRed2 prefixLiftIface red2Ops_isPure_liftRestRed2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  RAMStage1ChainHaltsOrAbortByKind RAMStage1ChainHonestRespPred RAMStage1LoopHaltsOrAbortByKind
  RAMStage1LoopHonestRespPred RAMStage2PostLoopHaltsOrAbortByKind RAMStage2PostLoopHonestRespPred
  SessHonestAns modelSessChalPreds)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixChainWords (PrefixChainWithin)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PrefRelocLinearOK)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compFullEMF
  compFullEMF_extOKOn_cap compOpSizeCap compUnInl_eval pureifyRed2)
open Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations (handlerFuels_le_of_totalTime)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono ramKindBudget2_two withKindFuels2)
open Computational.Proofs.WordRAM.Form1.KindFuelSim2 (ramTwoStageTotalTime_withKindFuels2)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (fwdU_withOpQ_isQueryBoundP_zero
  liftC_queries_wOp_le_cost wOp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded isGameKind
  isQueryBoundP_min restrictHonest)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (mem_supportWhere_bind supportWhere
  supportWhere_pure)
open Computational.Proofs.WordRAM.Native.DesCost (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK natCdPC_size_wide
  natFin2PC_size_wide natInitPC_size_wide pcCaps_of_init_wide pcCaps_of_step_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nativeWire_decodeOut_encode)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileRed2B_totalTime_le liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.WireTransport (eval1_transport eval2_transport)

local instance instBitCodecBhRangeLocal {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsBase (prefixPhase_mprimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsSim (PrefixRed2HaltHyp
  PrefixRed2SimHyp bhQueryKind_eq_zero_or_roQuery bhQueryTD_mono_w budget_tight_of_22k
  delta_handler_le_w fin_sR_le_of_xF_w fits_mono_w guardedRC2Of_phaseOverhead_bounds_w
  guardedRC2Of_tPre_tSuf_xMax_w hQu_hQs_h3_scalar_w hXF_k_scalar_w hXF_sc_scalar_w
  ha_on_scalar_w haltedPurePrefixRed2Guarded_perKind_cost_le_for_w
  haltedPurePrefixRed2Guarded_pi_eq_w haltedPurePrefixRed2Guarded_sigma_eq_w hb_ro_scalar_w
  heq_of_eq_proj_w hover_unif_scalar_w packBits_len_add_one_le_sR_w
  phaseFuel35_eq_add_overhead_w post_of_stepAt_evalRAMPhase preSum_inl_time_le_guardedTSP_w
  qTot_le_of_two_mul_add_two_w ramKindBudget2_tight_of_costs red2_totalCost_bounds_w
  tsp_ge_37250_w uPost_eq_of_sigma_w uPre_eq_of_sigma_pi_w withKindFuels2_totalTime_tight_w)

open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsProps (
  compilePhase_compHandlePC_tD_eq_w compilePhase_compPreSaveQPC_tD_eq_w le_of_succ_le_w
  pred_lt_of_le_w twentyThree_w_add_30_le_w wExec_sum_le_w)
theorem prefixWords_chainWithin_of_red2_memOK_w {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nAns nIO qTot : ℕ)
    (counts : Fin 2 → ℕ) (xPO xF : ℕ)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hnAns_le : nAns ≤ nIO)
    (hLaw : LawfulBitCodec Pt) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp)
    (hU : RedQueriesIn2 e2eActiveTag Rp)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (extraTbl_ok : ExtraPureMFTblOK ℓ w extraTbl)
    (rc : RedCode2)
    (hrc_x : rc.init.xMax = 0 ∧ rc.cd.xMax = 250000 ∧ rc.res.xMax = 0 ∧ rc.fin.xMax = xF)
    (a₁ b₁ a₂ b₂ : ℕ)
    (S_R qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop)
    (fP fO : (BhG S ℓ).Domain → ℕ)
    (XS₁ XS₂ : Env [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (xb_pre : CompXB (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO)
      (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) Rp.handlePre XS₁)
    (xb_post : CompXB (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO)
      (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)) Rp.handlePost XS₂)
    (hXS1_ro : ∀ (s : Rp.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
      (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length ≤ nIO →
      XS₁ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * nIO + 10 * w + 1600000)
    (hXS2_ro : ∀ (s : Rp.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
      (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length ≤ nIO →
      XS₂ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * nIO + 10 * w + 1600000)
    (hXS1_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      XS₁ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ xPO)
    (hXS2_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      XS₂ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ xPO)
    (hb_len_fn : ∀ bOut : Bool, ((prefixWire S ℓ Pt).cAOut.encode bOut).length ≤ nIO)
    (hy_len_fn : ∀ y : Bool, ((prefixWire S ℓ Pt).cIn₂.encode y).length ≤ nIO)
    (hSim : PrefixRed2SimHyp S ℓ MP w nIO qTot hw0 Rp extraTbl
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO)
      rc a₁ b₁ a₂ b₂ PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂)
    (hHalt : PrefixRed2HaltHyp S ℓ MP w nAns nIO qTot hw0 Rp extraTbl
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)
      rc a₁ b₁ a₂ b₂ S_R qInit qCD qRes qFin qPreK qPostK PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP) :
    let qc := prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    let W_R_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64
    let W_chal := MPrimG ℓ Pt + SessG ℓ
    let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    let ws := prefixWire S ℓ Pt
    let wPreK : Fin 2 → ℕ := fun ki =>
      if ki.val = 0 then xPO / 64 else (98 * nIO + 10 * w + 1600000) / 64
    PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1) W_R_exec R ∧
    (RAMPhaseMPrimWordsAt W_chal w R.initP R.tInit 0 ansChal
        (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) ∧
      (∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        (BitCodec.encode gq).length ≤ nIO →
        RAMPhaseMPrimWordsAt W_chal w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq)
          (wPreK (bhQueryKind gq)) ansChal snap (ws.game.encQ gq)) ∧
      (∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
        RAMPhaseMPrimWordsAt W_chal w R.chDoneP R.tCD 3906 ansChal snap (ws.cAOut.encode bOut)) ∧
      (∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
        PausedT₀ t → (BitCodec.encode t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
        RAMPhaseMPrimWordsAt W_chal w R.resumeP R.tRes 0 ansChal snap (ws.cIn₂.encode x₂)) ∧
      (∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        (BitCodec.encode gq).length ≤ nIO →
        RAMPhaseMPrimWordsAt W_chal w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq)
          (wPreK (bhQueryKind gq)) ansChal snap (ws.game.encQ gq)) ∧
      (∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin (xF / 64) ansChal
          snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂))) := by
  intro qc E EC R W_R_exec W_chal ansChal ws wPreK
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  let sc := prefixSampCode ℓ Pt MP w hw0
  obtain ⟨⟨XI, hXBI, hXI_0⟩, ⟨XC, hXBC, hXC_le⟩, ⟨XR, hXBR, hXR_0⟩, ⟨XF, hXBF, hFinX_rp⟩,
    hRoom, ⟨hfI, hfP_w, hfC, hfR, hfO_w, hfF⟩, hfPO_1, hfPO_2,
    hDS_init, hDS_pre, hDS_cd, hDS_res, hDS_post, hDS_fin⟩ := hSim
  have ⟨hHInit, hHPre, hHCD, hHRes, hHPost, hHFin⟩ := hHalt
  obtain ⟨hrcI_x, hrcC_x, hrcR_x, hrcF_x⟩ := hrc_x
  have hE_okOn : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E :=
    compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl
      extraTbl_ok.1 extraTbl_ok.2
  have hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) 35 sc :=
    atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := prefixLiftIface ℓ Pt MP w hw0)
      (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) _ hw64 rfl
  have hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt) P_wire w RAMMacros.none (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) 35 e2eActiveTag
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO) :=
    prefixLiftQueryCode_cleanOn P_wire hLaw hPtEq hw4
      (fun g x y _ hSh => prefixLiftShortAns_of_wireShortAns MP hw0 hnAns_le g x y hSh)
  have hqc_canon_true :=
    prefixLiftQueryCode_canonOn_of_qfree (O := atomicPureOps ℓ Pt) (capM := 9 * ℓ + 2 ^ 23)
      (capS := nIO) (B := 35) P_wire (fun _ _ => True)
      (prefixLiftExactBuf MP hw0 (fun _ _ => True))
      hLaw hPtEq hw4 (fun g x hg hQx => ⟨g, x, hg, hQx, rfl, rfl⟩)
      (fun o => qfree_rrGuardBlk w nIO o)
  have hKind01 := @bhQueryKind_eq_zero_or_roQuery S ℓ
  let A₀ := prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO
  let mkW := fun {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (pc : PhaseCode) (c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ u)
      (ρ : Env Γ) {X : Env Γ → ℕ} {tB xCap tRun : ℕ}
      (hXB : CompXB A₀ E EC c X) (hXCap : X ρ ≤ xCap)
      (hOp : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) c)
      (hAct : QueriesIn e2eActiveTag c) (hRm : compReq E EC c ≤ pc.room)
      (hTime : 35 * compCostAtL c ρ + X ρ ≤ tB)
      (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ tRun)
      (snap : RAMSnapshot numRegs) (inBits : List Bool)
      {β : Type} {f : u.denote → β} {Post : List Bool × RAMSnapshot numRegs → β → Prop}
      (hDS : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀
        pc (compilePhase w E EC pc c) (compLen E EC c) tB snap inBits c ρ f Post)
      (hFit : compFitsW w (@sEnc (atomicSig ℓ Pt) _) A₀ c ρ) =>
    prefixPhase_mprimWordsAt hLaw MP hw0 hw4 hw64 hw192 hnAns_le E hE_okOn hsc_ok hqc_clean
      hqc_canon_true pc c ρ (xCap := xCap) hXB hXCap hOp hAct hRm hTime hFuel snap inBits
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hDS) (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFit)
  have hWInit : RAMPhaseMPrimWordsAt W_chal w R.initP R.tInit 0 ansChal
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) :=
    mkW rc.init Rp.init (.cons () .nil) (xCap := 0) hXBI (hrcI_x ▸ hXI_0) hOps.1 hU.init hRoom.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.init _)) hXI_0)
      le_rfl (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (desSerOKG_of_desSerOK hDS_init) hfI
  have hWCD : ∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
      RAMPhaseMPrimWordsAt W_chal w R.chDoneP R.tCD 3906 ansChal snap (ws.cAOut.encode bOut) :=
    fun m snap s bOut hm hI1 hR1 =>
      mkW rc.cd Rp.chDone (.cons s (.cons bOut .nil)) (xCap := 250000) hXBC
        (hrcC_x ▸ hXC_le m snap s bOut hm hI1 hR1) hOps.2.2.1 hU.chDone hRoom.2.2.1
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.chDone _))
          (hXC_le m snap s bOut hm hI1 hR1))
        le_rfl snap (ws.cAOut.encode bOut) (hDS_cd m snap s bOut hm hI1 hR1) (hfC m snap s bOut hm hI1 hR1)
  have hWPre : ∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv1 (m + 1) snap s →
      Reach1 (m + 1) s → (BitCodec.encode gq).length ≤ nIO →
      RAMPhaseMPrimWordsAt W_chal w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq)
        (wPreK (bhQueryKind gq)) ansChal snap (ws.game.encQ gq) := by
    intro m snap s gq hm_lt hI1 hR1 hLen
    obtain ⟨hfle, hdsP⟩ := hDS_pre m gq snap s hLen hm_lt hI1 hR1
    rcases hKind01 gq with hk0 | ⟨sec, rfl⟩
    · have hw0_eq : wPreK (bhQueryKind gq) = xPO / 64 := by dsimp only [wPreK]; rw [hk0]; rfl
      rw [hw0_eq]
      exact mkW rc.pre Rp.handlePre (.cons s (.cons (Cd.qenc gq) .nil)) (xCap := xPO) xb_pre
        (hXS1_le m gq s hLen hm_lt hR1) hOps.2.1 hU.handlePre hRoom.2.1 le_rfl (hfle.trans (hfPO_1 gq hLen))
        snap (ws.game.encQ gq) hdsP (hfP_w m gq snap s hLen hm_lt hI1 hR1)
    · exact mkW rc.pre Rp.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil))
        (xCap := 98 * nIO + 10 * w + 1600000) xb_pre (hXS1_ro s sec hLen) hOps.2.1 hU.handlePre
        hRoom.2.1 le_rfl (hfle.trans (hfPO_1 _ hLen)) snap (ws.game.encQ _) hdsP
        (hfP_w m _ snap s hLen hm_lt hI1 hR1)
  have hWRes : ∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
      PausedT₀ t → (BitCodec.encode t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
      RAMPhaseMPrimWordsAt W_chal w R.resumeP R.tRes 0 ansChal snap (ws.cIn₂.encode x₂) :=
    fun snap pv s t x₂ hPau hLen hIP hRP =>
      mkW rc.res Rp.resume (.cons s (.cons pv (.cons x₂ .nil))) (xCap := 0) hXBR
        (hrcR_x ▸ hXR_0 t snap pv s x₂ hPau hLen hIP hRP) hOps.2.2.2.1 hU.resume hRoom.2.2.2.1
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.resume _))
          (hXR_0 t snap pv s x₂ hPau hLen hIP hRP))
        le_rfl snap (ws.cIn₂.encode x₂) (hDS_res snap pv s t x₂ hPau hLen hIP hRP)
        (hfR t snap pv s x₂ hPau hLen hIP hRP)
  have hWPost : ∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv2 (m + 1) snap s →
      Reach2 (m + 1) s → (BitCodec.encode gq).length ≤ nIO →
      RAMPhaseMPrimWordsAt W_chal w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq)
        (wPreK (bhQueryKind gq)) ansChal snap (ws.game.encQ gq) := by
    intro m snap s gq hm_lt hI2 hR2 hLen
    obtain ⟨hfle, hdsO⟩ := hDS_post m gq snap s hLen hm_lt hI2 hR2
    rcases hKind01 gq with hk0 | ⟨sec, rfl⟩
    · have hw0_eq : wPreK (bhQueryKind gq) = xPO / 64 := by dsimp only [wPreK]; rw [hk0]; rfl
      rw [hw0_eq]
      exact mkW rc.post Rp.handlePost (.cons s (.cons (Cd.qenc gq) .nil)) (xCap := xPO) xb_post
        (hXS2_le m gq s hLen hm_lt hR2) hOps.2.2.2.2.1 hU.handlePost hRoom.2.2.2.2.1 le_rfl
        (hfle.trans (hfPO_2 gq hLen)) snap (ws.game.encQ gq) hdsO (hfO_w m gq snap s hLen hm_lt hI2 hR2)
    · exact mkW rc.post Rp.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil))
        (xCap := 98 * nIO + 10 * w + 1600000) xb_post (hXS2_ro s sec hLen) hOps.2.2.2.2.1 hU.handlePost
        hRoom.2.2.2.2.1 le_rfl (hfle.trans (hfPO_2 _ hLen)) snap (ws.game.encQ _) hdsO
        (hfO_w m _ snap s hLen hm_lt hI2 hR2)
  have hWFin : ∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin (xF / 64) ansChal
        snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) :=
    fun m snap s bOut x₂ hm_le hI2 hR2 =>
      mkW rc.fin Rp.finish (.cons s (.cons bOut (.cons x₂ .nil))) (xCap := xF) hXBF
        (hrcF_x ▸ hFinX_rp m snap s bOut x₂ hm_le hI2 hR2) hOps.2.2.2.2.2 hU.finish hRoom.2.2.2.2.2
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.finish _))
          (hFinX_rp m snap s bOut x₂ hm_le hI2 hR2))
        le_rfl snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) (hDS_fin m snap s bOut x₂ hm_le hI2 hR2)
        (hfF m snap s bOut x₂ hm_le hI2 hR2)
  refine ⟨?_, hWInit, hWPre, hWCD, hWRes, hWPost, hWFin⟩
  refine PrefixChainWithin.of_perPhase
    (Inv1 := fun m _ _ snap =>
      m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv1 m snap s ∧ Reach1 m s)
    (InvDone := fun _ snap =>
      (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv2 qTot snap s ∧ Reach2 qTot s)
    (InvPaused := fun _ _ snap =>
      (∀ a ∈ snap.touched, a < S_R) ∧
        ∃ t pv s, PausedT₀ t ∧ (BitCodec.encode t).length ≤ nIO ∧ InvP t snap pv s ∧ ReachP t pv s)
    (Inv2 := fun _ m _ _ snap =>
      m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv2 m snap s ∧ Reach2 m s)
    0 3906 0 (xF / 64) wPreK wPreK
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr ?_)
  · dsimp only
    refine ⟨hWInit, fun pr hpr => ?_⟩
    have hp := post_of_stepAt_evalRAMPhase
      (hHInit () (show (ws.cIn₁.encode ()).length ≤ nIO from Nat.zero_le _)).1 hpr
    exact ⟨le_rfl, hp.1, hp.2.2⟩
  · rintro m _ _ snap ⟨hm, hmem, s, hI1, hR1⟩
    dsimp only; intro bOut
    refine ⟨hWCD m snap s bOut hm hI1 hR1, fun pr hpr => ?_⟩
    have hp := post_of_stepAt_evalRAMPhase
      (hHCD m snap s bOut hm hI1 hR1 (hb_len_fn bOut) hmem).1 hpr
    exact ⟨hp.1, hp.2.2⟩
  · rintro bOut snap ⟨_, s, hI2, hR2⟩
    dsimp only; intro x₂
    exact hWFin qTot snap s bOut x₂ le_rfl hI2 hR2
  · rintro m _ _ snap ⟨hm_le, hmem, s, hI1, hR1⟩
    dsimp only; intro gq hLen _
    have hm_lt : m < qTot := pred_lt_of_le_w hm_le
    let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
    have hki_eq : ki = bhQueryKind gq := by
      dsimp only [ki]; rcases hKind01 gq with hk0 | ⟨_, rfl⟩
      · rw [hk0]; rfl
      · rfl
    have hki_game : ws.game.kind gq = ki.val := by rw [hki_eq]; rfl
    refine ⟨by
      rw [show (if bhQueryKind gq = 1 then (1 : Fin 2) else 0) = bhQueryKind gq from hki_eq]
      exact hWPre m snap s gq hm_lt hI1 hR1 hLen, fun pr hpr => ?_⟩
    obtain ⟨hm', hp⟩ := post_of_stepAt_evalRAMPhase
      (hHPre m snap s gq ki hm_lt hI1 hR1 hki_game hLen hmem).1 hpr
    rcases hpr1 : pr.1 with _ | ⟨_ | _, tl⟩
    · trivial
    · rw [hpr1] at hp; exact ⟨le_of_succ_le_w hm_le, hm', hp.2.2⟩
    · rw [hpr1] at hp; obtain ⟨hPau, _, pv, s', hIP, hRP⟩ := hp
      exact ⟨hm', gq, pv, s', hPau, hLen, hIP, hRP⟩
  · rintro _ _ snap ⟨hmem, t, pv, s, hPau, hLen, hIP, hRP⟩
    dsimp only; intro x₂
    refine ⟨hWRes snap pv s t x₂ hPau hLen hIP hRP, fun p₁ hp₁ hNe => ?_⟩
    obtain ⟨hm₁, hp₁_or⟩ := post_of_stepAt_evalRAMPhase
      (hHRes snap pv s t x₂ hPau hLen hIP hRP (hy_len_fn x₂) hmem).1 hp₁
    rcases hp₁_or with hnil | ⟨_, _, s₁, hI₁, hR₁⟩
    · exact absurd hnil hNe
    · exact ⟨le_rfl, hm₁, s₁, hI₁, hR₁⟩
  · rintro _ m _ _ snap ⟨hm_le, hmem, s, hI2, hR2⟩
    dsimp only; intro gq hLen _
    have hm_lt : m < qTot := pred_lt_of_le_w hm_le
    let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
    have hki_eq : ki = bhQueryKind gq := by
      dsimp only [ki]; rcases hKind01 gq with hk0 | ⟨_, rfl⟩
      · rw [hk0]; rfl
      · rfl
    have hki_game : ws.game.kind gq = ki.val := by rw [hki_eq]; rfl
    refine ⟨by
      rw [show (if bhQueryKind gq = 1 then (1 : Fin 2) else 0) = bhQueryKind gq from hki_eq]
      exact hWPost m snap s gq hm_lt hI2 hR2 hLen, fun pr hpr hNe => ?_⟩
    obtain ⟨hm', hp⟩ := post_of_stepAt_evalRAMPhase
      (hHPost m snap s gq ki hm_lt hI2 hR2 hki_game hLen hmem).1 hpr
    rcases hp with hnil | ⟨_, _, s', hI2', hR2'⟩
    · exact absurd hnil hNe
    · exact ⟨le_of_succ_le_w hm_le, hm', s', hI2', hR2'⟩
  · rintro x₂ m _ _ snap ⟨hm_le, _, s, hI2, hR2⟩
    dsimp only; intro bOut
    exact hWFin m snap s bOut x₂ hm_le hI2 hR2
  · exact wExec_sum_le_w (counts 0) (counts 1) (xPO / 64) ((98 * nIO + 10 * w + 1600000) / 64) xF


end ChainAssembly

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsChain
