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
# Additive `#67 COMP-SESS-1` Track-A Obligations & Budget Lemmas (`HaltedPrefixWordsProps`)

**Not trusted.** Split from `HaltedPrefixWordsChain`: defines `PrefixReachTightGenFor`,
`PrefixFits6TightFor`, `PrefixTrackATightProps`, `PrefixTrackATightObligations`, and proves the
guarded `Rp'` exactX/budget lemmas (`prefixWords_budgets_only_at_w`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsProps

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
@[expose] def PrefixReachTightGenFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (qTot : ℕ)
    (Reach1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)))
    (cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))))
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  (∀ v ∈ gsupp J A (wireEval cInit (.cons () .nil)), Reach1 qTot v.2) ∧
  (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPre (.cons s (.cons (Cd.qenc t) .nil))),
      Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
  (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
  (∀ t pv s, PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s → ∀ y : Bool,
    ∀ v ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot v.2) ∧
  (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m v.2)

/-- **Opaque `For`-style 6-phase `compFitsW` bundle** over arbitrary `m`-indexed
`(Reach1, ReachP, Reach2)` (matching `PrefixFits6For` / `PrefixPhasesCompFitsWFor` without
unfolding `haltedPurePrefixRed2Guarded`). -/
@[expose] def PrefixFits6TightFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (qTot : ℕ)
    (Reach1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)))
    (cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))))
    (cCd : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
    (cFin : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .bool, .bool] .bool) : Prop :=
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cInit (.cons () .nil) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cPre (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ m s (bOut : Bool), m ≤ qTot → Reach1 m s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cCd (.cons s (.cons bOut .nil))) ∧
  (∀ t pv s (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cRes (.cons s (.cons pv (.cons y .nil)))) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cPost (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ m s (bOut y : Bool), m ≤ qTot → Reach2 m s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cFin (.cons s (.cons bOut (.cons y .nil))))

/-- **Generalized `m`-indexed Track-A obligation bundle on `Rp' := haltedPurePrefixRed2Guarded`**
supporting `m`-indexed reachability invariants `(Reach1, ReachP, Reach2)` (such as `hop2Prf-C`'s
unconditional zero-`h8Q` `PrefixReach{1,P,2}Tight ∧ PrefixKeyKiAndShortInv` across all
`64 ≤ w ≤ 192`). -/
structure PrefixTrackATightProps {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (Reach1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (B_orig cXF : ℕ) : Prop where
  hR1_canon :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ m s, Reach1 m s →
      PrefixReach1Inv S ℓ nIO b qStart qTot
        (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) m s
  hRP_canon :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ t pv s, ReachP t pv s →
      PrefixReachPInv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) t pv s
  hR2_canon :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ m s, Reach2 m s →
      PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) m s
  hBudget : 2 * 35 * 123 + 2 * B_orig + cXF ≤ 65536
  reach_ok :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    PrefixReachTightGenFor S ℓ MP w nIO hw0 qcs.A qTot Reach1 ReachP Reach2
      Rp'.init Rp'.handlePre Rp'.resume Rp'.handlePost
  fits :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    PrefixFits6TightFor S ℓ MP w nIO hw0 qcs.A qTot Reach1 ReachP Reach2
      Rp'.init Rp'.handlePre Rp'.chDone Rp'.resume Rp'.handlePost Rp'.finish
  exactX_fin_le :
    let hw0 := hwPos hWin
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    ∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
      exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤
        cXF * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
          (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
  exactX_pre_online_le :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach1 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * max R_orig.handlePre.cost R_orig.handlePost.cost + 486 * (nIO + 1)
  exactX_post_online_le :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach2 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * max R_orig.handlePre.cost R_orig.handlePost.cost + 486 * (nIO + 1)

/-- **Modular `m`-indexed Track-A obligation bundle on `Rp' := haltedPurePrefixRed2Guarded`**
generalizing `PrefixTrackAObligations` to arbitrary `m`-indexed reachability invariants
`(Reach1, ReachP, Reach2)`. -/
structure PrefixTrackATightObligations {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : Type where
  Reach1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop
  ReachP : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop
  Reach2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop
  B_orig : ℕ
  cXF : ℕ
  props : PrefixTrackATightProps S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    Reach1 ReachP Reach2 B_orig cXF

abbrev RpGAllProps {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w n : ℕ) (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt) (hπ : Rp'.π = .opt .nat) : Prop :=
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach1 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach1B m (cast (congrArg Ty.denote hσ) s)
    let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)
    let ReachP : (BhG S ℓ).Domain → Rp'.π.denote → Rp'.σ.denote → Prop := fun t pv s =>
      ReachPB t (cast (congrArg Ty.denote hπ) pv) (cast (congrArg Ty.denote hσ) s)
    let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
    ((∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A (wireEval Rp'.init (.cons () .nil)),
        Reach1 qTot v.2) ∧
      (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
        ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
          (wireEval Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
      (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
      (∀ t pv s, PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s → ∀ y : Bool,
        ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
          (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot v.2) ∧
      (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
        ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
          (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m v.2)) ∧
    (compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.init (.cons () .nil) ∧
      (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.handlePre
          (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ m s bOut, m ≤ qTot → Reach1 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.chDone (.cons s (.cons bOut .nil))) ∧
      (∀ t pv s (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.resume
          (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.handlePost
          (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.finish
          (.cons s (.cons bOut (.cons y .nil))))) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      ∀ ctx pv s', .inr (ctx, pv, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
        (wireEval Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → PausedT t) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      ∀ r s', .inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
        (wireEval Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t r) ∧
        BhAnsWordWFSat w S ℓ t (Cd.rdec t r)) ∧
    (∀ t pv s (y : Bool), PausedT t → ReachP t pv s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
        (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))),
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧
        BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1)) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
        (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time (Cd.qenc t, v.1) + 5) ≤ guardedTSO nIO) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ v ∈ support (simulateQ
          (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl)
          (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)))),
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧
          BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1))

private theorem rpG_all_props_of_heq_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (hR1_canon :
      let nIO := sessionIOBound ℓ qep n
      let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      ∀ m s, Reach1B m s →
        PrefixReach1Inv S ℓ nIO b qStart qTot
          (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) m s)
    (hRP_canon :
      let nIO := sessionIOBound ℓ qep n
      let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      ∀ t pv s, ReachPB t pv s →
        PrefixReachPInv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) t pv s)
    (hR2_canon :
      let nIO := sessionIOBound ℓ qep n
      let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      ∀ m s, Reach2B m s →
        PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) m s)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hπ : Rp'.π = .opt .nat)
    {cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))}
    {cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))))}
    {cCd : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt))}
    {cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cFin : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, .bool, .bool] .bool}
    (hcInit : HEq Rp'.init cInit)
    (hcPre : HEq Rp'.handlePre cPre)
    (hcCd : HEq Rp'.chDone cCd)
    (hcRes : HEq Rp'.resume cRes)
    (hcPost : HEq Rp'.handlePost cPost)
    (hcFin : HEq Rp'.finish cFin)
    (hReach : PrefixReachTightGenFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      Reach1B ReachPB Reach2B cInit cPre cRes cPost)
    (hFits : PrefixFits6TightFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      Reach1B ReachPB Reach2B cInit cPre cCd cRes cPost cFin)
    (hPreAns : GuardedPreAnsFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      b qStart (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) cPre)
    (hResInv : PrefixResumeInvOKFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin)
      b qStart (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (PrefixCanonicalInv S ℓ b qStart) cRes)
    (hPostSer : ∀ {m : ℕ} {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain},
      m < prefixQTot b qStart qs →
      PrefixReach2Inv S ℓ (sessionIOBound ℓ qep n) b qStart (prefixQTot b qStart qs)
        (PrefixCanonicalInv S ℓ b qStart) (m + 1) s →
      (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n →
      ∀ (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote),
        rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
          (prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
          (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
        2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
          ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, rs.1) + 5) ≤
          guardedTSO (sessionIOBound ℓ qep n))
    (hPostHon : GuardedPostBhAnsFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin)
      (prefixHonestAnsPred ℓ Pt MP w (hwPos hWin))
      b qStart (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (PrefixCanonicalInv S ℓ b qStart) cPost) :
    RpGAllProps S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs Reach1B ReachPB Reach2B Rp' hσ hπ := by
  cases Rp'
  dsimp only at hσ hπ hcInit hcPre hcCd hcRes hcPost hcFin ⊢
  subst hσ; subst hπ
  have eI := eq_of_heq hcInit; subst eI
  have eP := eq_of_heq hcPre; subst eP
  have eC := eq_of_heq hcCd; subst eC
  have eR := eq_of_heq hcRes; subst eR
  have eO := eq_of_heq hcPost; subst eO
  have eF := eq_of_heq hcFin; subst eF
  dsimp only [RpGAllProps]
  simp only [cast_eq]
  have huW := two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK hWin hW
  have huW' : 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 4 < 2 ^ (w - 32) := huW
  refine ⟨hReach, hFits, ?_, ?_, ?_, ?_, ?_⟩
  · intro m t s ht hm hR1 ctx pv s' hInr
    exact ((prefixReachP_iff S ℓ (sessionIOBound ℓ qep n) b qStart
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) t pv s').1
      (hRP_canon t pv s' (hReach.2.1 m s hm hR1 t ht (.inr (ctx, pv, s')) hInr)).1).2.1
  · intro m t s ht hm hR1 r s' hr
    have hPost := hPreAns m s t hm (hR1_canon (m + 1) s hR1) ht (.inl (r, s')) hr (r, s') rfl
    exact bhAns_of_prefixHandleAnsPost S ℓ w _ hWin (by omega) t r hPost
  · intro t pv s y _ hRP v hv
    have hRes := hResInv _ t pv s y (hRP_canon t pv s hRP) v hv
    exact bhAns_of_prefixHandleAnsPost S ℓ w _ hWin (by omega) t v.1 hRes.2
  · intro m t s ht hm hR2 v hv
    exact hPostSer hm (hR2_canon (m + 1) s hR2) ht v hv
  · intro m t s ht hm hR2 v hv
    exact hPostHon m s t hm (hR2_canon (m + 1) s hR2) ht v
      (mem_gsupp_prefixHonestAnsPred_of_support_restrictHonest ℓ Pt MP w (hwPos hWin) _ hv)

private theorem rpG_exactX_fin_of_heq_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop) (cXF : ℕ)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    {cFin : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, .bool, .bool] .bool}
    (hcFin : HEq Rp'.finish cFin)
    (hFinX :
      let hw0 := hwPos hWin
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
      ∀ m s bOut (y : Bool), m ≤ qTot → Reach2B m s →
        exactX qcs.A (compFullEMFInst ℓ Pt w hWin)
          (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc)
          cFin (.cons s (.cons bOut (.cons y .nil))) ≤
          cXF * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
            (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)
    ∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
      exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤
        cXF * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
          (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) := by
  cases Rp'; dsimp only at hσ hcFin ⊢
  subst hσ; subst hE; subst hEC
  have eF := eq_of_heq hcFin; subst eF
  simp only [cast_eq]; exact hFinX

private theorem rpG_exactX_pre_of_heq_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop) (B_orig MO MO₀ : ℕ) (hMO : MO = MO₀)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hπ : Rp'.π = .opt .nat)
    {uPre : Ty (atomicSig ℓ Pt)}
    (huPre : uPre = .sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))))
    {cPreX : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] uPre}
    (hcPreX : HEq Rp'.handlePre cPreX)
    (hPreOn :
      let hw0 := hwPos hWin
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
        Reach1B (m + 1) s →
        exactX qcs.A (compFullEMFInst ℓ Pt w hWin)
          (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc)
          cPreX (.cons s (.cons (Cd.qenc t) .nil)) ≤
          B_orig * MO₀ + 486 * (nIO + 1)) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach1 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach1B m (cast (congrArg Ty.denote hσ) s)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach1 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * MO + 486 * (nIO + 1) := by
  cases Rp'; dsimp only at hσ hπ hcPreX ⊢
  subst hσ; subst hπ; subst huPre; subst hE; subst hEC; subst hMO
  have eP := eq_of_heq hcPreX; subst eP
  simp only [cast_eq]; exact hPreOn

private theorem rpG_exactX_post_of_heq_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop) (B_orig MO MO₀ : ℕ) (hMO : MO = MO₀)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    {uPost : Ty (atomicSig ℓ Pt)}
    (huPost : uPost = .prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
    {cPostX : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] uPost}
    (hcPostX : HEq Rp'.handlePost cPostX)
    (hPostOn :
      let hw0 := hwPos hWin
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
        Reach2B (m + 1) s →
        exactX qcs.A (compFullEMFInst ℓ Pt w hWin)
          (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc)
          cPostX (.cons s (.cons (Cd.qenc t) .nil)) ≤
          B_orig * MO₀ + 486 * (nIO + 1)) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach2 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * MO + 486 * (nIO + 1) := by
  cases Rp'; dsimp only at hσ hcPostX ⊢
  subst hσ; subst huPost; subst hE; subst hEC; subst hMO
  have eO := eq_of_heq hcPostX; subst eO
  simp only [cast_eq]; exact hPostOn

theorem guarded_props_for_rp_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (B_orig cXF : ℕ)
    (trP : PrefixTrackATightProps S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      Reach1B ReachPB Reach2B B_orig cXF)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hπ : Rp'.π = .opt .nat)
    (hRpEq : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    RpGAllProps S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs Reach1B ReachPB Reach2B Rp' hσ hπ :=
  let hw0 := hwPos hWin
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let hu144 : 2 * qTot + 2 ≤ 2 ^ 144 :=
    two_prefixQTot_add_two_le_144 S ℓ qep w n b qStart qs hWin hW
  let hqStart_le := qStart_le_two_pow_32_add_prefixQTot_succ b qStart qs
  let hMPrimA := mprimGuardOn_prefixLiftAnsPred ℓ Pt MP_args w hw0 (9 * ℓ + 2 ^ 23) nIO
  rpG_all_props_of_heq_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k hW
    Reach1B ReachPB Reach2B trP.hR1_canon trP.hRP_canon trP.hR2_canon Rp' hσ hπ
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.init)
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.handlePre)
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.chDone)
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.resume)
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.handlePost)
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.finish)
    trP.reach_ok trP.fits
    (guardedPreAns_closed S ℓ MP_args qep w nIO hWin hMPrimA b qStart qDR qInst k qTot
      (qTot_le_of_two_mul_add_two_w hu144))
    (guarded_resume_reach2_and_ansPost_with_inv S ℓ MP_args qep w nIO hw0 b qStart qDR qInst k
      qTot hqStart_le (drvFlipPres_canonicalInv S ℓ b qStart))
    (fun hm hs ht rs hrs =>
      guarded_handlePost_ser_time_le S ℓ MP_args qep w n hWin b qStart qs k hW hm hs ht rs hrs)
    (prefixAnsOKWithInv_and_ex_honest S ℓ MP_args qep w n hWin b qStart qs k hW).1.2.2

theorem guarded_exactX_fin_for_rp_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (B_orig cXF : ℕ)
    (trP : PrefixTrackATightProps S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      Reach1B ReachPB Reach2B B_orig cXF)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP_args w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hRpEq : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
    let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)
    ∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
      exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤
        cXF * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
          (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) :=
  rpG_exactX_fin_of_heq_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs Reach2B cXF
    E hE EC hEC Rp' hσ (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.finish) trP.exactX_fin_le

theorem guarded_exactX_pre_for_rp_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (B_orig cXF : ℕ)
    (trP : PrefixTrackATightProps S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      Reach1B ReachPB Reach2B B_orig cXF)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP_args w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hπ : Rp'.π = .opt .nat)
    (hRpEq : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (MO : ℕ)
    (hMO : MO = max ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePre.cost
      ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePost.cost) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach1 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach1B m (cast (congrArg Ty.denote hσ) s)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach1 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * MO + 486 * (nIO + 1) :=
  rpG_exactX_pre_of_heq_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs
    Reach1B B_orig MO _ hMO E hE EC hEC Rp' hσ hπ
    (uPre_eq_of_sigma_pi_w S ℓ w
      (haltedPurePrefixRed2Guarded_sigma_eq_w S ℓ MP_args qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
      (haltedPurePrefixRed2Guarded_pi_eq_w S ℓ MP_args qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k))
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.handlePre) trP.exactX_pre_online_le

theorem guarded_exactX_post_for_rp_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (Reach1B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (ReachPB : (BhG S ℓ).Domain → Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (Reach2B : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (B_orig cXF : ℕ)
    (trP : PrefixTrackATightProps S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      Reach1B ReachPB Reach2B B_orig cXF)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP_args w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt)
    (hRpEq : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (MO : ℕ)
    (hMO : MO = max ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePre.cost
      ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePost.cost) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      Reach2 (m + 1) s →
      exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        B_orig * MO + 486 * (nIO + 1) :=
  rpG_exactX_post_of_heq_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs
    Reach2B B_orig MO _ hMO E hE EC hEC Rp' hσ
    (uPost_eq_of_sigma_w S ℓ w
      (haltedPurePrefixRed2Guarded_sigma_eq_w S ℓ MP_args qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k))
    (heq_of_eq_proj_w hRpEq TwoStageCostedReduction.handlePost) trP.exactX_post_online_le

theorem qStart_pos_cnt0_w (b : QueryBudget) (qStart qDR : ℕ) {k : ℕ} (hk : k < qStart) :
    1 ≤ bhKindCounts b qStart qDR 0 := by
  rw [bhKindCounts_zero]; omega

theorem qStart_pos_qTot_w (b : QueryBudget) (qStart qDR : ℕ) {k : ℕ} (hk : k < qStart) :
    1 ≤ b.q_total + qStart + qDR := by
  omega

theorem cnt_le_qTot_w (b : QueryBudget) (qStart qDR : ℕ) :
    bhKindCounts b qStart qDR 0 ≤ b.q_total + qStart + qDR ∧
      bhKindCounts b qStart qDR 1 ≤ b.q_total + qStart + qDR := by
  rw [bhKindCounts_zero, bhKindCounts_one]; exact ⟨by omega, by omega⟩

theorem qTot_add_qTot_add_one_w (qTot : ℕ) : qTot + qTot + 1 = 2 * qTot + 1 := by
  omega

theorem sessionGameAnsBound_le_sessionIOBound_w (ℓ qep n : ℕ) :
    sessionGameAnsBound ℓ qep n ≤ sessionIOBound ℓ qep n := by
  dsimp only [sessionIOBound]; omega

theorem one_le_sessionGameAnsBound_w (ℓ qep n : ℕ) :
    1 ≤ sessionGameAnsBound ℓ qep n := by
  dsimp only [sessionGameAnsBound, CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega

theorem twentyThree_w_add_30_le_w {w : ℕ} (hw192 : w ≤ 192) :
    23 * w + 30 ≤ 128 * 35 := by
  omega

theorem two_pow_28_val_le_sessionIOBound_w (ℓ qep n : ℕ) :
    268435456 ≤ sessionIOBound ℓ qep n :=
  (by norm_num : 268435456 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound ℓ qep n)

theorem pred_lt_of_le_w {m qTot : ℕ} (h : m + 1 ≤ qTot) : m < qTot := h

theorem le_of_succ_le_w {m qTot : ℕ} (h : m + 1 ≤ qTot) : m ≤ qTot :=
  Nat.le_of_lt h

theorem wExec_sum_le_w (cnt0 cnt1 w0 w1 xF : ℕ) :
    let wPreK : Fin 2 → ℕ := fun ki => if ki.val = 0 then w0 else w1
    0 + cnt0 * max (wPreK 0) (wPreK 0) + cnt1 * max (wPreK 1) (wPreK 1) +
      max 3906 0 + xF / 64 ≤ cnt0 * w0 + cnt1 * w1 + 3906 + xF / 64 := by
  intro wPreK
  simp only [wPreK, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, max_self, Nat.zero_add]
  have hmax : max 3906 0 = 3906 := by decide
  rw [hmax]

/-- All-regime word & slack inequality (`B_orig ≤ 22000, cXF ≤ 2000`):
bounds `2 * min T_u T_s + 16 * min Q_u Q_s + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64`
by `4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min` (using `124,196 ≤ 393,216` on `c_min`,
`2,168 ≤ 4,096` on `(qTot + 1) * (nIO + 1)`, and `2,112 ≤ 4,096` constant). -/
private theorem slack_words_ineq_scalar
    {B_orig cXF MO w nIO qTot cnt0 cnt1 c c_K c_min Q_u Q_s xPO xF T_u T_s W_exec : ℕ}
    (hB_orig : B_orig ≤ 22000) (hcXF : cXF ≤ 2000)
    (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (hcnt0_q : cnt0 ≤ qTot) (hcnt1_q : cnt1 ≤ qTot)
    (hqMO : qTot * MO ≤ c)
    (hkMO : cnt0 * MO ≤ 2 * c_K)
    (hc_min : c_min = min c c_K)
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1))
    (hxF : xF = cXF * min c_K c)
    (hTU : T_u = 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hTS : T_s = 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hQu : Q_u ≤ 246 * c)
    (hQs : Q_s ≤ 245 * c_K)
    (hW : W_exec = cnt0 * (xPO / 64) + cnt1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64) :
    2 * min T_u T_s + 16 * min Q_u Q_s + 600 * (2 * c_min + 2 * c_min) + 12 * W_exec + 64 ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := by
  have hxPO_div : xPO / 64 ≤ 344 * MO + 8 * (nIO + 1) := by
    subst hxPO
    have hmul : B_orig * MO + 486 * (nIO + 1) ≤ (344 * MO + 8 * (nIO + 1)) * 64 := by
      have h1 : B_orig * MO ≤ 22000 * MO := Nat.mul_le_mul_right MO hB_orig
      linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hcnt0_xPO : cnt0 * (xPO / 64) ≤ 688 * c_min + 8 * (qTot * (nIO + 1)) := by
    have hstep : cnt0 * (xPO / 64) ≤ 344 * (cnt0 * MO) + 8 * (cnt0 * (nIO + 1)) := by
      calc cnt0 * (xPO / 64)
          ≤ cnt0 * (344 * MO + 8 * (nIO + 1)) := Nat.mul_le_mul_left cnt0 hxPO_div
        _ = 344 * (cnt0 * MO) + 8 * (cnt0 * (nIO + 1)) := by ring
    have hcnt0_nIO : cnt0 * (nIO + 1) ≤ qTot * (nIO + 1) := Nat.mul_le_mul_right _ hcnt0_q
    have hcnt0_MO : cnt0 * MO ≤ 2 * c_min := by
      rw [hc_min]
      rcases Nat.le_total c c_K with hle | hle
      · rw [Nat.min_eq_left hle]
        exact (Nat.mul_le_mul_right MO hcnt0_q).trans (hqMO.trans (by omega))
      · rw [Nat.min_eq_right hle]
        exact hkMO
    linarith
  have hro_div : (98 * nIO + 10 * w + 1600000) / 64 ≤ 2 * (nIO + 1) := by
    have hmul : 98 * nIO + 10 * w + 1600000 ≤ (2 * (nIO + 1)) * 64 := by linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hcnt1_ro : cnt1 * ((98 * nIO + 10 * w + 1600000) / 64) ≤ 2 * (qTot * (nIO + 1)) := by
    calc cnt1 * ((98 * nIO + 10 * w + 1600000) / 64)
        ≤ cnt1 * (2 * (nIO + 1)) := Nat.mul_le_mul_left cnt1 hro_div
      _ ≤ qTot * (2 * (nIO + 1)) := Nat.mul_le_mul_right _ hcnt1_q
      _ = 2 * (qTot * (nIO + 1)) := by ring
  have hxF_div : xF / 64 ≤ 32 * c_min := by
    subst hxF
    have hmin_comm : min c_K c = c_min := by rw [hc_min, Nat.min_comm]
    rw [hmin_comm]
    have hmul : cXF * c_min ≤ (32 * c_min) * 64 := by
      have h1 : cXF * c_min ≤ 2000 * c_min := Nat.mul_le_mul_right c_min hcXF
      linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hW_le : W_exec ≤ 720 * c_min + 10 * ((qTot + 1) * (nIO + 1)) := by
    rw [hW]
    have h3906 : 3906 ≤ 1 * (nIO + 1) := by linarith
    have hio10 : 8 * (qTot * (nIO + 1)) + 2 * (qTot * (nIO + 1)) + 1 * (nIO + 1) ≤
        10 * ((qTot + 1) * (nIO + 1)) := by
      calc 8 * (qTot * (nIO + 1)) + 2 * (qTot * (nIO + 1)) + 1 * (nIO + 1)
          = (10 * qTot + 1) * (nIO + 1) := by ring
        _ ≤ (10 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 10 * ((qTot + 1) * (nIO + 1)) := by ring
    linarith
  have hMinT : min T_u T_s ≤ 54610 * c_min + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    rw [hTU, hTS, hc_min]
    rcases Nat.le_total c c_K with hle | hle
    · rw [Nat.min_eq_left hle]; exact Nat.min_le_left _ _
    · rw [Nat.min_eq_right hle]; exact Nat.min_le_right _ _
  have hMinQ : min Q_u Q_s ≤ 246 * c_min := by
    rw [hc_min]
    rcases Nat.le_total c c_K with hle | hle
    · rw [Nat.min_eq_left hle]; exact (Nat.min_le_left _ _).trans hQu
    · rw [Nat.min_eq_right hle]
      exact (Nat.min_le_right _ _).trans (hQs.trans (by omega))
  have hRT : ramTime c_min qTot nIO =
      65536 * c_min + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hpow17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  rw [hRT, hpow17]
  linarith

private theorem bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetSplit
    (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ w : ℕ)
    (hw192 : w ≤ 192)
    (h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w) :
    bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ≤
      2 * bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ := by
  unfold bhE2ECostBudgetByKindN bhE2ECostBudgetSplit
  dsimp only
  have hM_on : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hM_ro : min b.q_ro b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hT1 :
      2 ^ 10 * (min b.q_on b.q_total + qStart + qDR + 1) *
          (min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
            min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
              min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) ≤
      2 ^ 11 * (b.q_total + qStart + qDR + 1) *
          (min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
            min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
              min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (by omega))
  have hLogLe : Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) ≤ 191 := by
    have hArgLt : min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1 < 2 ^ 192 := by
      have hPow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
      have hBound : min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1 ≤
          3 * (b.q_total + qStart + qDR) + 1 := by omega
      exact lt_of_le_of_lt hBound (lt_of_lt_of_le h3q hPow)
    have hLt : Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) < 192 :=
      Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hArgLt
    omega
  clear h3q hw192
  have hMFJ : 25000 ≤ _root_.CryptoGames.LibsignalSession.maxForwardJumps := by
    unfold _root_.CryptoGames.LibsignalSession.maxForwardJumps; norm_num
  have hT2 :
      2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
          (Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 1 + 4) ≤
      2 ^ 11 * (b.q_total + qStart + qDR + 1) *
          (min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
            min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
              min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) := by
    have hL :
        2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
            (Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 1 + 4) ≤
        2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have hMid :
        2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196 ≤
        2 ^ 11 * (b.q_total + qStart + qDR + 1) * 25000 := by
      have hC : (2 : ℕ) ^ 13 * 2 * 196 ≤ 2 ^ 11 * 25000 := by norm_num
      calc 2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196
          = (2 ^ 13 * 2 * 196) * (b.q_total + qStart + qDR + 1) := by ring
        _ ≤ (2 ^ 11 * 25000) * (b.q_total + qStart + qDR + 1) := Nat.mul_le_mul_right _ hC
        _ = 2 ^ 11 * (b.q_total + qStart + qDR + 1) * 25000 := by ring
    have hRHS : 25000 ≤
        min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
          min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
          10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
            min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
          _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1 :=
      hMFJ.trans (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ ℓ) (Nat.le_add_right _ 1)))
    exact hL.trans (hMid.trans (Nat.mul_le_mul_left _ hRHS))
  have h2 : ∀ x y : ℕ, x + x + y ≤ 2 * (x + y) := fun x y => by omega
  exact (Nat.add_le_add (Nat.add_le_add hT1 hT2) le_rfl).trans (h2 _ _)

private theorem bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudget
    (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ w : ℕ)
    (hw192 : w ≤ 192)
    (h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w) :
    bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ≤
      2 * bhE2ECostBudget S b qStart qDR qInst qep ℓ := by
  unfold bhE2ECostBudgetByKindN bhE2ECostBudget
  dsimp only
  have hM_on : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hM_ro : min b.q_ro b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hId : min (min b.q_on b.q_total) S.N_id ≤ min b.q_total S.N_id :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hM_on, Nat.min_le_right _ _⟩
  have hSpk : min (min b.q_on b.q_total) S.N_spk_tot ≤ min b.q_total S.N_spk_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hM_on, Nat.min_le_right _ _⟩
  have hOpk : min (min b.q_on b.q_total) S.N_opk_tot ≤ min b.q_total S.N_opk_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hM_on, Nat.min_le_right _ _⟩
  have hSend : min (min b.q_on b.q_total) S.N_send_tot ≤ min b.q_total S.N_send_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hM_on, Nat.min_le_right _ _⟩
  have hRecv : min (min b.q_on b.q_total) S.N_recv_tot ≤ min b.q_total S.N_recv_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hM_on, Nat.min_le_right _ _⟩
  have hInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) ≤
      min qStart (min b.q_total S.N_send_tot) :=
    Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans hSend⟩
  have hT1 :
      2 ^ 10 * (min b.q_on b.q_total + qStart + qDR + 1) *
          (min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
            min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
              min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) ≤
      2 ^ 10 * (b.q_total + qStart + qDR + 1) *
          (b.q_total + min b.q_total S.N_opk_tot +
            min qStart (min b.q_total S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
              min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have hLogLe : Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) ≤ 191 := by
    have hArgLt : min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1 < 2 ^ 192 := by
      have hPow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
      have hBound : min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1 ≤
          3 * (b.q_total + qStart + qDR) + 1 := by omega
      exact lt_of_le_of_lt hBound (lt_of_lt_of_le h3q hPow)
    have hLt : Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) < 192 :=
      Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hArgLt
    omega
  clear h3q hw192
  have hMFJ : 25000 ≤ _root_.CryptoGames.LibsignalSession.maxForwardJumps := by
    unfold _root_.CryptoGames.LibsignalSession.maxForwardJumps; norm_num
  have hT2 :
      2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
          (Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 1 + 4) ≤
      2 ^ 10 * (b.q_total + qStart + qDR + 1) *
          (b.q_total + min b.q_total S.N_opk_tot +
            min qStart (min b.q_total S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
              min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) := by
    have hL :
        2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
            (Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 1 + 4) ≤
        2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have hMid :
        2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196 ≤
        2 ^ 10 * (b.q_total + qStart + qDR + 1) * 25000 := by
      have hC : (2 : ℕ) ^ 13 * 2 * 196 ≤ 2 ^ 10 * 25000 := by norm_num
      calc 2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196
          = (2 ^ 13 * 2 * 196) * (b.q_total + qStart + qDR + 1) := by ring
        _ ≤ (2 ^ 10 * 25000) * (b.q_total + qStart + qDR + 1) := Nat.mul_le_mul_right _ hC
        _ = 2 ^ 10 * (b.q_total + qStart + qDR + 1) * 25000 := by ring
    have hRHS : 25000 ≤
        b.q_total + min b.q_total S.N_opk_tot +
          min qStart (min b.q_total S.N_send_tot) + qInst + Nat.log 2 qep +
          10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
            min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) +
          _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1 :=
      hMFJ.trans (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ ℓ) (Nat.le_add_right _ 1)))
    exact hL.trans (hMid.trans (Nat.mul_le_mul_left _ hRHS))
  have hF :
      2 ^ 13 * min qStart (min (min b.q_on b.q_total) S.N_send_tot) *
          (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
            min (min b.q_on b.q_total) S.N_recv_tot + 1) ≤
      2 ^ 13 * min qStart (min b.q_total S.N_send_tot) *
          (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
            min b.q_total S.N_recv_tot + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hInst) (by omega)
  have h2 : ∀ x y : ℕ, x + x + y ≤ 2 * (x + y) := fun x y => by omega
  exact (Nat.add_le_add (Nat.add_le_add hT1 hT2) hF).trans (h2 _ _)

theorem bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetMin
    (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ w : ℕ)
    (hw192 : w ≤ 192)
    (h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w) :
    bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ≤
      2 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  unfold bhE2ECostBudgetMin
  rcases le_total (bhE2ECostBudget S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ) with hle | hle
  · rw [Nat.min_eq_left hle]
    exact bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudget S b qStart qDR qInst qep ℓ w hw192 h3q
  · rw [Nat.min_eq_right hle]
    exact bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ w hw192 h3q

/-- Split-only word & slack inequality (`c_K ≤ 2 * c ⇒ c_K ≤ 2 * c_min`): bounds
`2 * T_s + 600 * (2 * c_min + 2 * c_min) + 12 * W_exec + 64 ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min`,
allowing flat session prologues to use `T_split` directly against `modelTimeKi` / `cliTimeKi`. -/
theorem slack_words_ineq_split_scalar
    {B_orig cXF MO w nIO qTot cnt0 cnt1 c c_K c_min xPO xF T_s W_exec : ℕ}
    (hB_orig : B_orig ≤ 22000) (hcXF : cXF ≤ 2000)
    (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (hcnt0_q : cnt0 ≤ qTot) (hcnt1_q : cnt1 ≤ qTot)
    (hqMO : qTot * MO ≤ c)
    (hkMO : cnt0 * MO ≤ 2 * c_K)
    (hcK_le : c_K ≤ 2 * c)
    (hc_min : c_min = min c c_K)
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1))
    (hxF : xF = cXF * min c_K c)
    (hTS : T_s = 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hW : W_exec = cnt0 * (xPO / 64) + cnt1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64) :
    2 * T_s + 600 * (2 * c_min + 2 * c_min) + 12 * W_exec + 64 ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := by
  have hxPO_div : xPO / 64 ≤ 344 * MO + 8 * (nIO + 1) := by
    subst hxPO
    have hmul : B_orig * MO + 486 * (nIO + 1) ≤ (344 * MO + 8 * (nIO + 1)) * 64 := by
      have h1 : B_orig * MO ≤ 22000 * MO := Nat.mul_le_mul_right MO hB_orig
      linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hcnt0_xPO : cnt0 * (xPO / 64) ≤ 688 * c_min + 8 * (qTot * (nIO + 1)) := by
    have hstep : cnt0 * (xPO / 64) ≤ 344 * (cnt0 * MO) + 8 * (cnt0 * (nIO + 1)) := by
      calc cnt0 * (xPO / 64)
          ≤ cnt0 * (344 * MO + 8 * (nIO + 1)) := Nat.mul_le_mul_left cnt0 hxPO_div
        _ = 344 * (cnt0 * MO) + 8 * (cnt0 * (nIO + 1)) := by ring
    have hcnt0_nIO : cnt0 * (nIO + 1) ≤ qTot * (nIO + 1) := Nat.mul_le_mul_right _ hcnt0_q
    have hcnt0_MO : cnt0 * MO ≤ 2 * c_min := by
      rw [hc_min]
      rcases Nat.le_total c c_K with hle | hle
      · rw [Nat.min_eq_left hle]
        exact (Nat.mul_le_mul_right MO hcnt0_q).trans (hqMO.trans (by omega))
      · rw [Nat.min_eq_right hle]
        exact hkMO
    linarith
  have hro_div : (98 * nIO + 10 * w + 1600000) / 64 ≤ 2 * (nIO + 1) := by
    have hmul : 98 * nIO + 10 * w + 1600000 ≤ (2 * (nIO + 1)) * 64 := by linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hcnt1_ro : cnt1 * ((98 * nIO + 10 * w + 1600000) / 64) ≤ 2 * (qTot * (nIO + 1)) := by
    calc cnt1 * ((98 * nIO + 10 * w + 1600000) / 64)
        ≤ cnt1 * (2 * (nIO + 1)) := Nat.mul_le_mul_left cnt1 hro_div
      _ ≤ qTot * (2 * (nIO + 1)) := Nat.mul_le_mul_right _ hcnt1_q
      _ = 2 * (qTot * (nIO + 1)) := by ring
  have hxF_div : xF / 64 ≤ 32 * c_min := by
    subst hxF
    have hmin_comm : min c_K c = c_min := by rw [hc_min, Nat.min_comm]
    rw [hmin_comm]
    have hmul : cXF * c_min ≤ (32 * c_min) * 64 := by
      have h1 : cXF * c_min ≤ 2000 * c_min := Nat.mul_le_mul_right c_min hcXF
      linarith
    exact (Nat.div_le_div_right hmul).trans (by rw [Nat.mul_div_cancel _ (by decide)])
  have hW_le : W_exec ≤ 720 * c_min + 10 * ((qTot + 1) * (nIO + 1)) := by
    rw [hW]
    have h3906 : 3906 ≤ 1 * (nIO + 1) := by linarith
    have hio10 : 8 * (qTot * (nIO + 1)) + 2 * (qTot * (nIO + 1)) + 1 * (nIO + 1) ≤
        10 * ((qTot + 1) * (nIO + 1)) := by
      calc 8 * (qTot * (nIO + 1)) + 2 * (qTot * (nIO + 1)) + 1 * (nIO + 1)
          = (10 * qTot + 1) * (nIO + 1) := by ring
        _ ≤ (10 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 10 * ((qTot + 1) * (nIO + 1)) := by ring
    linarith
  have hcK_min : c_K ≤ 2 * c_min := by
    rw [hc_min]
    rcases Nat.le_total c c_K with hle | hle
    · rw [Nat.min_eq_left hle]; exact hcK_le
    · rw [Nat.min_eq_right hle]; omega
  have hRT : ramTime c_min qTot nIO =
      65536 * c_min + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hpow17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  rw [hTS, hRT, hpow17]
  linarith

private theorem guardPurePrefixRed2_queriesIn4_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {P_tag : I.Tag → Prop}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (h0 : QueriesIn P_tag Rp.init ∧ QueriesIn P_tag Rp.chDone ∧
      QueriesIn P_tag Rp.resume ∧ QueriesIn P_tag Rp.finish) :
    QueriesIn P_tag (guardPurePrefixRed2 S ℓ w Rp).init ∧
      QueriesIn P_tag (guardPurePrefixRed2 S ℓ w Rp).chDone ∧
      QueriesIn P_tag (guardPurePrefixRed2 S ℓ w Rp).resume ∧
      QueriesIn P_tag (guardPurePrefixRed2 S ℓ w Rp).finish := h0

theorem haltedPurePrefixRed2Guarded_queriesIn_isPow8Tag_for_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) :
    QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.init ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.chDone ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.resume ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.finish := by
  subst hRp'
  exact guardPurePrefixRed2_queriesIn4_w S ℓ w _
    (haltedPurePrefixRed2Sat_queriesIn_isPow8Tag S ℓ MP qep w hw0 b qStart qDR qInst k)

theorem compilePhase_compPreSaveQPC_tD_eq_w (S : Setup) {ℓ w : ℕ} (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (FB room xMax lB tD₁ tD₂ tS dst : ℕ)
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (E : ExtCode O) (EC : ExtCodeC O I) {Γ : List (Ty (atomicSig ℓ Pt))}
    {u : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ u) :
    compilePhase w E EC (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD₁ tS dst) c =
      compilePhase w E EC (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD₂ tS dst) c := rfl

theorem compilePhase_compHandlePC_tD_eq_w (S : Setup) {ℓ w : ℕ} (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (FB room xMax lB tD₁ tD₂ tS dst : ℕ)
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (E : ExtCode O) (EC : ExtCodeC O I) {Γ : List (Ty (atomicSig ℓ Pt))}
    {u : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ u) :
    compilePhase w E EC (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD₁ tS dst) c =
      compilePhase w E EC (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD₂ tS dst) c := rfl

theorem prefixWords_budgets_only_at_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt)
    (B_orig cXF : ℕ) (hB_orig_22k : B_orig ≤ 22000) (hcXF_2k : cXF ≤ 2000)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n))
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRpEq : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (MO : ℕ)
    (hMO : MO = max ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePre.cost
      ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
        MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePost.cost)
    (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (rc : RedCode2)
    (hrc : rc = guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs
      (B_orig * MO + 486 * (sessionIOBound ℓ qep n + 1))
      (B_orig * MO + 486 * (sessionIOBound ℓ qep n + 1))
      (cXF * min (bhE2ECostBudgetByKindN S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ)
        (bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
          (Finset.sup (Finset.range qStart) qs) qep ℓ)))
    (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : a₁ = phaseFuel 35 rc.pre Rp'.handlePre)
    (ha₂ : a₂ = phaseFuel 35 rc.post Rp'.handlePost)
    (hb₁ : b₁ = rc.pre.tPre + (35 * (122 * 1690) +
      (98 * sessionIOBound ℓ qep n + 10 * w + 1600000)) + rc.pre.tSuf + 1)
    (hb₂ : b₂ = rc.post.tPre + (35 * (122 * 1690) +
      (98 * sessionIOBound ℓ qep n + 10 * w + 1600000)) + rc.post.tSuf + 1) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let c_K := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let xPO := B_orig * MO + 486 * (nIO + 1)
    let xF := cXF * min c_K c
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    let T_unif_tight := 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    let T_split_tight := 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    let W_R_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64
    let qInit := Rp'.init.cost
    let qCD := Rp'.chDone.cost
    let qRes := Rp'.resume.cost
    let qFin := Rp'.finish.cost
    let qPreK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp'.handlePre.cost else min Rp'.handlePre.cost (122 * 1690)
    let qPostK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp'.handlePost.cost else min Rp'.handlePost.cost (122 * 1690)
    (35 * 245 + 2 * B_orig + cXF ≤ 65536 ∧
      Rp'.totalCost qTot ≤ 123 * c ∧
      qTot * MO ≤ c ∧
      counts 0 * MO + counts 1 * 1689 ≤ 2 * c_K ∧
      rc.pre.xMax = xPO ∧
      rc.post.xMax = xPO) ∧
    R.tPre ≤ T_unif_tight ∧
    R.tPost ≤ T_unif_tight ∧
    RAMTwoStageTotalTime R qTot T_unif_tight ∧
    RAMKindBudget2 R w nIO 2 counts T_split_tight ∧
    (2 * T_unif_tight +
      16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
        qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
      3 * modelRAMTime S ℓ qep b qStart qs nIO + 2 ^ 17 * c) ∧
    (2 * T_split_tight +
      16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
        counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
      3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO + 2 ^ 17 * c_K) ∧
    (2 * min T_unif_tight T_split_tight +
      16 * min
        (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
          qRes + qTot * max (qPostK 0) (qPostK 1) + qFin)
        (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
          counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) +
      600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min) := by
  intro nIO qDR qInst qTot counts c c_K c_min xPO xF R T_unif_tight T_split_tight W_R_exec
    qInit qCD qRes qFin qPreK qPostK
  have hw0 : 0 < w := hwPos hWin
  have hw192 : w ≤ 192 := hWin.2
  have hn268 : 268435456 ≤ nIO := two_pow_28_val_le_sessionIOBound_w ℓ qep n
  obtain ⟨hovEnd, hovPre, hovPost, hovMax⟩ := guardedRC2Of_phaseOverhead_bounds_w S ℓ MP_args qep
    w n hWin Rp' twoOps qcs xPO xPO xF nIO rfl rc hrc
  have hCostL_U : Rp'.totalCost qTot ≤ 123 * c := by
    rw [hRpEq]
    exact haltedPurePrefixRed2Guarded_totalCost_le S ℓ MP_args qep w hw0 b qStart qs hk
  have hCostO_U :=
    redsHalted_prefixRed_totalCost_le_min (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
      MP_args.sp.decT MP_args.sp.encT b qStart qs k
  dsimp only at hCostO_U
  have hqMO : qTot * MO ≤ c := by
    rw [hMO]
    exact (Nat.le_add_right _ _).trans ((red2_totalCost_bounds_w _ qTot).1.trans hCostO_U)
  obtain ⟨hBK_u, hBK_s, hB_65k⟩ := budget_tight_of_22k hB_orig_22k hcXF_2k
  have hover_u := hover_unif_scalar_w hovEnd hovMax
    (Nat.mul_le_mul_left cXF (Nat.min_le_right _ _)) rfl hqMO
  have hTotTime : RAMTwoStageTotalTime R qTot T_unif_tight :=
    withKindFuels2_totalTime_tight_w w E EC Rp' rc [a₁, b₁] [a₂, b₂]
      hCostL_U hover_u hBK_u rfl
  have hq1 : 1 ≤ qTot := qStart_pos_qTot_w b qStart qDR hk
  obtain ⟨hPreLe, hPostLe⟩ := handlerFuels_le_of_totalTime hTotTime hq1
  obtain ⟨htPreP, htSufP, hxMaxP, htPreO, htSufO, hxMaxO⟩ :=
    guardedRC2Of_tPre_tSuf_xMax_w S ℓ MP_args qep w n hWin Rp' twoOps qcs xPO xPO xF nIO rfl rc hrc
  have hb_ro : max b₁ b₂ ≤ 35 * (122 * 1690) + B_orig * 1689 + 267 * (nIO + 1) :=
    hb_ro_scalar_w hw192 hn268 htPreP htSufP htPreO htSufO hb₁ hb₂
  have ha_on : max a₁ a₂ ≤ 35 * max Rp'.handlePre.cost Rp'.handlePost.cost +
      B_orig * MO + 651 * (nIO + 1) :=
    ha_on_scalar_w (ha₁.trans (phaseFuel35_eq_add_overhead_w rc.pre Rp'.handlePre))
      (ha₂.trans (phaseFuel35_eq_add_overhead_w rc.post Rp'.handlePost)) hovPre hovPost rfl
  have hXF_k : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin ≤ cXF * c_K + (nIO + 1) :=
    hXF_k_scalar_w hovEnd (Nat.mul_le_mul_left cXF (Nat.min_le_left _ _))
  have hXF_sc : nIO + 1 ≤ 1 * ((qTot + 1) * (nIO + 1)) + 0 := hXF_sc_scalar_w qTot nIO
  have hCostO_full := redsHalted_prefixRed_unlifted_costs_le (Pt := Pt) S ℓ MP_args.P
    MP_args.sp.C MP_args.sp.K qep MP_args.sp.decT MP_args.sp.encT b qStart qs hk
  have hCostO_K : counts 0 * MO + counts 1 * 1689 ≤ 2 * c_K := by
    rw [hMO]; exact (Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hCostO_full
  have hCostK_L : (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      counts 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + counts 1 * (122 * 1690) ≤
      245 * c_K :=
    haltedPurePrefixRed2Guarded_perKind_cost_le_for_w S ℓ MP_args qep w hw0 b qStart qs hk
      Rp' hRpEq
  obtain ⟨hcnt0_q, hcnt1_q⟩ := cnt_le_qTot_w b qStart qDR
  have hKB2 : RAMKindBudget2 R w nIO 2 counts T_split_tight :=
    ramKindBudget2_tight_of_costs S ℓ MP_args B_orig cXF qep w n hWin b qStart qs Rp'
      MO hCostK_L hCostO_K E EC rc a₁ b₁ a₂ b₂ hBK_s hXF_k ha_on hb_ro hXF_sc le_rfl le_rfl
      (by decide) (by decide) rfl
  have hqPre0 : qPreK 0 ≤ Rp'.handlePre.cost := le_rfl
  have hqPost0 : qPostK 0 ≤ Rp'.handlePost.cost := le_rfl
  have hqPre1 : qPreK 1 ≤ min Rp'.handlePre.cost (122 * 1690) := le_rfl
  have hqPost1 : qPostK 1 ≤ min Rp'.handlePost.cost (122 * 1690) := le_rfl
  obtain ⟨hQu_le, hQs_le, h3Unif, h3Split⟩ :=
    hQu_hQs_h3_scalar_w
      (T_u := T_unif_tight) (T_s := T_split_tight)
      (M_u := modelRAMTime S ℓ qep b qStart qs nIO)
      (M_s := modelRAMTimeByKind S ℓ qep b qStart qs nIO)
      rfl rfl rfl rfl hCostL_U (red2_totalCost_bounds_w Rp' qTot).2
      (Nat.mul_le_mul_left qTot
        ((max_le hqPre0 (hqPre1.trans (Nat.min_le_left _ _))).trans (Nat.le_max_left _ _)))
      (Nat.mul_le_mul_left qTot
        ((max_le hqPost0 (hqPost1.trans (Nat.min_le_left _ _))).trans (Nat.le_max_right _ _)))
      hCostK_L
      (Nat.mul_le_mul_left (counts 0)
        (max_le (hqPre0.trans (Nat.le_max_left _ _)) (hqPost0.trans (Nat.le_max_right _ _))))
      (Nat.mul_le_mul_left (counts 1)
        (max_le (hqPre1.trans (Nat.min_le_right _ _)) (hqPost1.trans (Nat.min_le_right _ _))))
  have hSlack4 := slack_words_ineq_scalar hB_orig_22k hcXF_2k hw192 hn268 hcnt0_q hcnt1_q hqMO
    ((Nat.le_add_right _ _).trans hCostO_K) rfl rfl rfl rfl rfl hQu_le hQs_le rfl
  exact ⟨⟨hB_65k, hCostL_U, hqMO, hCostO_K, hxMaxP, hxMaxO⟩,
    hPreLe, hPostLe, hTotTime, hKB2, h3Unif, h3Split, hSlack4⟩


end ChainAssembly

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsProps
