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
# Additive `#67 COMP-SESS-1` 6-Phase Touched Bounds (`HaltedPrefixWordsTouched`)

**Not trusted.** Proves `prefixWords_touched6_at_w` (split from `HaltedPrefixWordsChain` for fast
compilation).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsTouched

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

theorem prefixWords_touched6_at_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt)
    (qep w n nAns nIO qTot S_R xPO xF Δ Δ_tch : ℕ)
    (hWin : RAMWordWindow w) (hnIO : nIO = sessionIOBound ℓ qep n) (hnAns_le : nAns ≤ nIO)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (htwoOps : twoOps = compTwoOpsInst ℓ Pt w hWin)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hqcs : qcs = prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp')
    (hAct : RedQueriesIn2 e2eActiveTag Rp')
    (E : ExtCode (atomicPureOps ℓ Pt))
    (hE : E = compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (O := atomicPureOps ℓ Pt)
      (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc)
    (rc : RedCode2)
    (hrc : rc = guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xPO xPO xF)
    (hLay :
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp'.init) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp'.handlePre) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp'.chDone) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 4 (compReq E EC Rp'.resume) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp'.handlePost) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp'.finish))
    (Reach1 Reach2 : ℕ → Rp'.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp'.π.denote → Rp'.σ.denote → Prop)
    (XI : Env [.unit] → ℕ)
    (XS₁ : Env [Rp'.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (XC : Env [Rp'.σ, .bool] → ℕ)
    (XR : Env [Rp'.σ, Rp'.π, .bool] → ℕ)
    (XS₂ : Env [Rp'.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (XF : Env [Rp'.σ, .bool, .bool] → ℕ)
    (hXB : CompXB qcs.A E EC Rp'.init XI ∧ CompXB qcs.A E EC Rp'.handlePre XS₁ ∧
      CompXB qcs.A E EC Rp'.chDone XC ∧ CompXB qcs.A E EC Rp'.resume XR ∧
      CompXB qcs.A E EC Rp'.handlePost XS₂ ∧ CompXB qcs.A E EC Rp'.finish XF)
    (hfFits :
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.init (.cons () .nil) ∧
      (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.handlePre
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) ∧
      (∀ m s bOut, m ≤ qTot → Reach1 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.chDone (.cons s (.cons bOut .nil))) ∧
      (∀ t pv s (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.resume
          (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.handlePost
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) ∧
      (∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.finish
          (.cons s (.cons bOut (.cons y .nil)))))
    (hInOK : ∀ {bs : List Bool}, bs.length ≤ nIO → InOK w (compNatHB nIO) bs)
    (hFitsSR : Fits w S_R)
    (hHB_le : compNatHB nIO ≤ S_R)
    (hDeltaLe : Δ ≤ Δ_tch)
    (hDelta_tch_eq : Δ_tch = bhQueryTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost +
      xPO + 1000000)
    (hDeltaI_tch : compNatTDI w + (35 * Rp'.init.cost + XI (.cons () .nil)) ≤ Δ_tch)
    (hDeltaC : compNatTDC w + (35 * Rp'.chDone.cost + 250000) ≤ Δ)
    (hDeltaR : compNatTDR w + (35 * Rp'.resume.cost + 0) ≤ Δ)
    (hXC_le : ∀ s bOut, XC (.cons s (.cons bOut .nil)) ≤ 250000)
    (hXR_0 : ∀ s pv y, XR (.cons s (.cons pv (.cons y .nil))) ≤ 0)
    (hFinX_rp : ∀ m s bOut y, m ≤ qTot → Reach2 m s →
      XF (.cons s (.cons bOut (.cons y .nil))) ≤ xF)
    (hXS1_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      XS₁ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ xPO)
    (hXS2_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      XS₂ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ xPO)
    (hB_bounds :
      let HB := compNatHB nIO
      Hmax HB Δ_tch (2 * qTot + 1) + compNatTSI ≤ S_R ∧
      Hmax HB Δ_tch (qTot + qTot + 1) + compNatTSC ≤ S_R ∧
      Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSR ≤ S_R ∧
      Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSP nIO ≤ S_R ∧
      Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSO nIO ≤ S_R ∧
      HB + (qTot + qTot + 2) * Δ + (compNatTDF w + (35 * Rp'.finish.cost + xF)) + compNatTSF ≤ S_R)
    (hPreAnsA : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      ∀ r s', .inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) qcs.A
        (wireEval Rp'.handlePre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) ∧
        BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r))
    (hResSerA : ∀ t pv s (y : Bool), PausedT t → ReachP t pv s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) qcs.A
        (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤
        guardedTSR)
    (hPostSerA : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) qcs.A
        (wireEval Rp'.handlePost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤
        guardedTSO nIO)
    (hb_len_fn : ∀ bOut : Bool, ((prefixWire S ℓ Pt).cAOut.encode bOut).length ≤ nIO)
    (hy_len_fn : ∀ y : Bool, ((prefixWire S ℓ Pt).cIn₂.encode y).length ≤ nIO)
    (hby_len_fn : ∀ bOut y : Bool,
      ((prefixWire S ℓ Pt).cAOut.encode bOut ++ (prefixWire S ℓ Pt).cIn₂.encode y).length ≤ nIO) :
    let hw0 := hwPos hWin
    let ws := prefixWire S ℓ Pt
    let HB := compNatHB nIO
    let FB := compNatFB nIO
    let Inv1 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop :=
      Inv1N w (aEnc ℓ Pt) HB Δ qTot qTot Rp'.σ
    let Inv2 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop :=
      Inv2N w (aEnc ℓ Pt) HB Δ qTot qTot Rp'.σ
    let InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp'.π.denote → Rp'.σ.denote → Prop :=
      fun t => InvPQT S ℓ w FB HB Δ qTot qTot Pt Rp'.π Rp'.σ t
    let P_wire := prefixLiftWireShortAns ℓ Pt MP_args w hw0 nAns
    (∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P_wire
        (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
          (compilePhase w E EC rc.init Rp'.init)
          fuel (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ())) →
      ∀ a ∈ c_end.touched, a < S_R) ∧
    (∀ m snap s t, m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      (ws.game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.pre Rp'.handlePre) fuel snap (ws.game.encQ t)) →
        ∀ a ∈ c_end.touched, a < S_R) ∧
    (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
      (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.cd Rp'.chDone) fuel snap (ws.cAOut.encode bOut)) →
        ∀ a ∈ c_end.touched, a < S_R) ∧
    (∀ snap pv s t x₂, PausedT t → (ws.game.encQ t).length ≤ nIO →
      InvP t snap pv s → ReachP t pv s → (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.res Rp'.resume) fuel snap (ws.cIn₂.encode x₂)) →
        ∀ a ∈ c_end.touched, a < S_R) ∧
    (∀ m snap s t, m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      (ws.game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.post Rp'.handlePost) fuel snap (ws.game.encQ t)) →
        ∀ a ∈ c_end.touched, a < S_R) ∧
    (∀ m snap s bOut x₂, m ≤ qTot → Inv2 m snap s → Reach2 m s →
      (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.fin Rp'.finish) fuel snap
            (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂)) →
        ∀ a ∈ c_end.touched, a < S_R) := by
  subst hnIO htwoOps hqcs hE hEC hrc
  intro hw0 ws HB FB Inv1 Inv2 InvP P_wire
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
  let hw4 : 4 ≤ w := hwFour hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
    (prefixSampCode ℓ Pt MP_args w hw0) qcs.qc
  let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xPO xPO xF
  obtain ⟨hXBI, hXBP, hXBC, hXBR, hXBO, hXBF⟩ := hXB
  obtain ⟨hfI, hfP_w, hfC, hfR, hfO_w, hfF⟩ := hfFits
  obtain ⟨hB_i, hB_c, hB_r, hB_p, hB_o, hFin_le⟩ := hB_bounds
  have hTwoOKT := extraTblOfTwoOps_twoUncoveredInlineOps97_OKT ℓ Pt hWin 35
  have hE_okT := compFullEMF_twoOps_extOKOnT_cap_aEnc (B := 35) ℓ Pt hw64 (by decide)
    RAMMacros.none twoOps hTwoOKT
  have hEC_okT := prefixLiftExtCodeC_extOKCHaltOn (nAns := nAns)
    (nIO := sessionIOBound ℓ qep n) MP_args hWin RAMMacros.none E hLaw hPtWidth hnAns_le
  have hw35 : 23 * w + 30 ≤ 128 * 35 := twentyThree_w_add_30_le_w hw192
  have hgI := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBI hOps.1 hAct.init
  have hgP := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBP hOps.2.1
    hAct.handlePre
  have hgC := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBC hOps.2.2.1
    hAct.chDone
  have hgR := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBR hOps.2.2.2.1
    hAct.resume
  have hgO := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBO hOps.2.2.2.2.1
    hAct.handlePost
  have hgF := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBF hOps.2.2.2.2.2
    hAct.finish
  have hTSP_37250 : 37250 ≤ guardedTSP (sessionIOBound ℓ qep n) := tsp_ge_37250_w _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fuel out c_end hmem
    have hfI_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.init (.cons () .nil) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfI
    have hDS := compInit_dsInit_touched
      (I := prefixLiftIface ℓ Pt MP_args w hw0) (σ := Rp'.σ) hw0 RAMMacros.none FB HB 3
      (compReq E EC Rp'.init) Δ_tch (2 * qTot + 1) 0 (compLen E EC Rp'.init)
      (35 * Rp'.init.cost + XI (.cons () .nil)) (compNatTDI w) compNatTSI S_R
      (compileComp w E EC Rp'.init rc.init.offs rc.init.dst rc.init.pre.length)
      (hgI.1 _ _ _) ws.cIn₁ ws.cAIn rfl rfl ⟨hw0, fits_mono_w hFitsSR hB_i⟩ hLay.1
      hDeltaI_tch le_rfl (by decide) hB_i
    exact hDS.phaseProg_touched_where P_wire hgI le_rfl fuel hfI_a
      (emptySnap_touched_lt (r := numRegs) S_R)
      (packBits_len_add_one_le_sR_w hw0 hHB_le (show (ws.cIn₁.encode ()).length ≤ sessionIOBound ℓ qep n by
        change ([] : List Bool).length ≤ sessionIOBound ℓ qep n; exact Nat.zero_le _)) hmem
  · intro m snap s t hm hI1 hR1 hlen hsnap fuel out c_end hmem
    let pcP_tch := compPreSaveQPC S ℓ w Pt hw4 FB (compReq E EC Rp'.handlePre) xPO
      (compLen E EC Rp'.handlePre) (bhQueryTD w (sessionIOBound ℓ qep n))
      (guardedTSP (sessionIOBound ℓ qep n)) 3
    have hrcP_eq : rc.pre = compPreSaveQPC S ℓ w Pt hw4 FB (compReq E EC Rp'.handlePre) xPO
        (compLen E EC Rp'.handlePre) (guardedTDS w (sessionIOBound ℓ qep n))
        (guardedTSP (sessionIOBound ℓ qep n)) 3 := rfl
    have hprog_p : compilePhase w E EC rc.pre Rp'.handlePre =
        compilePhase w E EC pcP_tch Rp'.handlePre :=
      (congrArg (fun pc => compilePhase w E EC pc Rp'.handlePre) hrcP_eq).trans
        (compilePhase_compPreSaveQPC_tD_eq_w S Pt hw4 FB (compReq E EC Rp'.handlePre) xPO
          (compLen E EC Rp'.handlePre) (guardedTDS w (sessionIOBound ℓ qep n))
          (bhQueryTD w (sessionIOBound ℓ qep n)) (guardedTSP (sessionIOBound ℓ qep n)) 3
          E EC Rp'.handlePre)
    have hmem' : some (out, c_end) ∈ supportWhere P_wire
        (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
          (compilePhase w E EC pcP_tch Rp'.handlePre) fuel snap (ws.game.encQ t)) := by
      rwa [← hprog_p]
    have hfP_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.handlePre
        (.cons s (.cons (Cd.qenc t) .nil)) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfP_w m t s hlen hm hR1
    have hDS := compPreSaveQ_dsPre_touched hw4 RAMMacros.none qcs.A Rp' ws.cCh rfl FB HB 3
      (compReq E EC Rp'.handlePre) Δ_tch qTot qTot xPO (compLen E EC Rp'.handlePre)
      (35 * Rp'.handlePre.cost + XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
      (bhQueryTD w (sessionIOBound ℓ qep n)) (guardedTSP (sessionIOBound ℓ qep n)) S_R
      (compileComp w E EC Rp'.handlePre pcP_tch.offs pcP_tch.dst pcP_tch.pre.length)
      (hgP.1 _ _ _) hm
      (fun r s' hr => preSum_inl_time_le_guardedTSP_w t r (hPreAnsA m t s hlen hm hR1 r s' hr).1)
      hTSP_37250 ⟨hw0, fits_mono_w hFitsSR hB_p⟩ hLay.2.1 (by decide)
      (delta_handler_le_w le_rfl (le_max_left Rp'.handlePre.cost Rp'.handlePost.cost)
        (hXS1_le m t s hlen hm hR1) hDelta_tch_eq)
      (InvN_mono_Δ hDeltaLe hI1)
      (hInOK hlen) (bhQueryTD_mono_w hlen) hB_p
    exact hDS.phaseProg_touched_where P_wire hgP le_rfl fuel hfP_a hsnap
      (packBits_len_add_one_le_sR_w hw0 hHB_le hlen) hmem'
  · intro m snap s bOut hm hI1 hR1 hsnap fuel out c_end hmem
    have hfC_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.chDone (.cons s (.cons bOut .nil)) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfC m s bOut hm hR1
    have hb_len := hb_len_fn bOut
    have hDeltaC_tch : compNatTDC w +
        (35 * Rp'.chDone.cost + XC (.cons s (.cons bOut .nil))) ≤ Δ_tch :=
      (Nat.add_le_add_left (Nat.add_le_add_left (hXC_le s bOut) _) _).trans
        (hDeltaC.trans hDeltaLe)
    have hDS := compCd_dsCD_touched hw0 RAMMacros.none qcs.A FB HB 3 (compReq E EC Rp'.chDone)
      Δ_tch qTot qTot 250000 (compLen E EC Rp'.chDone)
      (35 * Rp'.chDone.cost + XC (.cons s (.cons bOut .nil))) (compNatTDC w) compNatTSC S_R
      (compileComp w E EC Rp'.chDone rc.cd.offs rc.cd.dst rc.cd.pre.length)
      (hgC.1 _ _ _) Rp'.chDone ws.cAOut ws.cCh rfl rfl hm ⟨hw0, fits_mono_w hFitsSR hB_c⟩
      hLay.2.2.1 hDeltaC_tch le_rfl (by decide)
      (InvN_mono_Δ hDeltaLe hI1) (hInOK hb_len) hB_c
    exact hDS.phaseProg_touched_where P_wire hgC le_rfl fuel hfC_a hsnap
      (packBits_len_add_one_le_sR_w hw0 hHB_le hb_len) hmem
  · intro snap pv s t x₂ hpause hlen hIP hRP hsnap fuel out c_end hmem
    have hfR_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.resume
        (.cons s (.cons pv (.cons x₂ .nil))) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfR t pv s x₂ hpause hlen hRP
    have hx_len := hy_len_fn x₂
    have hDeltaR_tch : compNatTDR w +
        (35 * Rp'.resume.cost + XR (.cons s (.cons pv (.cons x₂ .nil)))) ≤ Δ_tch :=
      (Nat.add_le_add_left (Nat.add_le_add_left (hXR_0 s pv x₂) _) _).trans
        (hDeltaR.trans hDeltaLe)
    have hDS := compResPair_dsRes_touched hw0 RAMMacros.none qcs.A FB HB 4
      (compReq E EC Rp'.resume) Δ_tch qTot qTot 0 (compLen E EC Rp'.resume)
      (35 * Rp'.resume.cost + XR (.cons s (.cons pv (.cons x₂ .nil))))
      (compNatTDR w) guardedTSR S_R
      (compileComp w E EC Rp'.resume rc.res.offs rc.res.dst rc.res.pre.length)
      (hgR.1 _ _ _) Rp'.resume ws.cIn₂ rfl
      (hResSerA t pv s x₂ hpause hRP) ⟨hw0, fits_mono_w hFitsSR hB_r⟩ hLay.2.2.2.1 (by decide)
      hDeltaR_tch le_rfl (InvPQT_mono_Δ hDeltaLe hIP)
      (hInOK hx_len) hB_r
    exact hDS.phaseProg_touched_where P_wire hgR le_rfl fuel hfR_a hsnap
      (packBits_len_add_one_le_sR_w hw0 hHB_le hx_len) hmem
  · intro m snap s t hm hI2 hR2 hlen hsnap fuel out c_end hmem
    let pcO_tch := compHandlePC S ℓ w Pt hw4 FB (compReq E EC Rp'.handlePost) xPO
      (compLen E EC Rp'.handlePost) (bhQueryTD w (sessionIOBound ℓ qep n))
      (guardedTSO (sessionIOBound ℓ qep n)) 3
    have hrcO_eq : rc.post = compHandlePC S ℓ w Pt hw4 FB (compReq E EC Rp'.handlePost) xPO
        (compLen E EC Rp'.handlePost) (guardedTDS w (sessionIOBound ℓ qep n))
        (guardedTSO (sessionIOBound ℓ qep n)) 3 := rfl
    have hprog_o : compilePhase w E EC rc.post Rp'.handlePost =
        compilePhase w E EC pcO_tch Rp'.handlePost :=
      (congrArg (fun pc => compilePhase w E EC pc Rp'.handlePost) hrcO_eq).trans
        (compilePhase_compHandlePC_tD_eq_w S Pt hw4 FB (compReq E EC Rp'.handlePost) xPO
          (compLen E EC Rp'.handlePost) (guardedTDS w (sessionIOBound ℓ qep n))
          (bhQueryTD w (sessionIOBound ℓ qep n)) (guardedTSO (sessionIOBound ℓ qep n)) 3
          E EC Rp'.handlePost)
    have hmem' : some (out, c_end) ∈ supportWhere P_wire
        (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP_args w hw0)) w RAMMacros.none
          (compilePhase w E EC pcO_tch Rp'.handlePost) fuel snap (ws.game.encQ t)) := by
      rwa [← hprog_o]
    have hfO_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.handlePost
        (.cons s (.cons (Cd.qenc t) .nil)) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfO_w m t s hlen hm hR2
    have hDS := compHandle_dsPost_touched hw4 RAMMacros.none qcs.A FB HB 3
      (compReq E EC Rp'.handlePost) Δ_tch qTot qTot xPO (compLen E EC Rp'.handlePost)
      (35 * Rp'.handlePost.cost + XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
      (bhQueryTD w (sessionIOBound ℓ qep n)) (guardedTSO (sessionIOBound ℓ qep n)) S_R
      (compileComp w E EC Rp'.handlePost pcO_tch.offs pcO_tch.dst pcO_tch.pre.length)
      (hgO.1 _ _ _) Rp'.handlePost hm (hPostSerA m t s hlen hm hR2)
      ⟨hw0, fits_mono_w hFitsSR hB_o⟩ hLay.2.2.2.2.1
      (delta_handler_le_w le_rfl (le_max_right Rp'.handlePre.cost Rp'.handlePost.cost)
        (hXS2_le m t s hlen hm hR2) hDelta_tch_eq)
      (InvN_mono_Δ hDeltaLe hI2) (hInOK hlen) (bhQueryTD_mono_w hlen) hB_o
    exact hDS.phaseProg_touched_where P_wire hgO le_rfl fuel hfO_a hsnap
      (packBits_len_add_one_le_sR_w hw0 hHB_le hlen) hmem'
  · intro m snap s bOut x₂ hm hI2 hR2 hsnap fuel out c_end hmem
    have hB_f := fin_sR_le_of_xF_w (hFinX_rp m s bOut x₂ hm hR2) hFin_le
    have hfF_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.finish
        (.cons s (.cons bOut (.cons x₂ .nil))) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hfF m s bOut x₂ hm hR2
    have hby_len := hby_len_fn bOut x₂
    have hDS := compFin2_dsFin_touched_add hw0 RAMMacros.none qcs.A FB HB 3
      (compReq E EC Rp'.finish) Δ qTot qTot xF (compLen E EC Rp'.finish)
      (35 * Rp'.finish.cost + XF (.cons s (.cons bOut (.cons x₂ .nil))))
      (compNatTDF w) compNatTSF S_R
      (compileComp w E EC Rp'.finish rc.fin.offs rc.fin.dst rc.fin.pre.length)
      (hgF.1 _ _ _) Rp'.finish ws.cAOut ws.cIn₂ ws.cOut rfl rfl rfl hm
      (fits_mono_w hFitsSR hB_f) hLay.2.2.2.2.2 (by decide) le_rfl (by decide) hI2
      (hInOK hby_len) hB_f
    exact hDS.phaseProg_touched_where P_wire hgF le_rfl fuel hfF_a hsnap
      (packBits_len_add_one_le_sR_w hw0 hHB_le hby_len) hmem


end ChainAssembly

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsTouched
