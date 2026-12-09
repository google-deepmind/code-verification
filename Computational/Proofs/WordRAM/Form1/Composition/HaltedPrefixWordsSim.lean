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
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import Hmax, InvN in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import reSampR2 in public signatures
public import Computational.Proofs.WordRAM.Compile.Simulation -- proof-setup: allow-public-import liftImpl in public signatures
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
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt -- proof-setup: allow-public-import prefixStage2QDom in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit -- proof-setup: allow-public-import PausedT in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD -- proof-setup: allow-public-import PrefixExecSigmaTy, bhQueryTightTD in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst -- proof-setup: allow-public-import prefixLiftQueryCodecSpecInst in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1 -- proof-setup: allow-public-import hwPos in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import e2eSessionReSampFn, prefixLiftIface, prefixSampCode in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import MPrimSessHonest, RAMStage1ChainHaltsOrAbortByKind, RAMStage1ChainHonestRespPred, SessHonestAns in public signatures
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
import Computational.Proofs.WordRAM.Compile.CompCompileOn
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
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Spec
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
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.Composition.PrefixChainWords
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
# Additive `#67 COMP-SESS-1` Word-Slack Simulation & Scalar Budget Lemmas (`HaltedPrefixWordsSim`)

**Not trusted.** Local compiler/phase simulation helpers (`PrefixRed2SimHyp`, `PrefixRed2HaltHyp`,
`guarded_chain_honest_kernels_of_red2_memOK_w`), scalar resource/slack inequalities, and guarded
`Rp'` cost/projection wrappers consumed by `HaltedPrefixWordsChain` and `HaltedPrefixWordsClose`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsSim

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

section SimHelpers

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

/-! ### §4b. Local Compiler/Phase Helpers, `PrefixChainWithin`, & `compiledHaltedPrefixWordsForNative_of_trackA` -/

theorem fits_mono_w {w a b : ℕ} (hf : Fits w b) (h : a ≤ b) : Fits w a :=
  lt_of_le_of_lt h hf

theorem desSerOK_mono_w {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {pc : PhaseCode}
    {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S₀)} {t : Ty S₀} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (hImp : ∀ pr b, Rel₁ pr b → Rel₂ pr b)
    (h : DesSerOK I w M enc pc p lB tB snap bs t ρ m Rel₁) :
    DesSerOK I w M enc pc p lB tB snap bs t ρ m Rel₂ := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6,
    fun tm htm v c' hpc hfd =>
      let ⟨p1, p2, p3, p4⟩ := h7 tm htm v c' hpc hfd
      ⟨p1, p2, p3, hImp _ _ p4⟩⟩

theorem post_of_stepAt_evalRAMPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hSt : RAMPhaseHaltsStepAt spec w p T Q S ansW memOK post snap bs)
    {pr : List Bool × RAMSnapshot r}
    (hpr : pr ∈ supportAnsAt (spec := spec) ansW
      (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs)) :
    memOK pr.2.touched ∧ post pr.1 pr.2 := by
  have hAt := ramPhaseHaltsAt_of_stepAt hSt
  rw [supportAnsAt_eq_supportWhere] at hpr
  unfold evalRAMPhase at hpr
  obtain ⟨o, ho, hpr_o⟩ := (mem_supportWhere_bind _).1 hpr
  rw [← supportAnsAt_eq_supportWhere] at ho
  obtain ⟨out, c, rfl, -, -, -, hpost⟩ := hAt o ho
  simp only [supportWhere_pure, Set.mem_singleton_iff] at hpr_o
  subst hpr_o
  exact hpost

private theorem upd4_apply_w (m : ℕ → ℕ) (a b c d hp : ℕ) :
    let m' := Function.update
      (Function.update (Function.update (Function.update m hp a) (hp + 1) b) (hp + 2) c) (hp + 3) d
    m' hp = a ∧ m' (hp + 1) = b ∧ m' (hp + 2) = c ∧ m' (hp + 3) = d ∧
    ∀ z, z < hp → m' z = m z := by
  refine ⟨?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private theorem encode_prefixCtx_length_w (ctx : PrefixCtx) :
    (BitCodec.encode ctx).length = 768 := by
  have hBV : ∀ {m : ℕ} (v : BitVec m), (BitCodec.encode v).length = m := fun v => by
    simp [BitCodec.encode]
  have hIK : ∀ (ik : _root_.CryptoGames.LibsignalSession.IdentityKey),
      (BitCodec.encode ik).length = 256 := fun ik => by
    have hL : (ik.1.1.toList.flatMap BitCodec.encode).length = 8 * ik.1.1.toList.length := by
      have go : ∀ (xs : List (BitVec 8)), (xs.flatMap BitCodec.encode).length = 8 * xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih => rw [List.flatMap_cons, List.length_append, hBV x, ih, List.length_cons]; omega
      exact go ik.1.1.toList
    change (ik.1.1.toList.flatMap BitCodec.encode).length = 256
    rw [hL]; exact congrArg (8 * ·) ik.1.1.2
  rcases ctx with ⟨idA, idB, s⟩
  change (BitCodec.encode idA ++ (BitCodec.encode idB ++ BitCodec.encode s)).length = 768
  rw [List.length_append, List.length_append, hIK idA, hIK idB, hBV s]

theorem compPreSaveQ_dsPre_tight_strong_w {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {t : (BhG S ℓ).Domain} {m : ℕ} (hm : m < q₁) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hInl : ∀ r s',
      .inl (r, s') ∈ gsupp I A (wireEval R.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
        (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤ tS ∧
        respOK t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r))
    (hInr : ∀ ctx pv s',
      .inr (ctx, pv, s') ∈ gsupp I A (wireEval R.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      PausedT₀ t)
    (htSR : 37250 ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst3 : 3 ≤ dst)
    (hΔ : tD + tB ≤ Δ)
    (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ (m + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTightTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (@sEnc (atomicSig ℓ Pt) _) A
      (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) R.handlePre
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : ((e2eTargetGameCodecSat S ℓ Pt w).R.denote × R.σ.denote) ⊕
                (PrefixCtx × R.π.denote × R.σ.denote)) =>
        match o with
        | .inl (v, s') =>
            ∃ resp, p.1 = false :: resp ∧
              resp = @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t)
                ((bhGame S ℓ).decR t resp) ∧
              (bhGame S ℓ).decR t resp = (e2eTargetGameCodecSat S ℓ Pt w).rdec t v ∧
              respOK t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v) ∧
              Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ m p.2 s'
        | .inr (c, pv, s') =>
            PausedT₀ t ∧ ∃ chBits, p.1 = true :: chBits ∧
              chBits.length = 768 ∧
              (prefixWire S ℓ Pt).cCh.decode chBits = some (c, []) ∧
              (prefixWire S ℓ Pt).cCh.decodeOut chBits = c ∧
              InvPQT S ℓ w FB HB Δ q₁ q₂ Pt R.π R.σ t p.2 pv s') := by
  rw [sEnc_eq_aEnc ℓ Pt]
  have hw0 : 0 < w := by omega
  set pc := compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t with hbsDef
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨-, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ (q₁ + q₂ + 1) with hHm
  have hk1 : (q₁ + q₂ + 1 - (m + 1 + q₂ + 1) + 1) * Δ + Δ ≤
      (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ ≤ (q₁ + q₂ + 1 + 2) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hkP : (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ ≤ (q₁ + q₂ + 1 - (q₂ + 1) + 1) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (q₁ + q₂ + 1 + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono_w hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono_w hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono_w hWH (by omega)
  have h0 : BlockAt P 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++
      (stStoreCode FB ++ (body ++ (preQLoadSaveCode dst ++
        (natSerSufS 4 (compPreSumSer S ℓ w Pt) (bhQueryDesLen + 5 + lB + 25) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compPreSaveQPC, List.append_assoc]
    exact blockAt_whole _
  let InSingle : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop :=
    fun bs' q' => bs' = bs ∧ q' = (e2eTargetGameCodecSat S ℓ Pt w).qenc t
  have hDes := bhQueryDes_desOK_tight (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0
    HB tD InSingle (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  have hIn : InSingle bs ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) := ⟨rfl, rfl⟩
  let SumT := Ty.sum
    (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R)
    (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
  let PserS : SumT.denote → Prop := fun u =>
    match u with
    | .inl (q, r) => q = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
        4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inl (q, r)) + 5) ≤ tS
    | .inr _ => True
  have htS_all : ∀ u, PserS u → 4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time u + 5) ≤ tS := by
    rintro (⟨q, r⟩ | ⟨q, ctx⟩) hu
    · exact hu.2
    · exact le_trans (compPreSumSer_inr_tS_le S ℓ w Pt q ctx) htSR
  refine desSerOKG_of_V (natDesSerOK_haltVS hw0 M (aEnc ℓ Pt) pc body lB tB bhQueryDesLen 4 3 HB Hm
    tD tS (bhQueryDesCode S ℓ w Pt hw4 0) (compPreSumSer S ℓ w Pt) (stStoreCode FB)
    (preQLoadSaveCode dst) HB (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB rfl rfl rfl rfl
    (by simp [hpcDef, compPreSaveQPC, stStoreCode])
    (by simp [hpcDef, compPreSaveQPC, preQLoadSaveCode]) _ hDes PserS
    (fun bs' u => bs' = (compPreSumSer S ℓ w Pt).bits u) htS_all (fun _ _ => rfl) snap bs _
    hload _ hIn hDpre _
    (t := .sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R R.σ)
               (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod R.π R.σ)))
    id _ _ ?_)
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    desStore_facts w (aEnc ℓ Pt) FB HB tD (e2eTargetGameCodecSat S ℓ Pt w).Q
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8
  rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD with hc1
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := by
    intro a ha1 ha2
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem R.σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w (aEnc ℓ Pt) hagree (by omega) R.σ s _ hinv3
  have e1 : c1.data.regs regFp = FB := f1
  have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
  refine ⟨stStoreCode_safe w FB cD (fits_mono_w hFm (by omega)), ?_, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) [0, 1] ∧
      (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    rw [e1, e2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono_w hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ R.σ s _ hs,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ _ _ _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  · intro v c' hv hG
    obtain ⟨d1, d2, d3, d4, d5⟩ := hv
    simp only [e1, e2, hpcDef, compPreSaveQPC] at d1 d2 d3 d4 d5
    obtain ⟨g1, g2, g3, -, g5⟩ := preQLoadSaveCode_exec dst c'
    rw [d1] at g2 g5
    set m1 := Function.update c'.data.mem (FB + 2) (c'.data.mem (FB + 1)) with hm1Def
    have hm1_ge : ∀ a, HB ≤ a → m1 a = c'.data.mem a := by
      intro a _; rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_dst : m1 (FB + dst) = c'.data.mem (FB + dst) := by
      rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_1 : m1 (FB + 1) = c'.data.mem (FB + 1) := by
      rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_2 : m1 (FB + 2) = c'.data.mem (FB + 1) := by
      rw [hm1Def, Function.update_self]
    set cL := execs (preQLoadSaveCode dst) c' with hcL
    obtain ⟨u0, u1, u2, u3, u4⟩ := upd4_apply_w m1 (m1 (FB + 1))
      (m1 (m1 (m1 (FB + dst) + 1))) (m1 (m1 (FB + dst)))
      (c'.data.regs regHp) (c'.data.regs regHp)
    have hagBody : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hFB1 : c'.data.mem (FB + 1) = c1.data.mem (FB + 1) :=
      d5 (FB + 1) (by omega) (Or.inl (by omega))
    have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
        (c'.data.mem (FB + 1)) := by
      rw [hFB1]; exact Repr_transfer w (aEnc ℓ Pt) hagBody d2 _ _ _ f7
    have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem :=
      fun a ha1 ha2 => by rw [g5, u4 a ha2, hm1_ge a ha1]
    have hmL2_slot : cL.data.mem (FB + 2) = c'.data.mem (FB + 1) := by
      rw [g5, u4 (FB + 2) (by omega), hm1_2]
    have hmL0 : cL.data.mem (c'.data.regs regHp) = c'.data.mem (FB + 1) := by
      rw [g5, u0, hm1_1]
    have hmL1 : cL.data.mem (c'.data.regs regHp + 1) = m1 (m1 (m1 (FB + dst) + 1)) := by
      rw [g5, u1]
    have hmL2 : cL.data.mem (c'.data.regs regHp + 2) = m1 (m1 (FB + dst)) := by
      rw [g5, u2]
    have hmL3 : cL.data.mem (c'.data.regs regHp + 3) = c'.data.regs regHp := by
      rw [g5, u3]
    rcases v with ⟨r, s'⟩ | ⟨ctx, pv, s'⟩
    · obtain ⟨p0, p1, p2, ptag, q0, q1, q2, hrR, hsR⟩ := d4
      obtain ⟨hPr, hROK⟩ := hInl r s' hG
      have hq_m1 : m1 (m1 (FB + dst) + 1) = c'.data.mem (c'.data.mem (FB + dst) + 1) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hpay_m1 : m1 (m1 (m1 (FB + dst) + 1)) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      have htag_m1 : m1 (m1 (FB + dst)) = c'.data.mem (c'.data.mem (FB + dst)) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hst_m1 : m1 (m1 (m1 (FB + dst) + 1) + 1) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1) + 1) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      refine ⟨preQLoadSaveCode_safe w dst c' (fits_mono_w hFm (by omega)) hdst3
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; omega)
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (fits_mono_w hWH (by omega)),
        .inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r), ⟨rfl, hPr⟩,
        ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL2, htag_m1, ptag], ?_⟩
        rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by omega, hmL3]
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
        · rw [hmL1, hpay_m1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hrR
      · intro c'' o1 o3 _ o5 o6
        have hDec := bhGame_decR_bhRespPairSer S ℓ w Pt [true] t r
        have hBits := bhRespPairSer_bits S ℓ w Pt [true] t r
        refine ⟨(bhRespPairSer S ℓ w Pt [true]).bits
          ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r), o1,
          hBits.trans (congrArg BitCodec.encode hDec.symm), hDec, hDec ▸ hROK, ?_⟩
        simp only [Inv1N, InvN, haltSnap]
        rw [o3, g3, o5, g2, hst_m1]
        refine ⟨by omega, by omega, ?_⟩
        exact Repr_stable w (aEnc ℓ Pt)
          (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
          R.σ s' _ hsR
    · obtain ⟨p0, p1, p2, ptag, q0, q1, q2, hcR, hpsR⟩ := d4
      have hPt_pause := hInr ctx pv s' hG
      have hq_m1 : m1 (m1 (FB + dst) + 1) = c'.data.mem (c'.data.mem (FB + dst) + 1) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hpay_m1 : m1 (m1 (m1 (FB + dst) + 1)) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      have htag_m1 : m1 (m1 (FB + dst)) = c'.data.mem (c'.data.mem (FB + dst)) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hst_m1 : m1 (m1 (m1 (FB + dst) + 1) + 1) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1) + 1) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      refine ⟨preQLoadSaveCode_safe w dst c' (fits_mono_w hFm (by omega)) hdst3
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; omega)
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (by rw [d1]; exact fits_mono_w hFm (by omega))
        (fits_mono_w hWH (by omega)),
        .inr ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, ctx), trivial,
        ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL2, htag_m1, ptag], ?_⟩
        rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by omega, hmL3]
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
        · rw [hmL1, hpay_m1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hcR
      · intro c'' o1 o3 _ o5 o6
        refine ⟨hPt_pause, BitCodec.encode ctx, o1, encode_prefixCtx_length_w ctx,
          by simpa [prefixWire, nativeWire] using lawful_prefixCtx ctx [],
          nativeWire_decodeOut_encode lawful_prefixCtx _ ctx, ?_, ?_⟩
        · simp only [InvPN, InvN, haltSnap]
          rw [o3, g3, o5, g2, hst_m1]
          refine ⟨by omega, by omega, ?_⟩
          exact Repr_stable w (aEnc ℓ Pt)
            (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
            (.prod R.π R.σ) (pv, s') _ hpsR
        · simp only [haltSnap]
          rw [o3, g3, o6 (FB + 2) (by rw [g3]; omega), hmL2_slot]
          exact Repr_stable w (aEnc ℓ Pt)
            (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
            _ _ _ hqR'

@[expose] def PrefixRed2SimHyp {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO qTot : ℕ) (hw0 : 0 < w)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0))
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop)
    (fP fO : (BhG S ℓ).Domain → ℕ)
    (XS₁ XS₂ : Env [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ) : Prop :=
      let J := prefixLiftIface ℓ Pt MP w hw0
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
      let ws := prefixWire S ℓ Pt
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
        fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
      (∃ XI, CompXB A E EC Rp.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax) ∧
      (∃ XC, CompXB A E EC Rp.chDone XC ∧
        ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
          XC (.cons s (.cons bOut .nil)) ≤ rc.cd.xMax) ∧
      (∃ XR, CompXB A E EC Rp.resume XR ∧
        ∀ t snap pv s (y : Bool), PausedT₀ t → Q_in t → InvP t snap pv s → ReachP t pv s →
          XR (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax) ∧
      (∃ XF0, CompXB A E EC Rp.finish XF0 ∧
        ∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
          XF0 (.cons s (.cons bOut (.cons y .nil))) ≤ rc.fin.xMax) ∧
      (compReq E EC Rp.init ≤ rc.init.room ∧
        compReq E EC Rp.handlePre ≤ rc.pre.room ∧
        compReq E EC Rp.chDone ≤ rc.cd.room ∧
        compReq E EC Rp.resume ≤ rc.res.room ∧
        compReq E EC Rp.handlePost ≤ rc.post.room ∧
        compReq E EC Rp.finish ≤ rc.fin.room) ∧
      (compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.init (.cons () .nil) ∧
        (∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.chDone (.cons s (.cons bOut .nil))) ∧
        (∀ t snap pv s (y : Bool), PausedT₀ t → Q_in t → InvP t snap pv s → ReachP t pv s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
        (∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.finish
            (.cons s (.cons bOut (.cons y .nil))))) ∧
      (∀ t, Q_in t → fP t ≤ stepFuel w (phaseFuel 35 rc.pre Rp.handlePre) [a₁, b₁] ws.game t) ∧
      (∀ t, Q_in t → fO t ≤ stepFuel w (phaseFuel 35 rc.post Rp.handlePost) [a₂, b₂] ws.game t) ∧
      DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init
        (compilePhase w E EC rc.init Rp.init) (compLen E EC Rp.init)
        (35 * Rp.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ())
        (.prod .unit Rp.σ) (.cons () .nil : Env [.unit]) id
        (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) ∧
      (∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        rc.pre.tPre + (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧
          DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.pre
            (compilePhase w E EC rc.pre Rp.handlePre) (compLen E EC Rp.handlePre)
            (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
              XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
            snap (ws.game.encQ t) Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
            (PreRelCanon Rp t ws.game ws.cCh PausedT₀ respOK (Inv1 m) (InvP t))) ∧
      (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.cd
          (compilePhase w E EC rc.cd Rp.chDone) (compLen E EC Rp.chDone)
          (35 * Rp.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode bOut) Rp.chDone
          (.cons s (.cons bOut .nil)) id
          (fun p c => ws.cCh.decodeOut p.1 = c ∧ Inv2 qTot p.2 s)) ∧
      (∀ snap pv s t (y : Bool), PausedT₀ t → Q_in t → InvP t snap pv s → ReachP t pv s →
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.res
          (compilePhase w E EC rc.res Rp.resume) (compLen E EC Rp.resume)
          (35 * Rp.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) Rp.resume
          (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
          (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
            ws.game.decR t p.1 = q.1 ∧ respOK t q.1 ∧ Inv2 qTot p.2 q.2)) ∧
      (∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        rc.post.tPre + (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t ∧
          DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.post
            (compilePhase w E EC rc.post Rp.handlePost) (compLen E EC Rp.handlePost)
            (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
              XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
            snap (ws.game.encQ t) Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))
            (fun p => (Cd.rdec t p.1, p.2))
            (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
              ws.game.decR t p.1 = q.1 ∧ Inv2 m p.2 q.2)) ∧
      (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.fin
          (compilePhase w E EC rc.fin Rp.finish) (compLen E EC Rp.finish)
          (35 * Rp.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode y)
          Rp.finish (.cons s (.cons bOut (.cons y .nil))) id
          (fun p o => ws.cOut.decodeOut p.1 = o))

@[expose] def PrefixRed2HaltHyp {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nAns nIO qTot : ℕ) (hw0 : 0 < w)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0))
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ)
    (S_R qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop) : Prop :=
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
      let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
      let ws := prefixWire S ℓ Pt
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
      let qBufOK₁ : ℕ → List Bool → Prop := fun _ bs => bs.head? = some false
      let qBufOK₂ : ℕ → List Bool → Prop := fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq
      (∀ x₁ : Unit, (ws.cIn₁.encode x₁).length ≤ nIO →
        RAMPhaseHaltsStepAt W_chal w R.initP R.tInit qInit S_R ansChal memOK
          (fun outBits snap₀ =>
            (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧
            ∃ s₀, Inv1 qTot snap₀ s₀ ∧ Reach1 qTot s₀)
          (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.initP R.tInit ansChal
          (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁)) ∧
      (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2),
        m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO → memOK snap.touched →
        RAMPhaseHaltsStepAt W_chal w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game t)
          (qPreK ki) S_R ansChal memOK
          (fun outBits snap' =>
            match outBits with
            | true :: chBits =>
                PausedT₀ t ∧
                (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧
                ∃ pv s', InvP t snap' pv s' ∧ ReachP t pv s'
            | false :: respBits =>
                respBits = BitCodec.encode (ws.game.decR t respBits) ∧
                respBits.length ≤ bhAnsBudgetTight S ℓ t ∧
                ∃ s', Inv1 m snap' s' ∧ Reach1 m s'
            | [] => True)
          snap (ws.game.encQ t) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.handlePreP
          (stepFuel w R.tPre R.tPreK ws.game t) ansChal snap (ws.game.encQ t)) ∧
      (∀ m snap s (bOut : Bool),
        m ≤ qTot → Inv1 m snap s → Reach1 m s → (ws.cAOut.encode bOut).length ≤ nIO →
        memOK snap.touched →
        RAMPhaseHaltsStepAt W_chal w R.chDoneP R.tCD qCD S_R ansChal memOK
          (fun chBits snap' =>
            (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧
            ∃ s₂, Inv2 qTot snap' s₂ ∧ Reach2 qTot s₂)
          snap (ws.cAOut.encode bOut) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.chDoneP R.tCD ansChal
          snap (ws.cAOut.encode bOut)) ∧
      (∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
        PausedT₀ t → (ws.game.encQ t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
        (ws.cIn₂.encode x₂).length ≤ nIO → memOK snap.touched →
        RAMPhaseHaltsStepAt W_chal w R.resumeP R.tRes qRes S_R ansChal memOK
          (fun respBits snap₁ =>
            respBits = [] ∨
              (respBits = BitCodec.encode (ws.game.decR t respBits) ∧
                respBits.length ≤ bhAnsBudgetTight S ℓ t ∧
                ∃ s₁, Inv2 qTot snap₁ s₁ ∧ Reach2 qTot s₁))
          snap (ws.cIn₂.encode x₂) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.resumeP R.tRes ansChal
          snap (ws.cIn₂.encode x₂)) ∧
      (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2),
        m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO → memOK snap.touched →
        RAMPhaseHaltsStepAt W_chal w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game t)
          (qPostK ki) S_R ansChal memOK
          (fun outBits snap' =>
            outBits = [] ∨
              (outBits = BitCodec.encode (ws.game.decR t outBits) ∧
                (isBhDlOrIj t → outBits.length ≤ 8 * ℓ + 1024) ∧
                ∃ s', Inv2 m snap' s' ∧ Reach2 m s'))
          snap (ws.game.encQ t) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.handlePostP
          (stepFuel w R.tPost R.tPostK ws.game t) ansChal snap (ws.game.encQ t)) ∧
      (∀ m snap s (bOut x₂ : Bool),
        m ≤ qTot → Inv2 m snap s → Reach2 m s →
        (ws.cAOut.encode bOut).length ≤ nIO → (ws.cIn₂.encode x₂).length ≤ nIO →
        memOK snap.touched →
        RAMPhaseHaltsStepAt W_chal w R.finishP R.tFin qFin S_R ansChal memOK
          (fun outBits _ => ∃ out tail, ws.cOut.decode outBits = some (out, tail))
          snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) ∧
        RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.finishP R.tFin ansChal
          snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂))

theorem bhQueryKind_eq_zero_or_roQuery {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    bhQueryKind t = 0 ∨ ∃ sec, t = .inl (.inl (.roQuery sec)) := by
  rcases t with ((kq | _) | _)
  · cases kq with
    | roQuery sec => exact Or.inr ⟨sec, rfl⟩
    | _ => exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem ramStage1ChainHalts_of_haltHyp_and_canon {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w nAns nIO qTot : ℕ}
    {counts : Fin 2 → ℕ} {hw0 : 0 < w}
    {Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool}
    {extraTbl : InlineTbl (atomicPureOps ℓ Pt)}
    {qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0)}
    {rc : RedCode2} {a₁ b₁ a₂ b₂ S_R qInit qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    {PausedT₀ : (BhG S ℓ).Domain → Prop}
    {Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop}
    {InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop}
    {Reach1 Reach2 : ℕ → Rp.σ.denote → Prop}
    {ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop}
    {qBufOK₁ qBufOK₂ : ℕ → List Bool → Prop}
    (hHalt : PrefixRed2HaltHyp S ℓ MP w nAns nIO qTot hw0 Rp extraTbl qc rc a₁ b₁ a₂ b₂
      S_R qInit qCD qRes qFin qPreK qPostK PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP)
    (hCanInit : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ (x₁ : Unit), ((prefixWire S ℓ Pt).cIn₁.encode x₁).length ≤ nIO →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₁ R.initP R.tInit ansChal
          (RAMSnapshot.empty numRegs) ((prefixWire S ℓ Pt).cIn₁.encode x₁))
    (hCanPre : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2), m < qTot → Inv1 (m + 1) snap s →
        Reach1 (m + 1) s → (prefixWire S ℓ Pt).game.kind t = ki.val →
        ((prefixWire S ℓ Pt).game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₁ R.handlePreP
          (stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game t) ansChal snap ((prefixWire S ℓ Pt).game.encQ t))
    (hCanCD : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
        ((prefixWire S ℓ Pt).cAOut.encode bOut).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₁ R.chDoneP R.tCD ansChal
          snap ((prefixWire S ℓ Pt).cAOut.encode bOut))
    (hCanRes : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool), PausedT₀ t →
        ((prefixWire S ℓ Pt).game.encQ t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
        ((prefixWire S ℓ Pt).cIn₂.encode x₂).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₂ R.resumeP R.tRes ansChal
          snap ((prefixWire S ℓ Pt).cIn₂.encode x₂))
    (hCanPost : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2), m < qTot → Inv2 (m + 1) snap s →
        Reach2 (m + 1) s → (prefixWire S ℓ Pt).game.kind t = ki.val →
        ((prefixWire S ℓ Pt).game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₂ R.handlePostP
          (stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game t) ansChal snap ((prefixWire S ℓ Pt).game.encQ t))
    (hCanFin : let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
        (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      ∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        ((prefixWire S ℓ Pt).cAOut.encode bOut).length ≤ nIO →
        ((prefixWire S ℓ Pt).cIn₂.encode x₂).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w qBufOK₂ R.finishP R.tFin ansChal
          snap ((prefixWire S ℓ Pt).cAOut.encode bOut ++ (prefixWire S ℓ Pt).cIn₂.encode x₂)) :
    let R := withKindFuels2 (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc) [a₁, b₁] [a₂, b₂]
    let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
      qInit qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True) qBufOK₁ qBufOK₂ := by
  intro R ansChal
  have ⟨hHInit, hHPre, hHCD, hHRes, hHPost, hHFin⟩ := hHalt
  have hPostLoop : ∀ (x₂ : Bool), ((prefixWire S ℓ Pt).cIn₂.encode x₂).length ≤ nIO →
      ∀ (fuel₂ : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : Rp.σ.denote),
        fuel₂ ≤ qTot → (∀ a ∈ snap.touched, a < S_R) → Inv2 fuel₂ snap s → Reach2 fuel₂ s →
        RAMStage2PostLoopHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2
          qPostK qFin nIO S_R ansChal x₂ qBufOK₂ fuel₂ rem snap := by
    intro x₂ hx₂ fuel₂; induction fuel₂ with
    | zero =>
        intro rem snap s hle hm hI hR bOut hbOut
        exact ⟨ramPhaseHaltsAt_of_stepAt (hHFin 0 snap s bOut x₂ hle hI hR hbOut hx₂ hm).1,
          fun _ => hCanFin 0 snap s bOut x₂ hle hI hR hbOut hx₂ hm⟩
    | succ m ih =>
        intro rem snap s hle hm hI hR
        refine ⟨fun bOut hbOut =>
            ⟨ramPhaseHaltsAt_of_stepAt (hHFin (m + 1) snap s bOut x₂ hle hI hR hbOut hx₂ hm).1,
              fun _ => hCanFin (m + 1) snap s bOut x₂ hle hI hR hbOut hx₂ hm⟩,
          fun t ki hki _ ht => ?_⟩
        obtain ⟨hSt, _⟩ := hHPost m snap s t ki (by omega) hI hR hki ht hm
        refine ⟨ramPhaseHaltsAt_mono le_rfl le_rfl (fun outBits snap' ⟨hm', hp⟩ => ⟨hm', ?_⟩)
          (ramPhaseHaltsAt_of_stepAt hSt), fun _ => hCanPost m snap s t ki (by omega) hI hR hki ht hm⟩
        rcases hp with rfl | ⟨hEnc, _, s', hI', hR'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hEnc, ih _ snap' s' (by omega) hm' hI' hR'⟩
  have hPreLoop : ∀ (fuel₁ : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : Rp.σ.denote),
      fuel₁ ≤ qTot → (∀ a ∈ snap.touched, a < S_R) → Inv1 fuel₁ snap s → Reach1 fuel₁ s →
      RAMStage1LoopHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot
        qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True) qBufOK₁ qBufOK₂
        fuel₁ rem snap := by
    have mkCD : ∀ (m : ℕ) (snap : RAMSnapshot numRegs) (s : Rp.σ.denote),
        m ≤ qTot → (∀ a ∈ snap.touched, a < S_R) → Inv1 m snap s → Reach1 m s →
        RAMStage1LoopHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot
          qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True) qBufOK₁ qBufOK₂
          0 (fun _ => 0) snap := by
      intro m snap s hle hm hI hR bOut hbOut
      obtain ⟨hSt, _⟩ := hHCD m snap s bOut hle hI hR hbOut hm
      exact ⟨ramPhaseHaltsAt_mono le_rfl le_rfl
        (fun chBits snap' ⟨hm', ⟨ch, tl, hdec⟩, s₂, hI₂, hR₂⟩ =>
          ⟨hm', ⟨ch, tl, hdec, trivial⟩,
            fun x₂ hx₂ => ramPhaseHaltsAt_of_stepAt (hHFin qTot snap' s₂ bOut x₂ le_rfl hI₂ hR₂ hbOut hx₂ hm').1,
            fun _ x₂ hx₂ => hCanFin qTot snap' s₂ bOut x₂ le_rfl hI₂ hR₂ hbOut hx₂ hm'⟩)
        (ramPhaseHaltsAt_of_stepAt hSt), fun _ => hCanCD m snap s bOut hle hI hR hbOut hm⟩
    intro fuel₁; induction fuel₁ with
    | zero => intro _ snap s hle hm hI hR; exact mkCD 0 snap s hle hm hI hR
    | succ m ih =>
        intro rem snap s hle hm hI hR
        refine ⟨mkCD (m + 1) snap s hle hm hI hR, fun t ki hki _ ht => ?_⟩
        obtain ⟨hSt, _⟩ := hHPre m snap s t ki (by omega) hI hR hki ht hm
        refine ⟨ramPhaseHaltsAt_mono le_rfl le_rfl (fun outBits snap' ⟨hm', hp⟩ => ⟨hm', ?_⟩)
          (ramPhaseHaltsAt_of_stepAt hSt), fun _ => hCanPre m snap s t ki (by omega) hI hR hki ht hm⟩
        cases outBits with
        | nil => trivial
        | cons hd tl =>
            cases hd with
            | false =>
                obtain ⟨hEnc, _, s', hI', hR'⟩ := hp
                exact ⟨hEnc, ih _ snap' s' (by omega) hm' hI' hR'⟩
            | true =>
                obtain ⟨hPau, ⟨ch, tail, hdec⟩, pv, s', hIP, hRP⟩ := hp
                refine ⟨⟨ch, tail, hdec, trivial⟩, fun x₂ hx₂ => ?_⟩
                obtain ⟨hStR, _⟩ := hHRes snap' pv s' t x₂ hPau ht hIP hRP hx₂ hm'
                refine ⟨ramPhaseHaltsAt_mono le_rfl le_rfl
                  (fun respBits snap₁ ⟨hm₁, hp₁⟩ => ⟨hm₁, ?_⟩)
                  (ramPhaseHaltsAt_of_stepAt hStR), fun _ => hCanRes snap' pv s' t x₂ hPau ht hIP hRP hx₂ hm'⟩
                rcases hp₁ with rfl | ⟨hEncR, _, s₁, hI₁, hR₁⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hEncR, hPostLoop x₂ hx₂ qTot _ snap₁ s₁ le_rfl hm₁ hI₁ hR₁⟩
  intro x₁ hx₁
  obtain ⟨hSt, _⟩ := hHInit x₁ hx₁
  exact ⟨ramPhaseHaltsAt_mono le_rfl le_rfl
    (fun outBits snap₀ ⟨hm₀, hdec₀, s₀, hI₀, hR₀⟩ =>
      ⟨hm₀, hdec₀, hPreLoop qTot counts snap₀ s₀ le_rfl hm₀ hI₀ hR₀⟩)
    (ramPhaseHaltsAt_of_stepAt hSt), fun _ => hCanInit x₁ hx₁⟩

theorem guarded_chain_honest_kernels_of_red2_memOK_w {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nAns nIO qTot : ℕ)
    (counts : Fin 2 → ℕ) (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp)
    (hU : RedQueriesIn2 e2eActiveTag Rp)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (extraTbl_ok : ExtraPureMFTblOK ℓ w extraTbl)
    (qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0))
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
      A 35 e2eActiveTag qc)
    (honest_to_A :
      let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
      ∀ g z a, MPrimSessHonest ℓ (e.toQ ⟨g, z⟩) a → A g z (e.ansBack ⟨g, z⟩ a))
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ)
    (S_R qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop)
    (fP fO : (BhG S ℓ).Domain → ℕ)
    (XS₁ XS₂ : Env [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (xb_pre : CompXB A (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp.handlePre XS₁)
    (xb_post : CompXB A (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp.handlePost XS₂)
    (hReach :
      let J := prefixLiftIface ℓ Pt MP w hw0
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      (∀ v ∈ gsupp J A (wireEval Rp.init (.cons () .nil)), Reach1 qTot v.2) ∧
      (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, Q_in t →
        ∀ v ∈ gsupp J A (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
      (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
      (∀ t pv s, PausedT₀ t → Q_in t → ReachP t pv s → ∀ y : Bool,
        ∀ v ∈ gsupp J A (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot v.2) ∧
      (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, Q_in t →
        ∀ v ∈ gsupp J A (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m v.2))
    (hPostResp :
      let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
        fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
      ∀ m t s, Q_in t → m < qTot → Reach2 (m + 1) s →
        ∀ v ∈ support (simulateQ
            (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl)
            (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)))),
          respOK t (Cd.rdec t v.1))
    (hSim : PrefixRed2SimHyp S ℓ MP w nIO qTot hw0 Rp extraTbl qc A rc a₁ b₁ a₂ b₂
      PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂)
    (hHalt : PrefixRed2HaltHyp S ℓ MP w nAns nIO qTot hw0 Rp extraTbl qc rc a₁ b₁ a₂ b₂
      S_R qInit qCD qRes qFin qPreK qPostK PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP) :
    let J := prefixLiftIface ℓ Pt MP w hw0
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    let RelM := MidRelQPausedT Rp Q_in PausedT₀
      (fun snap s => Inv2 qTot snap s ∧ Reach2 qTot s)
      (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s)
    RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
      qInit qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True)
      (fun _ bs => bs.head? = some false)
      (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq) ∧
    RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
      (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
      (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) ∧
    (∀ (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool),
      (∀ a, AllGameQueries Q_in (Adv a)) →
      Coup (fun p q => p.1 = q.1 ∧ RelM p.2 q.2)
        (simulateQ (liftImpl (implA J A))
          (R.eval1Kernel w RAMMacros.none
            ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) Adv () qTot))
        (simulateQ (liftImpl (implA J A)) (wireEval1 Rp Adv () qTot false))) ∧
    (∀ mid m, RelM mid m → ∀ y : Bool,
      simulateQ (implA J A)
          (R.eval2Kernel w RAMMacros.none
            ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) mid y qTot) =
        simulateQ (implA J A) (wireEval2 Rp m y qTot false)) := by
  intro J E EC R ansChal Q_in RelM
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  let sc := prefixSampCode ℓ Pt MP w hw0
  have hChainHalt := ramStage1ChainHalts_of_haltHyp_and_canon (counts := counts) hHalt
    (fun x₁ hx₁ => (hHalt.1 x₁ hx₁).2)
    (fun m snap s t ki hm hI hR hki ht hmem => (hHalt.2.1 m snap s t ki hm hI hR hki ht hmem).2)
    (fun m snap s bOut hm hI hR hbOut hmem => (hHalt.2.2.1 m snap s bOut hm hI hR hbOut hmem).2)
    (fun snap pv s t x₂ hPau ht hIP hRP hx₂ hmem => (hHalt.2.2.2.1 snap pv s t x₂ hPau ht hIP hRP hx₂ hmem).2)
    (fun m snap s t ki hm hI hR hki ht hmem => (hHalt.2.2.2.2.1 m snap s t ki hm hI hR hki ht hmem).2)
    (fun m snap s bOut x₂ hm hI hR hbOut hx₂ hmem => (hHalt.2.2.2.2.2 m snap s bOut x₂ hm hI hR hbOut hx₂ hmem).2)
  have hExtOn := compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl
    extraTbl_ok.1 extraTbl_ok.2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) A hw64 rfl
  have hGen := gen2_of_concreteOn_ops E sc qc e2eActiveTag Rp hExtOn hSampOK qc_ok hOps hU
    (le_refl 35) hwB
  have genPreL := concreteCompileComp_okAtL_on E sc qc e2eActiveTag hExtOn hSampOK qc_ok
    (le_refl 35) hwB xb_pre hOps.2.1 hU.handlePre
  have genPostL := concreteCompileComp_okAtL_on E sc qc e2eActiveTag hExtOn hSampOK qc_ok
    (le_refl 35) hwB xb_post hOps.2.2.2.2.1 hU.handlePost
  obtain ⟨hRinit, hRpre, hRcd, hRres, hRpost⟩ := hReach
  obtain ⟨⟨XI, hXI, bXI⟩, ⟨XC, hXC, bXC⟩, ⟨XR, hXR, bXR⟩, ⟨XF0, hXF0, bXF0⟩,
    ⟨reqI, reqP, reqC, reqR, reqO, reqF⟩,
    ⟨fitsI, fitsP, fitsC, fitsR, fitsO, fitsF⟩,
    hfP, hfO, dsInit, dsPre, dsCD, dsRes, dsPost, dsFin⟩ := hSim
  have hInitOK : PhaseOK w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.initP R.tInit
      (RAMSnapshot.empty numRegs) ((prefixWire S ℓ Pt).cIn₁.encode ()) Rp.init (.cons () .nil) id
      (fun p q => (prefixWire S ℓ Pt).cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) :=
    phaseOK_of_genOKC (hGen.init hXI) rc.init reqI _ _ _ bXI _ _ dsInit fitsI
  have hPreOK_canon : ∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s →
      Reach1 (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePreP (fP t)
        snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
        (PreRelCanon Rp t (prefixWire S ℓ Pt).game (prefixWire S ℓ Pt).cCh PausedT₀
          (fun t' a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t' a ∧ BhAnsWordWFSat w S ℓ t' a)
          (Inv1 m) (InvP t)) := by
    intro m t snap s ht hm hI hR
    obtain ⟨hfle, hds⟩ := dsPre m t snap s ht hm hI hR
    exact phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A _ hfle _ _ _ _ _ _
      (phaseOKG_of_genOKCF genPreL rc.pre reqP snap ((prefixWire S ℓ Pt).game.encQ t) _ _ le_rfl
        id _ hds (fitsP m t snap s ht hm hI hR))
  have hPreOK : ∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePreP (fP t)
        snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
        (PreRelPaused Rp t (prefixWire S ℓ Pt).game (prefixWire S ℓ Pt).cCh PausedT₀
          (Inv1 m) (InvP t)) :=
    fun m t snap s ht hm hI hR =>
      phaseOKG_mono_rel (fun _ _ h => h.toPaused) (hPreOK_canon m t snap s ht hm hI hR)
  have hCDOK : ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.chDoneP R.tCD snap
        ((prefixWire S ℓ Pt).cAOut.encode bOut) Rp.chDone (.cons s (.cons bOut .nil)) id
        (fun p c => (prefixWire S ℓ Pt).cCh.decodeOut p.1 = c ∧ Inv2 qTot p.2 s) :=
    fun m snap s bOut hm hI hR =>
      phaseOKG_of_genOKC (hGen.chDone hXC) rc.cd reqC _ _ _ (bXC m snap s bOut hm hI hR) _ _
        (dsCD m snap s bOut hm hI hR) (fitsC m snap s bOut hm hI hR)
  have hResOK_canon : ∀ snap pv s t (y : Bool), PausedT₀ t → Q_in t → InvP t snap pv s →
      ReachP t pv s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.resumeP R.tRes snap
        ((prefixWire S ℓ Pt).cIn₂.encode y) Rp.resume (.cons s (.cons pv (.cons y .nil)))
        (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode ((prefixWire S ℓ Pt).game.decR t p.1) ∧
          (prefixWire S ℓ Pt).game.decR t p.1 = q.1 ∧
          (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t q.1 ∧ BhAnsWordWFSat w S ℓ t q.1) ∧
          Inv2 qTot p.2 q.2) :=
    fun snap pv s t y hPau ht hI hR =>
      phaseOKG_of_genOKC (hGen.resume hXR) rc.res reqR _ _ _ (bXR t snap pv s y hPau ht hI hR) _ _
        (dsRes snap pv s t y hPau ht hI hR) (fitsR t snap pv s y hPau ht hI hR)
  have hResOK : ∀ snap pv s t (y : Bool), PausedT₀ t → Q_in t → True → InvP t snap pv s →
      ReachP t pv s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.resumeP R.tRes snap
        ((prefixWire S ℓ Pt).cIn₂.encode y) Rp.resume (.cons s (.cons pv (.cons y .nil)))
        (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
        (fun p q => (prefixWire S ℓ Pt).game.decR t p.1 = q.1 ∧ Inv2 qTot p.2 q.2) :=
    fun snap pv s t y hPau ht _ hI hR =>
      phaseOKG_mono_rel (fun _ _ h => ⟨h.2.1, h.2.2.2⟩) (hResOK_canon snap pv s t y hPau ht hI hR)
  have hPostOK_enc : ∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s →
      Reach2 (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePostP (fO t)
        snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePost
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
        (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode ((prefixWire S ℓ Pt).game.decR t p.1) ∧
          (prefixWire S ℓ Pt).game.decR t p.1 = q.1 ∧ Inv2 m p.2 q.2) := by
    intro m t snap s ht hm hI hR
    obtain ⟨hfle, hds⟩ := dsPost m t snap s ht hm hI hR
    exact phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A _ hfle _ _ _ _ _ _
      (phaseOKG_of_genOKCF genPostL rc.post reqO snap ((prefixWire S ℓ Pt).game.encQ t) _ _ le_rfl
        _ _ hds (fitsO m t snap s ht hm hI hR))
  have hPostOK : ∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePostP (fO t)
        snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePost
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
        (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
        (fun p q => (prefixWire S ℓ Pt).game.decR t p.1 = q.1 ∧ Inv2 m p.2 q.2) :=
    fun m t snap s ht hm hI hR =>
      phaseOKG_mono_rel (fun _ _ h => ⟨h.2.1, h.2.2⟩) (hPostOK_enc m t snap s ht hm hI hR)
  have hFinOK : ∀ m snap s bOut (y : Bool), True → m ≤ qTot → Inv2 m snap s → Reach2 m s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.finishP R.tFin snap
        ((prefixWire S ℓ Pt).cAOut.encode bOut ++ (prefixWire S ℓ Pt).cIn₂.encode y)
        Rp.finish (.cons s (.cons bOut (.cons y .nil))) id
        (fun p o => (prefixWire S ℓ Pt).cOut.decodeOut p.1 = o) :=
    fun m snap s bOut y _ hm hI hR =>
      phaseOKG_of_genOKC (hGen.finish hXF0) rc.fin reqF _ _ _ (bXF0 m snap s bOut y hm hI hR) _ _
        (dsFin m snap s bOut y hm hI hR) (fitsF m snap s bOut y hm hI hR)
  let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  have hAnsHonest : AnswersIn
      (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl) A :=
    answersIn_restrictHonest_comp eW (MPrimSessHonest ℓ) A honest_to_A
  have hPostLoopHonest : ∀ (fuel₂ : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : Rp.σ.denote), fuel₂ ≤ qTot → Inv2 fuel₂ snap s → Reach2 fuel₂ s →
      RAMStage2PostLoopHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 nIO
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        (MPrimSessHonest ℓ) fuel₂ rem snap := by
    intro fuel₂
    induction fuel₂ with
    | zero => intro _ _ _ _ _ _; trivial
    | succ m ih =>
        intro rem snap s hle hI hR t ki _ _ ht pair hpair
        have hPM := phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePostP
          (hfO t ht) snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePost
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) _ _
          (hPostOK_enc m t snap s ht (by omega) hI hR)
        obtain ⟨v, hv, hvHon, hEnc, hDec, hI'⟩ :=
          phaseOKG_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A
            R.handlePostP _ snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePost _ _ _ hPM
            (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest pair hpair
        have hResp := hPostResp m t s ht (by omega) hR v hvHon
        exact ⟨hEnc, hDec.symm ▸ hResp,
          ih _ pair.2 v.2 (by omega) hI' (hRpost m s (by omega) hR t ht v hv)⟩
  have hPreLoopHonest : ∀ (fuel₁ : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : Rp.σ.denote), fuel₁ ≤ qTot → Inv1 fuel₁ snap s → Reach1 fuel₁ s →
      RAMStage1LoopHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot nIO
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) fuel₁ rem snap := by
    intro fuel₁
    induction fuel₁ with
    | zero => intro _ _ _ _ _ _ _ _ _ _; trivial
    | succ m ih =>
        intro rem snap s hle hI hR
        refine ⟨fun _ _ _ _ => trivial, fun t ki _ _ ht pair hpair => ?_⟩
        have hPM := phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.handlePreP
          (hfP t ht) snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePre
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id _
          (hPreOK_canon m t snap s ht (by omega) hI hR)
        obtain ⟨v, hv, -, hRel⟩ :=
          phaseOKG_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A
            R.handlePreP _ snap ((prefixWire S ℓ Pt).game.encQ t) Rp.handlePre _ id _ hPM
            (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest pair hpair
        have hRv := hRpre m s (by omega) hR t ht v hv
        rcases v with ⟨vr, s'⟩ | ⟨vc, pv, s'⟩
        · obtain ⟨resp, hp1, hEnc, hDec, hResp, hI'⟩ := hRel
          rw [hp1]; dsimp only
          exact ⟨hEnc, hDec.symm ▸ hResp, ih _ pair.2 s' (by omega) hI' hRv⟩
        · obtain ⟨hPau, chBits, hp1, _, hIP⟩ := hRel
          rw [hp1]; dsimp only
          refine ⟨trivial, fun x₂ _ p₁ hp₁ => ?_⟩
          obtain ⟨vr2, hv2, -, hEnc2, hDec2, hResp2, hI2⟩ :=
            phaseOKG_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A
              R.resumeP R.tRes pair.2 ((prefixWire S ℓ Pt).cIn₂.encode x₂) Rp.resume _ _ _
              (hResOK_canon pair.2 pv s' t x₂ hPau ht hIP hRv)
              (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest p₁ hp₁
          exact ⟨hEnc2, hDec2.symm ▸ hResp2, hPostLoopHonest qTot _ p₁.2 vr2.2 le_rfl hI2
            (hRres t pv s' hPau ht hRv x₂ vr2 hv2)⟩
  have hChainHonest : RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2
      qTot qTot counts nIO
      (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
      (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) := by
    intro x₁ _ p₀ hp₀
    cases x₁
    obtain ⟨v₀, hv₀, -, _, hI₀⟩ :=
      phaseOK_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R.initP
        R.tInit (RAMSnapshot.empty numRegs) ((prefixWire S ℓ Pt).cIn₁.encode ()) Rp.init
        (.cons () .nil) id _ hInitOK (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest p₀ hp₀
    exact hPreLoopHonest qTot counts p₀.2 v₀.2 le_rfl hI₀ (hRinit v₀ hv₀)
  have hK1 : ∀ (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool),
      (∀ a, AllGameQueries Q_in (Adv a)) →
      Coup (fun p q => p.1 = q.1 ∧ RelM p.2 q.2)
        (simulateQ (liftImpl (implA J A))
          (R.eval1Kernel w RAMMacros.none
            ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) Adv () qTot))
        (simulateQ (liftImpl (implA J A)) (wireEval1 Rp Adv () qTot false)) :=
    fun Adv hAdv =>
      eval1Kernel_coup_phases_kind_pausedT Rp _ _ _ _ _ _ _ _ _ _ _ _ [a₁, b₁] [a₂, b₂]
        ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J))
        Inv1 Inv2 InvP Reach1 Reach2 ReachP qTot qTot () fP hfP
        hRinit hRpre hRcd hInitOK hPreOK hCDOK
        (liftImpl (implA J A)) (answersInOpt_liftImpl _ A (answersIn_implA A)) Adv hAdv
  have hK2 : ∀ mid m, RelM mid m → ∀ y : Bool,
      simulateQ (implA J A)
          (R.eval2Kernel w RAMMacros.none
            ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) mid y qTot) =
        simulateQ (implA J A) (wireEval2 Rp m y qTot false) :=
    fun mid m hm y =>
      eval2Kernel_eq_phases_kind_pausedT (YOK := fun _ => True) Rp _ _ _ _ _ _ _ _ _ _ _ _
        [a₁, b₁] [a₂, b₂]
        ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J))
        Inv2 InvP Reach2 ReachP qTot fO hfO
        (fun t pv s hpau ht hr y' _ => hRres t pv s hpau ht hr y')
        hRpost hResOK hPostOK hFinOK mid m hm y trivial
  exact ⟨hChainHalt, hChainHonest, hK1, hK2⟩

theorem packBits_len_add_one_le_sR_w {w nIO S_R : ℕ} (hw0 : 0 < w)
    (hHB_le : compNatHB nIO ≤ S_R) {bs : List Bool} (hlen : bs.length ≤ nIO) :
    (packBits w bs).length + 1 ≤ S_R := by
  rw [packBits_length hw0]
  have hwle := wordsFor_le_self w bs.length
  dsimp only [compNatHB] at hHB_le
  omega

theorem allGameQueries_of_fit_w {S : Setup} {ℓ n : ℕ} {α : Type}
    (oa : OracleComp (unifSpec + BhG S ℓ) α) (h : AllGameQueriesFit n oa) :
    AllGameQueries (fun t => (BitCodec.encode t).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      rcases q with _ | _
      · simp only [AllGameQueriesFit, construct_query_bind] at h
        simp only [AllGameQueries, construct_query_bind]
        exact fun v => ih v (h v)
      · simp only [AllGameQueriesFit, construct_query_bind] at h
        simp only [AllGameQueries, construct_query_bind]
        exact ⟨h.1, fun v => ih v (h.2 v)⟩

theorem wireBij_impl_to_ans_w {S₀ : Sig} {ιW ιX : Type} {W : OracleSpec ιW}
    {X : OracleSpec ιX} {J : Iface S₀ (unifSpec + W)} (B : WireBij W J)
    (implX : QueryImpl (unifSpec + W) (OracleComp X)) (A : AnsPred J)
    (h : ∀ g z a, a ∈ support (implX (.inr (B.toQ g z))) → A g z (B.ansBack g z a))
    (g : J.Tag) (z : (J.dom g).denote) (u : (unifSpec + W).Range (J.enc g z))
    (hu : u ∈ support (implX (J.enc g z))) :
    A g z (J.dec g z u) := by
  have go : ∀ (q0 : (unifSpec + W).Domain) (hq : q0 = .inr (B.toQ g z))
      (f : (unifSpec + W).Range q0 → (J.cod g).denote) (hf : HEq f (B.ansBack g z))
      (v : (unifSpec + W).Range q0),
      v ∈ support (implX q0) → A g z (f v) := by
    rintro _ rfl f hf v hv
    cases eq_of_heq hf
    exact h g z v hv
  exact go (J.enc g z) (B.enc_eq g z) (J.dec g z) (B.dec_heq g z) u hu

private theorem boolSerA_len_eq_w (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []).len = 13 := rfl

private theorem unitSerA_len_eq_w (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []).len = 0 := rfl

private theorem compInitPC_pccaps_193_w {ℓ w FB HB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natInitPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB HB room xMax lB tD tS (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial unitLayA_noList
    (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, unitSerA_len_eq_w]; omega)
  rw [unitLayA_phaseDesLen, unitSerA_len_eq_w] at hsz
  have hlen := hsz.1
  exact pcCaps_of_init_wide hHB hFB (by dsimp only [compInitPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compCdPC_pccaps_193_w {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsL := prefixCtxSerA_len_le (ℓ := ℓ) (w := w) (Pt := Pt) (π := []) (by simp)
  have hsz := natCdPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB room xMax lB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; norm_num)
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o ho => sp_prefixCtxSerA [] o ho)
    (by rw [boolLayA_phaseDesLen]; omega)
  rw [boolLayA_phaseDesLen] at hsz
  have hlen := hsz.1
  exact pcCaps_of_step_wide hFB (by dsimp only [compCdPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compFin2PC_pccaps_193_w {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natFin2PC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB room xMax lB tD tS (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩
    boolPairLayA_noList (by rw [boolPairLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolPairLayA_phaseDesLen, boolSerA_len_eq_w]; omega)
  rw [boolPairLayA_phaseDesLen, boolSerA_len_eq_w] at hsz
  have hlen := hsz.1
  exact pcCaps_of_step_wide hFB (by dsimp only [compFin2PC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compHandlePC_pccaps_193_w (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compHandlePC_size_wide S ℓ w (2 ^ 193) Pt hw4 h512 hwN FB room xMax lB tD tS hdst
    (by rw [hbhLen]; omega)
  exact pcCaps_of_bhPhase_wide h15 hFB h8ℓ hsz.1 hsz.2.1 hsz.2.2.1

private theorem compPreSaveQPC_pccaps_193_w (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := compPreSumSer_len_le S ℓ w Pt
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compPreSaveQPC_size_wide S ℓ w (2 ^ 193) Pt hw4 h512 hwN FB room xMax lB tD tS hdst
    (by rw [hbhLen]; omega)
  exact pcCaps_of_bhPhase_wide h15 hFB h8ℓ hsz.1 hsz.2.1 hsz.2.2.1

private theorem compResPairPC_pccaps_193_w (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hsz := compResPairPC_size_wide S ℓ w (2 ^ 193) Pt hw h15 hwN FB room xMax lB tD tS hdst
    (by omega)
  exact pcCaps_of_resPair_wide h15 hFB (by omega) hsz.2.1 hsz.2.2.1

theorem fb_hb_le_193_w {w nIO : ℕ} (hWin : RAMWordWindow w) (hFits : Fits w nIO) :
    compNatFB nIO ≤ 2 ^ 193 ∧ compNatHB nIO ≤ 2 ^ 193 := by
  have hw192 : w ≤ 192 := hWin.2
  have hpow : 2 ^ w ≤ (2 : ℕ) ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hn192 : nIO < 2 ^ 192 := lt_of_lt_of_le hFits hpow
  have hc1 : (8 : ℕ) < 2 ^ 192 := by norm_num
  have hc2 : (756000016 : ℕ) < 2 ^ 192 := by norm_num
  have htwo : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
  refine ⟨?_, ?_⟩
  · dsimp only [compNatFB]
    calc nIO + 8 ≤ 2 ^ 192 + 2 ^ 192 := Nat.add_le_add (Nat.le_of_lt hn192) (Nat.le_of_lt hc1)
      _ = 2 ^ 193 := htwo
  · dsimp only [compNatHB]
    calc nIO + 756000016 ≤ 2 ^ 192 + 2 ^ 192 :=
          Nat.add_le_add (Nat.le_of_lt hn192) (Nat.le_of_lt hc2)
      _ = 2 ^ 193 := htwo

theorem compNatRC2SaveQ_pccaps_room_layout_w {S : Setup} {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {P : I.Tag → Prop}
    (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hEL : ExtLSize 16384 E) (hscL : SampL 16384 sc) (hqcL : QueryLOn 16384 P qc)
    (hReq : ∀ {Γ u} (c : Comp O I Γ u), compReq E (concreteExtCodeC sc qc) c ≤ 7 * compNodes c)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hU : RedQueriesIn2 P R)
    (hSz : R.size ≤ 108000000)
    (hNodes : compNodes R.init + compNodes R.handlePre + compNodes R.chDone +
      compNodes R.resume + compNodes R.handlePost + compNodes R.finish ≤ 108000000)
    {nIO : ℕ} (hFB : compNatFB nIO ≤ 2 ^ 193) (hHB : compNatHB nIO ≤ 2 ^ 193)
    (xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF : ℕ)
    (EC : ExtCodeC O I) (hEC : EC = concreteExtCodeC sc qc)
    (rc : RedCode2)
    (hrc : rc = compNatRC2SaveQ hw4 E EC R (compNatFB nIO) (compNatHB nIO)
      xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF) :
    (PCCaps (2 ^ 193) 16000 rc.init ∧ PCCaps (2 ^ 193) 16000 rc.pre ∧
      PCCaps (2 ^ 193) 16000 rc.cd ∧ PCCaps (2 ^ 193) 16000 rc.res ∧
      PCCaps (2 ^ 193) 16000 rc.post ∧ PCCaps (2 ^ 193) 16000 rc.fin) ∧
    (rc.init.dst ≤ 2 ^ 192 ∧ rc.pre.dst ≤ 2 ^ 192 ∧ rc.cd.dst ≤ 2 ^ 192 ∧
      rc.res.dst ≤ 2 ^ 192 ∧ rc.post.dst ≤ 2 ^ 192 ∧ rc.fin.dst ≤ 2 ^ 192) ∧
    (compReq E EC R.init ≤ rc.init.room ∧ compReq E EC R.handlePre ≤ rc.pre.room ∧
      compReq E EC R.chDone ≤ rc.cd.room ∧ compReq E EC R.resume ≤ rc.res.room ∧
      compReq E EC R.handlePost ≤ rc.post.room ∧ compReq E EC R.finish ≤ rc.fin.room) ∧
    (LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC R.init) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC R.handlePre) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC R.chDone) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 4 (compReq E EC R.resume) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC R.handlePost) ∧
      LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC R.finish)) := by
  subst hEC hrc
  have hszEq : R.init.size + R.handlePre.size + R.chDone.size +
      R.resume.size + R.handlePost.size + R.finish.size = R.size := rfl
  have l1 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.init hU.init
  have l2 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.handlePre hU.handlePre
  have l3 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.chDone hU.chDone
  have l4 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.resume hU.resume
  have l5 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.handlePost hU.handlePost
  have l6 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.finish hU.finish
  have m1 : 16384 * compNodes R.init ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m2 : 16384 * compNodes R.handlePre ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m3 : 16384 * compNodes R.chDone ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m4 : 16384 * compNodes R.resume ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m5 : 16384 * compNodes R.handlePost ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m6 : 16384 * compNodes R.finish ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have hReq7 : ∀ k0, k0 ≤ compNodes R.init + compNodes R.handlePre + compNodes R.chDone +
      compNodes R.resume + compNodes R.handlePost + compNodes R.finish →
      7 * k0 ≤ 7 * 108000000 := fun k0 hk0 => Nat.mul_le_mul_left 7 (hk0.trans hNodes)
  have hdst3 : (3 : ℕ) ≤ 2 ^ 192 := by norm_num
  have hdst4 : (4 : ℕ) ≤ 2 ^ 192 := by norm_num
  have hdst3_193 : (3 : ℕ) ≤ 2 ^ 193 := by norm_num
  have hdst4_193 : (4 : ℕ) ≤ 2 ^ 193 := by norm_num
  exact ⟨⟨compInitPC_pccaps_193_w Pt (by omega) hw192 hFB hHB hdst3_193 (le_trans l1 (by omega)),
      compPreSaveQPC_pccaps_193_w S Pt hw4 hw192 hFB h8ℓ hdst3_193 (le_trans l2 (by omega)),
      compCdPC_pccaps_193_w Pt (by omega) hw192 hFB hdst3_193 (le_trans l3 (by omega)),
      compResPairPC_pccaps_193_w S Pt (by omega) hw192 hFB hdst4_193 (le_trans l4 (by omega)),
      compHandlePC_pccaps_193_w S Pt hw4 hw192 hFB h8ℓ hdst3_193 (le_trans l5 (by omega)),
      compFin2PC_pccaps_193_w Pt (by omega) hw192 hFB hdst3_193 (le_trans l6 (by omega))⟩,
    ⟨hdst3, hdst3, hdst3, hdst4, hdst3, hdst3⟩,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    ⟨compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide)
        ((hReq R.init).trans (hReq7 _ (by omega))),
      compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide)
        ((hReq R.handlePre).trans (hReq7 _ (by omega))),
      compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide)
        ((hReq R.chDone).trans (hReq7 _ (by omega))),
      compNat_layoutOK_of_req_le nIO 4 _ (by decide) (by decide)
        ((hReq R.resume).trans (hReq7 _ (by omega))),
      compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide)
        ((hReq R.handlePost).trans (hReq7 _ (by omega))),
      compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide)
        ((hReq R.finish).trans (hReq7 _ (by omega)))⟩⟩

theorem guardedRC2Of_tPre_tSuf_xMax_w {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (xP xO xF nIO : ℕ) (hnIO : nIO = sessionIOBound ℓ qep n)
    (rc : RedCode2) (hrc : rc = guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xP xO xF) :
    rc.pre.tPre = guardedTDS w nIO + 5 ∧
      rc.pre.tSuf = 25 + (3 + 2 * guardedTSP nIO) ∧
      rc.pre.xMax = xP ∧
      rc.post.tPre = guardedTDS w nIO + 5 ∧
      rc.post.tSuf = 14 + (3 + 2 * guardedTSO nIO) ∧
      rc.post.xMax = xO := by
  subst hnIO hrc
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem guardedRC2Of_phaseOverhead_bounds_w {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (xP xO xF nIO : ℕ) (hnIO : nIO = sessionIOBound ℓ qep n)
    (rc : RedCode2) (hrc : rc = guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xP xO xF) :
    phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin ≤
        xF + (nIO + 1) ∧
      phaseOverhead rc.pre ≤ xP + 165 * (nIO + 1) ∧
      phaseOverhead rc.post ≤ xO + 165 * (nIO + 1) ∧
      max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤ max xP xO + 165 * (nIO + 1) := by
  subst hnIO hrc
  let nIO := sessionIOBound ℓ qep n
  let rc := guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xP xO xF
  have hn268 : 268435456 ≤ nIO :=
    (by norm_num : 268435456 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound ℓ qep n)
  have hw192 : w ≤ 192 := hWin.2
  have hi : phaseOverhead rc.init =
      (1 + (compNatTDI w + 5)) + (7 + (2 + 2 * compNatTSI)) + 0 + 1 := rfl
  have hc : phaseOverhead rc.cd =
      (compNatTDC w + 5) + (4 + (2 + 2 * compNatTSC)) + 250000 + 1 := rfl
  have hr : phaseOverhead rc.res =
      (compNatTDR w + 18) + (14 + (3 + 2 * guardedTSR)) + 0 + 1 := rfl
  have hf : phaseOverhead rc.fin =
      (compNatTDF w + 11) + (3 + (2 + 2 * compNatTSF)) + xF + 1 := rfl
  have hp : phaseOverhead rc.pre =
      (guardedTDS w nIO + 5) + (25 + (3 + 2 * guardedTSP nIO)) + xP + 1 := rfl
  have ho : phaseOverhead rc.post =
      (guardedTDS w nIO + 5) + (14 + (3 + 2 * guardedTSO nIO)) + xO + 1 := rfl
  have hPreLe : phaseOverhead rc.pre ≤ xP + 165 * (nIO + 1) := by
    rw [hp]; clear hi hc hr hf hp ho; clear_value nIO rc
    dsimp only [guardedTDS, bhQueryTightTD, guardedTSP]; omega
  have hPostLe : phaseOverhead rc.post ≤ xO + 165 * (nIO + 1) := by
    rw [ho]; clear hi hc hr hf hp ho hPreLe; clear_value nIO rc
    dsimp only [guardedTDS, bhQueryTightTD, guardedTSO]; omega
  have hEndLe : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin ≤ xF + (nIO + 1) := by
    rw [hi, hc, hr, hf]; clear hi hc hr hf hp ho hPreLe hPostLe; clear_value nIO rc
    dsimp only [compNatTDI, compNatTSI, compNatTDC, compNatTSC, compNatTDR, guardedTSR,
      compNatTDF, compNatTSF]; omega
  exact ⟨hEndLe, hPreLe, hPostLe,
    max_le (hPreLe.trans (Nat.add_le_add_right (le_max_left xP xO) _))
      (hPostLe.trans (Nat.add_le_add_right (le_max_right xP xO) _))⟩

theorem red2_totalCost_bounds_w {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (qTot : ℕ) :
    qTot * max R.handlePre.cost R.handlePost.cost + R.finish.cost ≤ R.totalCost qTot ∧
      R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost +
        2 * (qTot * max R.handlePre.cost R.handlePost.cost) ≤ 2 * R.totalCost qTot := by
  have hm : max R.handlePre.cost R.handlePost.cost ≤
      max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) :=
    (Nat.le_add_right _ _).trans (Nat.le_max_right _ _)
  have hmul := Nat.mul_le_mul_left qTot hm
  have hcd1 : R.chDone.cost ≤ max R.chDone.cost R.resume.cost := le_max_left _ _
  have hcd2 : R.resume.cost ≤ max R.chDone.cost R.resume.cost := le_max_right _ _
  dsimp only [TwoStageCostedReduction.totalCost]
  change qTot * max R.handlePre.cost R.handlePost.cost + R.finish.cost ≤
      R.init.cost + qTot * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) +
        max R.chDone.cost R.resume.cost + R.finish.cost ∧
    R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost +
      2 * (qTot * max R.handlePre.cost R.handlePost.cost) ≤
      2 * (R.init.cost + qTot * max I.uCost (max R.handlePre.cost R.handlePost.cost +
        Cd.codecCost) + max R.chDone.cost R.resume.cost + R.finish.cost)
  exact ⟨by linarith, by linarith⟩

private theorem compileRed2B_fixed_le_w {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (Rp' : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) {K : ℕ}
    (hOver : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin ≤ K) :
    (compileRed2B B w E EC Rp' rc).tInit + (compileRed2B B w E EC Rp' rc).tCD +
      (compileRed2B B w E EC Rp' rc).tRes + (compileRed2B B w E EC Rp' rc).tFin ≤
      B * Rp'.init.cost + B * Rp'.chDone.cost + B * Rp'.resume.cost + B * Rp'.finish.cost + K := by
  simp only [compileRed2B_tInit, compileRed2B_tCD, compileRed2B_tRes, compileRed2B_tFin]
  unfold phaseOverhead at hOver
  omega

theorem budget_tight_of_22k {B_orig cXF : ℕ}
    (hB : B_orig ≤ 22000) (hcXF : cXF ≤ 2000) :
    2 * 35 * 123 + (B_orig + cXF) ≤ 54610 ∧
      35 * 245 + 2 * B_orig + cXF ≤ 54610 ∧
      35 * 245 + 2 * B_orig + cXF ≤ 65536 := by
  exact ⟨by omega, by omega, by omega⟩

theorem phaseFuel35_eq_add_overhead_w {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    (pc : PhaseCode) (c : Comp O I Γ t) :
    phaseFuel 35 pc c = 35 * c.cost + phaseOverhead pc := by
  dsimp only [phaseFuel, phaseOverhead]; linarith

theorem hover_unif_scalar_w {ovEnd ovMax qTot xF xPO B_orig cXF MO c nIO : ℕ}
    (hovEnd : ovEnd ≤ xF + (nIO + 1))
    (hovMax : ovMax ≤ max xPO xPO + 165 * (nIO + 1))
    (hxFc : xF ≤ cXF * c)
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1))
    (hqMO : qTot * MO ≤ c) :
    ovEnd + qTot * ovMax ≤ (B_orig + cXF) * c + 652 * ((qTot + 1) * (nIO + 1)) := by
  have hm1 : ovMax ≤ B_orig * MO + 651 * (nIO + 1) := by
    rw [max_self, hxPO] at hovMax; linarith
  have hqMax : qTot * ovMax ≤ B_orig * c + 651 * (qTot * (nIO + 1)) := by
    calc qTot * ovMax
        ≤ qTot * (B_orig * MO + 651 * (nIO + 1)) := Nat.mul_le_mul_left qTot hm1
      _ = B_orig * (qTot * MO) + 651 * (qTot * (nIO + 1)) := by ring
      _ ≤ B_orig * c + 651 * (qTot * (nIO + 1)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left B_orig hqMO) _
  have h652 : (nIO + 1) + 651 * (qTot * (nIO + 1)) ≤ 652 * ((qTot + 1) * (nIO + 1)) := by
    calc (nIO + 1) + 651 * (qTot * (nIO + 1))
        = (651 * qTot + 1) * (nIO + 1) := by ring
      _ ≤ (652 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 652 * ((qTot + 1) * (nIO + 1)) := by ring
  have hcx : B_orig * c + cXF * c = (B_orig + cXF) * c := by ring
  linarith

theorem withKindFuels2_totalTime_tight_w {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (Rp' : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (f₁ f₂ : List ℕ) {qTot c B_orig cXF nIO T_u : ℕ}
    (hCost : Rp'.totalCost qTot ≤ 123 * c)
    (hover : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin + qTot * max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤
      (B_orig + cXF) * c + 652 * ((qTot + 1) * (nIO + 1)))
    (hB : 2 * 35 * 123 + (B_orig + cXF) ≤ 54610)
    (hTU : T_u = 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024) :
    RAMTwoStageTotalTime (withKindFuels2 (compileRed2B 35 w E EC Rp' rc) f₁ f₂) qTot T_u := by
  rw [ramTwoStageTotalTime_withKindFuels2]
  refine compileRed2B_totalTime_le 35 w E EC Rp' rc hCost hover ?_
  subst hTU
  have hBc : (2 * 35 * 123 + (B_orig + cXF)) * c ≤ 54610 * c := Nat.mul_le_mul_right c hB
  have hio : 652 * ((qTot + 1) * (nIO + 1)) ≤ 1024 * ((qTot + 1) * (nIO + 1)) :=
    Nat.mul_le_mul_right _ (by decide)
  have hring : 2 * 35 * (123 * c) + (B_orig + cXF) * c =
      (2 * 35 * 123 + (B_orig + cXF)) * c := by ring
  linarith

theorem hb_ro_scalar_w {w nIO B_orig tPreP tSufP tPreO tSufO b₁ b₂ : ℕ}
    (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (htPreP : tPreP = guardedTDS w nIO + 5)
    (htSufP : tSufP = 25 + (3 + 2 * guardedTSP nIO))
    (htPreO : tPreO = guardedTDS w nIO + 5)
    (htSufO : tSufO = 14 + (3 + 2 * guardedTSO nIO))
    (hb1 : b₁ = tPreP + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + tSufP + 1)
    (hb2 : b₂ = tPreO + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + tSufO + 1) :
    max b₁ b₂ ≤ 35 * (122 * 1690) + B_orig * 1689 + 267 * (nIO + 1) := by
  subst htPreP htSufP htPreO htSufO hb1 hb2
  dsimp only [guardedTDS, bhQueryTightTD, guardedTSP, guardedTSO]
  exact max_le (by linarith) (by linarith)

theorem ha_on_scalar_w {a₁ a₂ cP cO ovP ovO xPO B_orig MO nIO : ℕ}
    (ha1 : a₁ = 35 * cP + ovP) (ha2 : a₂ = 35 * cO + ovO)
    (hovP : ovP ≤ xPO + 165 * (nIO + 1)) (hovO : ovO ≤ xPO + 165 * (nIO + 1))
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1)) :
    max a₁ a₂ ≤ 35 * max cP cO + B_orig * MO + 651 * (nIO + 1) := by
  subst ha1 ha2 hxPO
  have hmP := le_max_left cP cO
  have hmO := le_max_right cP cO
  exact max_le (by linarith) (by linarith)

theorem hXF_k_scalar_w {ovEnd xF cXF cK nIO : ℕ}
    (hovEnd : ovEnd ≤ xF + (nIO + 1)) (hxFk : xF ≤ cXF * cK) :
    ovEnd ≤ cXF * cK + (nIO + 1) := by linarith

theorem hXF_sc_scalar_w (qTot nIO : ℕ) :
    nIO + 1 ≤ 1 * ((qTot + 1) * (nIO + 1)) + 0 := by
  calc nIO + 1 = 1 * (1 * (nIO + 1)) := by ring
    _ ≤ 1 * ((qTot + 1) * (nIO + 1)) + 0 :=
        Nat.le_add_right_of_le
          (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le qTot))))

theorem ramKindBudget2_tight_of_costs {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (B_orig cXF qep w n : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (M_orig : ℕ)
    (hCostL :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let cnt := bhKindCounts b qStart qDR
      (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
        cnt 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + cnt 1 * (122 * 1690) ≤
        245 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
    (hCostO :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let cnt := bhKindCounts b qStart qDR
      cnt 0 * M_orig + cnt 1 * 1689 ≤ 2 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ) {XF Xa Xb kF kF0 kA kB T_s : ℕ}
    (hB : 35 * 245 + 2 * B_orig + cXF ≤ 54610)
    (hXF :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin ≤
        cXF * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + XF)
    (ha : max a₁ a₂ ≤ 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig + Xa)
    (hb : max b₁ b₂ ≤ 35 * (122 * 1690) + B_orig * 1689 + Xb)
    (hXF_sc :
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      XF ≤ kF * ((qTot + 1) * (nIO + 1)) + kF0)
    (hXa_sc : Xa ≤ kA * (sessionIOBound ℓ qep n + 1))
    (hXb_sc : Xb ≤ kB * (sessionIOBound ℓ qep n + 1))
    (hk_sum : kF + kA + kB + 36 ≤ 1024) (hk0 : kF0 ≤ 1024)
    (hTS :
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      T_s = 54610 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ +
        1024 * ((qTot + 1) * (nIO + 1)) + 1024) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let cnt := bhKindCounts b qStart qDR
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    RAMKindBudget2 R w nIO 2 cnt T_s := by
  intro nIO qDR cnt R
  let qInst := Finset.sup (Finset.range qStart) qs
  let CB := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  let qTot := b.q_total + qStart + qDR
  have hn512 : 512 ≤ nIO := five12_le_sessionIOBound ℓ qep n
  have hcnt0 : cnt 0 ≤ qTot := by
    dsimp only [cnt, bhKindCounts, qTot]; clear_value nIO qDR qInst R CB; omega
  have hcnt1 : cnt 1 ≤ qTot := by
    dsimp only [cnt, bhKindCounts, qTot]; clear_value nIO qDR qInst R CB; omega
  have hCostL' : (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      cnt 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + cnt 1 * (122 * 1690) ≤ 245 * CB :=
    hCostL
  have hCostO' : cnt 0 * M_orig + cnt 1 * 1689 ≤ 2 * CB := hCostO
  have hXF' : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin ≤ cXF * CB + XF := hXF
  have hfix := compileRed2B_fixed_le_w 35 w E EC Rp' rc hXF'
  have hio := hio_of_scaled w nIO qTot cnt hWin.1 hn512 hcnt0 hcnt1 hXF_sc hXa_sc hXb_sc hk_sum hk0
  have hTS' : T_s = 54610 * CB + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := hTS
  rw [hTS']
  refine ramKindBudget2_two (compileRed2B 35 w E EC Rp' rc) a₁ b₁ a₂ b₂ w nIO cnt _ ?_
  clear_value nIO qDR qInst cnt R CB qTot
  have hL35 : 35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost +
      35 * Rp'.finish.cost + cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost) +
      cnt 1 * (35 * (122 * 1690)) ≤ 35 * (245 * CB) := by
    have hring : 35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost +
        35 * Rp'.finish.cost + cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost) +
        cnt 1 * (35 * (122 * 1690)) =
        35 * ((Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
          cnt 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + cnt 1 * (122 * 1690)) := by ring
    rw [hring]; exact Nat.mul_le_mul_left 35 hCostL'
  have hO_B : cnt 0 * (B_orig * M_orig) + cnt 1 * (B_orig * 1689) ≤ 2 * B_orig * CB := by
    calc cnt 0 * (B_orig * M_orig) + cnt 1 * (B_orig * 1689)
        = B_orig * (cnt 0 * M_orig + cnt 1 * 1689) := by ring
      _ ≤ B_orig * (2 * CB) := Nat.mul_le_mul_left B_orig hCostO'
      _ = 2 * B_orig * CB := by ring
  have hsum : 35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost +
      35 * Rp'.finish.cost +
      cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig) +
      cnt 1 * (35 * (122 * 1690) + B_orig * 1689) + cXF * CB ≤ 54610 * CB := by
    calc 35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost +
          35 * Rp'.finish.cost +
          cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig) +
          cnt 1 * (35 * (122 * 1690) + B_orig * 1689) + cXF * CB
        = (35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost +
            35 * Rp'.finish.cost +
            cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost) +
            cnt 1 * (35 * (122 * 1690))) +
          (cnt 0 * (B_orig * M_orig) + cnt 1 * (B_orig * 1689)) + cXF * CB := by ring
      _ ≤ 35 * (245 * CB) + 2 * B_orig * CB + cXF * CB :=
          Nat.add_le_add_right (Nat.add_le_add hL35 hO_B) _
      _ = (35 * 245 + 2 * B_orig + cXF) * CB := by ring
      _ ≤ 54610 * CB := Nat.mul_le_mul_right CB hB
  have ha1 : a₁ ≤ max a₁ a₂ := le_max_left _ _
  have ha2 : a₂ ≤ max a₁ a₂ := le_max_right _ _
  have hb1 : b₁ ≤ max b₁ b₂ := le_max_left _ _
  have hb2 : b₂ ≤ max b₁ b₂ := le_max_right _ _
  have h0 : cnt 0 * (max a₁ a₂ + ramKindIO w nIO) ≤
      cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig) +
        cnt 0 * (Xa + ramKindIO w nIO) := by
    calc cnt 0 * (max a₁ a₂ + ramKindIO w nIO)
        ≤ cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig +
            Xa + ramKindIO w nIO) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right ha _)
      _ = cnt 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * M_orig) +
          cnt 0 * (Xa + ramKindIO w nIO) := by ring
  have h1 : cnt 1 * (max b₁ b₂ + ramKindIO w nIO) ≤
      cnt 1 * (35 * (122 * 1690) + B_orig * 1689) + cnt 1 * (Xb + ramKindIO w nIO) := by
    calc cnt 1 * (max b₁ b₂ + ramKindIO w nIO)
        ≤ cnt 1 * (35 * (122 * 1690) + B_orig * 1689 + Xb + ramKindIO w nIO) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hb _)
      _ = cnt 1 * (35 * (122 * 1690) + B_orig * 1689) + cnt 1 * (Xb + ramKindIO w nIO) := by ring
  have hm0 : cnt 0 * (a₁ + ramKindIO w nIO) ≤ cnt 0 * (max a₁ a₂ + ramKindIO w nIO) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right ha1 _)
  have hn0 : cnt 0 * (a₂ + ramKindIO w nIO) ≤ cnt 0 * (max a₁ a₂ + ramKindIO w nIO) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right ha2 _)
  have hm1 : cnt 1 * (b₁ + ramKindIO w nIO) ≤ cnt 1 * (max b₁ b₂ + ramKindIO w nIO) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hb1 _)
  have hn1 : cnt 1 * (b₂ + ramKindIO w nIO) ≤ cnt 1 * (max b₁ b₂ + ramKindIO w nIO) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hb2 _)
  omega

theorem hQu_hQs_h3_scalar_w
    {T_u T_s M_u M_s c cK qTot nIO qI qCD qRes qFin cnt0 cnt1 mP mO m0 m1 maxPO totR : ℕ}
    (hTU : T_u = 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hTS : T_s = 54610 * cK + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hMU : M_u = 65536 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hMS : M_s = 65536 * cK + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)
    (hCost : totR ≤ 123 * c)
    (hPhase : qI + qCD + qRes + qFin + 2 * (qTot * maxPO) ≤ 2 * totR)
    (hm1 : qTot * mP ≤ qTot * maxPO)
    (hm2 : qTot * mO ≤ qTot * maxPO)
    (hCostK : (qI + qCD + qRes + qFin) + cnt0 * maxPO + cnt1 * (122 * 1690) ≤ 245 * cK)
    (hmul0 : cnt0 * m0 ≤ cnt0 * maxPO)
    (hmul1 : cnt1 * m1 ≤ cnt1 * (122 * 1690)) :
    (qI + qTot * mP + qCD + qRes + qTot * mO + qFin ≤ 246 * c) ∧
    (qI + cnt0 * m0 + cnt1 * m1 + qCD + qRes + qFin ≤ 245 * cK) ∧
    (2 * T_u + 16 * (qI + qTot * mP + qCD + qRes + qTot * mO + qFin) + 64 ≤
      3 * M_u + 2 ^ 17 * c) ∧
    (2 * T_s + 16 * (qI + cnt0 * m0 + cnt1 * m1 + qCD + qRes + qFin) + 64 ≤
      3 * M_s + 2 ^ 17 * cK) := by
  subst hTU hTS hMU hMS
  have hQu : qI + qTot * mP + qCD + qRes + qTot * mO + qFin ≤ 246 * c := by linarith
  have hQs : qI + cnt0 * m0 + cnt1 * m1 + qCD + qRes + qFin ≤ 245 * cK := by linarith
  have hpow17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  have h0 : 0 ≤ (qTot + 1) * (nIO + 1) := Nat.zero_le _
  exact ⟨hQu, hQs, by rw [hpow17]; linarith, by rw [hpow17]; linarith⟩

theorem guardedRC2_sR_bounds_scalar_w
    (B_orig cXF w nIO qTot cnt0 cU cK ML finL MO : ℕ)
    (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (hqTot1 : 1 ≤ qTot) (hcnt0_pos : 1 ≤ cnt0)
    (hB : 35 * 245 + 2 * B_orig + cXF ≤ 65536)
    (hML_tot : qTot * ML + finL ≤ 123 * cU)
    (hMO_q : qTot * MO ≤ cU)
    (hMO_k : cnt0 * MO ≤ 2 * cK)
    {xPO xF Δ Δ_tch S_R : ℕ}
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1))
    (hxF : xF ≤ cXF * cK)
    (hDeltaEq : Δ = bhQueryTightTD w nIO + 35 * ML + xPO + 1000000)
    (hDeltaTchEq : Δ_tch = bhQueryTD w nIO + 35 * ML + xPO + 1000000)
    (hSR : 2 * ((65536 * cU + 1024 * ((qTot + 1) * (nIO + 1)) + 1024) +
      (65536 * cK + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)) + nIO + 2 ≤ S_R) :
    Δ ≤ Δ_tch ∧
      Hmax (compNatHB nIO) Δ_tch (2 * qTot + 1) +
        max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) ≤
        S_R ∧
      compNatHB nIO + (qTot + qTot + 2) * Δ +
        (compNatTDF w + (35 * finL + xF)) + compNatTSF ≤ S_R := by
  subst hxPO hDeltaEq hDeltaTchEq
  have hML_q : qTot * ML ≤ 123 * cU := (Nat.le_add_right _ _).trans hML_tot
  have hFinL : finL ≤ 123 * cU := (Nat.le_add_left _ _).trans hML_tot
  have hMO_1 : MO ≤ 2 * cK := by
    have h1 : 1 * MO ≤ cnt0 * MO := Nat.mul_le_mul_right MO hcnt0_pos
    linarith
  have h35ML : (2 * qTot + 3) * (35 * ML) ≤ 21525 * cU := by
    have h5 : (2 * qTot + 3) * ML ≤ 5 * (qTot * ML) := by
      have h1 : 1 * ML ≤ qTot * ML := Nat.mul_le_mul_right ML hqTot1
      calc (2 * qTot + 3) * ML = 2 * (qTot * ML) + 3 * (1 * ML) := by ring
        _ ≤ 2 * (qTot * ML) + 3 * (qTot * ML) := Nat.add_le_add_left (Nat.mul_le_mul_left 3 h1) _
        _ = 5 * (qTot * ML) := by ring
    calc (2 * qTot + 3) * (35 * ML) = 35 * ((2 * qTot + 3) * ML) := by ring
      _ ≤ 35 * (5 * (qTot * ML)) := Nat.mul_le_mul_left 35 h5
      _ ≤ 35 * (5 * (123 * cU)) := Nat.mul_le_mul_left 35 (Nat.mul_le_mul_left 5 hML_q)
      _ = 21525 * cU := by ring
  have hBMO : (2 * qTot + 3) * (B_orig * MO) ≤ 3 * B_orig * cU + 4 * B_orig * cK := by
    have h1MO : 1 * MO ≤ qTot * MO := Nat.mul_le_mul_right MO hqTot1
    have h21 : (2 * qTot + 1) * MO ≤ 3 * (qTot * MO) := by
      calc (2 * qTot + 1) * MO = 2 * (qTot * MO) + 1 * MO := by ring
        _ ≤ 2 * (qTot * MO) + qTot * MO := Nat.add_le_add_left h1MO _
        _ = 3 * (qTot * MO) := by ring
    have hsplit : (2 * qTot + 3) * (B_orig * MO) =
        B_orig * ((2 * qTot + 1) * MO) + 2 * B_orig * MO := by ring
    have hA : B_orig * ((2 * qTot + 1) * MO) ≤ 3 * B_orig * cU := by
      calc B_orig * ((2 * qTot + 1) * MO) ≤ B_orig * (3 * (qTot * MO)) :=
            Nat.mul_le_mul_left B_orig h21
        _ ≤ B_orig * (3 * cU) := Nat.mul_le_mul_left B_orig (Nat.mul_le_mul_left 3 hMO_q)
        _ = 3 * B_orig * cU := by ring
    have hC : 2 * B_orig * MO ≤ 4 * B_orig * cK := by
      calc 2 * B_orig * MO ≤ 2 * B_orig * (2 * cK) := Nat.mul_le_mul_left (2 * B_orig) hMO_1
        _ = 4 * B_orig * cK := by ring
    rw [hsplit]; exact Nat.add_le_add hA hC
  have hCoeffU : 21525 + 3 * B_orig + 35 * 123 ≤ 131072 := by linarith
  have hCoeffK : 4 * B_orig + cXF ≤ 131072 := by linarith
  have hCombU : 21525 * cU + 3 * B_orig * cU + 35 * (123 * cU) ≤ 131072 * cU := by
    calc 21525 * cU + 3 * B_orig * cU + 35 * (123 * cU)
        = (21525 + 3 * B_orig + 35 * 123) * cU := by ring
      _ ≤ 131072 * cU := Nat.mul_le_mul_right cU hCoeffU
  have hCombK : 4 * B_orig * cK + cXF * cK ≤ 131072 * cK := by
    calc 4 * B_orig * cK + cXF * cK = (4 * B_orig + cXF) * cK := by ring
      _ ≤ 131072 * cK := Nat.mul_le_mul_right cK hCoeffK
  have hMaxTS : max compNatTSI (max compNatTSC
      (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) = 48 * nIO + 9000000 := by
    dsimp only [compNatTSI, compNatTSC, guardedTSR, guardedTSP, guardedTSO]
    rw [max_self, max_eq_right (Nat.le_add_left _ _),
      max_eq_right ((by decide : 37210 ≤ 9000000).trans (Nat.le_add_left _ _)),
      max_eq_right ((by decide : 10 ≤ 9000000).trans (Nat.le_add_left _ _))]
  have hDeltaLe :
      bhQueryTightTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000 ≤
        bhQueryTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000 := by
    dsimp only [bhQueryTightTD, bhQueryTD]; linarith
  have hMR : 131072 * cU + 2048 * ((qTot + 1) * (nIO + 1)) + 131072 * cK ≤ S_R := by
    have := Nat.zero_le ((qTot + 1) * (nIO + 1)); linarith
  let Dt := bhQueryTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000
  have hexp : (2 * qTot + 3) * Dt =
      (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
      (2 * qTot + 3) * (35 * ML) + (2 * qTot + 3) * (B_orig * MO) := by
    dsimp only [Dt]; ring
  have hbht : bhQueryTD w nIO + 486 * (nIO + 1) + 1000000 ≤ 702 * (nIO + 1) := by
    dsimp only [bhQueryTD]; linarith
  have hmul1 : (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) ≤
      (1404 * qTot + 2106) * (nIO + 1) := by
    calc (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000)
        ≤ (2 * qTot + 3) * (702 * (nIO + 1)) := Nat.mul_le_mul_left _ hbht
      _ = (1404 * qTot + 2106) * (nIO + 1) := by ring
  refine ⟨hDeltaLe, ?_, ?_⟩
  · rw [hMaxTS]
    have hHmax : Hmax (compNatHB nIO) Dt (2 * qTot + 1) = compNatHB nIO + (2 * qTot + 3) * Dt := rfl
    change Hmax (compNatHB nIO) Dt (2 * qTot + 1) + (48 * nIO + 9000000) ≤ S_R
    rw [hHmax, hexp]
    have hconst : compNatHB nIO + (48 * nIO + 9000000) ≤ 55 * (nIO + 1) := by
      dsimp only [compNatHB]; linarith
    have hcoef : (1404 * qTot + 2106) + 55 ≤ 2048 * (qTot + 1) := by linarith
    have hio_tight : (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
        (compNatHB nIO + (48 * nIO + 9000000)) ≤ 2048 * ((qTot + 1) * (nIO + 1)) := by
      calc (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
            (compNatHB nIO + (48 * nIO + 9000000))
          ≤ (1404 * qTot + 2106) * (nIO + 1) + 55 * (nIO + 1) := Nat.add_le_add hmul1 hconst
        _ = ((1404 * qTot + 2106) + 55) * (nIO + 1) := by ring
        _ ≤ (2048 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ hcoef
        _ = 2048 * ((qTot + 1) * (nIO + 1)) := by ring
    linarith
  · have h2q : qTot + qTot + 2 ≤ 2 * qTot + 3 := by linarith
    have hMulD : (qTot + qTot + 2) *
        (bhQueryTightTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000) ≤
        (2 * qTot + 3) * Dt := Nat.mul_le_mul h2q hDeltaLe
    have hconst : compNatHB nIO + compNatTDF w + compNatTSF ≤ 5 * (nIO + 1) := by
      dsimp only [compNatHB, compNatTDF, compNatTSF]; linarith
    have hcoef : (1404 * qTot + 2106) + 5 ≤ 2048 * (qTot + 1) := by linarith
    have hio_tight : (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
        (compNatHB nIO + compNatTDF w + compNatTSF) ≤ 2048 * ((qTot + 1) * (nIO + 1)) := by
      calc (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
            (compNatHB nIO + compNatTDF w + compNatTSF)
          ≤ (1404 * qTot + 2106) * (nIO + 1) + 5 * (nIO + 1) := Nat.add_le_add hmul1 hconst
        _ = ((1404 * qTot + 2106) + 5) * (nIO + 1) := by ring
        _ ≤ (2048 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ hcoef
        _ = 2048 * ((qTot + 1) * (nIO + 1)) := by ring
    have h35Fin : 35 * finL ≤ 35 * (123 * cU) := Nat.mul_le_mul_left 35 hFinL
    rw [hexp] at hMulD
    linarith

theorem roQuery_exactX_le_xPO_w {x qlen nIO w B_orig MO xPO : ℕ}
    (hRo : x ≤ 98 * qlen + 10 * w + 1600000)
    (hq : qlen ≤ nIO) (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1)) :
    x ≤ xPO := by
  subst hxPO; have := Nat.zero_le (B_orig * MO); linarith

theorem online_fuel_le_a_w {tPre cL cCost XS xMax xPO tSuf aFuel : ℕ}
    (hcL : cL ≤ cCost) (hXS : XS ≤ xPO) (hxMax : xMax = xPO)
    (ha : aFuel = tPre + (35 * cCost + xMax) + tSuf + 1) :
    tPre + (35 * cL + XS) + tSuf + 1 ≤ aFuel := by
  subst hxMax ha; linarith

theorem roQuery_fuel_le_b_w {tPre cL XS tSuf qlen nIO w bFuel : ℕ}
    (hcL : cL ≤ 122 * 1690)
    (hXS : XS ≤ 98 * qlen + 10 * w + 1600000)
    (hq : qlen ≤ nIO)
    (hb : bFuel = tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + tSuf + 1) :
    tPre + (35 * cL + XS) + tSuf + 1 ≤ bFuel := by
  subst hb; linarith

theorem delta_init_le_w {w cI xI td maxPO xPO D : ℕ}
    (hw192 : w ≤ 192) (hcI : cI ≤ 7500) (hxI : xI ≤ 0)
    (hD : D = td + 35 * maxPO + xPO + 1000000) :
    compNatTDI w + (35 * cI + xI) ≤ D := by
  subst hD; dsimp only [compNatTDI]; linarith

theorem delta_cd_le_w {w cC td maxPO xPO D : ℕ}
    (hw192 : w ≤ 192) (hcC : cC ≤ 20000)
    (hD : D = td + 35 * maxPO + xPO + 1000000) :
    compNatTDC w + (35 * cC + 250000) ≤ D := by
  subst hD; dsimp only [compNatTDC]; linarith

theorem delta_res_le_w {w cR td maxPO xPO D : ℕ}
    (hw192 : w ≤ 192) (hcR : cR ≤ 13000)
    (hD : D = td + 35 * maxPO + xPO + 1000000) :
    compNatTDR w + (35 * cR + 0) ≤ D := by
  subst hD; dsimp only [compNatTDR]; linarith

theorem tsp_ge_37250_w (nIO : ℕ) : 37250 ≤ guardedTSP nIO := by
  dsimp only [guardedTSP]; linarith

theorem guardedTDS_mono_w {w a b : ℕ} (h : a ≤ b) :
    bhQueryTightTD w a ≤ guardedTDS w b := by
  dsimp only [guardedTDS, bhQueryTightTD]; linarith

theorem bhQueryTD_mono_w {w a b : ℕ} (h : a ≤ b) :
    bhQueryTD w a ≤ bhQueryTD w b := by
  dsimp only [bhQueryTD]; linarith

theorem delta_handler_le_w {td cL cH maxPO XS xPO D : ℕ}
    (hcL : cL ≤ cH) (hcH : cH ≤ maxPO) (hXS : XS ≤ xPO)
    (hD : D = td + 35 * maxPO + xPO + 1000000) :
    td + (35 * cL + XS) ≤ D := by
  subst hD; linarith

theorem len_le_sessionIOBound_w {m : ℕ} (hm : m ≤ 2) (ℓ qep n : ℕ) :
    m ≤ sessionIOBound ℓ qep n :=
  hm.trans ((by decide : 2 ≤ 512).trans (five12_le_sessionIOBound ℓ qep n))

theorem fin_sR_le_of_xF_w {HB qTot Δ w cFin XF xF S_R : ℕ}
    (hxf : XF ≤ xF)
    (hFin : HB + (qTot + qTot + 2) * Δ + (compNatTDF w + (35 * cFin + xF)) + compNatTSF ≤ S_R) :
    HB + (qTot + qTot + 2) * Δ + (compNatTDF w + (35 * cFin + XF)) + compNatTSF ≤ S_R := by
  linarith

theorem haltedPurePrefixRed2Guarded_tight_size_and_nodes_le_for_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO))
      nIO)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    Rp'.size ≤ 108000000 ∧
      compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
        compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤ 108000000 := by
  subst hRp'
  exact haltedPurePrefixRed2Guarded_tight_size_and_nodes_le S ℓ MP qep w nIO hWin b qStart qs hk hW

theorem haltedPurePrefixRed2Guarded_perKind_cost_le_for_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let cnt := bhKindCounts b qStart qDR
    (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      cnt 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + cnt 1 * (122 * 1690) ≤
      245 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  subst hRp'
  exact haltedPurePrefixRed2Guarded_perKind_cost_le S ℓ MP qep w hw0 b qStart qs hk

theorem preSum_inl_time_le_guardedTSP_w {S : Setup} {ℓ qep w n : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
      (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤
      guardedTSP (sessionIOBound ℓ qep n) := by
  have hEnc := encode_bhG_range_le_of_shortAnsAt t _ hSh
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have h17 : bhAnsBudgetTight S ℓ (.inl (.inl kq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht := compPreSumSer_inl_tS_le S ℓ w Pt (.inl (.inl kq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht; dsimp only [guardedTSP]; omega
  · have h17 : bhAnsBudgetTight S ℓ (.inl (.inr cq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht := compPreSumSer_inl_tS_le S ℓ w Pt (.inl (.inr cq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht; dsimp only [guardedTSP]; omega
  · have hIO := hEnc.trans (bhAnsBudgetTight_le_sessionIOBound S ℓ qep n (.inr ⟨i, sq⟩))
    have ht := bhRespPairSer_time_tight48_sm S ℓ w Pt (π := [true]) (by decide) i sq r
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    have hrdec : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).rdec =
        (e2eTargetGameCodecSat S ℓ Pt w).rdec := rfl
    rw [hq, hrdec] at ht
    have hmul := Nat.mul_le_mul_left 48 hIO
    have hn0 : (navCode ([] : List Bool)).length = 1 := rfl
    generalize (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) = qt at ht ⊢
    dsimp only [compPreSumSer, nsersBranch, nsersPrefixed, List.length_singleton, guardedTSP]
    rw [hn0]; omega

theorem respPair_time_le_of_shortAnsAt_inl_w {S : Setup} {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (ht : ∃ x, t = .inl x)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ 9000000 := by
  obtain ⟨kq | cq, rfl⟩ := ht
  · have hEnc := encode_bhG_range_le_of_shortAnsAt (.inl (.inl kq)) _ hSh
    have h17 : bhAnsBudgetTight S ℓ (.inl (.inl kq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht1 := bhRespPairSer_tS_le S ℓ w Pt (.inl (.inl kq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht1
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht1; omega
  · have hEnc := encode_bhG_range_le_of_shortAnsAt (.inl (.inr cq)) _ hSh
    have h17 : bhAnsBudgetTight S ℓ (.inl (.inr cq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht1 := bhRespPairSer_tS_le S ℓ w Pt (.inl (.inr cq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht1
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht1; omega

private theorem guardPurePrefixRed2_sigma_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).σ = Rp.σ := rfl

private theorem guardPurePrefixRed2_pi_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).π = Rp.π := rfl

private theorem liftPureRed2_pi_w {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) :
    (liftPureRed2 MP R).π = R.π := rfl

theorem haltedPurePrefixRed2Guarded_sigma_eq_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hw0 : 0 < w) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ =
      PrefixExecSigmaTy S ℓ Pt :=
  (guardPurePrefixRed2_sigma_w S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)).trans
    (haltedPurePrefixRed2Sat_sigma_eq S ℓ MP qep w hw0 b qStart qDR qInst k)

theorem haltedPurePrefixRed2Guarded_pi_eq_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hw0 : 0 < w) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).π = .opt .nat :=
  (guardPurePrefixRed2_pi_w S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)).trans
    (liftPureRed2_pi_w MP
      (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k))))

theorem qTot_le_of_two_mul_add_two_w {qTot cap : ℕ} (h : 2 * qTot + 2 ≤ cap) :
    qTot ≤ cap := by linarith

theorem heq_of_eq_proj_w {α : Type} {x y : α} (h : x = y)
    {β : α → Type} (f : (a : α) → β a) : HEq (f x) (f y) := by
  subst h; exact HEq.rfl

theorem uPre_eq_of_sigma_pi_w {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w : ℕ)
    {σ π : Ty (atomicSig ℓ Pt)} (hσ : σ = PrefixExecSigmaTy S ℓ Pt) (hπ : π = .opt .nat) :
    Ty.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π σ)) =
    .sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))) := by
  subst hσ; subst hπ; rfl

theorem uPost_eq_of_sigma_w {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (hσ : σ = PrefixExecSigmaTy S ℓ Pt) :
    Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ =
      .prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt) := by
  subst hσ; rfl

private theorem rpG_init_cd_res_exactX_of_guard_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (A : AnsPred I)
    (E E₀ : ExtCode (atomicPureOps ℓ Pt)) (hE : E = E₀)
    (EC EC₀ : ExtCodeC (atomicPureOps ℓ Pt) I) (hEC : EC = EC₀)
    (Rp' Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (h : Rp' = guardPurePrefixRed2 S ℓ w Rp)
    (hXI : exactX A E₀ EC₀ Rp.init (.cons () .nil) = 0)
    (hXC : ∀ s bOut, exactX A E₀ EC₀ Rp.chDone (.cons s (.cons bOut .nil)) ≤ 250000)
    (hXR : ∀ s pv y, exactX A E₀ EC₀ Rp.resume (.cons s (.cons pv (.cons y .nil))) = 0) :
    exactX A E EC Rp'.init (.cons () .nil) ≤ 0 ∧
      (∀ s bOut, exactX A E EC Rp'.chDone (.cons s (.cons bOut .nil)) ≤ 250000) ∧
      (∀ s pv y, exactX A E EC Rp'.resume (.cons s (.cons pv (.cons y .nil))) ≤ 0) := by
  subst h; subst hE; subst hEC
  exact ⟨hXI.le, hXC, fun s pv y => (hXR s pv y).le⟩

theorem guarded_init_cd_res_exactX_for_rp_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtWidth : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP_args w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
    exactX qcs.A E EC Rp'.init (.cons () .nil) ≤ 0 ∧
      (∀ s bOut, exactX qcs.A E EC Rp'.chDone (.cons s (.cons bOut .nil)) ≤ 250000) ∧
      (∀ s pv y, exactX qcs.A E EC Rp'.resume (.cons s (.cons pv (.cons y .nil))) ≤ 0) :=
  rpG_init_cd_res_exactX_of_guard_w S ℓ w _ E _ hE EC _ hEC Rp'
    (haltedPurePrefixRed2Sat S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k) hRp'
    (prefix_XI_eq_zero S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qDR qInst k)
    (prefix_XC_le S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qDR qInst k)
    (prefix_XR_eq_zero S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qDR qInst k)

theorem haltedPurePrefixRed2Guarded_init_cd_res_cost_le_for_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) :
    Rp'.init.cost ≤ 7500 ∧ Rp'.chDone.cost ≤ 20000 ∧ Rp'.resume.cost ≤ 13000 := by
  subst hRp'
  exact haltedPurePrefixRed2Guarded_init_cd_res_cost_le S ℓ MP qep w hw0 b qStart qDR qInst k

private theorem rpG_roQuery_of_eq_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (A : AnsPred I)
    (E E₀ : ExtCode (atomicPureOps ℓ Pt)) (hE : E = E₀)
    (EC EC₀ : ExtCodeC (atomicPureOps ℓ Pt) I) (hEC : EC = EC₀)
    (Rp' RpG : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (hRp : Rp' = RpG)
    (hCost : ∀ s sec,
      compCostAtL RpG.handlePre
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec))))
            .nil)) ≤ 122 * 1690 ∧
        compCostAtL RpG.handlePost
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec))))
            .nil)) ≤ 122 * 1690)
    (hX : ∀ s sec,
      let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
      exactX A E₀ EC₀ RpG.handlePre
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec))))
            .nil)) ≤ 98 * qlen + 10 * w + 1600000 ∧
        exactX A E₀ EC₀ RpG.handlePost
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec))))
            .nil)) ≤ 98 * qlen + 10 * w + 1600000) :
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    (∀ s sec,
      compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          122 * 1690 ∧
        compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          122 * 1690) ∧
    (∀ s sec,
      let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
      exactX A E EC Rp'.handlePre
          (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          98 * qlen + 10 * w + 1600000 ∧
        exactX A E EC Rp'.handlePost
          (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          98 * qlen + 10 * w + 1600000) := by
  subst hRp; subst hE; subst hEC
  exact ⟨hCost, hX⟩

theorem guarded_roQuery_cost_and_x_for_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMFInst ℓ Pt w hWin)
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    (∀ s sec,
      compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          122 * 1690 ∧
        compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          122 * 1690) ∧
    (∀ s sec,
      let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
      exactX qcs.A E EC Rp'.handlePre
          (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          98 * qlen + 10 * w + 1600000 ∧
        exactX qcs.A E EC Rp'.handlePost
          (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
          98 * qlen + 10 * w + 1600000) :=
  rpG_roQuery_of_eq_w S ℓ w _ E _ hE EC _ hEC Rp' _ hRp'
    (guarded_roQuery_compCostAtL_le S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
    (guarded_XS1_XS2_roQuery_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qDR qInst k)

theorem guarded_qfit12_for_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) :
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let nIO := sessionIOBound ℓ qep n
    (∀ t s, compQFit A (prefixNoSessQDom ℓ Pt MP w (hwPos hWin))
      Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ t s, (BitCodec.encode t).length ≤ nIO →
      compQFit A (prefixStage2QDom ℓ Pt MP w nIO (hwPos hWin))
        Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))) := by
  subst hRp'
  exact ⟨(haltedPrefixGuarded_stage1_compQFit S ℓ MP qep w hWin b qStart qDR qInst k A).2.1,
    (haltedPrefixGuarded_stage2_compQFit S ℓ MP qep w n hWin b qStart qDR qInst k A).2.1⟩

end SimHelpers

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsSim
