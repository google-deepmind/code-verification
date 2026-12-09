/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted in public signatures
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import BhTargetAdvPerInstanceBounded in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import reSampR2 in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat, bhAnsBudgetTight, deqOnAnsPred in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight -- proof-setup: allow-public-import PrefRelocLinearOK in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import RAMPhaseMPrimCountAt in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt -- proof-setup: allow-public-import WCost in wCost_div alias
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsBase
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsProps -- proof-setup: allow-public-import PrefixTrackATightObligations, PrefixFits6TightFor, PrefixReachTightGenFor in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsTouched
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import e2eSessionReSampFn in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import MPrimSessHonest, RAMStage1ChainHonestRespPred, SessHonestAns, modelSessChalPreds in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.PrefixChainWords -- proof-setup: allow-public-import PrefixChainWithin in CompiledHaltedPrefixFlatForNative
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import AdvGameBounded in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow in public signatures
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
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Simulation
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
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsSim
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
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
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Linarith

/-!
# Flat-Link `#67 COMP-SESS-1` Prefix Words & Counts Closer (`HaltedPrefixWordsClose`)

**Not trusted.** Combines `HaltedPrefixWordsBase`, `HaltedPrefixWordsSim`, and
`HaltedPrefixWordsChain` to define `PrefixCountChainWithin`, `PrefixChainHonestPauseOK`,
`PrefixFlatPhasePack`, `CompiledHaltedPrefixFlatForNative`, and prove
`compiledHaltedPrefixFlatForNative_of_trackATight` for the flat-linked Session prologues.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose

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

/-! ## Compatibility Re-Exports from Split Layers -/

export HaltedPrefixWordsBase (div_sub_le_sub_div wCost_div flatPrefixQBufOK1 flatPrefixQBufOK2)
export HaltedPrefixWordsProps (PrefixReachTightGenFor PrefixFits6TightFor
  PrefixTrackATightObligations)


section FlatCloser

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
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsBase (flatPrefixQBufOK1
  flatPrefixQBufOK2 guardPure_liftPure_phases_eval isPow8Tag_imp_noSess isPow8Tag_imp_stage2
  isQueryBoundP_false_zero_local isQueryBoundP_liftC_reSampC_of_compQBound1
  kernel_qb_min_of_coup modelCls1_modelE_eq_false_local prefixLiftExactBuf_imp_flat1
  prefixLiftExactBuf_imp_flat2 prefixPhase_flatQBufOK prefixPhase_mprimCountAt
  roQuery_compQBound1_for_orig unlifted_costs_le_for_orig wireQDom_of_queriesIn_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsSim (PrefixRed2HaltHyp
  PrefixRed2SimHyp allGameQueries_of_fit_w bhQueryKind_eq_zero_or_roQuery
  compNatRC2SaveQ_pccaps_room_layout_w compPreSaveQ_dsPre_tight_strong_w delta_cd_le_w
  delta_handler_le_w delta_init_le_w delta_res_le_w desSerOK_mono_w fb_hb_le_193_w fits_mono_w
  guardedRC2_sR_bounds_scalar_w guardedTDS_mono_w guarded_chain_honest_kernels_of_red2_memOK_w
  guarded_init_cd_res_exactX_for_rp_w guarded_qfit12_for_w guarded_roQuery_cost_and_x_for_w
  haltedPurePrefixRed2Guarded_init_cd_res_cost_le_for_w haltedPurePrefixRed2Guarded_pi_eq_w
  haltedPurePrefixRed2Guarded_sigma_eq_w
  haltedPurePrefixRed2Guarded_tight_size_and_nodes_le_for_w len_le_sessionIOBound_w
  online_fuel_le_a_w post_of_stepAt_evalRAMPhase preSum_inl_time_le_guardedTSP_w
  ramStage1ChainHalts_of_haltHyp_and_canon red2_totalCost_bounds_w
  respPair_time_le_of_shortAnsAt_inl_w roQuery_exactX_le_xPO_w roQuery_fuel_le_b_w
  tsp_ge_37250_w wireBij_impl_to_ans_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsProps (
  PrefixTrackATightObligations bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetMin
  cnt_le_qTot_w guarded_exactX_fin_for_rp_w guarded_exactX_post_for_rp_w
  guarded_exactX_pre_for_rp_w guarded_props_for_rp_w
  haltedPurePrefixRed2Guarded_queriesIn_isPow8Tag_for_w le_of_succ_le_w
  one_le_sessionGameAnsBound_w pred_lt_of_le_w prefixWords_budgets_only_at_w qStart_pos_cnt0_w
  qStart_pos_qTot_w qTot_add_qTot_add_one_w sessionGameAnsBound_le_sessionIOBound_w
  slack_words_ineq_split_scalar twentyThree_w_add_30_le_w two_pow_28_val_le_sessionIOBound_w
  wExec_sum_le_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsChain
  (prefixWords_chainWithin_of_red2_memOK_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsTouched
  (prefixWords_touched6_at_w)

@[expose] def PrefixStage2PostCountWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns : ℕ) (x₂ : Bool) (R : TwoStageRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, Q_rem, snap =>
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ b_out : Bool,
        ∃ qF : ℕ,
          qF ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qF ansChal
            snap (BitCodec.encode b_out ++ BitCodec.encode x₂)
  | fuel + 1, c0, c1, Q_rem, snap =>
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      (∀ b_out : Bool,
        ∃ qF : ℕ,
          qF ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qF ansChal
            snap (BitCodec.encode b_out ++ BitCodec.encode x₂)) ∧
      (∀ gq : (BhG S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tO := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
        ∃ qO : ℕ,
          qO ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.handlePostP tO qO ansChal snap (BitCodec.encode gq) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePostP tO snap
                (BitCodec.encode gq)),
            p.1 ≠ [] →
              PrefixStage2PostCountWithin (Pt := Pt) S ℓ w nIO nAns x₂ R fuel c0' c1'
                (Q_rem - qO) p.2)

/-- Stage-2 paused `R.resumeP` + `PrefixStage2PostCountWithin` certificate. -/
@[expose] def PrefixStage2PausedCountWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₂ c0 c1 Q_rem : ℕ)
    (R : TwoStageRAMTransducer) (snap : RAMSnapshot R.r) : Prop :=
  let W_chal := MPrimG ℓ Pt + SessG ℓ
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
  ∀ x₂ : Bool,
    ∃ qRes : ℕ,
      qRes ≤ Q_rem ∧
      RAMPhaseMPrimCountAt W_chal w R.resumeP R.tRes qRes ansChal snap (BitCodec.encode x₂) ∧
      ∀ p₁ ∈ supportAnsAt (spec := W_chal) ansChal
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R.resumeP R.tRes snap
            (BitCodec.encode x₂)),
        p₁.1 ≠ [] →
          PrefixStage2PostCountWithin (Pt := Pt) S ℓ w nIO nAns x₂ R qFuel₂ c0 c1
            (Q_rem - qRes) p₁.2

/-- Coupled Stage-1 + Stage-2 `MPrimGA` query-count loop certificate along `ansChal`. -/
@[expose] def PrefixStage1LoopCountWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₂ : ℕ) (R : TwoStageRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, Q_rem, snap =>
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ b_out : Bool,
        ∃ qCD : ℕ,
          qCD ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.chDoneP R.tCD qCD ansChal snap (BitCodec.encode b_out) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap
                (BitCodec.encode b_out)),
            ∀ x₂ : Bool,
              ∃ qF : ℕ,
                qF ≤ Q_rem - qCD ∧
                RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qF ansChal
                  p.2 (BitCodec.encode b_out ++ BitCodec.encode x₂)
  | fuel + 1, c0, c1, Q_rem, snap =>
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      (∀ b_out : Bool,
        ∃ qCD : ℕ,
          qCD ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.chDoneP R.tCD qCD ansChal snap (BitCodec.encode b_out) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap
                (BitCodec.encode b_out)),
            ∀ x₂ : Bool,
              ∃ qF : ℕ,
                qF ≤ Q_rem - qCD ∧
                RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qF ansChal
                  p.2 (BitCodec.encode b_out ++ BitCodec.encode x₂)) ∧
      (∀ gq : (BhG S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
        ∃ qPre : ℕ,
          qPre ≤ Q_rem ∧
          RAMPhaseMPrimCountAt W_chal w R.handlePreP tPre qPre ansChal
            snap (BitCodec.encode gq) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
                (BitCodec.encode gq)),
            match p.1 with
            | true :: _ =>
                PrefixStage2PausedCountWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ c0' c1'
                  (Q_rem - qPre) R p.2
            | false :: _ =>
                PrefixStage1LoopCountWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ R fuel c0' c1'
                  (Q_rem - qPre) p.2
            | [] => True)

/-- **Full 2-stage cumulative `MPrimGA` query-count chain certificate (`PrefixCountChainWithin`):**
bounds total Stage-1 + Stage-2 `MPrimGA` query count by `Q_R` along `ansChal` (exact count twin
of `PrefixChainWithin`). -/
@[expose] def PrefixCountChainWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₁ qFuel₂ cnt0 cnt1 Q_R : ℕ)
    (R : TwoStageRAMTransducer) : Prop :=
  let W_chal := MPrimG ℓ Pt + SessG ℓ
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
  ∃ qI : ℕ,
    qI ≤ Q_R ∧
    RAMPhaseMPrimCountAt W_chal w R.initP R.tInit qI ansChal
      (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
    ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (BitCodec.encode ())),
      PrefixStage1LoopCountWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ R qFuel₁ cnt0 cnt1
        (Q_R - qI) p.2

private theorem PrefixCountChainWithin.of_perPhase {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot cnt0 cnt1 Q_R : ℕ}
    {R : TwoStageRAMTransducer}
    (Inv1 : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvDone : Bool → RAMSnapshot R.r → Prop)
    (InvPaused : ℕ → ℕ → RAMSnapshot R.r → Prop)
    (Inv2 : Bool → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (qInit qCD qRes qFin : ℕ)
    (qPreK qPostK : Fin 2 → ℕ)
    (hInit :
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      RAMPhaseMPrimCountAt W_chal w R.initP R.tInit qInit ansChal
        (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
      ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (BitCodec.encode ())),
        Inv1 qTot cnt0 cnt1 p.2)
    (hCD : ∀ {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv1 m c0 c1 snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ b_out : Bool,
        RAMPhaseMPrimCountAt W_chal w R.chDoneP R.tCD qCD ansChal snap (BitCodec.encode b_out) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap
              (BitCodec.encode b_out)),
          InvDone b_out p.2)
    (hFinDone : ∀ {b_out : Bool} {snap : RAMSnapshot R.r}, InvDone b_out snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ x₂ : Bool,
        RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qFin ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂))
    (hPre : ∀ {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv1 (m + 1) c0 c1 snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ gq : (BhG S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
        RAMPhaseMPrimCountAt W_chal w R.handlePreP tPre (qPreK ki) ansChal
          snap (BitCodec.encode gq) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
              (BitCodec.encode gq)),
          match p.1 with
          | true :: _ => InvPaused c0' c1' p.2
          | false :: _ => Inv1 m c0' c1' p.2
          | [] => True)
    (hRes : ∀ {c0 c1 : ℕ} {snap : RAMSnapshot R.r}, InvPaused c0 c1 snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ x₂ : Bool,
        RAMPhaseMPrimCountAt W_chal w R.resumeP R.tRes qRes ansChal snap (BitCodec.encode x₂) ∧
        ∀ p₁ ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.resumeP R.tRes snap
              (BitCodec.encode x₂)),
          p₁.1 ≠ [] → Inv2 x₂ qTot c0 c1 p₁.2)
    (hPost : ∀ {x₂ : Bool} {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv2 x₂ (m + 1) c0 c1 snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ gq : (BhG S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tO := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
        RAMPhaseMPrimCountAt W_chal w R.handlePostP tO (qPostK ki) ansChal
          snap (BitCodec.encode gq) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePostP tO snap
              (BitCodec.encode gq)),
          p.1 ≠ [] → Inv2 x₂ m c0' c1' p.2)
    (hFinPost : ∀ {x₂ : Bool} {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv2 x₂ m c0 c1 snap →
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
      ∀ b_out : Bool,
        RAMPhaseMPrimCountAt W_chal w R.finishP R.tFin qFin ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂))
    (hQ :
      qInit + qTot * max (qPreK 0) (qPreK 1) + max qCD (qRes + qTot * max (qPostK 0) (qPostK 1)) +
          qFin ≤ Q_R ∨
      qInit + cnt0 * max (qPreK 0) (qPostK 0) + cnt1 * max (qPreK 1) (qPostK 1) +
          max qCD qRes + qFin ≤ Q_R) :
    PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot cnt0 cnt1 Q_R R := by
  have hStage2 : ∀ (x₂ : Bool) (m c0 c1 Q_rem : ℕ) (snap : RAMSnapshot R.r),
      Inv2 x₂ m c0 c1 snap →
      (m * max (qPostK 0) (qPostK 1) + qFin ≤ Q_rem ∨
        c0 * qPostK 0 + c1 * qPostK 1 + qFin ≤ Q_rem) →
      PrefixStage2PostCountWithin (Pt := Pt) S ℓ w nIO nAns x₂ R m c0 c1 Q_rem snap := by
    intro x₂ m
    induction m with
    | zero =>
        intro c0 c1 Q_rem snap hI2 hq2 b_out
        exact ⟨qFin, by omega, hFinPost hI2 b_out⟩
    | succ m ih =>
        intro c0 c1 Q_rem snap hI2 hq2
        refine ⟨fun b_out => ⟨qFin, by omega, hFinPost hI2 b_out⟩, fun gq hLen hKindPos => ?_⟩
        obtain ⟨hQO, hNext2⟩ := hPost hI2 gq hLen hKindPos
        let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
        have hQ_step :
            qPostK ki ≤ Q_rem ∧
            (m * max (qPostK 0) (qPostK 1) + qFin ≤ Q_rem - qPostK ki ∨
              (if bhQueryKind gq = 1 then c0 else c0 - 1) * qPostK 0 +
                (if bhQueryKind gq = 1 then c1 - 1 else c1) * qPostK 1 + qFin ≤
                  Q_rem - qPostK ki) := by
          rcases hq2 with hU | hK
          · have hm1 : (m + 1) * max (qPostK 0) (qPostK 1) =
                m * max (qPostK 0) (qPostK 1) + max (qPostK 0) (qPostK 1) := Nat.succ_mul _ _
            by_cases hk1 : bhQueryKind gq = 1 <;>
              simp only [ki, hk1, ↓reduceIte] <;>
              have := Nat.le_max_left (qPostK 0) (qPostK 1) <;>
              have := Nat.le_max_right (qPostK 0) (qPostK 1) <;>
              exact ⟨by omega, Or.inl (by omega)⟩
          · by_cases hk1 : bhQueryKind gq = 1
            · simp only [ki, hk1, ↓reduceIte] at hKindPos ⊢
              have hc1_eq : (c1 - 1 + 1) * qPostK 1 = (c1 - 1) * qPostK 1 + qPostK 1 :=
                Nat.succ_mul _ _
              rw [Nat.sub_add_cancel hKindPos] at hc1_eq
              exact ⟨by omega, Or.inr (by omega)⟩
            · simp only [ki, hk1, ↓reduceIte] at hKindPos ⊢
              have hc0_eq : (c0 - 1 + 1) * qPostK 0 = (c0 - 1) * qPostK 0 + qPostK 0 :=
                Nat.succ_mul _ _
              rw [Nat.sub_add_cancel hKindPos] at hc0_eq
              exact ⟨by omega, Or.inr (by omega)⟩
        exact ⟨qPostK ki, hQ_step.1, hQO,
          fun p hp hNe => ih _ _ _ p.2 (hNext2 p hp hNe) hQ_step.2⟩
  have hStage1 : ∀ (m c0 c1 Q_rem : ℕ) (snap : RAMSnapshot R.r),
      c0 ≤ cnt0 → c1 ≤ cnt1 →
      Inv1 m c0 c1 snap →
      (m * max (qPreK 0) (qPreK 1) + max qCD (qRes + qTot * max (qPostK 0) (qPostK 1)) + qFin ≤ Q_rem ∨
        c0 * max (qPreK 0) (qPostK 0) + c1 * max (qPreK 1) (qPostK 1) + max qCD qRes + qFin ≤ Q_rem) →
      PrefixStage1LoopCountWithin (Pt := Pt) S ℓ w nIO nAns qTot R m c0 c1 Q_rem snap := by
    intro m
    induction m with
    | zero =>
        intro c0 c1 Q_rem snap _ _ hI1 hq1 b_out
        obtain ⟨hQCD, hDone⟩ := hCD hI1 b_out
        have hQCD_le : qCD + qFin ≤ Q_rem := by
          have := Nat.le_max_left qCD (qRes + qTot * max (qPostK 0) (qPostK 1))
          have := Nat.le_max_left qCD qRes
          rcases hq1 with hU | hK <;> omega
        exact ⟨qCD, by omega, hQCD, fun p hp x₂ => ⟨qFin, by omega, hFinDone (hDone p hp) x₂⟩⟩
    | succ m ih =>
        intro c0 c1 Q_rem snap hc0Le hc1Le hI1 hq1
        refine ⟨fun b_out => ?_, fun gq hLen hKindPos => ?_⟩
        · obtain ⟨hQCD, hDone⟩ := hCD hI1 b_out
          have hQCD_le : qCD + qFin ≤ Q_rem := by
            have := Nat.le_max_left qCD (qRes + qTot * max (qPostK 0) (qPostK 1))
            have := Nat.le_max_left qCD qRes
            rcases hq1 with hU | hK <;> omega
          exact ⟨qCD, by omega, hQCD, fun p hp x₂ => ⟨qFin, by omega, hFinDone (hDone p hp) x₂⟩⟩
        · obtain ⟨hQPre, hNext1⟩ := hPre hI1 gq hLen hKindPos
          let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
          let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
          let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
          have hc0'Le : c0' ≤ cnt0 := by dsimp [c0']; split_ifs <;> omega
          have hc1'Le : c1' ≤ cnt1 := by dsimp [c1']; split_ifs <;> omega
          have hQ_step :
              qPreK ki ≤ Q_rem ∧
              (m * max (qPreK 0) (qPreK 1) +
                  max qCD (qRes + qTot * max (qPostK 0) (qPostK 1)) + qFin ≤ Q_rem - qPreK ki ∨
                c0' * max (qPreK 0) (qPostK 0) + c1' * max (qPreK 1) (qPostK 1) +
                  max qCD qRes + qFin ≤ Q_rem - qPreK ki) ∧
              (qRes + qTot * max (qPostK 0) (qPostK 1) + qFin ≤ Q_rem - qPreK ki ∨
                qRes + c0' * qPostK 0 + c1' * qPostK 1 + qFin ≤ Q_rem - qPreK ki) := by
            rcases hq1 with hU | hK
            · have hm1 : (m + 1) * max (qPreK 0) (qPreK 1) =
                  m * max (qPreK 0) (qPreK 1) + max (qPreK 0) (qPreK 1) := Nat.succ_mul _ _
              have hMaxR := Nat.le_max_right qCD (qRes + qTot * max (qPostK 0) (qPostK 1))
              by_cases hk1 : bhQueryKind gq = 1 <;>
                simp only [ki, hk1, ↓reduceIte] <;>
                have := Nat.le_max_left (qPreK 0) (qPreK 1) <;>
                have := Nat.le_max_right (qPreK 0) (qPreK 1) <;>
                exact ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
            · have hMaxR := Nat.le_max_right qCD qRes
              have hc0Post : c0' * qPostK 0 ≤ c0' * max (qPreK 0) (qPostK 0) :=
                Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
              have hc1Post : c1' * qPostK 1 ≤ c1' * max (qPreK 1) (qPostK 1) :=
                Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
              by_cases hk1 : bhQueryKind gq = 1
              · simp only [ki, c0', c1', hk1, ↓reduceIte] at hKindPos hc0Post hc1Post ⊢
                have hc1_eq : (c1 - 1 + 1) * max (qPreK 1) (qPostK 1) =
                    (c1 - 1) * max (qPreK 1) (qPostK 1) + max (qPreK 1) (qPostK 1) :=
                  Nat.succ_mul _ _
                rw [Nat.sub_add_cancel hKindPos] at hc1_eq
                have := Nat.le_max_left (qPreK 1) (qPostK 1)
                exact ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
              · simp only [ki, c0', c1', hk1, ↓reduceIte] at hKindPos hc0Post hc1Post ⊢
                have hc0_eq : (c0 - 1 + 1) * max (qPreK 0) (qPostK 0) =
                    (c0 - 1) * max (qPreK 0) (qPostK 0) + max (qPreK 0) (qPostK 0) :=
                  Nat.succ_mul _ _
                rw [Nat.sub_add_cancel hKindPos] at hc0_eq
                have := Nat.le_max_left (qPreK 0) (qPostK 0)
                exact ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
          refine ⟨qPreK ki, hQ_step.1, hQPre, fun p hp => ?_⟩
          have hpInv := hNext1 p hp
          rcases hp1 : p.1 with _ | ⟨_ | _, _⟩
          · trivial
          · rw [hp1] at hpInv
            exact ih c0' c1' _ p.2 hc0'Le hc1'Le hpInv hQ_step.2.1
          · rw [hp1] at hpInv
            intro x₂
            obtain ⟨hQRes, hNextRes⟩ := hRes hpInv x₂
            have hQ2_sub : qRes ≤ Q_rem - qPreK ki ∧
                (qTot * max (qPostK 0) (qPostK 1) + qFin ≤ Q_rem - qPreK ki - qRes ∨
                  c0' * qPostK 0 + c1' * qPostK 1 + qFin ≤ Q_rem - qPreK ki - qRes) := by
              rcases hQ_step.2.2 with hU2 | hK2
              · exact ⟨by omega, Or.inl (by omega)⟩
              · exact ⟨by omega, Or.inr (by omega)⟩
            exact ⟨qRes, hQ2_sub.1, hQRes, fun p₁ hp₁ hNe =>
              hStage2 x₂ qTot c0' c1' _ p₁.2 (hNextRes p₁ hp₁ hNe) hQ2_sub.2⟩
  obtain ⟨hQI, hI0⟩ := hInit
  have hQI_le : qInit ≤ Q_R ∧
      (qTot * max (qPreK 0) (qPreK 1) + max qCD (qRes + qTot * max (qPostK 0) (qPostK 1)) + qFin ≤
          Q_R - qInit ∨
        cnt0 * max (qPreK 0) (qPostK 0) + cnt1 * max (qPreK 1) (qPostK 1) +
          max qCD qRes + qFin ≤ Q_R - qInit) := by
    rcases hQ with hU | hK
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr (by omega)⟩
  exact ⟨qInit, hQI_le.1, hQI, fun p hp =>
    hStage1 qTot cnt0 cnt1 _ p.2 le_rfl le_rfl (hI0 p hp) hQI_le.2⟩

/-- Honest Stage-1 pause output-length & `bhAnsBudgetTight` (`2 ^ 17`) certificate along
`MPrimSessHonest ℓ` (ensures `wrapHaltCap` never aborts on honest `handlePreP` / `resumeP` outputs). -/
@[expose] def PrefixStage1LoopHonestPauseOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO : ℕ) (R : TwoStageRAMTransducer) :
    ℕ → RAMSnapshot R.r → Prop
  | 0, _ => True
  | fuel + 1, snap =>
      ∀ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO →
        ∀ p ∈ support (simulateQ (restrictHonest (MPrimSessHonest ℓ))
            (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game t) snap (BitCodec.encode t))),
          match p.1 with
          | true :: chBits => bhAnsBudgetTight S ℓ t = 2 ^ 17 ∧ chBits.length = 768
          | false :: _ => PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R fuel p.2
          | [] => False

/-- Entry-to-Stage-1 honest pause certificate (`PrefixChainHonestPauseOK`). -/
@[expose] def PrefixChainHonestPauseOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO qFuel₁ : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  ∀ p₀ ∈ support (simulateQ (restrictHonest (MPrimSessHonest ℓ))
      (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.initP R.tInit
        (RAMSnapshot.empty R.r) (BitCodec.encode ()))),
    PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R qFuel₁ p₀.2

private theorem ramRunHaltsAt_mono_post_mem_w {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, memOK snap.touched → post₁ out snap → post₂ out snap) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₁ fuel c →
      _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₂ fuel c
  | 0, _, h => False.elim h
  | fuel + 1, c, h => by
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun st hst => ?_⟩
      have hst' := h.2.2.2.2.2 st hst
      cases st with
      | fault => exact hst'
      | next c' => exact ramRunHaltsAt_mono_post_mem_w hImp hst'
      | halt out c' => exact ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1,
          hImp out ⟨c'.data, c'.touched⟩ hst'.2.2.2.1 hst'.2.2.2.2⟩

private theorem ramPhaseHaltsStepAt_mono_post_mem_w {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hImp : ∀ out snap', memOK snap'.touched → post₁ out snap' → post₂ out snap')
    (h : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post₁ snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post₂ snap bs :=
  let ⟨c₀, hL, hR⟩ := h
  ⟨c₀, hL, ramRunHaltsAt_mono_post_mem_w hImp hR⟩

/-- Direct 6-phase `RAMPhaseHaltsStepAt` + `RAMPhaseMPrimCountAt` + `RAMPhaseMPrimWordsAt` +
`RAMPhaseCanonQueriesWhere` pack for `R : TwoStageRAMTransducer` over `(Inv1, InvPau, Inv2)`
where `chDoneP` lands in `Inv2 qTot` (independent of `bOut`) and `finishP` accepts any `(bOut, x₂)`,
allowing one-call instantiation of `FlatModelSpec` and `FlatCliSpec` via `FlatPrefixWrap.wrapHaltCap2`. -/
structure PrefixFlatPhasePack {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qTot S_R Q_R W_R : ℕ) (counts : Fin 2 → ℕ)
    (R : TwoStageRAMTransducer) : Type where
  Inv1 : ℕ → RAMSnapshot R.r → Prop
  InvPau : (BhG S ℓ).Domain → RAMSnapshot R.r → Prop
  Inv2 : ℕ → RAMSnapshot R.r → Prop
  qI : ℕ
  qC : ℕ
  qR : ℕ
  qF : ℕ
  qPreM : Fin 2 → ℕ
  qPostM : Fin 2 → ℕ
  wI : ℕ
  wC : ℕ
  wR : ℕ
  wF : ℕ
  wPreM : Fin 2 → ℕ
  wPostM : Fin 2 → ℕ
  hQSum :
    (qI + qTot * max (qPreM 0) (qPreM 1) + max qC (qR + qTot * max (qPostM 0) (qPostM 1)) + qF ≤ Q_R) ∨
    (qI + counts 0 * max (qPreM 0) (qPostM 0) + counts 1 * max (qPreM 1) (qPostM 1) + max qC qR + qF ≤ Q_R)
  hWSum :
    wI + counts 0 * max (wPreM 0) (wPostM 0) + counts 1 * max (wPreM 1) (wPostM 1) + max wC wR + wF ≤ W_R
  hInit :
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    (∃ Q ≤ R.tInit, RAMPhaseHaltsStepAt W w R.initP R.tInit Q S_R ansW memOK
      (fun _ snap₀ => Inv1 qTot snap₀) (RAMSnapshot.empty R.r) []) ∧
    RAMPhaseMPrimCountAt W w R.initP R.tInit qI ansW (RAMSnapshot.empty R.r) [] ∧
    RAMPhaseMPrimWordsAt W w R.initP R.tInit wI ansW (RAMSnapshot.empty R.r) [] ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.initP R.tInit ansW (RAMSnapshot.empty R.r) []
  hPre : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (gq : (BhG S ℓ).Domain),
    Inv1 (m + 1) snap → (BitCodec.encode gq).length ≤ nIO →
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let ki := bhQueryKind gq
    let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
    (∃ Q ≤ tPre, RAMPhaseHaltsStepAt W w R.handlePreP tPre Q S_R ansW memOK
      (fun outBits snap' =>
        match outBits with
        | true :: chBits =>
            (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
            InvPau gq snap'
        | false :: respBits =>
            respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
            Inv1 m snap' ∧
            respBits.length ≤ bhAnsBudgetTight S ℓ gq
        | [] => True)
      snap (BitCodec.encode gq)) ∧
    RAMPhaseMPrimCountAt W w R.handlePreP tPre (qPreM ki) ansW snap (BitCodec.encode gq) ∧
    RAMPhaseMPrimWordsAt W w R.handlePreP tPre (wPreM ki) ansW snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.handlePreP tPre ansW snap (BitCodec.encode gq)
  hCD : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (bOut : Bool),
    Inv1 m snap →
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    (∃ Q ≤ R.tCD, RAMPhaseHaltsStepAt W w R.chDoneP R.tCD Q S_R ansW memOK
      (fun chBits snap' =>
        (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
        Inv2 qTot snap')
      snap [bOut]) ∧
    RAMPhaseMPrimCountAt W w R.chDoneP R.tCD qC ansW snap [bOut] ∧
    RAMPhaseMPrimWordsAt W w R.chDoneP R.tCD wC ansW snap [bOut] ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.chDoneP R.tCD ansW snap [bOut]
  hRes : ∀ (gq : (BhG S ℓ).Domain) (snap : RAMSnapshot R.r) (x₂ : Bool),
    InvPau gq snap →
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    (∃ Q ≤ R.tRes, RAMPhaseHaltsStepAt W w R.resumeP R.tRes Q S_R ansW memOK
      (fun respBits snap₁ =>
        respBits = [] ∨
          (respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
            Inv2 qTot snap₁ ∧
            respBits.length ≤ bhAnsBudgetTight S ℓ gq))
      snap [x₂]) ∧
    RAMPhaseMPrimCountAt W w R.resumeP R.tRes qR ansW snap [x₂] ∧
    RAMPhaseMPrimWordsAt W w R.resumeP R.tRes wR ansW snap [x₂] ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) R.resumeP R.tRes ansW snap [x₂]
  hPost : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (gq : (BhG S ℓ).Domain),
    Inv2 (m + 1) snap → (BitCodec.encode gq).length ≤ nIO →
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let ki := bhQueryKind gq
    let tPost := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
    (∃ Q ≤ tPost, RAMPhaseHaltsStepAt W w R.handlePostP tPost Q S_R ansW memOK
      (fun respBits snap' =>
        respBits = [] ∨
          (respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
            Inv2 m snap' ∧
            (isBhDlOrIj gq → respBits.length ≤ 8 * ℓ + 1024)))
      snap (BitCodec.encode gq)) ∧
    RAMPhaseMPrimCountAt W w R.handlePostP tPost (qPostM ki) ansW snap (BitCodec.encode gq) ∧
    RAMPhaseMPrimWordsAt W w R.handlePostP tPost (wPostM ki) ansW snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) R.handlePostP tPost ansW snap (BitCodec.encode gq)
  hFin : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (bOut x₂ : Bool),
    Inv2 m snap →
    let W := MPrimG ℓ Pt + SessG ℓ
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    (∃ Q ≤ R.tFin, RAMPhaseHaltsStepAt W w R.finishP R.tFin Q S_R ansW memOK
      (fun _ _ => True) snap [bOut, x₂]) ∧
    RAMPhaseMPrimCountAt W w R.finishP R.tFin qF ansW snap [bOut, x₂] ∧
    RAMPhaseMPrimWordsAt W w R.finishP R.tFin wF ansW snap [bOut, x₂] ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) R.finishP R.tFin ansW snap [bOut, x₂]

/-- **Flat-link-ready compiled `#67` (`prefixRedG`) transducer certificate
(`CompiledHaltedPrefixFlatForNative`):** extends `CompiledHaltedPrefixWordsForNativeLinear (2 ^ 28)`
on the **exact same** `R : TwoStageRAMTransducer` with `R.descBits ≤ 229691774`,
`PrefixCountChainWithin ... (2 * c_min) R`, exact `flatPrefixQBufOK1` / `flatPrefixQBufOK2`
canonical query buffers, and `PrefixChainHonestPauseOK`! -/
@[expose] def CompiledHaltedPrefixFlatForNative {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n : ℕ) (hWin : RAMWordWindow w),
    modelWireMin ≤ n →
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec;
    ∀ k < qStart,
      ∃ (R : TwoStageRAMTransducer) (c_R1 c_R2 W_R_exec : ℕ),
        R.descBits ≤ 229691774 ∧
        PrefRelocLinearOK R (2 ^ 28) ∧
        R.r ≤ 252 ∧
        c_R1 ≤ 2 * c_min ∧
        c_R2 ≤ 2 * c_min ∧
        PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1)
          W_R_exec R ∧
        PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1)
          (2 * c_min) R ∧
        (∃ (S_R T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ),
          S_R ≤
            2 * (modelRAMTime S ℓ qep b qStart qs nIO +
              modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
          2 * T_unif +
            16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
              qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
            3 * modelRAMTime S ℓ qep b qStart qs nIO +
              2 ^ 17 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ ∧
          2 * T_split +
            16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
              counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
            3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO +
              2 ^ 17 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ∧
          2 * min T_unif T_split +
            16 * min
              (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
                qRes + qTot * max (qPostK 0) (qPostK 1) + qFin)
              (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
                counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) +
            600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
            4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
          2 * T_split + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
            4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
          R.tPre ≤ T_unif ∧
          R.tPost ≤ T_unif ∧
          RAMTwoStageTotalTime R qTot T_unif ∧
          RAMKindBudget2 R w nIO 2 counts T_split ∧
          RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
            qInit qCD qRes qFin qPreK qPostK nIO nIO
            S_R ansChal ansChal (fun _ => True)
            (flatPrefixQBufOK1 Pt ℓ) (flatPrefixQBufOK2 Pt ℓ nIO) ∧
          Nonempty (PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R (2 * c_min) W_R_exec counts R)) ∧
        RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
          (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
          (fun _ => True) (fun _ _ => True)
          (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) ∧
        PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R ∧
        (∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
          BhTargetAdvPerInstanceBounded S oa b qStart qs →
          AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa →
          (∀ j : Fin 2,
            IsQueryBoundP
              (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
              (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
              (![0, min c_R1 c] j)) ∧
          (∀ p ∈ support
              (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
            ∀ (flip : Bool) (j : Fin 2),
              IsQueryBoundP
                (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                  (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
                (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
                (![qs k, min c_R2 c] j))) ∧
        (∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
          BhTargetAdvPerInstanceBounded S B_A b qStart qs →
          AllGameQueriesFit nIO B_A →
          ∀ flip : Bool,
            let hw0 := pos_of_ramWordWindow hWin
            let oa_raw := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A)
            let oa_rs := stageOneAsProbComp
              ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1
                (fun _ => B_A) () qTot false)
            ∃ J : ProbComp ((PrefixCtx × _) × (PrefixCtx × _)),
              Prod.fst <$> J =ᵈ oa_rs ∧
              Prod.snd <$> J =ᵈ oa_raw ∧
              ∀ p ∈ support J,
                p.1.1 = p.2.1 ∧
                deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
                  ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2
                    p.1.2 flip qTot false)
                  (prefixStage2 (S := S) MP_args w qTot c R p.2.2 flip))

private theorem haltedPurePrefixRed2Guarded_phase_mprimQB_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ}
    (R0 : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hR0 : R0 = (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).prefixRed k)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = guardPurePrefixRed2 S ℓ w
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R0)))) :
    let P1 := fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
    (∀ ρ, IsQueryBoundP (Rp'.init.eval ρ) P1 R0.init.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.chDone.eval ρ) P1 R0.chDone.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.resume.eval ρ) P1 R0.resume.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.finish.eval ρ) P1 R0.finish.cost) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePre.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePre.cost 1689 else R0.handlePre.cost)) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePost.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePost.cost 1689 else R0.handlePost.cost)) := by
  subst hRp'
  intro P1
  let fn := e2eSessionReSampFn ℓ Pt w hw0
  let I := e2eSessionTargetIfaceR ℓ Pt w hw0
  let RpG := guardPurePrefixRed2 S ℓ w (liftPureRed2 MP (withCodec2Sat w (reSampR2 fn R0)))
  obtain ⟨hEvI, hEvC, hEvR, hEvF, hEvP, hEvO⟩ := guardPure_liftPure_phases_eval (S := S) MP hw0 R0
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  have hcost : ∀ o io, modelRawTbl ℓ Pt (SessG ℓ) MP o = some io →
      1 ≤ (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost o :=
    fun o io hio => (htbl o io hio).1
  have hwTag_op : ∀ g z,
      P1 ((withOpQ I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).enc g z) →
      1 ≤ wOp I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) g := by
    rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
    · exact le_rfl
    · cases hs
    · change modelCls ℓ Pt (SessG ℓ).Domain 1 ((modelE ℓ Pt (SessG ℓ)).emb (I.enc g z)) = true at hp
      exact absurd hp (by simp [modelCls1_modelE_eq_false_local])
  have hU_op : ∀ m', ((withOpQ I (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).fwdU m').IsQueryBoundP P1 0 :=
    fwdU_withOpQ_isQueryBoundP_zero P1
      (fun m'' => by
        dsimp only [P1]
        simp only [modelCls1_modelE_eq_false_local, Bool.false_eq_true]
        exact isQueryBoundP_false_zero_local (I.fwdU m''))
  have hLiftedStatic : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (c0 : Comp _ (e2eSessionTargetIface ℓ Pt) Γ u) (ρ : Env Γ),
      IsQueryBoundP
        ((Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
          (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
            (reSampC fn c0))).eval ρ)
        P1 c0.cost := by
    intro Γ u c0 ρ
    rw [Comp.inlR_eval]
    exact isQueryBoundP_liftC_reSampC_of_compQBound1 fn (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) P1 hcost hwTag_op hU_op (.static c0 ρ le_rfl)
  have hKind01_t : ∀ t : (BhG S ℓ).Domain,
      bhQueryKind t = 0 ∨ ∃ sec, t = .inl (.inl (.roQuery sec)) := by
    rintro ((kq | _) | _)
    · cases kq with
      | roQuery sec => exact Or.inr ⟨sec, rfl⟩
      | _ => exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  have hI : ∀ ρ, IsQueryBoundP (RpG.init.eval ρ) P1 R0.init.cost := fun ρ => by
    rw [hEvI ρ]; exact hLiftedStatic R0.init ρ
  have hC : ∀ ρ, IsQueryBoundP (RpG.chDone.eval ρ) P1 R0.chDone.cost := fun ρ => by
    rw [hEvC ρ]; exact hLiftedStatic R0.chDone ρ
  have hR : ∀ ρ, IsQueryBoundP (RpG.resume.eval ρ) P1 R0.resume.cost := fun ρ => by
    rw [hEvR ρ]; exact hLiftedStatic R0.resume ρ
  have hF : ∀ ρ, IsQueryBoundP (RpG.finish.eval ρ) P1 R0.finish.cost := fun ρ => by
    rw [hEvF ρ]; exact hLiftedStatic R0.finish ρ
  have hP : ∀ (t : (BhG S ℓ).Domain) (s : R0.σ.denote),
      IsQueryBoundP (RpG.handlePre.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePre.cost 1689 else R0.handlePre.cost) := by
    intro t s
    rw [hEvP s ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)]
    by_cases hb : (qEncBundle32OkPureE S ℓ Pt).eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) = true
    · simp only [hb, ↓reduceIte]
      rcases hKind01_t t with hk0 | ⟨sec, rfl⟩
      · have hne : bhQueryKind t ≠ 1 := by rw [hk0]; decide
        simp only [hne, ↓reduceIte]
        exact hLiftedStatic R0.handlePre _
      · have hk1 : bhQueryKind (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain) = 1 := rfl
        simp only [hk1, ↓reduceIte]
        exact isQueryBoundP_min _ (hLiftedStatic R0.handlePre _)
          (by
            rw [e2eTargetGameCodecSat_qenc_inl, Comp.inlR_eval]
            exact isQueryBoundP_liftC_reSampC_of_compQBound1 fn (modelE ℓ Pt (SessG ℓ))
              (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) P1 hcost hwTag_op hU_op
              (roQuery_compQBound1_for_orig S ℓ Pt MP qep b qStart
                (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k R0 hR0 s sec).1)
    · simp only [hb]; exact (isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _)
  have hO : ∀ (t : (BhG S ℓ).Domain) (s : R0.σ.denote),
      IsQueryBoundP (RpG.handlePost.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePost.cost 1689 else R0.handlePost.cost) := by
    intro t s
    rw [hEvO s ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)]
    by_cases hb : (qEncBundle32OkPureE S ℓ Pt).eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) = true
    · simp only [hb, ↓reduceIte]
      rcases hKind01_t t with hk0 | ⟨sec, rfl⟩
      · have hne : bhQueryKind t ≠ 1 := by rw [hk0]; decide
        simp only [hne, ↓reduceIte]
        exact hLiftedStatic R0.handlePost _
      · have hk1 : bhQueryKind (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain) = 1 := rfl
        simp only [hk1, ↓reduceIte]
        exact isQueryBoundP_min _ (hLiftedStatic R0.handlePost _)
          (by
            rw [e2eTargetGameCodecSat_qenc_inl, Comp.inlR_eval]
            exact isQueryBoundP_liftC_reSampC_of_compQBound1 fn (modelE ℓ Pt (SessG ℓ))
              (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) P1 hcost hwTag_op hU_op
              (roQuery_compQBound1_for_orig S ℓ Pt MP qep b qStart
                (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k R0 hR0 s sec).2)
    · simp only [hb]; exact (isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _)
  exact ⟨hI, hC, hR, hF, hP, hO⟩

set_option maxHeartbeats 600000 in
private theorem prefixCounts_and_flatQBuf_of_red2_memOK_w {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nAns nIO qTot : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hqTot : qTot = b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hnAns_le : nAns ≤ nIO)
    (hLaw : LawfulBitCodec Pt) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (hRpEq : Rp = haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp)
    (hU : RedQueriesIn2 e2eActiveTag Rp)
    (hPow8 : QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp.init ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp.chDone ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp.resume ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp.finish)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (extraTbl_ok : ExtraPureMFTblOK ℓ w extraTbl)
    (qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0))
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (hqc_eq : qc = prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)
    (hA_eq : A = prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO)
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ)
    (S_R qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (hPau217 : ∀ t, PausedT₀ t → bhAnsBudgetTight S ℓ t = 2 ^ 17)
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
    (hb_len_fn : ∀ bOut : Bool, ((prefixWire S ℓ Pt).cAOut.encode bOut).length ≤ nIO)
    (hy_len_fn : ∀ y : Bool, ((prefixWire S ℓ Pt).cIn₂.encode y).length ≤ nIO)
    (hQFit1 : ∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      WireQDom (prefixLiftIface ℓ Pt MP w hw0) A (prefixNoSessQDom ℓ Pt MP w hw0)
        (wireEval Rp.handlePre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))))
    (hQFit2 : ∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      (BitCodec.encode t).length ≤ nIO →
      WireQDom (prefixLiftIface ℓ Pt MP w hw0) A (prefixStage2QDom ℓ Pt MP w nIO hw0)
        (wireEval Rp.handlePost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))))
    (hqc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
      A 35 e2eActiveTag qc)
    (honest_to_A :
      let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
      ∀ g z a, MPrimSessHonest ℓ (e.toQ ⟨g, z⟩) a → A g z (e.ansBack ⟨g, z⟩ a))
    (hReach :
      let J := prefixLiftIface ℓ Pt MP w hw0
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      (∀ v ∈ gsupp J A (wireEval Rp.init (.cons () .nil)), Reach1 qTot v.2) ∧
      (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, Q_in t →
        ∀ v ∈ gsupp J A (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v))
    (hDS_pre_str :
      let J := prefixLiftIface ℓ Pt MP w hw0
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let ws := prefixWire S ℓ Pt
      let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
        fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
      ∀ m t snap s, (BitCodec.encode t).length ≤ nIO → m < qTot →
        Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        rc.pre.tPre + (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.pre
          (compilePhase w E EC rc.pre Rp.handlePre) (compLen E EC Rp.handlePre)
          (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (fun p o => match o with
            | .inl (v, s') =>
                ∃ resp, p.1 = false :: resp ∧
                  resp = @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t)
                    ((bhGame S ℓ).decR t resp) ∧
                  (bhGame S ℓ).decR t resp = Cd.rdec t v ∧
                  respOK t (Cd.rdec t v) ∧ Inv1 m p.2 s'
            | .inr (c, pv, s') =>
                PausedT₀ t ∧ ∃ chBits, p.1 = true :: chBits ∧ chBits.length = 768 ∧
                  ws.cCh.decode chBits = some (c, []) ∧ ws.cCh.decodeOut chBits = c ∧
                  InvP t p.2 pv s'))
    (hSim : PrefixRed2SimHyp S ℓ MP w nIO qTot hw0 Rp extraTbl qc A rc a₁ b₁ a₂ b₂
      PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂)
    (hHalt : PrefixRed2HaltHyp S ℓ MP w nAns nIO qTot hw0 Rp extraTbl qc rc a₁ b₁ a₂ b₂
      S_R qInit qCD qRes qFin qPreK qPostK PausedT₀ Inv1 Inv2 InvP Reach1 Reach2 ReachP)
    (xPO xF : ℕ)
    (hQLe6 :
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
      let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
      let ws := prefixWire S ℓ Pt
      qInit ≤ R.tInit ∧
      (∀ gq : (BhG S ℓ).Domain, qPreK (bhQueryKind gq) ≤ stepFuel w R.tPre R.tPreK ws.game gq) ∧
      qCD ≤ R.tCD ∧
      qRes ≤ R.tRes ∧
      (∀ gq : (BhG S ℓ).Domain, qPostK (bhQueryKind gq) ≤ stepFuel w R.tPost R.tPostK ws.game gq) ∧
      qFin ≤ R.tFin)
    (hW6 :
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
      let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
      let W_chal := MPrimG ℓ Pt + SessG ℓ
      let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
      let ws := prefixWire S ℓ Pt
      let wPreK : Fin 2 → ℕ := fun ki =>
        if ki.val = 0 then xPO / 64 else (98 * nIO + 10 * w + 1600000) / 64
      RAMPhaseMPrimWordsAt W_chal w R.initP R.tInit 0 ansChal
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
          snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂))) :
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    let counts := bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let W_R_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64
    let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1)
      (2 * c_min) R ∧
    RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
      qInit qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True)
      (flatPrefixQBufOK1 Pt ℓ) (flatPrefixQBufOK2 Pt ℓ nIO) ∧
    Nonempty (PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R (2 * c_min) W_R_exec counts R) ∧
    PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R := by
  subst hqc_eq; subst hA_eq
  intro E EC R counts c_min W_R_exec ansChal
  let qc := prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let ws := prefixWire S ℓ Pt
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  let sc := prefixSampCode ℓ Pt MP w hw0
  let A₀ := prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO
  obtain ⟨R_orig, hR_orig⟩ : ∃ R_orig,
      R_orig = (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k := ⟨_, rfl⟩
  obtain ⟨⟨XI, hXBI, hXI_0⟩, ⟨XC, hXBC, hXC_le⟩, ⟨XR, hXBR, hXR_0⟩, ⟨XF, hXBF, hFinX_rp⟩,
    hRoom, ⟨hfI, hfP_w, hfC, hfR, hfO_w, hfF⟩, hfPO_1, hfPO_2,
    hDS_init, hDS_pre, hDS_cd, hDS_res, hDS_post, hDS_fin⟩ := hSim
  have ⟨hHInit, hHPre, hHCD, hHRes, hHPost, hHFin⟩ := hHalt
  obtain ⟨hQB_I, hQB_C, hQB_R, hQB_F, hQB_P, hQB_O⟩ :
      let P1 := fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
      (∀ ρ, IsQueryBoundP (Rp.init.eval ρ) P1 R_orig.init.cost) ∧
      (∀ ρ, IsQueryBoundP (Rp.chDone.eval ρ) P1 R_orig.chDone.cost) ∧
      (∀ ρ, IsQueryBoundP (Rp.resume.eval ρ) P1 R_orig.resume.cost) ∧
      (∀ ρ, IsQueryBoundP (Rp.finish.eval ρ) P1 R_orig.finish.cost) ∧
      (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
        IsQueryBoundP (Rp.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil)))
          P1 (if bhQueryKind t = 1 then min R_orig.handlePre.cost 1689 else R_orig.handlePre.cost)) ∧
      (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
        IsQueryBoundP (Rp.handlePost.eval (.cons s (.cons (Cd.qenc t) .nil)))
          P1 (if bhQueryKind t = 1 then min R_orig.handlePost.cost 1689 else R_orig.handlePost.cost)) := by
    have hRpG : Rp = guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig))) := by
      rw [hRpEq]; unfold haltedPurePrefixRed2Guarded haltedPurePrefixRed2Sat; rw [← hR_orig]; rfl
    exact haltedPurePrefixRed2Guarded_phase_mprimQB_w S ℓ MP qep w hw0 b qStart qs R_orig hR_orig Rp hRpG
  have hE_okOn : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E :=
    compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl
      extraTbl_ok.1 extraTbl_ok.2
  have hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt) A₀ 35 sc :=
    atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := prefixLiftIface ℓ Pt MP w hw0)
      (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) _ hw64 rfl
  have hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt) P_wire w RAMMacros.none (aEnc ℓ Pt)
      A₀ 35 e2eActiveTag qc :=
    prefixLiftQueryCode_cleanOn P_wire hLaw hPtEq hw4
      (fun g x y _ hSh => prefixLiftShortAns_of_wireShortAns MP hw0 hnAns_le g x y hSh)
  have hqc_canon1 :=
    prefixLiftQueryCode_canonOn_of_qfree (O := atomicPureOps ℓ Pt) (capM := 9 * ℓ + 2 ^ 23)
      (capS := nIO) (B := 35) P_wire (prefixNoSessQDom ℓ Pt MP w hw0)
      (prefixLiftExactBuf MP hw0 (prefixNoSessQDom ℓ Pt MP w hw0))
      hLaw hPtEq hw4 (fun g x hg hQx => ⟨g, x, hg, hQx, rfl, rfl⟩)
      (fun o => qfree_rrGuardBlk w nIO o)
  have hqc_canon2 :=
    prefixLiftQueryCode_canonOn_of_qfree (O := atomicPureOps ℓ Pt) (capM := 9 * ℓ + 2 ^ 23)
      (capS := nIO) (B := 35) P_wire (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (prefixLiftExactBuf MP hw0 (prefixStage2QDom ℓ Pt MP w nIO hw0))
      hLaw hPtEq hw4 (fun g x hg hQx => ⟨g, x, hg, hQx, rfl, rfl⟩)
      (fun o => qfree_rrGuardBlk w nIO o)
  have hKind01 := @bhQueryKind_eq_zero_or_roQuery S ℓ
  -- Part 1: `PrefixCountChainWithin ... (2 * c_min) R` + reusable per-phase count lemmas
  let qPreM : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then R_orig.handlePre.cost else min R_orig.handlePre.cost 1689
  let qPostM : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then R_orig.handlePost.cost else min R_orig.handlePost.cost 1689
  let mkQ := fun {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (pc : PhaseCode) (c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ u)
      (ρ : Env Γ) {X : Env Γ → ℕ} {tB qCap tRun : ℕ}
      (hXB : CompXB A₀ E EC c X)
      (hQB : IsQueryBoundP (c.eval ρ) (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) qCap)
      (hOp : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) c)
      (hAct : QueriesIn e2eActiveTag c) (hRm : compReq E EC c ≤ pc.room)
      (hTime : 35 * compCostAtL c ρ + X ρ ≤ tB) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ tRun)
      (snap : RAMSnapshot numRegs) (inBits : List Bool)
      {β : Type} {f : u.denote → β} {Post : List Bool × RAMSnapshot numRegs → β → Prop}
      (hDS : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀
        pc (compilePhase w E EC pc c) (compLen E EC c) tB snap inBits c ρ f Post)
      (hFit : compFitsW w (@sEnc (atomicSig ℓ Pt) _) A₀ c ρ) =>
    prefixPhase_mprimCountAt MP hw0 hw4 hw192 E hE_okOn hsc_ok hqc_clean pc c ρ
      hXB hQB hOp hAct hRm hTime hFuel snap inBits
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hDS) (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFit)
  have hQInit : RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.initP R.tInit R_orig.init.cost
      ansChal (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) :=
    mkQ rc.init Rp.init (.cons () .nil) hXBI (hQB_I _) hOps.1 hU.init hRoom.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.init _)) hXI_0) le_rfl
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (desSerOKG_of_desSerOK hDS_init) hfI
  have hQCD : ∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.chDoneP R.tCD R_orig.chDone.cost
        ansChal snap (ws.cAOut.encode bOut) := fun m snap s bOut hm hI1 hR1 =>
    mkQ rc.cd Rp.chDone (.cons s (.cons bOut .nil)) hXBC (hQB_C _) hOps.2.2.1 hU.chDone hRoom.2.2.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.chDone _))
        (hXC_le m snap s bOut hm hI1 hR1)) le_rfl snap (ws.cAOut.encode bOut)
      (hDS_cd m snap s bOut hm hI1 hR1) (hfC m snap s bOut hm hI1 hR1)
  have hQPre : ∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv1 (m + 1) snap s →
      Reach1 (m + 1) s → (BitCodec.encode gq).length ≤ nIO →
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game gq) (qPreM (bhQueryKind gq)) ansChal snap (ws.game.encQ gq) := by
    intro m snap s gq hm_lt hI1 hR1 hLen
    obtain ⟨hfle, hdsP⟩ := hDS_pre m gq snap s hLen hm_lt hI1 hR1
    rw [show qPreM (bhQueryKind gq) = (if bhQueryKind gq = 1 then min R_orig.handlePre.cost 1689
      else R_orig.handlePre.cost) by
        rcases hKind01 gq with hk0 | ⟨_, rfl⟩
        · simp [qPreM, hk0]
        · rfl]
    exact mkQ rc.pre Rp.handlePre (.cons s (.cons (Cd.qenc gq) .nil)) xb_pre (hQB_P gq s)
      hOps.2.1 hU.handlePre hRoom.2.1 le_rfl (hfle.trans (hfPO_1 gq hLen))
      snap (ws.game.encQ gq) hdsP (hfP_w m gq snap s hLen hm_lt hI1 hR1)
  have hQRes : ∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
      PausedT₀ t → (BitCodec.encode t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.resumeP R.tRes R_orig.resume.cost
        ansChal snap (ws.cIn₂.encode x₂) := fun snap pv s t x₂ hPau hLen hIP hRP =>
    mkQ rc.res Rp.resume (.cons s (.cons pv (.cons x₂ .nil))) hXBR (hQB_R _)
      hOps.2.2.2.1 hU.resume hRoom.2.2.2.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.resume _))
        (hXR_0 t snap pv s x₂ hPau hLen hIP hRP)) le_rfl snap (ws.cIn₂.encode x₂)
      (hDS_res snap pv s t x₂ hPau hLen hIP hRP) (hfR t snap pv s x₂ hPau hLen hIP hRP)
  have hQPost : ∀ m snap s (gq : (BhG S ℓ).Domain), m < qTot → Inv2 (m + 1) snap s →
      Reach2 (m + 1) s → (BitCodec.encode gq).length ≤ nIO →
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game gq) (qPostM (bhQueryKind gq)) ansChal snap (ws.game.encQ gq) := by
    intro m snap s gq hm_lt hI2 hR2 hLen
    obtain ⟨hfle, hdsO⟩ := hDS_post m gq snap s hLen hm_lt hI2 hR2
    rw [show qPostM (bhQueryKind gq) = (if bhQueryKind gq = 1 then min R_orig.handlePost.cost 1689
      else R_orig.handlePost.cost) by
        rcases hKind01 gq with hk0 | ⟨_, rfl⟩
        · simp [qPostM, hk0]
        · rfl]
    exact mkQ rc.post Rp.handlePost (.cons s (.cons (Cd.qenc gq) .nil)) xb_post (hQB_O gq s)
      hOps.2.2.2.2.1 hU.handlePost hRoom.2.2.2.2.1 le_rfl (hfle.trans (hfPO_2 gq hLen))
      snap (ws.game.encQ gq) hdsO (hfO_w m gq snap s hLen hm_lt hI2 hR2)
  have hQFin : ∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.finishP R.tFin R_orig.finish.cost
        ansChal snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) := fun m snap s bOut x₂ hm_le hI2 hR2 =>
    mkQ rc.fin Rp.finish (.cons s (.cons bOut (.cons x₂ .nil))) hXBF (hQB_F _)
      hOps.2.2.2.2.2 hU.finish hRoom.2.2.2.2.2
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.finish _))
        (hFinX_rp m snap s bOut x₂ hm_le hI2 hR2)) le_rfl snap
      (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) (hDS_fin m snap s bOut x₂ hm_le hI2 hR2)
      (hfF m snap s bOut x₂ hm_le hI2 hR2)
  have hQSum :
      (R_orig.init.cost + qTot * max (qPreM 0) (qPreM 1) +
        max R_orig.chDone.cost (R_orig.resume.cost + qTot * max (qPostM 0) (qPostM 1)) +
        R_orig.finish.cost ≤ 2 * c_min) ∨
      (R_orig.init.cost + counts 0 * max (qPreM 0) (qPostM 0) +
        counts 1 * max (qPreM 1) (qPostM 1) +
        max R_orig.chDone.cost R_orig.resume.cost + R_orig.finish.cost ≤ 2 * c_min) := by
    let c_u := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let c_k := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    by_cases hck : c_u ≤ c_k
    · left
      have hcm : c_min = c_u := by
        dsimp only [c_min, modelStepCostMin, c_u, c_k, qDR, qInst]; exact min_eq_left hck
      rw [hcm]
      have hCostU :=
        redsHalted_prefixRed_totalCost_le_min (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
          MP.sp.decT MP.sp.encT b qStart qs k
      dsimp only at hCostU
      rw [← hR_orig] at hCostU
      have hMPre : max (qPreM 0) (qPreM 1) = R_orig.handlePre.cost := by
        dsimp only [qPreM]; exact max_eq_left (Nat.min_le_left _ _)
      have hMPost : max (qPostM 0) (qPostM 1) = R_orig.handlePost.cost := by
        dsimp only [qPostM]; exact max_eq_left (Nat.min_le_left _ _)
      rw [hMPre, hMPost]
      unfold TwoStageCostedReduction.totalCost at hCostU
      rw [← hqTot] at hCostU
      have hPreM : R_orig.handlePre.cost ≤
          max (e2eSessionTargetIface ℓ Pt).uCost
            (max R_orig.handlePre.cost R_orig.handlePost.cost +
              (e2eTargetGameCodec S ℓ Pt).codecCost) :=
        le_trans (le_trans (le_max_left _ _) (Nat.le_add_right _ _)) (le_max_right _ _)
      have hPostM : R_orig.handlePost.cost ≤
          max (e2eSessionTargetIface ℓ Pt).uCost
            (max R_orig.handlePre.cost R_orig.handlePost.cost +
              (e2eTargetGameCodec S ℓ Pt).codecCost) :=
        le_trans (le_trans (le_max_right _ _) (Nat.le_add_right _ _)) (le_max_right _ _)
      have hQPre' := Nat.mul_le_mul_left qTot hPreM
      have hQPost' := Nat.mul_le_mul_left qTot hPostM
      have hCD' := le_max_left R_orig.chDone.cost R_orig.resume.cost
      have hRes' := le_max_right R_orig.chDone.cost R_orig.resume.cost
      have hCu : R_orig.init.cost + qTot * max (e2eSessionTargetIface ℓ Pt).uCost
          (max R_orig.handlePre.cost R_orig.handlePost.cost +
            (e2eTargetGameCodec S ℓ Pt).codecCost) +
          max R_orig.chDone.cost R_orig.resume.cost + R_orig.finish.cost ≤ c_u := hCostU
      omega
    · right
      have hcm : c_min = c_k := by
        have hle' : c_k ≤ c_u := Nat.le_of_not_ge hck
        exact min_eq_right hle'
      rw [hcm]
      have hCostK := unlifted_costs_le_for_orig S ℓ Pt MP qep b qStart qs hk R_orig hR_orig
      have hM0 : max (qPreM 0) (qPostM 0) = max R_orig.handlePre.cost R_orig.handlePost.cost := rfl
      have hM1 : max (qPreM 1) (qPostM 1) ≤ 1689 :=
        max_le (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      rw [hM0]
      have hMul1 : counts 1 * max (qPreM 1) (qPostM 1) ≤ counts 1 * 1689 :=
        Nat.mul_le_mul_left _ hM1
      dsimp only [counts, qDR, qInst, c_k] at hCostK hMul1 ⊢
      omega
  have hCountChain : PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot
      (counts 0) (counts 1) (2 * c_min) R := by
    refine PrefixCountChainWithin.of_perPhase
      (Inv1 := fun m _ _ snap =>
        m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv1 m snap s ∧ Reach1 m s)
      (InvDone := fun _ snap =>
        (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv2 qTot snap s ∧ Reach2 qTot s)
      (InvPaused := fun _ _ snap =>
        (∀ a ∈ snap.touched, a < S_R) ∧
          ∃ t pv s, PausedT₀ t ∧ (BitCodec.encode t).length ≤ nIO ∧ InvP t snap pv s ∧ ReachP t pv s)
      (Inv2 := fun _ m _ _ snap =>
        m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv2 m snap s ∧ Reach2 m s)
      R_orig.init.cost R_orig.chDone.cost R_orig.resume.cost R_orig.finish.cost qPreM qPostM
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hQSum
    · dsimp only
      refine ⟨hQInit, fun pr hpr => ?_⟩
      have hp := post_of_stepAt_evalRAMPhase
        (hHInit () (show (ws.cIn₁.encode ()).length ≤ nIO from Nat.zero_le _)).1 hpr
      exact ⟨le_rfl, hp.1, hp.2.2⟩
    · rintro m _ _ snap ⟨hm, hmem, s, hI1, hR1⟩
      dsimp only; intro bOut
      refine ⟨hQCD m snap s bOut hm hI1 hR1, fun pr hpr => ?_⟩
      have hp := post_of_stepAt_evalRAMPhase
        (hHCD m snap s bOut hm hI1 hR1 (hb_len_fn bOut) hmem).1 hpr
      exact ⟨hp.1, hp.2.2⟩
    · rintro bOut snap ⟨_, s, hI2, hR2⟩
      dsimp only; intro x₂
      exact hQFin qTot snap s bOut x₂ le_rfl hI2 hR2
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
        exact hQPre m snap s gq hm_lt hI1 hR1 hLen, fun pr hpr => ?_⟩
      obtain ⟨hm', hp⟩ := post_of_stepAt_evalRAMPhase
        (hHPre m snap s gq ki hm_lt hI1 hR1 hki_game hLen hmem).1 hpr
      rcases hpr1 : pr.1 with _ | ⟨_ | _, tl⟩
      · trivial
      · rw [hpr1] at hp; exact ⟨le_of_succ_le_w hm_le, hm', hp.2.2⟩
      · rw [hpr1] at hp; obtain ⟨hPau, _, pv, s', hIP, hRP⟩ := hp
        exact ⟨hm', gq, pv, s', hPau, hLen, hIP, hRP⟩
    · rintro _ _ snap ⟨hmem, t, pv, s, hPau, hLen, hIP, hRP⟩
      dsimp only; intro x₂
      refine ⟨hQRes snap pv s t x₂ hPau hLen hIP hRP, fun p₁ hp₁ hNe => ?_⟩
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
        exact hQPost m snap s gq hm_lt hI2 hR2 hLen, fun pr hpr hNe => ?_⟩
      obtain ⟨hm', hp⟩ := post_of_stepAt_evalRAMPhase
        (hHPost m snap s gq ki hm_lt hI2 hR2 hki_game hLen hmem).1 hpr
      rcases hp with hnil | ⟨_, _, s', hI2', hR2'⟩
      · exact absurd hnil hNe
      · exact ⟨le_of_succ_le_w hm_le, hm', s', hI2', hR2'⟩
    · rintro x₂ m _ _ snap ⟨hm_le, _, s, hI2, hR2⟩
      dsimp only; intro bOut
      exact hQFin m snap s bOut x₂ hm_le hI2 hR2
  -- Part 2: `RAMStage1ChainHaltsOrAbortByKind` with exact `flatPrefixQBufOK1` / `flatPrefixQBufOK2`
  let mkCan := fun {Q_dom : (g : (prefixLiftIface ℓ Pt MP w hw0).Tag) →
        ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop}
      {qBufOK : ℕ → List Bool → Prop}
      (hCanQ : QueryCodeCanonOn P_wire Q_dom (prefixLiftExactBuf MP hw0 Q_dom) w (aEnc ℓ Pt) A₀ 35
        e2eActiveTag (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO))
      (hImp : ∀ rawLen bs, prefixLiftExactBuf MP hw0 Q_dom rawLen bs → qBufOK rawLen bs)
      {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (pc : PhaseCode) (c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ u)
      (ρ : Env Γ) {X : Env Γ → ℕ} {tB tRun : ℕ}
      (hXB : CompXB A₀ E EC c X)
      (hOp : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) c)
      (hAct : QueriesIn e2eActiveTag c) (hRm : compReq E EC c ≤ pc.room)
      (hTime : 35 * compCostAtL c ρ + X ρ ≤ tB)
      (snap : RAMSnapshot numRegs) (inBits : List Bool)
      {β : Type} {f : u.denote → β} {Post : List Bool × RAMSnapshot numRegs → β → Prop}
      (hDS : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀
        pc (compilePhase w E EC pc c) (compLen E EC c) tB snap inBits c ρ f Post)
      (hFit : compFitsW w (@sEnc (atomicSig ℓ Pt) _) A₀ c ρ)
      (hQDom : WireQDom (prefixLiftIface ℓ Pt MP w hw0) A₀ Q_dom (wireEval c ρ)) =>
    prefixPhase_flatQBufOK (fuel := tRun) MP hw0 hw4 hw192 E hE_okOn hsc_ok hCanQ hImp pc c ρ
      hXB hOp hAct hRm hTime snap inBits
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hDS) (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFit) hQDom
  have hCanInit : RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK1 Pt ℓ)
      R.initP R.tInit ansChal (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) :=
    mkCan hqc_canon1 (fun _ _ h => prefixLiftExactBuf_imp_flat1 h) rc.init Rp.init (.cons () .nil)
      hXBI hOps.1 hU.init hRoom.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.init _)) hXI_0)
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (desSerOKG_of_desSerOK hDS_init) hfI
      (wireQDom_of_queriesIn_w A₀ isPow8Tag_imp_noSess Rp.init _ hPow8.1)
  have hCanPre : ∀ m snap s (t : (BhG S ℓ).Domain), m < qTot → Inv1 (m + 1) snap s →
      Reach1 (m + 1) s → (ws.game.encQ t).length ≤ nIO →
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK1 Pt ℓ)
        R.handlePreP (stepFuel w R.tPre R.tPreK ws.game t) ansChal snap (ws.game.encQ t) := fun m snap s t hm hI1 hR1 ht =>
    mkCan hqc_canon1 (fun _ _ h => prefixLiftExactBuf_imp_flat1 h) rc.pre Rp.handlePre
      (.cons s (.cons (Cd.qenc t) .nil)) xb_pre hOps.2.1 hU.handlePre hRoom.2.1 le_rfl
      snap (ws.game.encQ t) (hDS_pre m t snap s ht hm hI1 hR1).2 (hfP_w m t snap s ht hm hI1 hR1) (hQFit1 t s)
  have hCanCD : ∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK1 Pt ℓ)
        R.chDoneP R.tCD ansChal snap (ws.cAOut.encode bOut) := fun m snap s bOut hm hI1 hR1 =>
    mkCan hqc_canon1 (fun _ _ h => prefixLiftExactBuf_imp_flat1 h) rc.cd Rp.chDone (.cons s (.cons bOut .nil))
      hXBC hOps.2.2.1 hU.chDone hRoom.2.2.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.chDone _))
        (hXC_le m snap s bOut hm hI1 hR1)) snap (ws.cAOut.encode bOut)
      (hDS_cd m snap s bOut hm hI1 hR1) (hfC m snap s bOut hm hI1 hR1)
      (wireQDom_of_queriesIn_w A₀ isPow8Tag_imp_noSess Rp.chDone _ hPow8.2.1)
  have hCanRes : ∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
      PausedT₀ t → (ws.game.encQ t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO)
        R.resumeP R.tRes ansChal snap (ws.cIn₂.encode x₂) := fun snap pv s t x₂ hPau ht hIP hRP =>
    mkCan hqc_canon2 (fun _ _ h => prefixLiftExactBuf_imp_flat2 h) rc.res Rp.resume
      (.cons s (.cons pv (.cons x₂ .nil))) hXBR hOps.2.2.2.1 hU.resume hRoom.2.2.2.1
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.resume _))
        (hXR_0 t snap pv s x₂ hPau ht hIP hRP)) snap (ws.cIn₂.encode x₂)
      (hDS_res snap pv s t x₂ hPau ht hIP hRP) (hfR t snap pv s x₂ hPau ht hIP hRP)
      (wireQDom_of_queriesIn_w A₀ isPow8Tag_imp_stage2 Rp.resume _ hPow8.2.2.1)
  have hCanPost : ∀ m snap s (t : (BhG S ℓ).Domain), m < qTot → Inv2 (m + 1) snap s →
      Reach2 (m + 1) s → (ws.game.encQ t).length ≤ nIO →
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO)
        R.handlePostP (stepFuel w R.tPost R.tPostK ws.game t) ansChal snap (ws.game.encQ t) := fun m snap s t hm hI2 hR2 ht =>
    mkCan hqc_canon2 (fun _ _ h => prefixLiftExactBuf_imp_flat2 h) rc.post Rp.handlePost
      (.cons s (.cons (Cd.qenc t) .nil)) xb_post hOps.2.2.2.2.1 hU.handlePost hRoom.2.2.2.2.1 le_rfl
      snap (ws.game.encQ t) (hDS_post m t snap s ht hm hI2 hR2).2 (hfO_w m t snap s ht hm hI2 hR2) (hQFit2 t s ht)
  have hCanFin : ∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO)
        R.finishP R.tFin ansChal snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) := fun m snap s bOut x₂ hm hI2 hR2 =>
    mkCan hqc_canon2 (fun _ _ h => prefixLiftExactBuf_imp_flat2 h) rc.fin Rp.finish
      (.cons s (.cons bOut (.cons x₂ .nil))) hXBF hOps.2.2.2.2.2 hU.finish hRoom.2.2.2.2.2
      (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp.finish _))
        (hFinX_rp m snap s bOut x₂ hm hI2 hR2)) snap
      (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) (hDS_fin m snap s bOut x₂ hm hI2 hR2)
      (hfF m snap s bOut x₂ hm hI2 hR2)
      (wireQDom_of_queriesIn_w A₀ isPow8Tag_imp_stage2 Rp.finish _ hPow8.2.2.2)
  have hChainFlat := ramStage1ChainHalts_of_haltHyp_and_canon (counts := counts) hHalt
    (fun x₁ _ => by cases x₁; exact hCanInit)
    (fun m snap s t _ hm hI hR _ ht _ => hCanPre m snap s t hm hI hR ht)
    (fun m snap s bOut hm hI hR _ _ => hCanCD m snap s bOut hm hI hR)
    (fun snap pv s t x₂ hPau ht hIP hRP _ _ => hCanRes snap pv s t x₂ hPau ht hIP hRP)
    (fun m snap s t _ hm hI hR _ ht _ => hCanPost m snap s t hm hI hR ht)
    (fun m snap s bOut x₂ hm hI hR _ _ _ => hCanFin m snap s bOut x₂ hm hI hR)
  -- Part 3: `PrefixChainHonestPauseOK`
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  have hExtOn := compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl
    extraTbl_ok.1 extraTbl_ok.2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := prefixLiftIface ℓ Pt MP w hw0)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) A₀ hw64 rfl
  have hGen := gen2_of_concreteOn_ops E sc qc e2eActiveTag Rp hExtOn hSampOK hqc_ok hOps hU
    (le_refl 35) hwB
  have genPreL := concreteCompileComp_okAtL_on E sc qc e2eActiveTag hExtOn hSampOK hqc_ok
    (le_refl 35) hwB xb_pre hOps.2.1 hU.handlePre
  have hInitOK : PhaseOK w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀ R.initP R.tInit
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) Rp.init (.cons () .nil) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) :=
    phaseOK_of_genOKC (hGen.init hXBI) rc.init hRoom.1 _ _ _ hXI_0 _ _ hDS_init hfI
  let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  have hAnsHonest : AnswersIn
      (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl) A₀ :=
    answersIn_restrictHonest_comp eW (MPrimSessHonest ℓ) A₀ honest_to_A
  have hHonestPauseLoop : ∀ (fuel₁ : ℕ) (snap : RAMSnapshot numRegs) (s : Rp.σ.denote),
      fuel₁ ≤ qTot → Inv1 fuel₁ snap s → Reach1 fuel₁ s →
      PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R fuel₁ snap := by
    intro fuel₁; induction fuel₁ with
    | zero => intro _ _ _ _ _; trivial
    | succ m ih =>
        intro snap s hle hI1 hR1 t ht pair hpair
        obtain ⟨hfle, hds⟩ := hDS_pre_str m t snap s ht (by omega) hI1 hR1
        have hPM := phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀ R.handlePreP
          (hfPO_1 t ht) snap (ws.game.encQ t) Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id _
          (phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀ _ hfle _ _ _ _ _ _
            (phaseOKG_of_genOKCF genPreL rc.pre hRoom.2.1 snap (ws.game.encQ t) _ _ le_rfl id _
              hds (hfP_w m t snap s ht (by omega) hI1 hR1)))
        obtain ⟨v, hv, -, hRel⟩ :=
          phaseOKG_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀
            R.handlePreP _ snap (ws.game.encQ t) Rp.handlePre _ id _ hPM
            (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest pair hpair
        have hRv := hReach.2 m s (by omega) hR1 t ht v hv
        rcases v with ⟨vr, s'⟩ | ⟨vc, pv, s'⟩
        · obtain ⟨resp, hp1, _, _, _, hI1'⟩ := hRel
          rw [hp1]; exact ih pair.2 s' (by omega) hI1' hRv
        · obtain ⟨hPau, chBits, hp1, hLen768, _, _, _⟩ := hRel
          rw [hp1]; exact ⟨hPau217 t hPau, hLen768⟩
  have hHonestPause : PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R := by
    intro p₀ hp₀
    obtain ⟨v₀, hv₀, -, _, hI₀⟩ :=
      phaseOK_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A₀ R.initP
        R.tInit (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) Rp.init (.cons () .nil) id _
        hInitOK (restrictHonest (MPrimSessHonest ℓ)) hAnsHonest p₀ hp₀
    exact hHonestPauseLoop qTot p₀.2 v₀.2 le_rfl hI₀ (hReach.1 v₀ hv₀)
  -- Part 4: `PrefixFlatPhasePack`
  obtain ⟨hQLeI, hQLeP, hQLeC, hQLeR, hQLeO, hQLeF⟩ := hQLe6
  obtain ⟨hWInit, hWPre, hWCD, hWRes, hWPost, hWFin⟩ := hW6
  let wPreK : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then xPO / 64 else (98 * nIO + 10 * w + 1600000) / 64
  have hPack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R (2 * c_min) W_R_exec counts R :=
    { Inv1 := fun m snap => m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv1 m snap s ∧ Reach1 m s
      InvPau := fun t snap => (∀ a ∈ snap.touched, a < S_R) ∧ PausedT₀ t ∧
        (BitCodec.encode t).length ≤ nIO ∧ ∃ pv s, InvP t snap pv s ∧ ReachP t pv s
      Inv2 := fun m snap => m ≤ qTot ∧ (∀ a ∈ snap.touched, a < S_R) ∧ ∃ s, Inv2 m snap s ∧ Reach2 m s
      qI := R_orig.init.cost
      qC := R_orig.chDone.cost
      qR := R_orig.resume.cost
      qF := R_orig.finish.cost
      qPreM := qPreM
      qPostM := qPostM
      wI := 0
      wC := 3906
      wR := 0
      wF := xF / 64
      wPreM := wPreK
      wPostM := wPreK
      hQSum := hQSum
      hWSum := wExec_sum_le_w (counts 0) (counts 1) (xPO / 64) ((98 * nIO + 10 * w + 1600000) / 64) xF
      hInit :=
        ⟨⟨qInit, hQLeI, ramPhaseHaltsStepAt_mono_post_mem_w (fun _ snap₀ hmem h => ⟨le_rfl, hmem, h.2⟩)
            (hHInit () (show (ws.cIn₁.encode ()).length ≤ nIO from Nat.zero_le _)).1⟩,
         hQInit, hWInit, hCanInit⟩
      hPre := by
        rintro m snap gq ⟨hm_le, hmem, s, hI1, hR1⟩ hLen
        have hm_lt : m < qTot := pred_lt_of_le_w hm_le
        refine ⟨⟨qPreK (bhQueryKind gq), hQLeP gq,
          ramPhaseHaltsStepAt_mono_post_mem_w (fun outBits snap' hmem' hp => ?_)
            (hHPre m snap s gq (bhQueryKind gq) hm_lt hI1 hR1 rfl hLen hmem).1⟩,
          hQPre m snap s gq hm_lt hI1 hR1 hLen,
          hWPre m snap s gq hm_lt hI1 hR1 hLen,
          hCanPre m snap s gq hm_lt hI1 hR1 hLen⟩
        cases outBits with
        | nil => trivial
        | cons hd tl =>
            cases hd with
            | false => exact ⟨hp.1, ⟨le_of_succ_le_w hm_le, hmem', hp.2.2⟩, hp.2.1⟩
            | true =>
                obtain ⟨hPau, hDec, pv, s', hIP, hRP⟩ := hp
                exact ⟨hDec, hmem', hPau, hLen, pv, s', hIP, hRP⟩
      hCD := by
        rintro m snap bOut ⟨hm, hmem, s, hI1, hR1⟩
        exact ⟨⟨qCD, hQLeC,
          ramPhaseHaltsStepAt_mono_post_mem_w (fun _ snap' hmem' hp => ⟨hp.1, le_rfl, hmem', hp.2⟩)
            (hHCD m snap s bOut hm hI1 hR1 (hb_len_fn bOut) hmem).1⟩,
          hQCD m snap s bOut hm hI1 hR1,
          hWCD m snap s bOut hm hI1 hR1,
          hCanCD m snap s bOut hm hI1 hR1⟩
      hRes := by
        rintro gq snap x₂ ⟨hmem, hPau, hLen, pv, s, hIP, hRP⟩
        refine ⟨⟨qRes, hQLeR,
          ramPhaseHaltsStepAt_mono_post_mem_w (fun respBits snap₁ hmem₁ hp => ?_)
            (hHRes snap pv s gq x₂ hPau hLen hIP hRP (hy_len_fn x₂) hmem).1⟩,
          hQRes snap pv s gq x₂ hPau hLen hIP hRP,
          hWRes snap pv s gq x₂ hPau hLen hIP hRP,
          hCanRes snap pv s gq x₂ hPau hLen hIP hRP⟩
        rcases hp with rfl | ⟨hEnc, hLenB, hS1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hEnc, ⟨le_rfl, hmem₁, hS1⟩, hLenB⟩
      hPost := by
        rintro m snap gq ⟨hm_le, hmem, s, hI2, hR2⟩ hLen
        have hm_lt : m < qTot := pred_lt_of_le_w hm_le
        refine ⟨⟨qPostK (bhQueryKind gq), hQLeO gq,
          ramPhaseHaltsStepAt_mono_post_mem_w (fun respBits snap' hmem' hp => ?_)
            (hHPost m snap s gq (bhQueryKind gq) hm_lt hI2 hR2 rfl hLen hmem).1⟩,
          hQPost m snap s gq hm_lt hI2 hR2 hLen,
          hWPost m snap s gq hm_lt hI2 hR2 hLen,
          hCanPost m snap s gq hm_lt hI2 hR2 hLen⟩
        rcases hp with rfl | ⟨hEnc, hDl, hS'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hEnc, ⟨le_of_succ_le_w hm_le, hmem', hS'⟩, hDl⟩
      hFin := by
        rintro m snap bOut x₂ ⟨hm, hmem, s, hI2, hR2⟩
        exact ⟨⟨qFin, hQLeF,
          ramPhaseHaltsStepAt_mono_post_mem_w (fun _ _ _ _ => trivial)
            (hHFin m snap s bOut x₂ hm hI2 hR2 (hb_len_fn bOut) (hy_len_fn x₂) hmem).1⟩,
          hQFin m snap s bOut x₂ hm hI2 hR2,
          hWFin m snap s bOut x₂ hm hI2 hR2,
          hCanFin m snap s bOut x₂ hm hI2 hR2⟩ }
  exact ⟨hCountChain, hChainFlat, ⟨hPack⟩, hHonestPause⟩

private theorem compileRed2B_qle6_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) I)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (rc : RedCode2) (b₁ b₂ : ℕ)
    (hb₁ : 122 * 1690 ≤ b₁) (hb₂ : 122 * 1690 ≤ b₂) :
    let a₁ := phaseFuel 35 rc.pre Rp.handlePre
    let a₂ := phaseFuel 35 rc.post Rp.handlePost
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    let ws := prefixWire S ℓ Pt
    let qPreK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp.handlePre.cost else min Rp.handlePre.cost (122 * 1690)
    let qPostK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp.handlePost.cost else min Rp.handlePost.cost (122 * 1690)
    Rp.init.cost ≤ R.tInit ∧
    (∀ gq : (BhG S ℓ).Domain, qPreK (bhQueryKind gq) ≤ stepFuel w R.tPre R.tPreK ws.game gq) ∧
    Rp.chDone.cost ≤ R.tCD ∧
    Rp.resume.cost ≤ R.tRes ∧
    (∀ gq : (BhG S ℓ).Domain, qPostK (bhQueryKind gq) ≤ stepFuel w R.tPost R.tPostK ws.game gq) ∧
    Rp.finish.cost ≤ R.tFin := by
  intro a₁ a₂ R ws qPreK qPostK
  have hCostLe : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (pc : PhaseCode) (c : Comp (atomicPureOps ℓ Pt) I Γ u), c.cost ≤ phaseFuel 35 pc c := by
    intro Γ u pc c; unfold phaseFuel; omega
  have hA1 : Rp.handlePre.cost ≤ a₁ := hCostLe rc.pre Rp.handlePre
  have hA2 : Rp.handlePost.cost ≤ a₂ := hCostLe rc.post Rp.handlePost
  have hKind01 : ∀ t : (BhG S ℓ).Domain, bhQueryKind t = 0 ∨ bhQueryKind t = 1 := by
    rintro ((kq | _) | _)
    · cases kq with
      | roQuery _ => exact Or.inr rfl
      | _ => exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  refine ⟨hCostLe rc.init Rp.init, fun gq => ?_, hCostLe rc.cd Rp.chDone,
    hCostLe rc.res Rp.resume, fun gq => ?_, hCostLe rc.fin Rp.finish⟩
  · rcases hKind01 gq with hk0 | hk1
    · have hgk : ws.game.kind gq = 0 := by change (bhQueryKind gq).val = 0; rw [hk0]; rfl
      have hq0 : qPreK (bhQueryKind gq) = Rp.handlePre.cost := by dsimp only [qPreK]; rw [hk0]; rfl
      rw [hq0]; unfold stepFuel
      change Rp.handlePre.cost ≤ min a₁ ([a₁, b₁].getD (ws.game.kind gq) a₁ +
        MainSecurity.runnerIOK * ((ws.game.encQ gq).length / w + 1))
      rw [hgk]; simp only [List.getD_cons_zero]
      exact Nat.le_min.mpr ⟨hA1, hA1.trans (Nat.le_add_right _ _)⟩
    · have hgk : ws.game.kind gq = 1 := by change (bhQueryKind gq).val = 1; rw [hk1]; rfl
      have hq1 : qPreK (bhQueryKind gq) = min Rp.handlePre.cost (122 * 1690) := by
        dsimp only [qPreK]; rw [hk1]; rfl
      rw [hq1]; unfold stepFuel
      change min Rp.handlePre.cost (122 * 1690) ≤ min a₁ ([a₁, b₁].getD (ws.game.kind gq) a₁ +
        MainSecurity.runnerIOK * ((ws.game.encQ gq).length / w + 1))
      rw [hgk]; simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hA1,
        (Nat.min_le_right _ _).trans (hb₁.trans (Nat.le_add_right _ _))⟩
  · rcases hKind01 gq with hk0 | hk1
    · have hgk : ws.game.kind gq = 0 := by change (bhQueryKind gq).val = 0; rw [hk0]; rfl
      have hq0 : qPostK (bhQueryKind gq) = Rp.handlePost.cost := by dsimp only [qPostK]; rw [hk0]; rfl
      rw [hq0]; unfold stepFuel
      change Rp.handlePost.cost ≤ min a₂ ([a₂, b₂].getD (ws.game.kind gq) a₂ +
        MainSecurity.runnerIOK * ((ws.game.encQ gq).length / w + 1))
      rw [hgk]; simp only [List.getD_cons_zero]
      exact Nat.le_min.mpr ⟨hA2, hA2.trans (Nat.le_add_right _ _)⟩
    · have hgk : ws.game.kind gq = 1 := by change (bhQueryKind gq).val = 1; rw [hk1]; rfl
      have hq1 : qPostK (bhQueryKind gq) = min Rp.handlePost.cost (122 * 1690) := by
        dsimp only [qPostK]; rw [hk1]; rfl
      rw [hq1]; unfold stepFuel
      change min Rp.handlePost.cost (122 * 1690) ≤ min a₂ ([a₂, b₂].getD (ws.game.kind gq) a₂ +
        MainSecurity.runnerIOK * ((ws.game.encQ gq).length / w + 1))
      rw [hgk]; simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hA2,
        (Nat.min_le_right _ _).trans (hb₂.trans (Nat.le_add_right _ _))⟩

private theorem guardedRC2_desc50_and_layout_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (xP xO xF a₁ b₁ a₂ b₂ : ℕ) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP_args qep w hw0 b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let sc := prefixSampCode ℓ Pt MP_args w hw0
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qcs.qc
    let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    let FB := compNatFB nIO
    let HB := compNatHB nIO
    R.descBits ≤ 2 ^ 50 ∧
    (compReq E EC Rp'.init ≤ rc.init.room ∧ compReq E EC Rp'.handlePre ≤ rc.pre.room ∧
      compReq E EC Rp'.chDone ≤ rc.cd.room ∧ compReq E EC Rp'.resume ≤ rc.res.room ∧
      compReq E EC Rp'.handlePost ≤ rc.post.room ∧ compReq E EC Rp'.finish ≤ rc.fin.room) ∧
    (LayoutOK FB HB 3 (compReq E EC Rp'.init) ∧ LayoutOK FB HB 3 (compReq E EC Rp'.handlePre) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.chDone) ∧ LayoutOK FB HB 4 (compReq E EC Rp'.resume) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.handlePost) ∧ LayoutOK FB HB 3 (compReq E EC Rp'.finish)) := by
  intro hw0 nIO twoOps qcs qDR qInst Rp' E sc EC rc R FB HB
  have hw4 : 4 ≤ w := hwFour hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hℓ : 9 * ℓ + 2 ≤ 2 ^ 193 := nine_ell_le_of_ramWidthOK hw192 hW
  have h8ℓ : 8 * ℓ ≤ 2 ^ 193 := by clear_value rc R; omega
  have hio193 := (fits_and_succ_le_193_of_ramWidthOK hWin hW).2
  obtain ⟨hFitsIO, _, _⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  obtain ⟨hFB, hHB⟩ := fb_hb_le_193_w hWin hFitsIO
  obtain ⟨hER, hEL8, hEW⟩ := compFullEMF_extBounds_193 ℓ Pt w hw64 hw192 hℓ (extraTblOfTwoOps twoOps)
    (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)
  have hEL : ExtLSize 16384 E := hEL8.mono (by decide)
  have hCapW : wordCap w ≤ 2 ^ 193 := by
    clear_value rc R; unfold wordCap
    have h1 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    have h2 : (2 : ℕ) ^ 192 ≤ 2 ^ 193 := by norm_num
    omega
  have hscW : SampW (2 ^ 193) sc := atomicSampCodeR_W hw0 (by norm_num) hCapW (by norm_num) rfl
  have hscL : SampL 16384 sc := atomicSampCodeR_L (by clear_value rc R; omega) (by decide) rfl
  have hscR : SampR 7 sc := atomicSampCodeR_R hw0 (by decide) rfl
  have hqcW : QueryW (2 ^ 193) qcs.qc :=
    qcs.qc_w (2 ^ 193) (by norm_num) (hw192.trans (by norm_num)) hio193 (by clear_value rc R; omega)
  have hqcL : QueryLOn 16384 e2eActiveTag qcs.qc := queryLOn_of_queryL (by decide) qcs.qc_l
  have hAct : RedQueriesIn2 e2eActiveTag Rp' :=
    haltedPurePrefixRed2Guarded_queriesIn_active S ℓ MP_args qep w hw0 b qStart qDR qInst k
  obtain ⟨hSz, hNodes⟩ :=
    haltedPurePrefixRed2Guarded_tight_size_and_nodes_le_for_w S ℓ MP_args qep w nIO hWin b qStart qs hk hW Rp' rfl
  obtain ⟨hCaps, hDst, hRoom, hLay⟩ := compNatRC2SaveQ_pccaps_room_layout_w hw4 hw192 h8ℓ
    E sc qcs.qc hEL hscL hqcL
    (fun c0 => compReq_concreteExtCodeC_le_nodes E sc qcs.qc (le_refl 7) hER hscR qcs.qc_r c0)
    Rp' hAct hSz hNodes hFB hHB 0 xP 250000 0 xO xF
    (compNatTDI w) compNatTSI (guardedTDS w nIO) (guardedTSP nIO)
    (compNatTDC w) compNatTSC (compNatTDR w) guardedTSR
    (guardedTDS w nIO) (guardedTSO nIO) (compNatTDF w) compNatTSF EC rfl rc rfl
  exact ⟨(pccaps2_descBits_le_two_pow_50 (B := 35) E sc qcs.qc Rp' rc [a₁, b₁] [a₂, b₂] hw192
    hEW hEL hER hscW hscL hscR hqcW hqcL qcs.qc_r hAct
    hCaps.1 hCaps.2.1 hCaps.2.2.1 hCaps.2.2.2.1 hCaps.2.2.2.2.1 hCaps.2.2.2.2.2
    hDst.1 hDst.2.1 hDst.2.2.1 hDst.2.2.2.1 hDst.2.2.2.2.1 hDst.2.2.2.2.2
    (by decide) (le_refl 16384) (by decide) (le_refl 190000)
    hNodes (le_refl 108000000) hSz (le_refl 108000000)).1, hRoom, hLay⟩

abbrev PrefixTrackATightFam (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Type _ :=
  ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k),
        SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
        (hP : CryptoWellFormedPrimitivesδ P)
        (hSpqr : SpqrOutBounded P),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        modelWireMin ≤ n →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n) →
      ∀ k < qStart,
        PrefixTrackATightObligations S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
          hLaw hPtW hP hSpqr b qStart qs k

abbrev PrefixTrackABTight {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (hTrackA : PrefixTrackATightFam Pt S ℓ) : Prop :=
  ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
        (hS : SetupFits32 S)
        (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
        (hP : CryptoWellFormedPrimitivesδ P)
        (hSpqr : SpqrOutBounded P)
        (hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
        (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (w n : ℕ) (hWin : RAMWordWindow w)
        (hnMin : modelWireMin ≤ n)
        (hW : RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n))
        (k : ℕ) (hk : k < qStart),
        let tr := hTrackA hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess
          b qStart qs hqs w n hWin hnMin hW k hk
        tr.B_orig ≤ 22000 ∧ tr.cXF ≤ 2000

abbrev PrefixTrackADescTight (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (P_desc : TwoStageRAMTransducer → Prop) : Prop :=
  ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
        (_hS : SetupFits32 S)
        (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
        (hP : CryptoWellFormedPrimitivesδ P)
        (hSpqr : SpqrOutBounded P)
        (_hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
        (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (w n : ℕ) (hWin : RAMWordWindow w)
        (_hW : RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n))
        (k : ℕ) (_hk : k < qStart)
        (xP xO xF a₁ b₁ a₂ b₂ : ℕ),
        let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
        let twoOps := compTwoOpsInst ℓ Pt w hWin
        let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
        let qDR := ∑ i ∈ Finset.range qStart, qs i
        let qInst := Finset.sup (Finset.range qStart) qs
        let Rp' := haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
        let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
        let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
          (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
        let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
        let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
        R.descBits ≤ 2 ^ 50 ∧ P_desc R

private theorem encode_bh_range_le_of_shortAnsAt_w {S : Setup} {ℓ : ℕ}
    {ansB : (BhG S ℓ).Domain → ℕ} (t : (BhG S ℓ).Domain)
    (a : (BhG S ℓ).Range t) (h : ShortAnsAt (BhG S ℓ) ansB t a) :
    letI : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    (BitCodec.encode a).length ≤ ansB t := by
  have hSig : BitCodec.encode (⟨t, a⟩ : Σ q', (BhG S ℓ).Range q') =
      BitCodec.encode t ++ @BitCodec.encode _ (OracleRangeCodec.codec t) a := by
    rcases t with (kq | sq) | ⟨i, (((_ | _) | _) | _) | _⟩
    · rfl
    · rfl
    all_goals (simp only [BitCodec.encode, List.cons_append, List.append_assoc]; try rfl)
  unfold ShortAnsAt at h
  rw [hSig, List.length_append] at h
  omega

private theorem natToBits_len_le_w : ∀ (k m : ℕ), m < 2 ^ k → (_root_.MainSecurity.natToBits m).length ≤ k
  | 0, m, hm => by
      have hm0 : m = 0 := by simp at hm; exact hm
      subst hm0; simp [_root_.MainSecurity.natToBits]
  | _ + 1, 0, _ => by simp [_root_.MainSecurity.natToBits]
  | k + 1, m + 1, hm => by
      rw [_root_.MainSecurity.natToBits]; simp only [List.length_cons]
      have ih := natToBits_len_le_w k ((m + 1) / 2) (by rw [Nat.pow_succ] at hm; omega)
      omega

private theorem flatMap_two_len_w {α : Type} (f : α → Bool) :
    ∀ bs : List α, (bs.flatMap fun b => [true, f b]).length = 2 * bs.length
  | [] => rfl
  | _ :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        flatMap_two_len_w f xs]
      omega

private theorem encode_nat_len_le_w {k m : ℕ} (hm : m < 2 ^ k) :
    (BitCodec.encode m).length ≤ 2 * k + 2 := by
  change (((_root_.MainSecurity.natToBits m).flatMap fun b => [true, b]) ++ [false, false]).length ≤ _
  rw [List.length_append, flatMap_two_len_w]
  have := natToBits_len_le_w k m hm
  simp only [List.length_cons, List.length_nil]
  omega

private theorem flatMap_encode_bv8_len_w :
    ∀ l : List (BitVec 8), (l.flatMap BitCodec.encode).length = 8 * l.length
  | [] => rfl
  | b :: bs => by
      simp only [List.flatMap_cons, List.length_append, flatMap_encode_bv8_len_w bs,
        List.length_cons]
      have hb : (BitCodec.encode b).length = 8 := List.length_ofFn
      omega

private theorem encode_plain_len_w {ℓ : ℕ} (m : CryptoGames.CBC.Plain ℓ) :
    (BitCodec.encode m).length = 8 * ℓ := by
  change (m.toList.flatMap BitCodec.encode).length = 8 * ℓ
  rw [flatMap_encode_bv8_len_w, m.toList_length]

private theorem encode_rdec_dlIj_le_of_valFitsW {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (t : (BhG S ℓ).Domain) (ht : isBhDlOrIj t)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hFit : ValFitsW w (aEnc ℓ Pt) (e2eTargetGameCodecSat S ℓ Pt w).R r) :
    letI : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    (BitCodec.encode ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)).length ≤ 8 * ℓ + 1024 := by
  let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
  have h2pow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hOpt : ∀ (rr? : (Ty.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))).denote),
      ValFitsW w (aEnc ℓ Pt) (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))) rr? →
      (BitCodec.encode (rr?.map (_root_.ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := Pt)))).length ≤
        8 * ℓ + 1024 := by
    intro rr? hrr
    rcases rr? with _ | (⟨⟩ | ⟨ep, idx, m?⟩)
    · change ([false] : List Bool).length ≤ _; simp
    · change ([true, false] : List Bool).length ≤ _; simp
    · obtain ⟨hep, hidx, _⟩ := hrr
      have lep : (BitCodec.encode ep).length ≤ 2 * 192 + 2 :=
        encode_nat_len_le_w (lt_of_lt_of_le hep h2pow)
      have lidx : (BitCodec.encode idx).length ≤ 2 * 192 + 2 :=
        encode_nat_len_le_w (lt_of_lt_of_le hidx h2pow)
      rcases m? with _ | m
      · change (true :: true :: (BitCodec.encode ep ++
          (BitCodec.encode idx ++ [false]))).length ≤ _
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
      · change (true :: true :: (BitCodec.encode ep ++
          (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
        simp only [List.length_cons, List.length_append, encode_plain_len_w m]
        omega
  rcases t with (kq | cq) | ⟨sid, (((tr | ch) | dl) | ij) | cr⟩
  · exact False.elim ht
  · exact False.elim ht
  · exact False.elim ht
  · exact False.elim ht
  · rcases r with rl | sr
    · change ([false] : List Bool).length ≤ _; simp
    · exact hOpt sr.2.1 hFit.2.1
  · rcases r with rl | sr
    · change ([false] : List Bool).length ≤ _; simp
    · exact hOpt sr.2.1 hFit.2.1
  · exact False.elim ht

private theorem envFitsW_of_desSerOKG_w {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel) :
    EnvFitsW w enc ρ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFP, _, _⟩ := h
  exact hFP.2.2.2.2.2.2

set_option maxHeartbeats 600000 in
/-- Generic `#67` B2b word-slack + flat-link closer core parameterized by the compiled transducer
description predicate `P_desc : TwoStageRAMTransducer → Prop`. -/
private theorem compiledHaltedPrefixFlatGen_of_trackATight {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P_desc : TwoStageRAMTransducer → Prop) (S : Setup) (ℓ : ℕ)
    (hTrackA : PrefixTrackATightFam Pt S ℓ)
    (hB_tight : PrefixTrackABTight hTrackA)
    (hDescTight : PrefixTrackADescTight Pt S ℓ P_desc) :
    LawfulBitCodec Pt →
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    SetupFits32 S →
    ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
      (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
      CryptoWellFormedPrimitivesδ P →
      SpqrOutBounded P →
      SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
    ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
      (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
    ∀ (w n : ℕ) (hWin : RAMWordWindow w),
      modelWireMin ≤ n →
      let nAns := sessionGameAnsBound ℓ qep n
      let nIO := sessionIOBound ℓ qep n
      RAMWidthOK w
        (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
          modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let counts := bhKindCounts b qStart qDR
      let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
      let c_min := modelStepCostMin S ℓ qep b qStart qs
      let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)
      let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec;
      ∀ k < qStart,
        ∃ (R : TwoStageRAMTransducer) (c_R1 c_R2 W_R_exec : ℕ),
          R.descBits ≤ 2 ^ 50 ∧
          P_desc R ∧
          R.r ≤ 252 ∧
          c_R1 ≤ 2 * c_min ∧
          c_R2 ≤ 2 * c_min ∧
          PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1)
            W_R_exec R ∧
          PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1)
            (2 * c_min) R ∧
          (∃ (S_R T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ),
            S_R ≤
              2 * (modelRAMTime S ℓ qep b qStart qs nIO +
                modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
            2 * T_unif +
              16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
                qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
              3 * modelRAMTime S ℓ qep b qStart qs nIO +
                2 ^ 17 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ ∧
            2 * T_split +
              16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
                counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
              3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO +
                2 ^ 17 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ∧
            2 * min T_unif T_split +
              16 * min
                (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
                  qRes + qTot * max (qPostK 0) (qPostK 1) + qFin)
                (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
                  counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) +
              600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
              4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
            2 * T_split + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
              4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
            R.tPre ≤ T_unif ∧
            R.tPost ≤ T_unif ∧
            RAMTwoStageTotalTime R qTot T_unif ∧
            RAMKindBudget2 R w nIO 2 counts T_split ∧
            RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
              qInit qCD qRes qFin qPreK qPostK nIO nIO
              S_R ansChal ansChal (fun _ => True)
              (fun _ bs => bs.head? = some false)
              (fun rawLen bs =>
                match bs with
                | false :: _ => True
                | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq) ∧
            RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
              qInit qCD qRes qFin qPreK qPostK nIO nIO
              S_R ansChal ansChal (fun _ => True)
              (flatPrefixQBufOK1 Pt ℓ) (flatPrefixQBufOK2 Pt ℓ nIO) ∧
            Nonempty (PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R (2 * c_min) W_R_exec counts R)) ∧
          RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
            (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
            (fun _ => True) (fun _ _ => True)
            (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) ∧
          PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R ∧
          (∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
            BhTargetAdvPerInstanceBounded S oa b qStart qs →
            AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa →
            (∀ j : Fin 2,
              IsQueryBoundP
                (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                  (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
                (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
                (![0, min c_R1 c] j)) ∧
            (∀ p ∈ support
                (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                  (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
              ∀ (flip : Bool) (j : Fin 2),
                IsQueryBoundP
                  (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                    (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
                  (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
                  (![qs k, min c_R2 c] j))) ∧
          (∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
            BhTargetAdvPerInstanceBounded S B_A b qStart qs →
            AllGameQueriesFit nIO B_A →
            ∀ flip : Bool,
              let hw0 := pos_of_ramWordWindow hWin
              let oa_raw := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A)
              let oa_rs := stageOneAsProbComp
                ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1
                  (fun _ => B_A) () qTot false)
              ∃ J : ProbComp ((PrefixCtx × _) × (PrefixCtx × _)),
                Prod.fst <$> J =ᵈ oa_rs ∧
                Prod.snd <$> J =ᵈ oa_raw ∧
                ∀ p ∈ support J,
                  p.1.1 = p.2.1 ∧
                  deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
                    ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2
                      p.1.2 flip qTot false)
                    (prefixStage2 (S := S) MP_args w qTot c R p.2.2 flip)) := by
  intro hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs
    w n hWin hnMin nAns nIO hW qDR qInst qTot counts c c_min MP_args ansChal Re k hk
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := (ptWidth_eq_and_le hPtWidth).2.2
  have hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt := (ptWidth_eq_and_le hPtWidth).1
  let hw0 : 0 < w := hwPos hWin
  let hw4 : 4 ≤ w := hwFour hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
  let trA := hTrackA hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess
    b qStart qs hqs w n hWin hnMin hW k hk
  obtain ⟨hB_orig_22k, hcXF_2k⟩ := hB_tight hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh
    hP hSpqr hSess b qStart qs hqs w n hWin hnMin hW k hk
  let trP := trA.props
  obtain ⟨Rp', hRpEq⟩ : ∃ Rp',
      Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w hw0 b qStart qDR qInst k := ⟨_, rfl⟩
  obtain ⟨MO, hMO⟩ : ∃ MO,
      MO = max ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
          MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
          (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
          MP_args.sp.decT MP_args.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
          (Finset.sup (Finset.range qStart) qs)).prefixRed k).handlePost.cost := ⟨_, rfl⟩
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let ws := prefixWire S ℓ Pt
  let extraTbl := extraTblOfTwoOps twoOps
  let E := compFullEMF ℓ Pt w extraTbl
  let sc := prefixSampCode ℓ Pt MP_args w hw0
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qcs.qc
  let c_K := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  let xPO := trA.B_orig * MO + 486 * (nIO + 1)
  let xF := trA.cXF * min c_K c
  let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xPO xPO xF
  let a₁ := phaseFuel 35 rc.pre Rp'.handlePre
  let a₂ := phaseFuel 35 rc.post Rp'.handlePost
  let b₁ := rc.pre.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.pre.tSuf + 1
  let b₂ := rc.post.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.post.tSuf + 1
  let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
  let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
    modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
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
  -- 1. `descBits`, `modelAdviceBudget`, `R.r ≤ 256`
  obtain ⟨hFitsIO, hFitsSR, hHB_MR_lt⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  have hAct : RedQueriesIn2 e2eActiveTag Rp' := by
    rw [hRpEq]
    exact haltedPurePrefixRed2Guarded_queriesIn_active S ℓ MP_args qep w hw0 b qStart qDR qInst k
  have hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp' := by
    rw [hRpEq]
    exact haltedPurePrefixRed2Guarded_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hk hW
  obtain ⟨_, hRoom, hLay⟩ := by
    have hG := guardedRC2_desc50_and_layout_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr
      b qStart qs hk hW xPO xPO xF a₁ b₁ a₂ b₂
    dsimp only at hG; rwa [← hRpEq] at hG
  obtain ⟨hDesc50, hAdvB⟩ : R.descBits ≤ 2 ^ 50 ∧ P_desc R := by
    have hD := hDescTight hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess
      b qStart qs w n hWin hW k hk xPO xPO xF a₁ b₁ a₂ b₂
    change (withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]).descBits ≤ 2 ^ 50 ∧
      P_desc (withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂])
    dsimp only [rc]
    rw [hRpEq]
    exact hD
  have hrLe : R.r ≤ 252 := by change numRegs ≤ 252; decide
  -- 2. Tightened `T_unif_tight` & `T_split_tight` budgets + `4 * ramTime c_min` slack
  have hn268 : 268435456 ≤ nIO := two_pow_28_val_le_sessionIOBound_w ℓ qep n
  have hq1 : 1 ≤ qTot := qStart_pos_qTot_w b qStart qDR hk
  obtain ⟨⟨hB_65k, hCostL_U, hqMO, hCostO_K, hxMaxP, hxMaxO⟩,
      hPreLe, hPostLe, hTotTime, hKB2, h3Unif, h3Split, hSlack4⟩ :=
    prefixWords_budgets_only_at_w S ℓ MP_args trA.B_orig trA.cXF hB_orig_22k hcXF_2k
      qep w n hWin b qStart qs hk twoOps qcs Rp' hRpEq MO hMO E EC rc rfl a₁ b₁ a₂ b₂
      rfl rfl rfl rfl
  have hSlack4_split :
      2 * T_split_tight + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
        4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := by
    obtain ⟨hcnt0_q, hcnt1_q⟩ := cnt_le_qTot_w b qStart qDR
    have h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w := by
      have hSR_lt : S_R < 2 ^ w := hFitsSR
      have hMR_ge : 1024 * ((qTot + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
        unfold modelRAMTime ramTime ramQueryIOK
        dsimp only [qDR, qInst, qTot]
        omega
      have h3le : 3 * qTot + 1 ≤ 1024 * ((qTot + 1) * (nIO + 1)) := by
        have h1 : qTot + 1 ≤ (qTot + 1) * (nIO + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos nIO)
        omega
      dsimp only [S_R, qTot] at hSR_lt hMR_ge h3le ⊢
      omega
    have hcK_le : c_K ≤ 2 * c :=
      bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ w hw192 h3q
    exact slack_words_ineq_split_scalar hB_orig_22k hcXF_2k hw192 hn268 hcnt0_q hcnt1_q hqMO
      ((Nat.le_add_right _ _).trans hCostO_K) hcK_le rfl rfl rfl rfl rfl
  -- 3. `CompXB`, `DesSerOK` / `DesSerOKG`, `touched < S_R`, & `phases_halt_of_desSerOK_and_touched_gen`
  let HB := compNatHB nIO
  let FB := compNatFB nIO
  let Δ := bhQueryTightTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
  let Δ_tch := bhQueryTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
  let Inv1 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop :=
    Inv1N w (aEnc ℓ Pt) HB Δ qTot qTot Rp'.σ
  let Inv2 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop :=
    Inv2N w (aEnc ℓ Pt) HB Δ qTot qTot Rp'.σ
  let InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp'.π.denote → Rp'.σ.denote → Prop :=
    fun t => InvPQT S ℓ w FB HB Δ qTot qTot Pt Rp'.π Rp'.σ t
  have hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt :=
    (congrArg TwoStageCostedReduction.σ hRpEq).trans
      (haltedPurePrefixRed2Guarded_sigma_eq_w S ℓ MP_args qep w hw0 b qStart qDR qInst k)
  have hπ : Rp'.π = .opt .nat :=
    (congrArg TwoStageCostedReduction.π hRpEq).trans
      (haltedPurePrefixRed2Guarded_pi_eq_w S ℓ MP_args qep w hw0 b qStart qDR qInst k)
  let Reach1 : ℕ → Rp'.σ.denote → Prop := fun m s =>
    trA.Reach1 m (cast (congrArg Ty.denote hσ) s)
  let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s =>
    trA.Reach2 m (cast (congrArg Ty.denote hσ) s)
  let ReachP : (BhG S ℓ).Domain → Rp'.π.denote → Rp'.σ.denote → Prop := fun t pv s =>
    trA.ReachP t (cast (congrArg Ty.denote hπ) pv) (cast (congrArg Ty.denote hσ) s)
  let fP : (BhG S ℓ).Domain → ℕ := fun t => min a₁ (if ws.game.kind t = 0 then a₁ else b₁)
  let fO : (BhG S ℓ).Domain → ℕ := fun t => min a₂ (if ws.game.kind t = 0 then a₂ else b₂)
  let XI := exactX qcs.A E EC Rp'.init
  let XS₁ := exactX qcs.A E EC Rp'.handlePre
  let XC := exactX qcs.A E EC Rp'.chDone
  let XR := exactX qcs.A E EC Rp'.resume
  let XS₂ := exactX qcs.A E EC Rp'.handlePost
  let XF := exactX qcs.A E EC Rp'.finish
  have hAFin := prefixLiftAnsPred_active_finite (capM := 9 * ℓ + 2 ^ 23) (capS := nIO) hLaw
    MP_args hw0
  have hXBI : CompXB qcs.A E EC Rp'.init XI := compXB_exactX_on qcs.A E EC hAFin _ hAct.init
  have hXBP : CompXB qcs.A E EC Rp'.handlePre XS₁ :=
    compXB_exactX_on qcs.A E EC hAFin _ hAct.handlePre
  have hXBC : CompXB qcs.A E EC Rp'.chDone XC := compXB_exactX_on qcs.A E EC hAFin _ hAct.chDone
  have hXBR : CompXB qcs.A E EC Rp'.resume XR := compXB_exactX_on qcs.A E EC hAFin _ hAct.resume
  have hXBO : CompXB qcs.A E EC Rp'.handlePost XS₂ :=
    compXB_exactX_on qcs.A E EC hAFin _ hAct.handlePost
  have hXBF : CompXB qcs.A E EC Rp'.finish XF := compXB_exactX_on qcs.A E EC hAFin _ hAct.finish
  obtain ⟨hXI_0, hXC_le, hXR_0⟩ :=
    guarded_init_cd_res_exactX_for_rp_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr
      b qStart qDR qInst k E rfl EC rfl Rp' hRpEq
  obtain ⟨hInitCost, hCdCost, hResCost⟩ :=
    haltedPurePrefixRed2Guarded_init_cd_res_cost_le_for_w S ℓ MP_args qep w hw0 b qStart qDR qInst k
      Rp' hRpEq
  obtain ⟨hRoCost_rp, hRoX_rp⟩ :=
    guarded_roQuery_cost_and_x_for_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr
      b qStart qDR qInst k E rfl EC rfl Rp' hRpEq
  obtain ⟨hReach_rp, ⟨hfI, hfP_w, hfC, hfR, hfO_w, hfF⟩,
      hPrePauseA, hPreAnsA, hResAnsA, hPostSerA, hPostResp_rp⟩ :=
    guarded_props_for_rp_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k hW
      trA.Reach1 trA.ReachP trA.Reach2 trA.B_orig trA.cXF trP Rp' hσ hπ hRpEq
  have hFinX_rp :=
    guarded_exactX_fin_for_rp_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      trA.Reach1 trA.ReachP trA.Reach2 trA.B_orig trA.cXF trP E rfl EC rfl Rp' hσ hRpEq
  have hPreOn_rp :=
    guarded_exactX_pre_for_rp_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      trA.Reach1 trA.ReachP trA.Reach2 trA.B_orig trA.cXF trP E rfl EC rfl Rp' hσ hπ hRpEq MO hMO
  have hPostOn_rp :=
    guarded_exactX_post_for_rp_w S ℓ MP_args qep w n hWin hLaw hPtWidth hP hSpqr b qStart qs k
      trA.Reach1 trA.ReachP trA.Reach2 trA.B_orig trA.cXF trP E rfl EC rfl Rp' hσ hRpEq MO hMO
  have hHB_lt : HB < S_R := lt_of_le_of_lt (Nat.le_add_right _ _) hHB_MR_lt
  have hHB_le : HB ≤ S_R := Nat.le_of_lt hHB_lt
  obtain ⟨hDeltaLe, hHmax_le, hFin_le⟩ := guardedRC2_sR_bounds_scalar_w trA.B_orig trA.cXF w nIO
    qTot (counts 0) c c_K (max Rp'.handlePre.cost Rp'.handlePost.cost) Rp'.finish.cost MO
    hw192 hn268 hq1 (qStart_pos_cnt0_w b qStart qDR hk) hB_65k
    ((red2_totalCost_bounds_w Rp' qTot).1.trans hCostL_U) hqMO
    ((Nat.le_add_right _ _).trans hCostO_K)
    rfl (Nat.mul_le_mul_left trA.cXF (Nat.min_le_left _ _)) rfl rfl le_rfl
  have hq2 : qTot + qTot + 1 = 2 * qTot + 1 := qTot_add_qTot_add_one_w qTot
  have hB_i : Hmax HB Δ_tch (2 * qTot + 1) + compNatTSI ≤ S_R :=
    (Nat.add_le_add_left (le_max_left _ _) _).trans hHmax_le
  have hB_c : Hmax HB Δ_tch (qTot + qTot + 1) + compNatTSC ≤ S_R := by
    rw [hq2]
    exact (Nat.add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _).trans hHmax_le
  have hB_r : Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSR ≤ S_R := by
    rw [hq2]
    exact (Nat.add_le_add_left ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) _).trans hHmax_le
  have hB_p : Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSP nIO ≤ S_R := by
    rw [hq2]
    exact (Nat.add_le_add_left ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))) _).trans hHmax_le
  have hB_o : Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSO nIO ≤ S_R := by
    rw [hq2]
    exact (Nat.add_le_add_left ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))) _).trans hHmax_le
  have hHmax_mono : ∀ tS, NatWidthOK w HB Δ_tch (qTot + qTot + 1) tS →
      NatWidthOK w HB Δ (qTot + qTot + 1) tS := fun tS h =>
    ⟨hw0, fits_mono_w h.2 (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hDeltaLe) _) _)⟩
  have hW_i : NatWidthOK w HB Δ (2 * qTot + 1) compNatTSI :=
    ⟨hw0, fits_mono_w hFitsSR ((Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hDeltaLe) _) _).trans hB_i)⟩
  have hW_c : NatWidthOK w HB Δ (qTot + qTot + 1) compNatTSC :=
    hHmax_mono _ ⟨hw0, fits_mono_w hFitsSR hB_c⟩
  have hW_r : NatWidthOK w HB Δ (qTot + qTot + 1) guardedTSR :=
    hHmax_mono _ ⟨hw0, fits_mono_w hFitsSR hB_r⟩
  have hW_p : NatWidthOK w HB Δ (qTot + qTot + 1) (guardedTSP nIO) :=
    hHmax_mono _ ⟨hw0, fits_mono_w hFitsSR hB_p⟩
  have hW_o : NatWidthOK w HB Δ (qTot + qTot + 1) (guardedTSO nIO) :=
    hHmax_mono _ ⟨hw0, fits_mono_w hFitsSR hB_o⟩
  have hTwoOKT := extraTblOfTwoOps_twoUncoveredInlineOps97_OKT ℓ Pt hWin 35
  have hE_okT := compFullEMF_twoOps_extOKOnT_cap_aEnc (B := 35) ℓ Pt hw64 (by decide)
    RAMMacros.none twoOps hTwoOKT
  have hnAns_le : nAns ≤ nIO := sessionGameAnsBound_le_sessionIOBound_w ℓ qep n
  have hnAns_pos : 1 ≤ nAns := one_le_sessionGameAnsBound_w ℓ qep n
  have hEC_okT := prefixLiftExtCodeC_extOKCHaltOn (nAns := nAns) (nIO := nIO) MP_args hWin
    RAMMacros.none E hLaw hPtWidth hnAns_le
  have hw35 : 23 * w + 30 ≤ 128 * 35 := twentyThree_w_add_30_le_w hw192
  let P_wire := prefixLiftWireShortAns ℓ Pt MP_args w hw0 nAns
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
  have hKind01 := @bhQueryKind_eq_zero_or_roQuery S ℓ
  have hXS1_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      XS₁ (.cons s (.cons (Cd.qenc t) .nil)) ≤ xPO := by
    intro m t s ht hm hR1
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · exact hPreOn_rp m t s ht hk0 hm hR1
    · exact roQuery_exactX_le_xPO_w (hRoX_rp s sec).1 ht hw192 hn268 rfl
  have hXS2_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      XS₂ (.cons s (.cons (Cd.qenc t) .nil)) ≤ xPO := by
    intro m t s ht hm hR2
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · exact hPostOn_rp m t s ht hk0 hm hR2
    · exact roQuery_exactX_le_xPO_w (hRoX_rp s sec).2 ht hw192 hn268 rfl
  have hfP_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      rc.pre.tPre + (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
        XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t := by
    intro m t s ht hm hR1
    have ha1_ge : rc.pre.tPre + (35 * compCostAtL Rp'.handlePre
        (.cons s (.cons (Cd.qenc t) .nil)) + XS₁ (.cons s (.cons (Cd.qenc t) .nil))) +
        rc.pre.tSuf + 1 ≤ a₁ :=
      online_fuel_le_a_w (compCostAtL_le_cost Rp'.handlePre _) (hXS1_le m t s ht hm hR1) hxMaxP rfl
    dsimp only [fP]
    refine le_min ha1_ge ?_
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · have hgk : ws.game.kind t = 0 := by change (bhQueryKind t).val = 0; rw [hk0]; rfl
      rw [hgk]; simp only [↓reduceIte]; exact ha1_ge
    · have hgk : ws.game.kind (.inl (.inl (.roQuery sec))) = 1 := rfl
      rw [hgk]; simp only [Nat.one_ne_zero, ↓reduceIte]
      exact roQuery_fuel_le_b_w (hRoCost_rp s sec).1 (hRoX_rp s sec).1 ht rfl
  have hfO_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      rc.post.tPre + (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
        XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t := by
    intro m t s ht hm hR2
    have ha2_ge : rc.post.tPre + (35 * compCostAtL Rp'.handlePost
        (.cons s (.cons (Cd.qenc t) .nil)) + XS₂ (.cons s (.cons (Cd.qenc t) .nil))) +
        rc.post.tSuf + 1 ≤ a₂ :=
      online_fuel_le_a_w (compCostAtL_le_cost Rp'.handlePost _) (hXS2_le m t s ht hm hR2) hxMaxO rfl
    dsimp only [fO]
    refine le_min ha2_ge ?_
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · have hgk : ws.game.kind t = 0 := by change (bhQueryKind t).val = 0; rw [hk0]; rfl
      rw [hgk]; simp only [↓reduceIte]; exact ha2_ge
    · have hgk : ws.game.kind (.inl (.inl (.roQuery sec))) = 1 := rfl
      rw [hgk]; simp only [Nat.one_ne_zero, ↓reduceIte]
      exact roQuery_fuel_le_b_w (hRoCost_rp s sec).2 (hRoX_rp s sec).2 ht rfl
  have hResSerA : ∀ t pv s (y : Bool), PausedT t → ReachP t pv s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP_args w hw0) qcs.A
        (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time (Cd.qenc t, v.1) + 5) ≤ guardedTSR := by
    intro t pv s y hpau hRP v hv
    obtain ⟨sid, rfl⟩ := hpau
    exact respPair_time_le_of_shortAnsAt_inl_w _ ⟨.inr sid, rfl⟩ v.1
      (hResAnsA _ pv s y ⟨sid, rfl⟩ hRP v hv).1
  have hDeltaI : compNatTDI w + (35 * Rp'.init.cost + 0) ≤ Δ :=
    delta_init_le_w hw192 hInitCost le_rfl rfl
  have hDeltaI_tch : compNatTDI w + (35 * Rp'.init.cost + XI (.cons () .nil)) ≤ Δ_tch :=
    delta_init_le_w hw192 hInitCost hXI_0 rfl
  have hDeltaC : compNatTDC w + (35 * Rp'.chDone.cost + 250000) ≤ Δ :=
    delta_cd_le_w hw192 hCdCost rfl
  have hDeltaR : compNatTDR w + (35 * Rp'.resume.cost + 0) ≤ Δ :=
    delta_res_le_w hw192 hResCost rfl
  have hTSP_37250 : 37250 ≤ guardedTSP nIO := tsp_ge_37250_w nIO
  have hb_len_fn : ∀ bOut : Bool, (ws.cAOut.encode bOut).length ≤ nIO :=
    fun bOut => len_le_sessionIOBound_w (by cases bOut <;> exact Nat.le_succ 1) ℓ qep n
  have hy_len_fn : ∀ y : Bool, (ws.cIn₂.encode y).length ≤ nIO :=
    fun y => len_le_sessionIOBound_w (by cases y <;> exact Nat.le_succ 1) ℓ qep n
  have hby_len_fn : ∀ bOut y : Bool, (ws.cAOut.encode bOut ++ ws.cIn₂.encode y).length ≤ nIO :=
    fun bOut y => len_le_sessionIOBound_w (by cases bOut <;> cases y <;> exact le_rfl) ℓ qep n
  have hDS_init_a : DesSerOK (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (aEnc ℓ Pt)
      rc.init (compilePhase w E EC rc.init Rp'.init) (compLen E EC Rp'.init)
      (35 * Rp'.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ())
      (.prod .unit Rp'.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) := by
    have hW_i' : NatWidthOK w HB Δ (qTot + qTot + 1) compNatTSI := by rw [hq2]; exact hW_i
    exact compInit_dsInit (I := prefixLiftIface ℓ Pt MP_args w hw0) (σ := Rp'.σ)
      hw0 RAMMacros.none FB HB 3 (compReq E EC Rp'.init) Δ (qTot + qTot + 1) 0
      (compLen E EC Rp'.init) (35 * Rp'.init.cost + 0) (compNatTDI w) compNatTSI
      (compileComp w E EC Rp'.init rc.init.offs rc.init.dst rc.init.pre.length)
      (hgI.1 _ _ _) ws.cIn₁ ws.cAIn rfl rfl hW_i' hLay.1 hDeltaI le_rfl (by decide)
  have hDS_init : DesSerOK (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _) rc.init (compilePhase w E EC rc.init Rp'.init)
      (compLen E EC Rp'.init) (35 * Rp'.init.cost + rc.init.xMax)
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (.prod .unit Rp'.σ)
      (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) := by
    rw [sEnc_eq_aEnc ℓ Pt]; exact hDS_init_a
  have hDS_pre_strong := fun (m : ℕ) (t : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs)
      (s : Rp'.σ.denote) (ht : (BitCodec.encode t).length ≤ nIO) (hm : m < qTot)
      (hI1 : Inv1 (m + 1) snap s) (hR1 : Reach1 (m + 1) s) =>
    (⟨hfP_le m t s ht hm hR1,
      compPreSaveQ_dsPre_tight_strong_w hw4 RAMMacros.none qcs.A Rp' PausedT
        (fun t' a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t' a ∧ BhAnsWordWFSat w S ℓ t' a)
        FB HB 3 (compReq E EC Rp'.handlePre) Δ qTot qTot xPO (compLen E EC Rp'.handlePre)
        (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
          XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
        (guardedTDS w nIO) (guardedTSP nIO)
        (compileComp w E EC Rp'.handlePre rc.pre.offs rc.pre.dst rc.pre.pre.length)
        (hgP.1 _ _ _) hm
        (fun r s' hr => ⟨preSum_inl_time_le_guardedTSP_w t r (hPreAnsA m t s ht hm hR1 r s' hr).1,
          hPreAnsA m t s ht hm hR1 r s' hr⟩)
        (fun ctx pv s' hr => hPrePauseA m t s ht hm hR1 ctx pv s' hr)
        hTSP_37250 hW_p hLay.2.1 (by decide)
        (delta_handler_le_w (compCostAtL_le_cost Rp'.handlePre _)
          (le_max_left Rp'.handlePre.cost Rp'.handlePost.cost) (hXS1_le m t s ht hm hR1) rfl)
        hI1 (compNat_inOK hw0 hFitsIO ht)
        (guardedTDS_mono_w ht)⟩ :
      rc.pre.tPre + (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
          XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧ _)
  have hDS_pre : ∀ m t snap s, (BitCodec.encode t).length ≤ nIO → m < qTot →
      Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      rc.pre.tPre + (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
          XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧
        DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none
          (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.pre
          (compilePhase w E EC rc.pre Rp'.handlePre) (compLen E EC Rp'.handlePre)
          (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (PreRelCanon Rp' t ws.game ws.cCh PausedT
            (fun t' a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t' a ∧
              BhAnsWordWFSat w S ℓ t' a) (Inv1 m) (InvP t)) := by
    intro m t snap s ht hm hI1 hR1
    obtain ⟨hfle, hds⟩ := hDS_pre_strong m t snap s ht hm hI1 hR1
    refine ⟨hfle, desSerOKG_mono_gsupp hds fun v _ _ hRel => ?_⟩
    rcases v with ⟨r, s'⟩ | ⟨c0, pv, s'⟩
    · exact hRel
    · obtain ⟨hpau, chBits, hp1, _, _, hdecOut, hIP⟩ := hRel
      exact ⟨hpau, chBits, hp1, hdecOut, hIP⟩
  have hDS_cd_strong : ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s →
      DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
        qcs.A rc.cd (compilePhase w E EC rc.cd Rp'.chDone) (compLen E EC Rp'.chDone)
        (35 * Rp'.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode bOut) Rp'.chDone
        (.cons s (.cons bOut .nil)) id
        (fun p ch =>
          (p.1 = BitCodec.encode ch ∧ p.1 ≠ [] ∧ ws.cCh.decode p.1 = some (ch, []) ∧
            ws.cCh.decodeOut p.1 = ch) ∧ Inv2 qTot p.2 s) := by
    intro m snap s bOut hm hI1
    rw [sEnc_eq_aEnc ℓ Pt]
    exact (compCd_dsCD_touched hw0 RAMMacros.none qcs.A FB HB 3 (compReq E EC Rp'.chDone)
      Δ qTot qTot 250000 (compLen E EC Rp'.chDone) (35 * Rp'.chDone.cost + 250000)
      (compNatTDC w) compNatTSC (Hmax HB Δ (qTot + qTot + 1) + compNatTSC)
      (compileComp w E EC Rp'.chDone rc.cd.offs rc.cd.dst rc.cd.pre.length)
      (hgC.1 _ _ _) Rp'.chDone ws.cAOut ws.cCh rfl rfl hm hW_c hLay.2.2.1
      hDeltaC le_rfl (by decide) hI1 (compNat_inOK hw0 hFitsIO (hb_len_fn bOut)) le_rfl).toDesSerOKG
  have hDS_cd : ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
      DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
        qcs.A rc.cd (compilePhase w E EC rc.cd Rp'.chDone) (compLen E EC Rp'.chDone)
        (35 * Rp'.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode bOut) Rp'.chDone
        (.cons s (.cons bOut .nil)) id
        (fun p ch => ws.cCh.decodeOut p.1 = ch ∧ Inv2 qTot p.2 s) := fun m snap s bOut hm hI1 _ =>
    desSerOKG_mono_gsupp (hDS_cd_strong m snap s bOut hm hI1) fun _ _ _ h => ⟨h.1.2.2.2, h.2⟩
  have hDS_res : ∀ snap pv s t (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO →
      InvP t snap pv s → ReachP t pv s →
      DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
        qcs.A rc.res (compilePhase w E EC rc.res Rp'.resume) (compLen E EC Rp'.resume)
        (35 * Rp'.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) Rp'.resume
        (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
          ws.game.decR t p.1 = q.1 ∧
          (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t q.1 ∧ BhAnsWordWFSat w S ℓ t q.1) ∧
          Inv2 qTot p.2 q.2) := by
    intro snap pv s t y hpau _ hIP hRP
    rw [sEnc_eq_aEnc ℓ Pt]
    have hStr := compResPair_dsRes_strong hw0 RAMMacros.none qcs.A FB HB 4
      (compReq E EC Rp'.resume) Δ qTot qTot 0 (compLen E EC Rp'.resume)
      (35 * Rp'.resume.cost + 0) (compNatTDR w) guardedTSR
      (compileComp w E EC Rp'.resume rc.res.offs rc.res.dst rc.res.pre.length)
      (hgR.1 _ _ _) Rp'.resume ws.cIn₂ rfl
      (hResSerA t pv s y hpau hRP) hW_r hLay.2.2.2.1 (by decide)
      hDeltaR le_rfl hIP (compNat_inOK hw0 hFitsIO (hy_len_fn y))
    refine desSerOKG_mono_gsupp hStr fun v hv pr ⟨⟨hEnc, _, hDec⟩, hI2⟩ => ?_
    exact ⟨hDec.symm ▸ hEnc, hDec, hResAnsA t pv s y hpau hRP v hv, hI2⟩
  have hDS_post : ∀ m t snap s, (BitCodec.encode t).length ≤ nIO → m < qTot →
      Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      rc.post.tPre + (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
          XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t ∧
        DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none
          (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.post
          (compilePhase w E EC rc.post Rp'.handlePost) (compLen E EC Rp'.handlePost)
          (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))
          (fun p => (Cd.rdec t p.1, p.2))
          (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
            ws.game.decR t p.1 = q.1 ∧ Inv2 m p.2 q.2) := by
    intro m t snap s ht hm hI2 hR2
    refine ⟨hfO_le m t s ht hm hR2, ?_⟩
    rw [sEnc_eq_aEnc ℓ Pt]
    exact compHandle_dsPost_tight hw4 RAMMacros.none qcs.A FB HB 3
      (compReq E EC Rp'.handlePost) Δ qTot qTot xPO (compLen E EC Rp'.handlePost)
      (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
        XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
      (guardedTDS w nIO) (guardedTSO nIO)
      (compileComp w E EC Rp'.handlePost rc.post.offs rc.post.dst rc.post.pre.length)
      (hgO.1 _ _ _) Rp'.handlePost hm (hPostSerA m t s ht hm hR2) hW_o hLay.2.2.2.2.1
      (delta_handler_le_w (compCostAtL_le_cost Rp'.handlePost _)
        (le_max_right Rp'.handlePre.cost Rp'.handlePost.cost) (hXS2_le m t s ht hm hR2) rfl)
      hI2 (compNat_inOK hw0 hFitsIO ht) (guardedTDS_mono_w ht)
  have hDS_fin_tch : ∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s →
      DesSerOKGT (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (aEnc ℓ Pt) qcs.A rc.fin
        (compilePhase w E EC rc.fin Rp'.finish) (compLen E EC Rp'.finish)
        (35 * Rp'.finish.cost + rc.fin.xMax) snap
        (ws.cAOut.encode bOut ++ ws.cIn₂.encode y) Rp'.finish
        (.cons s (.cons bOut (.cons y .nil))) id
        (fun p o => p.1 = BitCodec.encode o ∧ p.1 ≠ [] ∧ ws.cOut.decode p.1 = some (o, []) ∧
          ws.cOut.decodeOut p.1 = o) S_R := by
    intro m snap s bOut y hm hI2
    exact compFin2_dsFin_touched_add hw0 RAMMacros.none qcs.A FB HB 3
      (compReq E EC Rp'.finish) Δ qTot qTot xF (compLen E EC Rp'.finish)
      (35 * Rp'.finish.cost + xF) (compNatTDF w) compNatTSF S_R
      (compileComp w E EC Rp'.finish rc.fin.offs rc.fin.dst rc.fin.pre.length)
      (hgF.1 _ _ _) Rp'.finish ws.cAOut ws.cIn₂ ws.cOut rfl rfl rfl hm
      (fits_mono_w hFitsSR hFin_le) hLay.2.2.2.2.2 (by decide) le_rfl (by decide) hI2
      (compNat_inOK hw0 hFitsIO (hby_len_fn bOut y)) hFin_le
  have hTch6 := prefixWords_touched6_at_w S ℓ MP_args qep w n nAns nIO qTot S_R xPO xF Δ Δ_tch
    hWin rfl hnAns_le hLaw hPtWidth hP hSpqr twoOps rfl qcs rfl Rp' hOps hAct E rfl EC rfl rc rfl
    hLay Reach1 Reach2 ReachP XI XS₁ XC XR XS₂ XF
    ⟨hXBI, hXBP, hXBC, hXBR, hXBO, hXBF⟩
    ⟨hfI, hfP_w, hfC, hfR, hfO_w, hfF⟩
    (fun hlen => compNat_inOK hw0 hFitsIO hlen) hFitsSR hHB_le hDeltaLe rfl
    hDeltaI_tch hDeltaC hDeltaR hXC_le hXR_0 hFinX_rp hXS1_le hXS2_le
    ⟨hB_i, hB_c, hB_r, hB_p, hB_o, hFin_le⟩
    hPreAnsA hResSerA hPostSerA hb_len_fn hy_len_fn hby_len_fn
  have hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt) P_wire w RAMMacros.none (aEnc ℓ Pt)
      qcs.A 35 e2eActiveTag qcs.qc := by
    exact prefixLiftQueryCode_cleanOn P_wire hLaw hPtEq hw4
      (fun g x y _ hSh => prefixLiftShortAns_of_wireShortAns MP_args hw0 hnAns_le g x y hSh)
  have hqc_canon := fun (Q : ∀ g : (prefixLiftIface ℓ Pt MP_args w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP_args w hw0).dom g).denote → Prop) =>
    prefixLiftQueryCode_canonOn_of_qfree (O := atomicPureOps ℓ Pt) (capM := 9 * ℓ + 2 ^ 23)
      (capS := nIO) (B := 35) P_wire Q (prefixLiftExactBuf MP_args hw0 Q)
      hLaw hPtEq hw4 (fun g x hg hQx => ⟨g, x, hg, hQx, rfl, rfl⟩)
      (fun o => qfree_rrGuardBlk w nIO o)
  have hPow8 : QueriesIn (@isPow8Tag ℓ Pt _ MP_args w hw0) Rp'.init ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP_args w hw0) Rp'.chDone ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP_args w hw0) Rp'.resume ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP_args w hw0) Rp'.finish := by
    exact haltedPurePrefixRed2Guarded_queriesIn_isPow8Tag_for_w S ℓ MP_args qep w hw0 b qStart
      qDR qInst k Rp' hRpEq
  have hqCaps_gen : Rp'.init.cost ≤ qInit ∧ Rp'.chDone.cost ≤ qCD ∧ Rp'.resume.cost ≤ qRes ∧
      Rp'.finish.cost ≤ qFin ∧
      (∀ (s : Rp'.σ.denote) (t : (BhG S ℓ).Domain) (ki : Fin 2),
        ws.game.kind t = ki.val →
        compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤ qPreK ki ∧
        compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤ qPostK ki) := by
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun s t ki hki => ?_⟩
    have hcP := compCostAtL_le_cost Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))
    have hcO := compCostAtL_le_cost Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · have hk_val : ki.val = 0 := by
        have hg : ws.game.kind t = 0 := by change (bhQueryKind t).val = 0; rw [hk0]; rfl
        rw [← hki, hg]
      have hP0 : qPreK ki = Rp'.handlePre.cost := by dsimp only [qPreK]; rw [hk_val]; rfl
      have hO0 : qPostK ki = Rp'.handlePost.cost := by dsimp only [qPostK]; rw [hk_val]; rfl
      rw [hP0, hO0]; exact ⟨hcP, hcO⟩
    · have hk_ne : ki.val ≠ 0 := by
        have hg : ws.game.kind (.inl (.inl (.roQuery sec))) = 1 := rfl
        rw [← hki, hg]; decide
      have hRo := hRoCost_rp s sec
      have hP1 : qPreK ki = min Rp'.handlePre.cost (122 * 1690) := by
        simp only [qPreK, hk_ne, ↓reduceIte]
      have hO1 : qPostK ki = min Rp'.handlePost.cost (122 * 1690) := by
        simp only [qPostK, hk_ne, ↓reduceIte]
      rw [hP1, hO1]
      exact ⟨le_min hcP hRo.1, le_min hcO hRo.2⟩
  have hfPO_bounds : (∀ t, (ws.game.encQ t).length ≤ nIO →
        fP t ≤ stepFuel w (phaseFuel 35 rc.pre Rp'.handlePre) [a₁, b₁] ws.game t) ∧
      (∀ t, (ws.game.encQ t).length ≤ nIO →
        fO t ≤ stepFuel w (phaseFuel 35 rc.post Rp'.handlePost) [a₂, b₂] ws.game t) :=
    ⟨fun t _ => (prefixRC2_stepFuel_bounds S ℓ w rc.pre rc.post Rp'.handlePre Rp'.handlePost
        b₁ b₂ t).1,
     fun t _ => (prefixRC2_stepFuel_bounds S ℓ w rc.pre rc.post Rp'.handlePre Rp'.handlePost
        b₁ b₂ t).2⟩
  obtain ⟨hQFit1, hQFit2⟩ :=
    guarded_qfit12_for_w S ℓ MP_args qep w n hWin b qStart qDR qInst k qcs.A Rp' hRpEq
  have hHalt := phases_halt_of_desSerOK_and_touched_gen S ℓ MP_args w nAns nIO qTot S_R hWin
    hnAns_le hnAns_pos hPtWidth hP hSpqr twoOps qcs rfl hqc_clean hqc_canon Rp' hOps hAct hPow8
    rc a₁ b₁ a₂ b₂ qInit qCD qRes qFin qPreK qPostK PausedT Inv1 InvP Inv2 Reach1 ReachP Reach2
    XI XS₁ XC XR XS₂ XF fP fO hRoom
    ⟨hXBI, hXI_0, hXBP, hXBC, hXBR, hXBO, hXBF⟩
    ⟨fun _ _ s bOut _ _ _ => hXC_le s bOut,
     fun _ _ pv s y _ _ _ _ => hXR_0 s pv y,
     fun m _ s bOut y hm _ hR2 => hFinX_rp m s bOut y hm hR2⟩
    ⟨hfI,
     fun m t _ s ht hm _ hR1 => hfP_w m t s ht hm hR1,
     fun m _ s bOut hm _ hR1 => hfC m s bOut hm hR1,
     fun t _ pv s y hp ht _ hRP => hfR t pv s y hp ht hRP,
     fun m t _ s ht hm _ hR2 => hfO_w m t s ht hm hR2,
     fun m _ s bOut y hm _ hR2 => hfF m s bOut y hm hR2⟩
    hqCaps_gen hfPO_bounds
    (fun _ t _ s _ _ _ _ => hQFit1 t s)
    (fun _ t _ s ht _ _ _ => hQFit2 t s ht)
    ⟨hReach_rp.1,
     fun m t s ht hm hR1 =>
       ⟨fun r s' hr => hReach_rp.2.1 m s hm hR1 t ht (.inl (r, s')) hr,
        fun ch pv s' hr => hReach_rp.2.1 m s hm hR1 t ht (.inr (ch, pv, s')) hr⟩,
     fun m s _ hm hR1 _ _ => hReach_rp.2.2.1 m s hm hR1,
     fun t pv s y hp ht hRP z hz => hReach_rp.2.2.2.1 t pv s hp ht hRP y z hz,
     fun m t s ht hm hR2 z hz => hReach_rp.2.2.2.2 m s hm hR2 t ht z hz⟩
    (desSerOK_mono_w
      (fun p _ ⟨_, hI1⟩ => ⟨⟨(), p.1, rfl⟩, hI1⟩) hDS_init)
    (fun m t snap s ht hm hI1 hR1 => by
      obtain ⟨hfle, hds⟩ := hDS_pre_strong m t snap s ht hm hI1 hR1
      refine ⟨hfle, desSerOKG_mono_gsupp hds fun v _ _ hRel => ?_⟩
      rcases v with ⟨r, s'⟩ | ⟨c0, pv, s'⟩
      · obtain ⟨resp, hp1, hEnc, hDec, hAns, hI1'⟩ := hRel
        have hLenB : resp.length ≤ bhAnsBudgetTight S ℓ t := by
          have h0 := encode_bh_range_le_of_shortAnsAt_w t (Cd.rdec t r) hAns.1
          rwa [← hDec, ← hEnc] at h0
        exact ⟨resp, hp1, hEnc, hLenB, hI1'⟩
      · obtain ⟨hpau, chBits, hp1, _, hdec, _, hIP⟩ := hRel
        exact ⟨hpau, chBits, hp1, ⟨c0, [], hdec⟩, hIP⟩)
    (fun m snap s bOut hm hI1 _ =>
      desSerOKG_mono_gsupp (hDS_cd_strong m snap s bOut hm hI1) fun ch _ _ h =>
        ⟨⟨ch, [], h.1.2.2.1⟩, h.2⟩)
    (fun snap pv s t y hp ht hIP hRP =>
      desSerOKG_mono_gsupp (hDS_res snap pv s t y hp ht hIP hRP) fun _ _ _ h =>
        ⟨h.1, by
          have h0 := encode_bh_range_le_of_shortAnsAt_w t _ h.2.2.1.1
          rwa [← h.2.1, ← h.1] at h0,
         h.2.2.2⟩)
    (fun m t snap s ht hm hI2 hR2 => by
      obtain ⟨hfle, hds⟩ := hDS_post m t snap s ht hm hI2 hR2
      have hEnvFit : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons (Cd.qenc t) .nil)) := by
        rw [sEnc_eq_aEnc ℓ Pt] at hds
        exact envFitsW_of_desSerOKG_w hds
      have hCFit : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.handlePost
          (.cons s (.cons (Cd.qenc t) .nil)) := by
        rw [← sEnc_eq_aEnc ℓ Pt]
        exact hfO_w m t s ht hm hR2
      refine ⟨hfle, desSerOKG_mono_gsupp hds fun z hz _ h => ⟨h.1, fun hDI => ?_, h.2.2⟩⟩
      have hVFit := Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w (aEnc ℓ Pt)
        qcs.A Rp'.handlePost _ hEnvFit hCFit z hz
      have hDecZ := h.2.1
      dsimp only at hDecZ
      have h0 := encode_rdec_dlIj_le_of_valFitsW hw192 t hDI z.1 hVFit.1
      rwa [← hDecZ, ← h.1] at h0)
    (fun m snap s bOut y hm hI2 _ => by
      rw [sEnc_eq_aEnc ℓ Pt]
      exact desSerOKG_mono_gsupp (hDS_fin_tch m snap s bOut y hm hI2).toDesSerOKG
        fun o _ _ h => ⟨o, [], h.2.2.1⟩)
    hTch6
  have hDS_fin : ∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      DesSerOKG (prefixLiftIface ℓ Pt MP_args w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
        qcs.A rc.fin (compilePhase w E EC rc.fin Rp'.finish) (compLen E EC Rp'.finish)
        (35 * Rp'.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode y)
        Rp'.finish (.cons s (.cons bOut (.cons y .nil))) id
        (fun p o => ws.cOut.decodeOut p.1 = o) := by
    intro m snap s bOut y hm hI2 _
    rw [sEnc_eq_aEnc ℓ Pt]
    exact desSerOKG_mono_gsupp (hDS_fin_tch m snap s bOut y hm hI2).toDesSerOKG
      fun _ _ _ h => h.2.2.2
  -- 4. Assemble `PrefixChainWithin`, `hChainHalt`, `hChainHonest`, `hQB_slack`, & `hJoint`
  have hSim_rp : PrefixRed2SimHyp S ℓ MP_args w nIO qTot hw0 Rp' extraTbl qcs.qc qcs.A
      rc a₁ b₁ a₂ b₂ PausedT Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂ :=
    ⟨⟨XI, hXBI, hXI_0⟩,
     ⟨XC, hXBC, fun _ _ s bOut _ _ _ => hXC_le s bOut⟩,
     ⟨XR, hXBR, fun _ _ pv s y _ _ _ _ => hXR_0 s pv y⟩,
     ⟨XF, hXBF, fun m _ s bOut y hm _ hR2 => hFinX_rp m s bOut y hm hR2⟩,
     hRoom,
     ⟨hfI,
      fun m t _ s ht hm _ hR1 => hfP_w m t s ht hm hR1,
      fun m _ s bOut hm _ hR1 => hfC m s bOut hm hR1,
      fun t _ pv s y hp ht _ hRP => hfR t pv s y hp ht hRP,
      fun m t _ s ht hm _ hR2 => hfO_w m t s ht hm hR2,
      fun m _ s bOut y hm _ hR2 => hfF m s bOut y hm hR2⟩,
     hfPO_bounds.1, hfPO_bounds.2,
     hDS_init, hDS_pre, hDS_cd, hDS_res, hDS_post, hDS_fin⟩
  obtain ⟨hChainWords, hW6⟩ :=
    prefixWords_chainWithin_of_red2_memOK_w S ℓ MP_args w nAns nIO qTot counts xPO xF
      hw0 hw4 hw64 hw192 hnAns_le hLaw hPtEq Rp' hOps hAct extraTbl
      (extraTblOfTwoOps_ok twoOps) rc ⟨rfl, rfl, rfl, rfl⟩ a₁ b₁ a₂ b₂
      S_R qInit qCD qRes qFin qPreK qPostK PausedT
      Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂ hXBP hXBO
      (fun s sec hLen => (hRoX_rp s sec).1.trans
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 98 hLen) _) _))
      (fun s sec hLen => (hRoX_rp s sec).2.trans
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 98 hLen) _) _))
      hXS1_le hXS2_le hb_len_fn hy_len_fn hSim_rp hHalt
  obtain ⟨hChainHalt, hChainHonest, hK1, hK2⟩ :=
    guarded_chain_honest_kernels_of_red2_memOK_w S ℓ MP_args w nAns nIO qTot counts
      hw0 hw64 hw192 Rp' hOps hAct extraTbl (extraTblOfTwoOps_ok twoOps) qcs.qc qcs.A
      qcs.qc_ok (qcs.honest_to_A_sessionIO hw0) rc a₁ b₁ a₂ b₂
      S_R qInit qCD qRes qFin qPreK qPostK PausedT
      Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂ hXBP hXBO
      hReach_rp hPostResp_rp hSim_rp hHalt
  have hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2) :=
    nInst_succ_le_two_pow_of_ramWidthOK hWin hW
  let B_bij := prefixWireBij ℓ Pt MP_args w hw0
  have hHonest := qcs.honest_to_A_sessionIO hw0
  have hAHonest :
      let J := prefixLiftIface ℓ Pt MP_args w hw0
      ∀ g z u,
        u ∈ support (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ)
          (MPrimSessHonest ℓ) (J.enc g z)) →
          qcs.A g z (J.dec g z u) := by
    refine wireBij_impl_to_ans_w B_bij
      (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
      qcs.A fun g z a ha => ?_
    simp only [restrictAnsPred, support_map, Set.mem_image] at ha
    obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha
    exact hHonest g z a' ha'
  let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
  let RelM := MidRelQPausedT Rp' Q_in PausedT
    (fun snap s => Inv2 qTot snap s ∧ Reach2 qTot s)
    (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s)
  let s_dflt := cast (congrArg Ty.denote
      ((haltedPurePrefixRed2Sat_sigma_eq S ℓ MP_args qep w hw0 b qStart qDR qInst k).trans hσ.symm))
    (haltedPurePrefixRed2Sat_stateDflt S ℓ MP_args qep w hw0 b qStart qDR qInst k)
  obtain ⟨hQB, hJoint⟩ :=
    haltedPrefixGuardedKernel_qb_and_joint S ℓ MP_args hP qep w n hWin b qStart qs hk
      hwInst R Rp' hRpEq s_dflt qcs.A RelM
      (qcs.A_dflt (eight_ell_add_1024_le_sessionIOBound ℓ qep n))
      (qcs.A_stage1 (nine_ell_add_23_le_sessionIOBound ℓ qep n))
      hAHonest
      (qcs.simHonest_sessionIO hw0 hPt hP hSpqr)
      (fun oa _ hFit => hK1 (fun _ => oa) (fun _ => allGameQueries_of_fit_w oa hFit))
      (fun mid m hm flip => hK2 mid m hm flip)
  have hQB_slack :=
    kernel_qb_min_of_coup S ℓ MP_args qep w n hWin b qStart qs hk
      R Rp' hRpEq s_dflt qcs.A RelM hAHonest
      (fun oa hFit => hK1 (fun _ => oa) (fun _ => allGameQueries_of_fit_w oa hFit))
      (fun mid m hm flip => hK2 mid m hm flip) hQB
  have hQLe6 := compileRed2B_qle6_w S ℓ w E EC Rp' rc b₁ b₂
    (Nat.le_trans (by decide : 122 * 1690 ≤ 35 * (122 * 1690))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    (Nat.le_trans (by decide : 122 * 1690 ≤ 35 * (122 * 1690))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
  obtain ⟨hCountChain, hChainFlat, hPack, hHonestPause⟩ :=
    prefixCounts_and_flatQBuf_of_red2_memOK_w S ℓ MP_args qep w nAns nIO qTot b qStart qs hk rfl
      hw0 hw4 hw64 hw192 hnAns_le hLaw hPtEq Rp' hRpEq hOps hAct hPow8 extraTbl
      (extraTblOfTwoOps_ok twoOps) qcs.qc qcs.A rfl rfl rc a₁ b₁ a₂ b₂ S_R qInit qCD qRes qFin qPreK qPostK
      PausedT (fun _ ⟨_, hEq⟩ => by rw [hEq]; rfl) Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO
      XS₁ XS₂ hXBP hXBO hb_len_fn hy_len_fn
      (fun t s => wireQDom_of_compQFit (prefixLiftIface ℓ Pt MP_args w hw0) _ _ (hQFit1 t s))
      (fun t s ht => wireQDom_of_compQFit (prefixLiftIface ℓ Pt MP_args w hw0) _ _ (hQFit2 t s ht))
      qcs.qc_ok
      (qcs.honest_to_A_sessionIO hw0)
      ⟨hReach_rp.1, hReach_rp.2.1⟩
      (fun m t snap s ht hm hI1 hR1 => by
        obtain ⟨hfle, hds⟩ := hDS_pre_strong m t snap s ht hm hI1 hR1
        exact ⟨hfle, desSerOKG_mono_gsupp hds fun v _ _ hRel => by
          rcases v with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact hRel⟩)
      hSim_rp
      hHalt xPO xF hQLe6 hW6
  refine ⟨R, 2 * c_min, 2 * c_min, W_R_exec, hDesc50, hAdvB, hrLe, le_rfl, le_rfl,
    hChainWords, hCountChain,
    ⟨S_R, T_unif_tight, T_split_tight, qInit, qCD, qRes, qFin, qPreK, qPostK,
      le_rfl, h3Unif, h3Split, hSlack4, hSlack4_split, hPreLe, hPostLe, hTotTime, hKB2,
      hChainHalt, hChainFlat, hPack⟩,
    hChainHonest, hHonestPause, hQB_slack, ?_⟩
  clear_value R rc a₁ a₂ b₁ b₂
  intro B_A hBh hFit flip _ oa_raw oa_rs
  exact hJoint B_A hBh hFit flip


/-- **Flat-link `#67` B2b Closer (`compiledHaltedPrefixFlatForNative_of_trackATight`):**
discharges `CompiledHaltedPrefixFlatForNative (Pt := Pt) S ℓ` (with `PrefixCountChainWithin`,
exact `flatPrefixQBufOK1`/`flatPrefixQBufOK2`, and `PrefixChainHonestPauseOK`) for the
flat-linked session prologues. -/
theorem compiledHaltedPrefixFlatForNative_of_trackATight {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hTrackA : PrefixTrackATightFam Pt S ℓ)
    (hB_tight : PrefixTrackABTight hTrackA)
    (hDescTight : PrefixTrackADescTight Pt S ℓ (fun R => R.descBits ≤ 229691774 ∧ PrefRelocLinearOK R (2 ^ 28))) :
    CompiledHaltedPrefixFlatForNative (Pt := Pt) S ℓ := by
  intro hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
    w n hWin hn nAns nIO hW qDR qInst qTot counts c c_min MP_args ansChal Re k hk
  obtain ⟨R, c1, c2, Wx, _, ⟨hDesc, hLin⟩, hr, hc1, hc2, hWCh, hCCh,
      ⟨SR, Tu, Ts, qI, qC, qR, qF, qP, qO, h1, h2, h3, h4, h4s, h5, h6, h7, h8, _, hFlat, hPack⟩,
      hHon, hPause, hQB, hJ⟩ :=
    compiledHaltedPrefixFlatGen_of_trackATight
      (fun R => R.descBits ≤ 229691774 ∧ PrefRelocLinearOK R (2 ^ 28)) S ℓ
      hTrackA hB_tight hDescTight
      hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
      w n hWin hn hW k hk
  exact ⟨R, c1, c2, Wx, hDesc, hLin, hr, hc1, hc2, hWCh, hCCh,
    ⟨SR, Tu, Ts, qI, qC, qR, qF, qP, qO, h1, h2, h3, h4, h4s, h5, h6, h7, h8, hFlat, hPack⟩,
    hHon, hPause, hQB, hJ⟩


end FlatCloser

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
