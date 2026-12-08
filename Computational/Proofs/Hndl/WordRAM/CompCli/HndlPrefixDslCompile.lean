/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted appears in transparent hndlPrefixMO
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds -- proof-setup: allow-public-import hndlPrefixRedGuarded appears in HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Compile.CompileCodec2 -- proof-setup: allow-public-import Inv1N, Inv2N appear in transparent HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Compile.CompileRed -- proof-setup: allow-public-import phaseFuel appears in transparent hndlPrefixTransducer
public import Computational.Proofs.WordRAM.Compile.CompileRed2 -- proof-setup: allow-public-import RedCode2 appears in transparent hndlPrefixRC2
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import PhaseOKG appears in transparent HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Compile.CompileSim2 -- proof-setup: allow-public-import compileRed2B appears in transparent hndlPrefixTransducer
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC -- proof-setup: allow-public-import concreteExtCodeC appears in transparent hndlPrefixTransducer
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import Hmax, InvN, LayoutOK appear in transparent HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Compile.Transducer -- proof-setup: allow-public-import PhaseOK appears in transparent HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import RAMPhaseMPrimWordsAt, BhAnsWordWFSat, bhAnsBudgetTight appear in public pack
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer -- proof-setup: allow-public-import InvPQT appears in transparent HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import RAMPhaseMPrimCountAt, PreRelCanon appear in public pack
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import compTwoOpsInst appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst -- proof-setup: allow-public-import e2eTargetGameCodecSat appears in transparent pack
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst -- proof-setup: allow-public-import extraTblOfTwoOps appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers -- proof-setup: allow-public-import compNatFB, compNatHB appear in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose -- proof-setup: allow-public-import guardedRC2Of appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD -- proof-setup: allow-public-import PrefixExecSigmaTy, bhQueryTightTD appear in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose -- proof-setup: allow-public-import flatPrefixQBufOK1, flatPrefixQBufOK2 appear in public statements
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst -- proof-setup: allow-public-import prefixLiftQueryCodecSpecInst appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1 -- proof-setup: allow-public-import hwPos appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import prefixLiftIface, prefixSampCode, prefixWireBij appear in transparent pack
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import MPrimSessHonest appears in HndlPrefixCompiledPack.hPostHonAns
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps -- proof-setup: allow-public-import compFullEMF appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer2BitsTight appears in public static pack
public import Computational.Proofs.WordRAM.Form1.KindFuel -- proof-setup: allow-public-import withKindFuels2 appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import restrictHonest appears in HndlPrefixCompiledPack.hPostHonAns
public import Computational.Proofs.WordRAM.Native.PqLay -- proof-setup: allow-public-import aEnc appears in transparent defs
public import Computational.Proofs.WordRAM.Session.WireBijIso -- proof-setup: allow-public-import WireIso.ofBij appears in HndlPrefixCompiledPack.hPostHonAns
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
import Computational.Proofs.ReductionDsl.OpQuerySessBij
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
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compiled HNDL Prefix-Finish 2-Stage Transducer (`HndlPrefixDslCompile`)

Compiles `hndlPrefixRedGuarded` (identical to classical `haltedPurePrefixRed2Guarded` on phases
1–5 and using HNDL `finishPrefixHndlClampedC` on phase 6) into the concrete 2-stage transducer
`hndlPrefixTransducer` (`R_h`) and exports a single transparent `HndlPrefixCompiledPack` exposing:

1. **Transparent heap geometry and invariants** (`FB`, `HB`, `Δ`, `Inv1N`, `InvPQT`, `Inv2N`,
   `Reach1`, `ReachP`, `Reach2`) with step-down monotonicity for zero-query `.revealDhSecrets`
   and `SM.corr` dispatch in `HndlPrefixWrap`;
2. **All 6 phases' `RAMPhaseHaltsStepAt`**, **`RAMPhaseMPrimCountAt`**, **`RAMPhaseMPrimWordsAt`**,
   and **`RAMPhaseCanonQueriesWhere`** — including **`flatPrefixQBufOK2NoCorr`** on `handlePostP`
   for every non-`SM.corr` query `gq` (guaranteeing zero `SessG.corr` queries);
3. **All 6 phases' `DesSerOK` / `DesSerOKG`** for direct `PhaseOK` / `PhaseOKG` coupling of the
   outer wrapper `Rw_hndl` to `bhHndlPrefixRedWithSessionTracked`;
4. **Tight time, split-budget, and relocation bounds** (`relocTransducer2BitsTight (wrapHaltCap2 ℓ R_h)
   ≤ 1_400_000_000`, `sumLen ≤ 2_320_000`, `hSplitSlack`, and `120 * nIO + 10_000_000 ≤ min a₁ a₂`
   and `≤ Δ` headroom for standalone `.revealDhSecrets` handlers).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWordWindow ShortAnsAt
  TwoStageRAMTransducer ansBudgetSum evalRAMPhase packBits ramLoad ramRunPhase ramRunWithin
  ramTime ramQueryIOK stepFuel wordsFor)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime RAMWidthOK)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty anyML atomicE2EOps atomicPureOps
  atomicSig consumeFirstML findML foldML iterM mapML prefixCtxT TwoStageCostedReduction)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetByKindN bhE2ECostBudgetMin
  bhE2ECostBudgetSplit bhKindCounts bhQueryKind e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (SessionGroupAndKemOK modelStepCostMin mprimAnsBudget
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG bhGame modelCls
  modelRAMTime modelRAMTimeByKind modelWireMin prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted
  redsHalted_prefixRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs (hndlPrefixRedRaw
  haltedPurePrefixRed2SatHndl)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds (hndlPrefixRedGuarded
  hndlPrefixRedGuarded_finish_compFitsW hndlPrefixRedGuarded_finish_cost_le
  hndlPrefixRedGuarded_opSize_le_cap
  hndlPrefixRedGuarded_queriesIn_active hndlPrefixRedGuarded_queriesIn_isPow8Tag
  hndlPrefixRedRaw_finish_cost_le hndlPrefixWrap0_static_bounds prefixReach1Tight_step_down
  prefixReach2Tight_step_down prefix_XF_hndl_of_tables_le)
open Computational.Proofs.WordRAM.Compile.CanonQueries (QueryCodeCanonOn WireQDom
  compQFit_of_queriesIn ramPhaseCanonQueriesWhere_mono
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso wireQDom_mono wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFoldM (foldML_append_singleton)
open Computational.Proofs.WordRAM.Compile.CompIter (iterM_succ')
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode compilePhase phaseFuel
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG compQFit desSerOKG_of_desSerOK
  phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW SampCode
  SampCodeOK SampL SampR SampW asmExtCodeC compReq_concreteExtCodeC_le_nodes concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameRepr Repr ValFitsW gsupp
  numRegs regFp regHp wireBridge wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (DesPre Hmax InOK InvN LayoutOK Repr_valFitsW
  desStore_facts loadCfg regLen regOut regSt stStoreCode stStoreCode_safe)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable
  Repr_transfer execs)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (compileComp_okOnHT)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_R
  atomicSampCodeR_W atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetBit0_le_sessionGameAnsBound bhAnsBudgetTight
  bhAnsBudgetTight_le_bit0 isBhDlOrIj)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (InvPQT
  bhGame_decR_bhRespPairSer bhQueryDesCode bhQueryDesCode_length bhQueryTD bhRespPairSer
  bhRespPairSer_bits bhRespPairSer_tS_le compCd_dsCD_touched compFin2_dsFin_touched
  compHandlePC compHandle_dsPost_touched compInit_dsInit compInit_dsInit_touched compPreSaveQPC
  compPreSaveQ_dsPre_touched compPreSumSer compPreSumSer_inl_tS_le compPreSumSer_inr_tS_le
  compResPair_dsRes_strong compResPair_dsRes_touched lawful_prefixCtx natDesSerOK_haltVS
  nsersBranch preQLoadSaveCode preQLoadSaveCode_exec preQLoadSaveCode_safe)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nativeWire_decodeOut_encode)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap_le_rawExt
  nsersPrefixed prefixLiftAnsPred prefixLiftQueryCode prefixLiftShortAns ptWidth)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (prefixLiftExactBuf
  prefixLiftQueryCode_canonOn_of_qfree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (ExtLSize QueryLOn
  compCostAtL compCostAtL_le_cost compFullEMF_extBounds_193 nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (PreRelCanon
  RAMPhaseMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst
  compXB_exactX_on prefixLiftAnsPred_active_finite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt (QueryCodeCleanOn
  concreteCompileComp_cleanAtL_on wCost_bind_add_where)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost
  decode_sum_head_false_isLeft ramMPrimCountAt_of_wCost wCost_mono wCost_pure wCost_query_inr_bind
  wCost_simulateQ_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords (packBits_length_le_wordsFor
  qBufWD qBufWE_imp_qBufWD ramMPrimWordsAt_of_wCost_canonD wordsFor_mono_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_len extraTblOfTwoOps_ok
  extraTblOfTwoOps_req extraTblOfTwoOps_w fits_and_succ_le_193_of_ramWidthOK queryLOn_of_queryL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain (pccaps2_descBits_le_two_pow_50)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNatTDC compNatTDF compNatTDI compNatTDR compNatTSC compNatTSF compNatTSI compNat_inOK
  compNat_sR_fits_w desSerOKG_mono_gsupp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
  (guarded_XS1_online_trackA_le guarded_XS2_online_trackA_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
  (PrefixKeyKiAndShortInv haltedPurePrefixRed2Guarded_phases_pres_shortKeys)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
  (guardedRC2Of guardedTDS guardedTSO guardedTSP guardedTSR guarded_XS1_XS2_roQuery_le
  guarded_handlePost_ser_time_le guarded_roQuery_compCostAtL_le
  haltedPurePrefixRed2Guarded_init_cd_res_cost_le haltedPurePrefixRed2Guarded_tight_size_and_nodes_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt (InvN_mono_Δ
  InvPQT_mono_Δ compFin2_dsFin_touched_add isPow8Tag mem_gsupp_of_mem_supportWhere
  phase_clean_wCost_dom phases_halt_of_desSerOK_and_touched_gen prefixLiftQueryCode_cleanOn
  prefixNoSessQDom prefixStage2QDom wireAnsOk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose
  (PrefixReach1Tight PrefixReach2Tight PrefixReachPTight prefixReachTight_reach_ok tight_bundle_qcs)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
  (prefixHeadroom_of_hyps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  bhQueryDes_desOK_tight bhQueryTightTD bhRespPairSer_time_tight48_sm compHandle_dsPost_tight
  haltedPurePrefixRed2Sat_sigma_eq prefixRC2_stepFuel_bounds prefix_XC_le prefix_XI_eq_zero
  prefix_XR_eq_zero)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
  (compFullEMF_twoOps_extOKOnT_cap_aEnc extraTblOfTwoOps_twoUncoveredInlineOps97_OKT
  prefixLiftExtCodeC_extOKCHaltOn prefixLiftShortAns_of_wireShortAns prefixLiftWireShortAns)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose (div_sub_le_sub_div
  flatPrefixQBufOK1 flatPrefixQBufOK2 wCost_div)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eActiveTag hwPos modelTblOK_modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (liftPureRed2 prefixLiftIface
  prefixSampCode prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compOpSizeCap)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap (wrapHaltCap2)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (ramRunWithin_transport)

@[reducible] local instance instHndlPrefDomCodec {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} :
    BitCodec (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :=
  (prefixWireBij ℓ Pt MP w hw0).domCodec

@[reducible] local instance instHndlPrefPairCodec {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} :
    BitCodec (Σ q : (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote),
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q) :=
  (prefixWireBij ℓ Pt MP w hw0).pairCodec

/-! ## §1. No-Corruption Stage-2 Query Buffer Predicate & Transparent Definitions -/

/-- Exact Stage-2 query-buffer predicate excluding `SessG.corr` (`¬ (sq matches .inr _)`),
matching `flatR2QBufOK Pt ℓ nIO (fun sq => ¬ (sq matches .inr _)) true`. -/
@[expose] def flatPrefixQBufOK2NoCorr (Pt : Type) [BitCodec Pt] (ℓ nIO : ℕ)
    (rawLen : ℕ) (bs : List Bool) : Prop :=
  (∃ pq : (MPrimG ℓ Pt).Domain,
    bs = BitCodec.encode (.inl pq : (MPrimG ℓ Pt + SessG ℓ).Domain)) ∨
  (∃ sq : (SessG ℓ).Domain,
    ¬ (sq matches .inr _) ∧
    (BitCodec.encode sq).length ≤ nIO ∧
    rawLen = (BitCodec.encode sq).length + 1 ∧
    bs = BitCodec.encode (.inr sq : (MPrimG ℓ Pt + SessG ℓ).Domain))

theorem flatPrefixQBufOK1_imp_noCorr {Pt : Type} [BitCodec Pt] {ℓ nIO rawLen : ℕ}
    {bs : List Bool} (h : flatPrefixQBufOK1 Pt ℓ rawLen bs) :
    flatPrefixQBufOK2NoCorr Pt ℓ nIO rawLen bs :=
  Or.inl h

theorem flatPrefixQBufOK2NoCorr_imp_flat2 {Pt : Type} [BitCodec Pt] {ℓ nIO rawLen : ℕ}
    {bs : List Bool} (h : flatPrefixQBufOK2NoCorr Pt ℓ nIO rawLen bs) :
    flatPrefixQBufOK2 Pt ℓ nIO rawLen bs := by
  rcases h with h1 | ⟨sq, _, hLen, hRaw, hBs⟩
  · exact Or.inl h1
  · exact Or.inr ⟨sq, hLen, hRaw, hBs⟩

theorem prefixLiftExactBuf_imp_flat1_hndl {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} {rawLen : ℕ} {bs : List Bool}
    (h : prefixLiftExactBuf MP hw0 (prefixNoSessQDom ℓ Pt MP w hw0) rawLen bs) :
    flatPrefixQBufOK1 Pt ℓ rawLen bs := by
  obtain ⟨g, x, -, hQ, -, hbs⟩ := h
  cases hq : (prefixWireBij ℓ Pt MP w hw0).toQ g x with
  | inl pq => exact ⟨pq, by rw [hbs, hq]⟩
  | inr sq => exact (hQ sq hq).elim

theorem prefixLiftExactBuf_imp_flat2_hndl {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} {rawLen : ℕ} {bs : List Bool}
    (h : prefixLiftExactBuf MP hw0 (prefixStage2QDom ℓ Pt MP w nIO hw0) rawLen bs) :
    flatPrefixQBufOK2 Pt ℓ nIO rawLen bs := by
  obtain ⟨g, x, -, hQ, hlen, hbs⟩ := h
  cases hq : (prefixWireBij ℓ Pt MP w hw0).toQ g x with
  | inl pq => exact Or.inl ⟨pq, by rw [hbs, hq]⟩
  | inr sq =>
      refine Or.inr ⟨sq, hQ sq hq, ?_, by rw [hbs, hq]⟩
      rw [hlen, hq]; rfl

/-- Unlifted per-query online cost ceiling `MO` shared between classical and HNDL prefix reds. -/
@[expose] def hndlPrefixMO {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : ℕ :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let R0 := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  max R0.handlePre.cost R0.handlePost.cost

/-- Extra-cost budget `xPO` for `handlePre` and `handlePost`. -/
@[expose] def hndlPrefixXPO {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep n : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : ℕ :=
  22000 * hndlPrefixMO S ℓ MP qep b qStart qs k + 486 * (sessionIOBound ℓ qep n + 1)

/-- Extra-cost budget `xF` for `finish`. -/
@[expose] def hndlPrefixXF (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) : ℕ :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
    (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)

/-- Concrete `RedCode2` for `hndlPrefixRedGuarded`. -/
@[expose] def hndlPrefixRC2 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : RedCode2 :=
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  let xPO := hndlPrefixXPO S ℓ MP qep n b qStart qs k
  let xF := hndlPrefixXF S ℓ qep b qStart qs
  guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xPO xPO xF

/-- Concrete compiled HNDL 2-stage prefix transducer `R_h` (`initP..handlePostP` `rfl`-equal to
classical `R_class`; `finishP` compiled from HNDL `finishPrefixHndlClampedC`). -/
@[expose] def hndlPrefixTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : TwoStageRAMTransducer :=
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
  let rc := hndlPrefixRC2 S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let nIO := sessionIOBound ℓ qep n
  let a₁ := phaseFuel 35 rc.pre Rp'.handlePre
  let a₂ := phaseFuel 35 rc.post Rp'.handlePost
  let b₁ := rc.pre.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.pre.tSuf + 1
  let b₂ := rc.post.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.post.tSuf + 1
  withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]

/-- Transparent heap stride `Δ` used by `hndlPrefixTransducer` (and shared with standalone
`.revealDhSecrets` handlers in `HndlPrefixWrap`). -/
@[expose] def hndlPrefixDelta {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : ℕ :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  let nIO := sessionIOBound ℓ qep n
  bhQueryTightTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost +
    hndlPrefixXPO S ℓ MP qep n b qStart qs k + 1000000

/-- Transparent Stage-1 snapshot invariant (`Inv1N` at `HB = compNatHB nIO` and `Δ = hndlPrefixDelta`). -/
@[expose] def hndlPrefixInv1 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    ℕ → RAMSnapshot numRegs → (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  Inv1N w (aEnc ℓ Pt) (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
    qTot qTot (PrefixExecSigmaTy S ℓ Pt)

/-- Transparent paused snapshot invariant (`InvPQT` at `FB`, `HB`, `Δ`). -/
@[expose] def hndlPrefixInvP {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    (BhG S ℓ).Domain → RAMSnapshot numRegs → (Ty.opt (S := atomicSig ℓ Pt) .nat).denote →
    (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  fun t => InvPQT S ℓ w (compNatFB nIO) (compNatHB nIO)
    (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k) qTot qTot Pt (.opt .nat)
    (PrefixExecSigmaTy S ℓ Pt) t

/-- Transparent Stage-2 snapshot invariant (`Inv2N` at `HB = compNatHB nIO` and `Δ = hndlPrefixDelta`). -/
@[expose] def hndlPrefixInv2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    ℕ → RAMSnapshot numRegs → (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  Inv2N w (aEnc ℓ Pt) (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
    qTot qTot (PrefixExecSigmaTy S ℓ Pt)

/-- Transparent Stage-1 reachability invariant. -/
@[expose] def hndlPrefixReach1 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  fun m s => PrefixReach1Tight S ℓ (sessionIOBound ℓ qep n) b qStart qTot k m s ∧
    PrefixKeyKiAndShortInv nInst s

/-- Transparent paused reachability invariant. -/
@[expose] def hndlPrefixReachP {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    (BhG S ℓ).Domain → (Ty.opt (S := atomicSig ℓ Pt) .nat).denote → (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  fun t pv s => PrefixReachPTight S ℓ (sessionIOBound ℓ qep n) b qStart qTot t pv s ∧
    PrefixKeyKiAndShortInv nInst s

/-- Transparent Stage-2 reachability invariant. -/
@[expose] def hndlPrefixReach2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  fun m s => PrefixReach2Tight S ℓ (sessionIOBound ℓ qep n) b qStart qTot m s ∧
    PrefixKeyKiAndShortInv nInst s

theorem hndlPrefixInv1_step_down {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k m : ℕ} {snap : RAMSnapshot numRegs}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hm : m < b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (h : hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s) :
    hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m snap s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _), h3⟩

theorem hndlPrefixInv2_step_down {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k m : ℕ} {snap : RAMSnapshot numRegs}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hm : m < b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (h : hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s) :
    hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m snap s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _), h3⟩

theorem hndlPrefixReach1_step_down {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k m : ℕ}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) s) :
    hndlPrefixReach1 S ℓ qep n b qStart qs k m s :=
  ⟨prefixReach1Tight_step_down h.1, h.2⟩

theorem hndlPrefixReach2_step_down {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {m : ℕ}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s) :
    hndlPrefixReach2 S ℓ qep n b qStart qs m s :=
  ⟨prefixReach2Tight_step_down h.1, h.2⟩

/-! ## §2. Local `WCost` & `DesSerOKG` Helpers -/

section LocalHelpers

private theorem wCost_bind_where_add_loc {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ}
    {α β : Type} {oa : OracleComp (unifSpec + spec) α}
    {ob : α → OracleComp (unifSpec + spec) β} {B₁ B₂ : ℕ}
    (ha : WCost Ok wt oa B₁)
    (hb : ∀ a ∈ supportWhere Ok oa, WCost Ok wt (ob a) B₂) :
    WCost Ok wt (oa >>= ob) (B₁ + B₂) :=
  wCost_bind_add_where oa pure ob B₂
    (fun a ha_in r _ => wCost_mono (hb a ha_in) (Nat.le_add_left B₂ r))
    B₁ (by simpa only [bind_pure] using ha)

private theorem wCost_wireCoins_loc {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (Ok : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (wt : (wireSpec I).Domain → ℕ) {α : Type} (p : ProbComp α) :
    WCost Ok wt (simulateQ (wireCoins I) p) 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [WCost]
  | query_bind u mx ih =>
    rw [simulateQ_query_bind]
    refine wCost_bind_where_add_loc ?_ (fun v _ => ih v)
    dsimp only [wireCoins]
    change WCost Ok wt (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= pure) 0
    simp only [WCost, construct_query_bind]
    exact fun _ => trivial

private theorem wCost_iterM_gsupp_loc {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) (wt : (wireSpec I).Domain → ℕ) {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) α) (X : α → ℕ) (n : ℕ) (a₀ : α) (Y : ℕ)
    (hf : ∀ a, WCost (wireAnsOk A) wt (f a) (X a))
    (hY : ∀ k < n, ∀ a ∈ gsupp I A (iterM f k a₀), X a ≤ Y) :
    ∀ k ≤ n, WCost (wireAnsOk A) wt (iterM f k a₀) (k * Y)
  | 0, _ => by simp [iterM, WCost]
  | k + 1, hk => by
    rw [iterM_succ', Nat.succ_mul]
    exact wCost_bind_where_add_loc (wCost_iterM_gsupp_loc A wt f X n a₀ Y hf hY k (by omega))
      fun a ha => wCost_mono (hf a)
        (hY k (by omega) a (mem_gsupp_of_mem_supportWhere A _ ha))

private theorem wCost_findML_loc {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    (p : α → OracleComp (unifSpec + spec) Bool) (X : α → ℕ)
    (hp : ∀ x, WCost Ok wt (p x) (X x)) :
    ∀ xs : List α, WCost Ok wt (findML p xs) ((xs.map X).sum)
  | [] => by simp [findML, WCost]
  | x :: xs => by
    simp only [findML, List.map_cons, List.sum_cons]
    exact wCost_bind_where_add_loc (hp x) fun b _ => by
      cases b
      · exact wCost_findML_loc p X hp xs
      · exact wCost_pure (some x) _

private theorem wCost_anyML_loc {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    (p : α → OracleComp (unifSpec + spec) Bool) (X : α → ℕ)
    (hp : ∀ x, WCost Ok wt (p x) (X x)) :
    ∀ xs : List α, WCost Ok wt (anyML p xs) ((xs.map X).sum)
  | [] => by simp [anyML, WCost]
  | x :: xs => by
    simp only [anyML, List.map_cons, List.sum_cons]
    exact wCost_bind_where_add_loc (hp x) fun b _ => by
      cases b
      · exact wCost_anyML_loc p X hp xs
      · exact wCost_pure true _

private theorem wCost_mapML_loc {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α β : Type}
    (f : α → OracleComp (unifSpec + spec) β) (X : α → ℕ)
    (hf : ∀ x, WCost Ok wt (f x) (X x)) :
    ∀ xs : List α, WCost Ok wt (mapML f xs) ((xs.map X).sum)
  | [] => by simp [mapML, WCost]
  | x :: xs => by
    simp only [mapML, List.map_cons, List.sum_cons]
    refine wCost_bind_where_add_loc (hf x) fun y _ => ?_
    simpa only [Nat.add_zero] using
      wCost_bind_where_add_loc (wCost_mapML_loc f X hf xs) fun ys _ => wCost_pure (y :: ys) 0

private theorem wCost_consumeFirstML_loc {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    (p : α → OracleComp (unifSpec + spec) Bool) (mk : α → α) (X : α → ℕ)
    (hp : ∀ x, WCost Ok wt (p x) (X x)) :
    ∀ xs : List α, WCost Ok wt (consumeFirstML p mk xs) ((xs.map X).sum)
  | [] => by simp [consumeFirstML, WCost]
  | x :: xs => by
    simp only [consumeFirstML, List.map_cons, List.sum_cons]
    refine wCost_bind_where_add_loc (hp x) fun b _ => ?_
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simpa only [Nat.add_zero] using
        wCost_bind_where_add_loc (wCost_consumeFirstML_loc p mk X hp xs) fun r _ =>
          wCost_pure (r.1, x :: r.2) 0
    · simp only [↓reduceIte]
      exact wCost_pure (true, mk x :: xs) _

private theorem getElem_mem_take_loc {α : Type} :
    ∀ (xs : List α) {k K : ℕ} (hk : k < xs.length), k < K → xs[k] ∈ xs.take K
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ + 1, _, _ => by simp [List.take]
  | _ :: xs, k + 1, K + 1, hk, hkK => by
    simp only [List.take, List.mem_cons]
    exact Or.inr (getElem_mem_take_loc xs (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hkK))

private theorem wCost_foldML_take_loc {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) (wt : (wireSpec I).Domain → ℕ) {α β : Type}
    (f : α → β → OracleComp (unifSpec + wireSpec I) β) (X : α → β → ℕ)
    (xs : List α) (z : β) (K Y : ℕ)
    (hf : ∀ x acc, WCost (wireAnsOk A) wt (f x acc) (X x acc))
    (hY : ∀ k < K, ∀ x ∈ xs.take K, ∀ acc ∈ gsupp I A (foldML f z (xs.take k)), X x acc ≤ Y) :
    WCost (wireAnsOk A) wt (foldML f z (xs.take K)) (K * Y) := by
  suffices hcore : ∀ k ≤ min K xs.length,
      WCost (wireAnsOk A) wt (foldML f z (xs.take k)) (k * Y) by
    have hm : xs.take K = xs.take (min K xs.length) := by
      rcases Nat.le_total K xs.length with hle | hle
      · rw [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right hle, List.take_of_length_le hle, List.take_length]
    rw [hm]
    exact wCost_mono (hcore (min K xs.length) le_rfl)
      (Nat.mul_le_mul_right Y (Nat.min_le_left K xs.length))
  intro k hk
  induction k with
  | zero => simp [List.take, foldML, WCost]
  | succ k ih =>
    have hk_lt_len : k < xs.length :=
      lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans (Nat.min_le_right _ _))
    have hk_lt_K : k < K :=
      lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans (Nat.min_le_left _ _))
    rw [List.take_succ_eq_append_getElem hk_lt_len, foldML_append_singleton, Nat.succ_mul]
    refine wCost_bind_where_add_loc (ih (Nat.le_of_succ_le hk)) fun acc hacc => ?_
    exact wCost_mono (hf xs[k] acc)
      (hY k hk_lt_K xs[k] (getElem_mem_take_loc xs hk_lt_len hk_lt_K) acc
        (mem_gsupp_of_mem_supportWhere A _ hacc))

private theorem wCost_of_compXB_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {E : ExtCode O} {sc : SampCode I} {qc : QueryCode I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) :
    ∀ ρ, WCost (wireAnsOk A) (fun q => qc.XQ q.1 q.2) (wireEval cm ρ) (X ρ) := by
  induction hX with
  | ret _ X _ => intro ρ; exact wCost_pure _ (X ρ)
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro ρ
    obtain ⟨h1, h2⟩ := h ρ
    have hsum : Xc ρ + (X ρ - Xc ρ) = X ρ := Nat.add_sub_of_le h1
    rw [← hsum]
    refine wCost_bind_where_add_loc (ihc ρ) fun x hx => ?_
    have hxk := h2 x (mem_gsupp_of_mem_supportWhere A _ hx)
    exact wCost_mono (ihk (.cons x ρ)) (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro ρ; have hb := h ρ; dsimp only [wireEval]; split_ifs with he
    · exact wCost_mono (ihc ρ) (by simp only [he, ↓reduceIte] at hb; omega)
    · exact wCost_mono (ihd ρ) (by simp only [he, Bool.false_eq_true, ↓reduceIte] at hb; omega)
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro ρ; have hb := h ρ; dsimp only [wireEval]
    rcases he : e.eval ρ with _ | v
    · exact wCost_mono (ihn ρ) (by simp only [he, Option.elim] at hb; omega)
    · exact wCost_mono (ihs (.cons v ρ)) (by simp only [he, Option.elim] at hb; omega)
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro ρ; have hb := h ρ; dsimp only [wireEval]
    rcases he : e.eval ρ with a | b
    · exact wCost_mono (ihl (.cons a ρ)) (by simp only [he, Sum.elim_inl] at hb; omega)
    · exact wCost_mono (ihr (.cons b ρ)) (by simp only [he, Sum.elim_inr] at hb; omega)
  | sample s e X _ =>
    intro ρ; exact wCost_mono (wCost_wireCoins_loc _ _ (I.smp.samp s (e.eval ρ))) (Nat.zero_le _)
  | query g e X h =>
    intro ρ; have hb := h ρ; dsimp only [concreteExtCodeC, asmExtCodeC, mkExtCodeC] at hb
    have hq : WCost (wireAnsOk A) (fun q => qc.XQ q.1 q.2)
        (query (spec := unifSpec + wireSpec I) (.inr (⟨g, e.eval ρ⟩ : (wireSpec I).Domain)) >>= pure)
        (X ρ) :=
      (wCost_query_inr_bind (Ok := wireAnsOk A) (wt := fun q => qc.XQ q.1 q.2)
        (⟨g, e.eval ρ⟩ : (wireSpec I).Domain) (ob := pure) (rem := X ρ)).2
        ⟨by dsimp only; omega, fun a _ => wCost_pure a _⟩
    rwa [bind_pure] at hq
  | iter n e body Xb Y X _ hY h ihb =>
    intro ρ; have hb := h ρ
    exact wCost_mono (wCost_iterM_gsupp_loc A _ (fun a => wireEval body (.cons a ρ))
      (fun a => Xb (.cons a ρ)) n (e.eval ρ) (Y ρ) (fun a => ihb (.cons a ρ)) (hY ρ) n le_rfl)
      (by omega)
  | findM K l p Xp X _ h ihp =>
    intro ρ; have hb := h ρ
    exact wCost_mono (wCost_findML_loc (fun x => wireEval p (.cons x ρ)) (fun x => Xp (.cons x ρ))
      (fun x => ihp (.cons x ρ)) ((l.eval ρ).take K)) (by dsimp only [loopX] at hb; omega)
  | anyM K l p Xp X _ h ihp =>
    intro ρ; have hb := h ρ
    exact wCost_mono (wCost_anyML_loc (fun x => wireEval p (.cons x ρ)) (fun x => Xp (.cons x ρ))
      (fun x => ihp (.cons x ρ)) ((l.eval ρ).take K)) (by dsimp only [loopX] at hb; omega)
  | mapM K l f Xf X _ h ihf =>
    intro ρ; have hb := h ρ
    exact wCost_mono (wCost_mapML_loc (fun x => wireEval f (.cons x ρ)) (fun x => Xf (.cons x ρ))
      (fun x => ihf (.cons x ρ)) ((l.eval ρ).take K)) (by dsimp only [loopX] at hb; omega)
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro ρ; have hb := h ρ
    have hSumLe : ∀ {α : Type} (xs : List α) (f g : α → ℕ),
        (xs.map f).sum ≤ (xs.map (fun x => f x + g x)).sum := by
      intro α xs f g
      induction xs with
      | nil => exact le_rfl
      | cons a tl ih => simp only [List.map_cons, List.sum_cons]; omega
    have hLe := hSumLe ((l.eval ρ).take K) (fun x => Xp (.cons x ρ))
      (fun x => Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra E mk (.cons x ρ))
    exact wCost_mono (wCost_consumeFirstML_loc (fun x => wireEval p (.cons x ρ))
      (fun x => mk.eval (.cons x ρ)) (fun x => Xp (.cons x ρ))
      (fun x => ihp (.cons x ρ)) ((l.eval ρ).take K)) (by dsimp only [loopX] at hb; omega)
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro ρ; have hb := h ρ
    exact wCost_mono (wCost_foldML_take_loc A _ (fun x a => wireEval f (.cons x (.cons a ρ)))
      (fun x a => Xf (.cons x (.cons a ρ))) (l.eval ρ) (z.eval ρ) K (Y ρ)
      (fun x a => ihf (.cons x (.cons a ρ))) (hY ρ)) (by omega)

private theorem wCost_of_isQueryBoundP_wireBridge_loc {ℓ w : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (Ok : ∀ q : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain,
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q → Prop)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec (prefixLiftIface ℓ Pt MP w hw0)) α)
    (rem : ℕ)
    (hQB : IsQueryBoundP (simulateQ (wireBridge (prefixLiftIface ℓ Pt MP w hw0)) oa)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) rem) :
    let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
    WCost Ok (fun q => if (e_iso.toQ q).isLeft then 1 else 0) oa rem := by
  intro e_iso
  let I := prefixLiftIface ℓ Pt MP w hw0
  let B := prefixWireBij ℓ Pt MP w hw0
  let P1 : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Domain → Prop :=
    fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure _ => simp [WCost]
  | query_bind t mx ih =>
      simp only [WCost, construct_query_bind]
      rcases t with u | ⟨g, x⟩
      · intro v
        have hEq : simulateQ (wireBridge I)
            (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
            (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query (.inl u)) >>=
              fun r => simulateQ (wireBridge I) (mx r)) := by
          rw [simulateQ_bind]
          change (I.fwdU u >>= fun r => simulateQ (wireBridge I) (mx r)) = _
          rfl
        rw [hEq, isQueryBoundP_query_bind_iff] at hQB
        have hF : ¬ modelCls ℓ Pt (SessG ℓ).Domain 1 (.inl u) = true := by simp [modelCls]
        exact ih v rem (by simpa [hF] using hQB.2 v)
      · have hEq : simulateQ (wireBridge I)
            (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
            (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query (I.enc g x)) >>=
              fun r => simulateQ (wireBridge I) (mx (I.dec g x r))) := by
          rw [simulateQ_bind]
          change ((I.dec g x <$> liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query (I.enc g x))) >>=
            fun y => simulateQ (wireBridge I) (mx y)) = _
          simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
        rw [hEq] at hQB
        have hStep : ∀ (qT : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Domain)
            (hEqQ : qT = .inr (B.toQ g x))
            (decF : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Range qT → (I.cod g).denote)
            (hDec : HEq decF (B.ansBack g x)),
            IsQueryBoundP
              (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query qT) >>=
                fun r => simulateQ (wireBridge I) (mx (decF r))) P1 rem →
            (if (B.toQ g x).isLeft then 1 else 0) ≤ rem ∧
            ∀ a, Ok ⟨g, x⟩ a →
              WCost Ok (fun q => if (e_iso.toQ q).isLeft then 1 else 0) (mx a)
                (rem - (if (B.toQ g x).isLeft then 1 else 0)) := by
          rintro _ rfl decF hDec hQ
          cases eq_of_heq hDec
          rw [isQueryBoundP_query_bind_iff] at hQ
          cases hL : B.toQ g x with
          | inl pq =>
              have hT : P1 (.inr (B.toQ g x)) := by rw [hL]; rfl
              have hPos : 0 < rem := hQ.1.resolve_left (not_not.mpr hT)
              refine ⟨by simp; omega, fun a _ => ?_⟩
              have ha' := hQ.2 (B.ansFwd g x a)
              rw [B.back_fwd g x a] at ha'
              simp only [hT, ↓reduceIte] at ha'
              simpa using ih a (rem - 1) ha'
          | inr sq =>
              have hF : ¬ P1 (.inr (B.toQ g x)) := by rw [hL]; simp [P1, modelCls]
              refine ⟨by simp, fun a _ => ?_⟩
              have ha' := hQ.2 (B.ansFwd g x a)
              rw [B.back_fwd g x a] at ha'
              simp only [hF, ↓reduceIte] at ha'
              simpa using ih a rem ha'
        exact hStep (I.enc g x) (B.enc_eq g x) (I.dec g x) (B.dec_heq g x) hQB

private theorem prefixPhase_mprimCountAt_loc {ℓ w nAns nIO : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0)}
    (hA_eq : A = prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO)
    (hqc_eq : qc = prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (hE_ok : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E)
    (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt)
      A 35 (prefixSampCode ℓ Pt MP w hw0))
    (hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt)
      (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) w RAMMacros.none (aEnc ℓ Pt)
      A 35 e2eActiveTag qc)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (pc : PhaseCode) (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ t)
    (ρ : Env Γ) {X : Env Γ → ℕ} {tB fuel qCap : ℕ}
    (hX : CompXB A E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) cm X)
    (hQB : IsQueryBoundP (cm.eval ρ)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) qCap)
    (hOps : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) cm)
    (hAct : QueriesIn e2eActiveTag cm)
    (hreq : compReq E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) cm ≤ pc.room)
    (htB : 35 * compCostAtL cm ρ + X ρ ≤ tB)
    (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (aEnc ℓ Pt) A pc
      (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) pc cm)
      (compLen E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) cm)
      tB snap bs cm ρ m Rel)
    (hfits : compFitsW w (aEnc ℓ Pt) A cm ρ) :
    RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w
      (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) pc cm)
      fuel qCap (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap bs := by
  subst hA_eq; subst hqc_eq
  let qc := prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  let sc := prefixSampCode ℓ Pt MP w hw0
  let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  let wtW : (MPrimG ℓ Pt + SessG ℓ).Domain → ℕ := fun q => if q.isLeft then 1 else 0
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by omega
  have hGenCl := concreteCompileComp_cleanAtL_on P_wire E sc qc hE_ok hsc_ok hqc_clean
    (by decide) hw35 hX hOps hAct
  have hWE : WCost (wireAnsOk (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO))
      (fun q => wtW (e_iso.toQ q)) (wireEval cm ρ) qCap :=
    wCost_of_isQueryBoundP_wireBridge_loc _ (wireEval cm ρ) qCap
      (by rwa [wireBridge_sound cm ρ])
  have hW_phase : WCost P_wire (fun q => wtW (e_iso.toQ q))
      (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
        (compilePhase w E (concreteExtCodeC sc qc) pc cm) fuel snap bs) qCap :=
    phase_clean_wCost_dom (I := prefixLiftIface ℓ Pt MP w hw0) P_wire hGenCl pc hreq fuel snap bs ρ
      htB hfuel hds hfits hWE
  intro c₀ hload
  have hW_run : WCost (ShortAnsAt (wireSpec (prefixLiftIface ℓ Pt MP w hw0)) (ansChal ∘ e_iso.toQ))
      (fun q => wtW (e_iso.toQ q))
      (ramRunWithin (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
        (compilePhase w E (concreteExtCodeC sc qc) pc cm) fuel fuel c₀) qCap := by
    dsimp only [P_wire, prefixLiftWireShortAns] at hW_phase
    simpa [ramRunPhase, hload] using hW_phase
  have hW_tr := wCost_simulateQ_wireIso e_iso
    (wt := fun q => wtW (e_iso.toQ q)) (wt' := wtW)
    (fun q a ha => (shortAnsAt_wireIso_iff e_iso ansChal q a).1 ha)
    (fun _ => le_rfl) _ qCap hW_run
  rw [← ramRunWithin_transport e_iso] at hW_tr
  exact ramMPrimCountAt_of_wCost ansChal wtW
    (fun bs' q rest hd hh => by
      have hL := decode_sum_head_false_isLeft bs' q rest hd hh
      simp [wtW, hL])
    w _ fuel fuel qCap c₀ hW_tr

private def prefixXQWt_loc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) (capM capS : ℕ)
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain) : ℕ :=
  let gx := (prefixWireBij ℓ Pt MP w hw0).ofQ q
  (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ gx.1 gx.2 / 64

private theorem prefixXQWt_toQ_loc {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :
    prefixXQWt_loc ℓ Pt MP w hw0 hw4 capM capS ((prefixWireBij ℓ Pt MP w hw0).toQ g x) =
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g x / 64 := by
  dsimp only [prefixXQWt_loc]
  rw [(prefixWireBij ℓ Pt MP w hw0).ofQ_toQ g x]

private theorem wordsFor_le_div64_loc {w m : ℕ} (hw64 : 64 ≤ w) :
    wordsFor w m ≤ (m + 63) / 64 := by
  unfold wordsFor
  rw [ite_eq_right_iff.2 fun h => absurd h (by omega)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · have h1 : m + w - 1 = (m - 1) + w := by omega
    have h2 : m + 63 = (m - 1) + 64 := by omega
    rw [h1, h2, Nat.add_div_right _ (by omega), Nat.add_div_right _ (by decide)]
    exact Nat.add_le_add_right (Nat.div_le_div_left hw64 (by decide)) 1

private theorem prefixLiftExactBuf_true_imp_qBufWD_loc {ℓ w nAns nIO : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hLaw : LawfulBitCodec Pt) (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw64 : 64 ≤ w) (hnAns : nAns ≤ nIO)
    (rawLen : ℕ) (bs : List Bool)
    (h : prefixLiftExactBuf MP hw0 (fun _ _ => True) rawLen bs) :
    qBufWD (MPrimG ℓ Pt + SessG ℓ) w (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (prefixXQWt_loc ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO) rawLen bs := by
  refine qBufWE_imp_qBufWD
    (Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful.lawful_prefixWire_domain ℓ Pt hLaw)
    w _ _ rawLen bs ?_
  intro hh
  obtain ⟨g, x, hg, -, hlen, hbs⟩ := h
  let Bij := prefixWireBij ℓ Pt MP w hw0
  refine ⟨Bij.toQ g x, hbs, fun a ha => ?_⟩
  rw [prefixXQWt_toQ_loc]
  rcases g with (⟨o, ho⟩ | (s | gS)) | r
  · have hnh : Computational.Proofs.WordRAM.Form1.Composition.Inst2.isNonHmacE2EOp o = true := hg
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inl ⟨o, ho⟩)
    let S0 := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.e2eOpSer MP
      (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh
    let qlen := (BitCodec.encode (Bij.toQ g0 x)).length
    let rExt := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.e2eOpRawExt ℓ o qlen
    have hbits : S0.2.bits x =
        BitCodec.encode (⟨g0, x⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
          ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote) :=
      Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.e2eOpSer_bits MP _
        (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionWireBijR ℓ Pt w hw0) w o ho hnh x
    have hqlen_le_tS : qlen ≤ S0.2.time x := by
      have hbt := S0.2.bits_le_time x
      rw [hbits] at hbt
      exact hbt
    have hrExt_ge : 1024 ≤ rExt :=
      (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.one_zero_two_four_le_e2eOpGuardCap ℓ o).trans
        (e2eOpGuardCap_le_rawExt ℓ o qlen)
    have hSh : prefixLiftShortAns ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO g0 x (Bij.ansBack g0 x a) :=
      Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.prefixLiftShortAns_of_shortAnsAt
        MP hw0 le_rfl hnAns g0 x (Bij.ansBack g0 x a) (by rwa [Bij.fwd_back g0 x a])
    dsimp only [prefixLiftShortAns, g0] at hSh
    have hAnsLe : (BitCodec.encode (⟨Bij.toQ g0 x, a⟩ :
        Σ q', (MPrimG ℓ Pt + SessG ℓ).Range q')).length ≤ qlen + rExt := by
      have h1 := hSh hnh
      rw [Bij.fwd_back g0 x a] at h1
      exact h1
    have hw1 : wordsFor w rawLen ≤ (qlen + 63) / 64 := by
      rw [hlen]; exact wordsFor_le_div64_loc hw64
    have hw2 : (packBits w (BitCodec.encode (⟨Bij.toQ g0 x, a⟩ :
        Σ q', (MPrimG ℓ Pt + SessG ℓ).Range q'))).length ≤ (qlen + rExt + 63) / 64 :=
      (packBits_length_le_wordsFor w _).trans
        ((wordsFor_mono_w w hAnsLe).trans (wordsFor_le_div64_loc hw64))
    have hXQ_ge : 2 * qlen + rExt + 126 ≤
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO).XQ g0 x := by
      dsimp only [prefixLiftQueryCode, g0]
      simp only [hnh, ↓reduceDIte]
      split_ifs <;> dsimp only [qlen, rExt, S0, Bij, g0] at hqlen_le_tS hrExt_ge ⊢ <;> omega
    have hdiv_sum : (qlen + 63) / 64 + (qlen + rExt + 63) / 64 ≤
        (2 * qlen + rExt + 126) / 64 := by
      refine (Nat.le_div_iff_mul_le (by decide : 0 < 64)).2 ?_
      rw [Nat.add_mul]
      calc (qlen + 63) / 64 * 64 + (qlen + rExt + 63) / 64 * 64
          ≤ (qlen + 63) + (qlen + rExt + 63) :=
            Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
        _ = 2 * qlen + rExt + 126 := by omega
    exact (Nat.add_le_add hw1 hw2).trans (hdiv_sum.trans (Nat.div_le_div_right hXQ_ge))
  · nomatch s
  · exfalso
    have htrue : (BitCodec.encode (Bij.toQ (.inl (.inr (.inr gS))) x)).head? = some true := rfl
    rw [hbs] at hh
    exact Option.some.inj (hh.symm.trans htrue) |> Bool.noConfusion
  · exact hg.elim

private theorem wireQDom_true_loc {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    WireQDom I A (fun _ _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WireQDom]
  | query_bind t mx ih =>
    simp only [WireQDom, construct_query_bind]
    rcases t with u | ⟨g, x⟩
    · exact fun v => ih v
    · exact ⟨trivial, fun y _ => ih y⟩

private theorem prefixPhase_mprimWordsAt_loc {ℓ w nAns nIO : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hLaw : LawfulBitCodec Pt) (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hnAns : nAns ≤ nIO)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0)}
    (hA_eq : A = prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO)
    (hqc_eq : qc = prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (hE_ok : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E)
    (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt)
      A 35 (prefixSampCode ℓ Pt MP w hw0))
    (hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt)
      (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) w RAMMacros.none (aEnc ℓ Pt)
      A 35 e2eActiveTag qc)
    (hqc_canon_true : QueryCodeCanonOn (O := atomicPureOps ℓ Pt)
      (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) (fun _ _ => True)
      (prefixLiftExactBuf MP hw0 (fun _ _ => True)) w (aEnc ℓ Pt)
      A 35 e2eActiveTag qc)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (pc : PhaseCode) (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ t)
    (ρ : Env Γ) {X : Env Γ → ℕ} {xCap tB fuel : ℕ}
    (hX : CompXB A E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) cm X)
    (hXle : X ρ ≤ xCap)
    (hOps : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) cm)
    (hAct : QueriesIn e2eActiveTag cm)
    (hreq : compReq E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) cm ≤ pc.room)
    (htB : 35 * compCostAtL cm ρ + X ρ ≤ tB)
    (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (aEnc ℓ Pt) A pc
      (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) pc cm)
      (compLen E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) cm)
      tB snap bs cm ρ m Rel)
    (hfits : compFitsW w (aEnc ℓ Pt) A cm ρ) :
    RAMPhaseMPrimWordsAt (MPrimG ℓ Pt + SessG ℓ) w
      (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) pc cm)
      fuel (xCap / 64) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap bs := by
  subst hA_eq; subst hqc_eq
  let qc := prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  let sc := prefixSampCode ℓ Pt MP w hw0
  let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  let wtW := prefixXQWt_loc ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by omega
  have hGenCl := concreteCompileComp_cleanAtL_on P_wire E sc qc hE_ok hsc_ok hqc_clean
    (by decide) hw35 hX hOps hAct
  have hWE : WCost (wireAnsOk (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO))
      (fun q => qc.XQ q.1 q.2 / 64) (wireEval cm ρ) (xCap / 64) :=
    wCost_mono (wCost_div _ _ 64 _ (X ρ) (wCost_of_compXB_loc hX ρ)) (Nat.div_le_div_right hXle)
  have hW_phase : WCost P_wire (fun q => qc.XQ q.1 q.2 / 64)
      (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
        (compilePhase w E (concreteExtCodeC sc qc) pc cm) fuel snap bs) (xCap / 64) :=
    phase_clean_wCost_dom (I := prefixLiftIface ℓ Pt MP w hw0) P_wire hGenCl pc hreq fuel snap bs ρ
      htB hfuel hds hfits hWE
  have hGenCan := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon.concreteCompileComp_canonAtL_on
    E sc qc hE_ok hsc_ok hqc_canon_true (by decide) hw35 hX hOps hAct
  have hCan_buf : RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w
      (qBufWD (MPrimG ℓ Pt + SessG ℓ) w ansChal wtW)
      (compilePhase w E (concreteExtCodeC sc qc) pc cm) fuel ansChal snap bs :=
    ramPhaseCanonQueriesWhere_mono (MPrimG ℓ Pt + SessG ℓ)
      (prefixLiftExactBuf_true_imp_qBufWD_loc hLaw MP hw0 hw4 hw64 hnAns)
      (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso
        e_iso ansChal w (aEnc ℓ Pt)
        (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) (fun _ _ => True)
        (prefixLiftExactBuf MP hw0 (fun _ _ => True)) pc cm hGenCan hreq tB fuel snap bs ρ
        htB m Rel hfits (wireQDom_true_loc _ _) hds)
  intro c₀ hload
  have hW_run : WCost (ShortAnsAt (wireSpec (prefixLiftIface ℓ Pt MP w hw0)) (ansChal ∘ e_iso.toQ))
      (fun q => qc.XQ q.1 q.2 / 64)
      (ramRunWithin (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
        (compilePhase w E (concreteExtCodeC sc qc) pc cm) fuel fuel c₀) (xCap / 64) := by
    dsimp only [P_wire, prefixLiftWireShortAns, ansChal, e_iso] at hW_phase
    simpa [ramRunPhase, hload] using hW_phase
  have hW_tr := wCost_simulateQ_wireIso e_iso
    (wt := fun q => qc.XQ q.1 q.2 / 64) (wt' := wtW)
    (fun q a ha => (shortAnsAt_wireIso_iff e_iso ansChal q a).1 ha)
    (fun ⟨g, x⟩ => by dsimp only [wtW, e_iso, WireIso.ofBij]; rw [prefixXQWt_toQ_loc])
    _ (xCap / 64) hW_run
  rw [← ramRunWithin_transport e_iso] at hW_tr
  exact ramMPrimWordsAt_of_wCost_canonD ansChal wtW w _ fuel fuel (xCap / 64) c₀
    (hCan_buf c₀ hload) hW_tr

private theorem bhG_encode_sigma_len_loc {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain)
    (a : (BhG S ℓ).Range t) :
    (BitCodec.encode (⟨t, a⟩ : Σ q : (BhG S ℓ).Domain, (BhG S ℓ).Range q)).length =
      (BitCodec.encode t).length +
      (@BitCodec.encode ((BhG S ℓ).Range t) (@OracleRangeCodec.codec _ (BhG S ℓ) _ t) a).length := by
  have h : BitCodec.encode (⟨t, a⟩ : Σ q : (BhG S ℓ).Domain, (BhG S ℓ).Range q) =
      BitCodec.encode t ++ @BitCodec.encode ((BhG S ℓ).Range t) (@OracleRangeCodec.codec _ (BhG S ℓ) _ t) a := by
    rcases t with (kq | cq) | ⟨i, sq⟩
    · rfl
    · rfl
    · rcases sq with (((_ | _) | _) | _) | _ <;>
        simp only [BitCodec.encode, List.cons_append, List.append_assoc]
  rw [h, List.length_append]

private theorem preSum_inl_time_le_guardedTSP_loc {S : Setup} {ℓ qep w n : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
      (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤
      guardedTSP (sessionIOBound ℓ qep n) := by
  have hEnc : (@BitCodec.encode ((BhG S ℓ).Range t) (@OracleRangeCodec.codec _ (BhG S ℓ) _ t)
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)).length ≤ bhAnsBudgetTight S ℓ t := by
    have h := hSh
    unfold ShortAnsAt at h
    rw [bhG_encode_sigma_len_loc] at h
    omega
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have h17 : bhAnsBudgetTight S ℓ (.inl (.inl kq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht : 4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
        (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq)), r)) + 5) ≤ 64 * 2 ^ 17 + 4840 :=
      compPreSumSer_inl_tS_le S ℓ w Pt (.inl (.inl kq)) r hEnc
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht; dsimp only [guardedTSP]; omega
  · have h17 : bhAnsBudgetTight S ℓ (.inl (.inr cq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht : 4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
        (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inr cq)), r)) + 5) ≤ 64 * 2 ^ 17 + 4840 :=
      compPreSumSer_inl_tS_le S ℓ w Pt (.inl (.inr cq)) r hEnc
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht; dsimp only [guardedTSP]; omega
  · have hIO : (@BitCodec.encode ((BhG S ℓ).Range (.inr ⟨i, sq⟩))
        (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inr ⟨i, sq⟩))
        ((e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, sq⟩) r)).length ≤
        sessionIOBound ℓ qep n := by
      have hB : bhAnsBudgetTight S ℓ (.inr ⟨i, sq⟩) ≤ sessionIOBound ℓ qep n :=
        (bhAnsBudgetTight_le_bit0 S ℓ _).trans
          ((bhAnsBudgetBit0_le_sessionGameAnsBound S ℓ qep n _).trans (by unfold sessionIOBound; omega))
      omega
    have ht : (bhRespPairSer S ℓ w Pt [true]).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩), r) ≤
        48 * (@BitCodec.encode ((BhG S ℓ).Range (.inr ⟨i, sq⟩))
          (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inr ⟨i, sq⟩))
          ((e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, sq⟩) r)).length + 1200 :=
      bhRespPairSer_time_tight48_sm S ℓ w Pt (π := [true]) (by decide) i sq r
    have hmul := Nat.mul_le_mul_left 48 hIO
    have hn0 : (navCode ([] : List Bool)).length = 1 := rfl
    generalize (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) = qt at ht ⊢
    dsimp only [compPreSumSer, nsersBranch, nsersPrefixed, List.length_singleton, guardedTSP]
    rw [hn0]; omega

private theorem respPair_time_le_of_shortAnsAt_inl_loc {S : Setup} {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (ht : ∃ x, t = .inl x)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ guardedTSR := by
  have hEnc : (@BitCodec.encode ((BhG S ℓ).Range t) (@OracleRangeCodec.codec _ (BhG S ℓ) _ t)
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)).length ≤ bhAnsBudgetTight S ℓ t := by
    have h := hSh; unfold ShortAnsAt at h
    rw [bhG_encode_sigma_len_loc] at h
    omega
  obtain ⟨kq | cq, rfl⟩ := ht
  · have h17 : bhAnsBudgetTight S ℓ (.inl (.inl kq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht1 : 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq)), r) + 5) ≤ 64 * 2 ^ 17 + 4820 :=
      bhRespPairSer_tS_le S ℓ w Pt (.inl (.inl kq)) r hEnc
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht1; dsimp only [guardedTSR]; omega
  · have h17 : bhAnsBudgetTight S ℓ (.inl (.inr cq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht1 : 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inr cq)), r) + 5) ≤ 64 * 2 ^ 17 + 4820 :=
      bhRespPairSer_tS_le S ℓ w Pt (.inl (.inr cq)) r hEnc
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht1; dsimp only [guardedTSR]; omega

private theorem compPreSaveQ_dsPre_tight_strong_loc {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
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
  have hFm : Fits w Hm := lt_of_le_of_lt (by omega) hWH
  have hload := Computational.Proofs.WordRAM.Compile.Phase.ramLoad_eq w HB snap bs hin
    (lt_of_le_of_lt (by omega) hFm)
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_lt _ bs w i hi,
      hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact lt_of_le_of_lt (by omega) hWH
  have h0 : Computational.Proofs.WordRAM.RamLib.Spec.BlockAt P 0
      (bhQueryDesCode S ℓ w Pt hw4 0 ++ (stStoreCode FB ++ (body ++ (preQLoadSaveCode dst ++
        (Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.natSerSufS 4 (compPreSumSer S ℓ w Pt)
          (Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.bhQueryDesLen + 5 + lB + 25) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compPreSaveQPC, List.append_assoc]
    exact Computational.Proofs.WordRAM.Compile.CompileCodec.blockAt_whole _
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
  refine desSerOKG_of_V (natDesSerOK_haltVS hw0 M (aEnc ℓ Pt) pc body lB tB
    Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.bhQueryDesLen 4 3 HB Hm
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
    exact Computational.Proofs.WordRAM.Compile.Phase.writeWords_input_ge _ bs w a
      (by have := hin.2; omega)
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem R.σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w (aEnc ℓ Pt) hagree (by omega) R.σ s _ hinv3
  have e1 : c1.data.regs regFp = FB := f1
  have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
  refine ⟨stStoreCode_safe w FB cD (lt_of_le_of_lt (by omega) hFm), ?_, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) [0, 1] ∧
      (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    rw [e1, e2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, lt_of_le_of_lt (by omega) hFm,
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
    have hu0 : (Function.update (Function.update (Function.update (Function.update m1
        (c'.data.regs regHp) (m1 (FB + 1))) (c'.data.regs regHp + 1) (m1 (m1 (m1 (FB + dst) + 1))))
        (c'.data.regs regHp + 2) (m1 (m1 (FB + dst)))) (c'.data.regs regHp + 3) (c'.data.regs regHp))
        (c'.data.regs regHp) = m1 (FB + 1) := by simp
    have hu1 : (Function.update (Function.update (Function.update (Function.update m1
        (c'.data.regs regHp) (m1 (FB + 1))) (c'.data.regs regHp + 1) (m1 (m1 (m1 (FB + dst) + 1))))
        (c'.data.regs regHp + 2) (m1 (m1 (FB + dst)))) (c'.data.regs regHp + 3) (c'.data.regs regHp))
        (c'.data.regs regHp + 1) = m1 (m1 (m1 (FB + dst) + 1)) := by simp
    have hu2 : (Function.update (Function.update (Function.update (Function.update m1
        (c'.data.regs regHp) (m1 (FB + 1))) (c'.data.regs regHp + 1) (m1 (m1 (m1 (FB + dst) + 1))))
        (c'.data.regs regHp + 2) (m1 (m1 (FB + dst)))) (c'.data.regs regHp + 3) (c'.data.regs regHp))
        (c'.data.regs regHp + 2) = m1 (m1 (FB + dst)) := by simp
    have hu3 : (Function.update (Function.update (Function.update (Function.update m1
        (c'.data.regs regHp) (m1 (FB + 1))) (c'.data.regs regHp + 1) (m1 (m1 (m1 (FB + dst) + 1))))
        (c'.data.regs regHp + 2) (m1 (m1 (FB + dst)))) (c'.data.regs regHp + 3) (c'.data.regs regHp))
        (c'.data.regs regHp + 3) = c'.data.regs regHp := by simp
    have hu4 : ∀ a < c'.data.regs regHp,
        (Function.update (Function.update (Function.update (Function.update m1
          (c'.data.regs regHp) (m1 (FB + 1))) (c'.data.regs regHp + 1) (m1 (m1 (m1 (FB + dst) + 1))))
          (c'.data.regs regHp + 2) (m1 (m1 (FB + dst)))) (c'.data.regs regHp + 3) (c'.data.regs regHp)) a = m1 a := by
      intro a ha
      simp [Function.update_of_ne (by omega : a ≠ c'.data.regs regHp + 3),
        Function.update_of_ne (by omega : a ≠ c'.data.regs regHp + 2),
        Function.update_of_ne (by omega : a ≠ c'.data.regs regHp + 1),
        Function.update_of_ne (by omega : a ≠ c'.data.regs regHp)]
    have hagBody : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hFB1 : c'.data.mem (FB + 1) = c1.data.mem (FB + 1) :=
      d5 (FB + 1) (by omega) (Or.inl (by omega))
    have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
        (c'.data.mem (FB + 1)) := by
      rw [hFB1]; exact Repr_transfer w (aEnc ℓ Pt) hagBody d2 _ _ _ f7
    have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem :=
      fun a ha1 ha2 => by rw [g5, hu4 a ha2, hm1_ge a ha1]
    have hmL2_slot : cL.data.mem (FB + 2) = c'.data.mem (FB + 1) := by
      rw [g5, hu4 (FB + 2) (by omega), hm1_2]
    have hmL0 : cL.data.mem (c'.data.regs regHp) = c'.data.mem (FB + 1) := by
      rw [g5, hu0, hm1_1]
    have hmL1 : cL.data.mem (c'.data.regs regHp + 1) = m1 (m1 (m1 (FB + dst) + 1)) := by
      rw [g5, hu1]
    have hmL2 : cL.data.mem (c'.data.regs regHp + 2) = m1 (m1 (FB + dst)) := by
      rw [g5, hu2]
    have hmL3 : cL.data.mem (c'.data.regs regHp + 3) = c'.data.regs regHp := by
      rw [g5, hu3]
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
      refine ⟨preQLoadSaveCode_safe w dst c' (lt_of_le_of_lt (by omega) hFm) hdst3
        (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm)
        (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm)
        (by rw [d1]; omega)
        (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm)
        (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm)
        (lt_of_le_of_lt (by omega) hWH),
        .inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r), ⟨rfl, hPr⟩,
        ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL2, htag_m1, ptag], ?_⟩
        rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by omega, hmL3]
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
        · rw [hmL1, hpay_m1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hrR
      · intro c'' o1 o3 _ o5 o6
        let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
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
      have hCtxLen : (BitCodec.encode ctx).length = 768 := encode_prefixCtx_length ctx
      have hLawCtx : LawfulBitCodec PrefixCtx := lawful_prefixCtx
      refine ⟨preQLoadSaveCode_safe w dst c' (lt_of_le_of_lt (by omega) hFm) hdst3
        (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm)
        (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm)
        (by rw [d1]; omega)
        (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm)
        (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm)
        (lt_of_le_of_lt (by omega) hWH),
        .inr ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, ctx), trivial,
        ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL2, htag_m1, ptag], ?_⟩
        rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by omega, hmL3]
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
        · rw [hmL1, hpay_m1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hcR
      · intro c'' o1 o3 _ o5 o6
        refine ⟨hPt_pause, BitCodec.encode ctx, o1, hCtxLen,
          by change BitCodec.decode (BitCodec.encode ctx) = some (ctx, [])
             simpa using hLawCtx ctx [],
          nativeWire_decodeOut_encode hLawCtx _ ctx, ?_, ?_⟩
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

private theorem bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudget_loc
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
    min_le_min_right S.N_id hM_on
  have hSpk : min (min b.q_on b.q_total) S.N_spk_tot ≤ min b.q_total S.N_spk_tot :=
    min_le_min_right S.N_spk_tot hM_on
  have hOpk : min (min b.q_on b.q_total) S.N_opk_tot ≤ min b.q_total S.N_opk_tot :=
    min_le_min_right S.N_opk_tot hM_on
  have hSend : min (min b.q_on b.q_total) S.N_send_tot ≤ min b.q_total S.N_send_tot :=
    min_le_min_right S.N_send_tot hM_on
  have hRecv : min (min b.q_on b.q_total) S.N_recv_tot ≤ min b.q_total S.N_recv_tot :=
    min_le_min_right S.N_recv_tot hM_on
  have hInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) ≤
      min qStart (min b.q_total S.N_send_tot) :=
    min_le_min_left qStart hSend
  have hT1 :
      2 ^ 10 * (min b.q_on b.q_total + qStart + qDR + 1) *
          (min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
            min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
            10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
              min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) ≤
      2 ^ 10 * (b.q_total + qStart + qDR + 1) *
          (b.q_total + min b.q_total S.N_opk_tot + min qStart (min b.q_total S.N_send_tot) +
            qInst + Nat.log 2 qep +
            10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
              min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) +
            _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have hT3 :
      2 ^ 13 * min qStart (min (min b.q_on b.q_total) S.N_send_tot) *
          (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
            min (min b.q_on b.q_total) S.N_recv_tot + 1) ≤
      2 ^ 13 * min qStart (min b.q_total S.N_send_tot) *
          (min b.q_total S.N_id + min b.q_total S.N_spk_tot + min b.q_total S.N_recv_tot + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hInst) (by omega)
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
          (b.q_total + min b.q_total S.N_opk_tot + min qStart (min b.q_total S.N_send_tot) +
            qInst + Nat.log 2 qep +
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
        b.q_total + min b.q_total S.N_opk_tot + min qStart (min b.q_total S.N_send_tot) +
          qInst + Nat.log 2 qep +
          10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
            min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) +
          _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1 :=
      hMFJ.trans (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ ℓ) (Nat.le_add_right _ 1)))
    exact hL.trans (hMid.trans (Nat.mul_le_mul_left _ hRHS))
  have h2 : ∀ x y : ℕ, x + x + y ≤ 2 * (x + y) := fun x y => by omega
  exact (Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3).trans (h2 _ _)

private theorem bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetSplit_loc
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

private theorem bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetMin_loc
    (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ w : ℕ)
    (hw192 : w ≤ 192)
    (h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w) :
    bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ≤
      2 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  unfold bhE2ECostBudgetMin
  rcases le_total (bhE2ECostBudget S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ) with hle | hle
  · rw [Nat.min_eq_left hle]
    exact bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudget_loc S b qStart qDR qInst qep ℓ w hw192 h3q
  · rw [Nat.min_eq_right hle]
    exact bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetSplit_loc S b qStart qDR qInst qep ℓ w hw192 h3q

private theorem encode_bh_range_le_of_shortAnsAt_loc {S : Setup} {ℓ : ℕ}
    {ansB : (BhG S ℓ).Domain → ℕ} (t : (BhG S ℓ).Domain)
    (a : (BhG S ℓ).Range t) (h : ShortAnsAt (BhG S ℓ) ansB t a) :
    letI : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    (BitCodec.encode a).length ≤ ansB t := by
  have hSig : BitCodec.encode (⟨t, a⟩ : Σ q', (BhG S ℓ).Range q') =
      BitCodec.encode t ++ @BitCodec.encode _ (OracleRangeCodec.codec t) a := by
    rcases t with (kq | sq) | ⟨i, (((_ | _) | _) | _) | _⟩
    · rfl
    · rfl
    all_goals simp only [BitCodec.encode, List.cons_append, List.append_assoc]
  unfold ShortAnsAt at h
  rw [hSig, List.length_append] at h
  omega

private theorem natToBits_len_le_loc : ∀ (k m : ℕ), m < 2 ^ k → (_root_.MainSecurity.natToBits m).length ≤ k
  | 0, m, hm => by
      have hm0 : m = 0 := by simp at hm; exact hm
      subst hm0; simp [_root_.MainSecurity.natToBits]
  | _ + 1, 0, _ => by simp [_root_.MainSecurity.natToBits]
  | k + 1, m + 1, hm => by
      rw [_root_.MainSecurity.natToBits]; simp only [List.length_cons]
      have ih := natToBits_len_le_loc k ((m + 1) / 2) (by rw [Nat.pow_succ] at hm; omega)
      omega

private theorem flatMap_two_len_loc {α : Type} (f : α → Bool) :
    ∀ bs : List α, (bs.flatMap fun b => [true, f b]).length = 2 * bs.length
  | [] => rfl
  | _ :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        flatMap_two_len_loc f xs]
      omega

private theorem encode_nat_len_le_loc {k m : ℕ} (hm : m < 2 ^ k) :
    (BitCodec.encode m).length ≤ 2 * k + 2 := by
  change (((_root_.MainSecurity.natToBits m).flatMap fun b => [true, b]) ++ [false, false]).length ≤ _
  rw [List.length_append, flatMap_two_len_loc]
  have := natToBits_len_le_loc k m hm
  simp only [List.length_cons, List.length_nil]
  omega

private theorem flatMap_encode_bv8_len_loc :
    ∀ l : List (BitVec 8), (l.flatMap BitCodec.encode).length = 8 * l.length
  | [] => rfl
  | b :: bs => by
      simp only [List.flatMap_cons, List.length_append, flatMap_encode_bv8_len_loc bs,
        List.length_cons]
      have hb : (BitCodec.encode b).length = 8 := List.length_ofFn
      omega

private theorem encode_plain_len_loc {ℓ : ℕ} (m : CryptoGames.CBC.Plain ℓ) :
    (BitCodec.encode m).length = 8 * ℓ := by
  change (m.toList.flatMap BitCodec.encode).length = 8 * ℓ
  rw [flatMap_encode_bv8_len_loc, m.toList_length]

private theorem encode_rdec_dlIj_le_of_valFitsW_loc {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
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
        encode_nat_len_le_loc (lt_of_lt_of_le hep h2pow)
      have lidx : (BitCodec.encode idx).length ≤ 2 * 192 + 2 :=
        encode_nat_len_le_loc (lt_of_lt_of_le hidx h2pow)
      rcases m? with _ | m
      · change (true :: true :: (BitCodec.encode ep ++
          (BitCodec.encode idx ++ [false]))).length ≤ _
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
      · change (true :: true :: (BitCodec.encode ep ++
          (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
        simp only [List.length_cons, List.length_append, encode_plain_len_loc m]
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

private theorem envFitsW_of_desSerOKG_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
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

private theorem comp_eval_eq_pure_of_pureEval?_loc {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) {x : t.denote},
      c.pureEval? ρ = some x → c.eval ρ = pure x
  | _, _, .ret e, ρ, _, h => by simp only [Comp.pureEval?, Option.some.injEq] at h; subst h; rfl
  | _, _, .bind c k, ρ, _, h => by
    simp only [Comp.pureEval?, Option.bind_eq_some_iff] at h
    obtain ⟨y, hc, hk⟩ := h
    simp only [Comp.eval, comp_eval_eq_pure_of_pureEval?_loc c ρ hc, pure_bind,
      comp_eval_eq_pure_of_pureEval?_loc k (.cons y ρ) hk]
  | _, _, .ite b c d, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact comp_eval_eq_pure_of_pureEval?_loc d ρ h
    · exact comp_eval_eq_pure_of_pureEval?_loc c ρ h
  | _, _, .caseOpt e n s, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact comp_eval_eq_pure_of_pureEval?_loc n ρ h
    · exact comp_eval_eq_pure_of_pureEval?_loc s _ h
  | _, _, .caseSum e l r, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact comp_eval_eq_pure_of_pureEval?_loc l _ h
    · exact comp_eval_eq_pure_of_pureEval?_loc r _ h
  | _, _, .sample _ _, _, _, h | _, _, .query _ _, _, _, h | _, _, .iter _ _ _, _, _, h
  | _, _, .findM _ _ _, _, _, h | _, _, .anyM _ _ _, _, _, h | _, _, .mapM _ _ _, _, _, h
  | _, _, .consumeFirstM _ _ _ _, _, _, h | _, _, .foldM _ _ _ _, _, _, h => by
    simp [Comp.pureEval?] at h

private theorem comp_renameM_eval_env_loc {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {u : Ty S₀}
    (c : Comp O I Γ₁ u) {ξ : ∀ ⦃v⦄, _root_.ReductionDsl.Var Γ₁ v → _root_.ReductionDsl.Var Γ₂ v}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃v⦄ (x : _root_.ReductionDsl.Var Γ₁ v), ρ₂.get (ξ x) = ρ₁.get x) :
    (c.renameM ξ).eval ρ₂ = c.eval ρ₁ := by
  induction c generalizing Γ₂ with
  | ret e => simp [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
  | bind c k ihc ihk =>
    simp only [Comp.renameM, Comp.eval, ihc hξ]
    congr 1; funext x; exact ihk (_root_.ReductionDsl.get_liftRen hξ x)
  | ite b c d ihc ihd =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval b hξ]
    cases b.eval ρ₁
    · exact ihd hξ
    · exact ihc hξ
  | caseOpt e n s ihn ihs =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with
    | none => exact ihn hξ
    | some x => exact ihs (_root_.ReductionDsl.get_liftRen hξ x)
  | caseSum e l r ihl ihr =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with
    | inl x => exact ihl (_root_.ReductionDsl.get_liftRen hξ x)
    | inr y => exact ihr (_root_.ReductionDsl.get_liftRen hξ y)
  | sample _ e => dsimp only [Comp.renameM, Comp.eval]; rw [Expr.renameM_eval e hξ]
  | query _ e => dsimp only [Comp.renameM, Comp.eval]; rw [Expr.renameM_eval e hξ]
  | iter _ e body ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    have hf : (fun a => (body.renameM (_root_.ReductionDsl.liftRen ξ)).eval (.cons a ρ₂)) =
        (fun a => body.eval (.cons a ρ₁)) := by
      funext a; exact ih (_root_.ReductionDsl.get_liftRen hξ a)
    rw [hf]
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ]
    congr 1; funext x; exact ih (_root_.ReductionDsl.get_liftRen hξ x)
  | consumeFirstM _ l p mk ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ]
    have hp : (fun x => (p.renameM (_root_.ReductionDsl.liftRen ξ)).eval (.cons x ρ₂)) =
        (fun x => p.eval (.cons x ρ₁)) := by
      funext x; exact ih (_root_.ReductionDsl.get_liftRen hξ x)
    have hmk : (fun x => (mk.renameM (_root_.ReductionDsl.liftRen ξ)).eval (.cons x ρ₂)) =
        (fun x => mk.eval (.cons x ρ₁)) := by
      funext x; exact Expr.renameM_eval mk (_root_.ReductionDsl.get_liftRen hξ x)
    rw [hp, hmk]
  | foldM _ l z f ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
    have hf : (fun x acc =>
        (f.renameM (_root_.ReductionDsl.liftRen (_root_.ReductionDsl.liftRen ξ))).eval
          (.cons x (.cons acc ρ₂))) =
        (fun x acc => f.eval (.cons x (.cons acc ρ₁))) := by
      funext x acc
      exact ih (_root_.ReductionDsl.get_liftRen (_root_.ReductionDsl.get_liftRen hξ acc) x)
    rw [hf]

private theorem get_liftRen_asb_loc {S₀ : Sig} {Γ₁ Γ₂ : List (Ty S₀)} {a : Ty S₀}
    {f : ∀ {u}, _root_.ReductionDsl.Var Γ₁ u → _root_.ReductionDsl.Var Γ₂ u}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : _root_.ReductionDsl.Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) (x : a.denote) :
    ∀ {u} (v : _root_.ReductionDsl.Var (a :: Γ₁) u),
      (Env.cons x ρ₂).get
        (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
        (Env.cons x ρ₁).get v
  | _, .zero => rfl
  | _, .succ v => hf v

private theorem renExpr_eval_env_loc {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {f : ∀ {u}, _root_.ReductionDsl.Var Γ₁ u → _root_.ReductionDsl.Var Γ₂ u}
    (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : _root_.ReductionDsl.Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) :
    (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr f e).eval ρ₂ =
      e.eval ρ₁ := by
  induction e generalizing Γ₂ with
  | var v => exact hf v
  | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih =>
    simp [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.eval, ih hf]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    simp [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.eval, iha hf, ihb hf]
  | tset _ _ _ ihm ihi iha =>
    simp [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.eval, ihm hf, ihi hf, iha hf]
  | ite _ _ _ ihc iha ihb =>
    simp [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.eval, ihc hf, iha hf, ihb hf]
  | letE x _ ihx ihb =>
    simp [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.eval, ihx hf,
      ihb (get_liftRen_asb_loc hf (x.eval ρ₁))]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.eval, ihe hf]
    cases e.eval ρ₁ with
    | none => exact ihn hf
    | some v => exact ihs (get_liftRen_asb_loc hf v)
  | caseSum e _ _ ihe ihl ihr =>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.eval, ihe hf]
    cases e.eval ρ₁ with
    | inl x => exact ihl (get_liftRen_asb_loc hf x)
    | inr y => exact ihr (get_liftRen_asb_loc hf y)
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.eval, ihl hf]
    congr 1; funext x; exact ihp (get_liftRen_asb_loc hf x)
  | foldrB _ _ _ _ ihl ihz ihg =>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.eval, ihl hf, ihz hf]
    congr 1; funext x acc; exact ihg (get_liftRen_asb_loc (get_liftRen_asb_loc hf acc) x)

private theorem renExpr_noExecOpLoop_loc {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {f : ∀ {u}, _root_.ReductionDsl.Var Γ₁ u → _root_.ReductionDsl.Var Γ₂ u}
    (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : _root_.ReductionDsl.Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) :
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr f e) ρ₂ =
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop e ρ₁ := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    simp [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop, ih hf]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    simp [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop, iha hf, ihb hf]
  | tset _ _ _ ihm ihi iha =>
    simp [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop, ihm hf, ihi hf, iha hf]
  | letE x _ ihx ihb =>
    simp [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop,
      renExpr_eval_env_loc x hf, ihx hf, ihb (get_liftRen_asb_loc hf (x.eval ρ₁))]
  | ite c _ _ ihc iha ihb =>
    simp [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop,
      renExpr_eval_env_loc c hf, ihc hf, iha hf, ihb hf]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop,
      renExpr_eval_env_loc e hf, ihe hf]
    cases e.eval ρ₁ with
    | none => simp [ihn hf]
    | some v => simp [ihs (get_liftRen_asb_loc hf v)]
  | caseSum e _ _ ihe ihl ihr =>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop,
      renExpr_eval_env_loc e hf, ihe hf]
    cases e.eval ρ₁ with
    | inl x => simp [ihl (get_liftRen_asb_loc hf x)]
    | inr y => simp [ihr (get_liftRen_asb_loc hf y)]

private inductive CompQBound1_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} : ∀ {Γ : List (Ty S₀)} {u : Ty S₀}, Comp O I Γ u → Env Γ → Nat → Prop where
  | static {Γ : List (Ty S₀)} {u : Ty S₀} (c : Comp O I Γ u) (ρ : Env Γ) {D : Nat}
      (h : c.cost ≤ D) : CompQBound1_loc c ρ D
  | bind_ret {Γ : List (Ty S₀)} {t u : Ty S₀} {e : Expr O Γ t} {k : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {D : Nat}
      (hno : Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop e ρ = true)
      (hk : CompQBound1_loc k (.cons (e.eval ρ) ρ) D) : CompQBound1_loc (.bind (.ret e) k) ρ D
  | bind_cost {Γ : List (Ty S₀)} {t u : Ty S₀} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {Dc D : Nat} (hc : CompQBound1_loc c ρ Dc) (hD : Dc + k.cost ≤ D) :
      CompQBound1_loc (.bind c k) ρ D
  | ite {Γ : List (Ty S₀)} {u : Ty S₀} {b : Expr O Γ .bool} {c₁ c₂ : Comp O I Γ u}
      {ρ : Env Γ} {D₁ D₂ D : Nat}
      (hno : Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop b ρ = true)
      (h₁ : b.eval ρ = true → CompQBound1_loc c₁ ρ D₁)
      (h₂ : b.eval ρ = false → CompQBound1_loc c₂ ρ D₂)
      (hD : (if b.eval ρ then D₁ else D₂) ≤ D) : CompQBound1_loc (.ite b c₁ c₂) ρ D
  | caseSum_inl {Γ : List (Ty S₀)} {t₁ t₂ u : Ty S₀}
      {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
      {ρ : Env Γ} {x : t₁.denote} {D : Nat}
      (hno : Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop e ρ = true)
      (he : e.eval ρ = .inl x) (hl : CompQBound1_loc l (.cons x ρ) D) :
      CompQBound1_loc (.caseSum e l r) ρ D
  | caseSum_inr {Γ : List (Ty S₀)} {t₁ t₂ u : Ty S₀}
      {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
      {ρ : Env Γ} {y : t₂.denote} {D : Nat}
      (hno : Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop e ρ = true)
      (he : e.eval ρ = .inr y) (hr : CompQBound1_loc r (.cons y ρ) D) :
      CompQBound1_loc (.caseSum e l r) ρ D

private theorem CompQBound1_loc.renComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ₁ u} {ρ₁ : Env Γ₁} {D : Nat}
    (h : CompQBound1_loc c ρ₁ D)
    (f : ∀ {v}, _root_.ReductionDsl.Var Γ₁ v → _root_.ReductionDsl.Var Γ₂ v) {ρ₂ : Env Γ₂}
    (hf : ∀ {v} (x : _root_.ReductionDsl.Var Γ₁ v), ρ₂.get (f x) = ρ₁.get x) :
    CompQBound1_loc
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f c) ρ₂ D := by
  induction h generalizing Γ₂ with
  | static c _ hD =>
    exact .static _ ρ₂
      (by rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp_cost]; exact hD)
  | bind_ret hno _ ihk =>
    refine .bind_ret (by rw [renExpr_noExecOpLoop_loc _ hf]; exact hno) ?_
    rw [renExpr_eval_env_loc _ hf]; exact ihk _ (get_liftRen_asb_loc hf _)
  | bind_cost _ hD ihc =>
    exact .bind_cost (ihc f hf)
      (by rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp_cost]; exact hD)
  | ite hno _ _ hD ih₁ ih₂ =>
    refine .ite (by rw [renExpr_noExecOpLoop_loc _ hf]; exact hno)
      (fun hb => ih₁ (by rwa [renExpr_eval_env_loc _ hf] at hb) f hf)
      (fun hb => ih₂ (by rwa [renExpr_eval_env_loc _ hf] at hb) f hf) ?_
    rwa [renExpr_eval_env_loc _ hf]
  | caseSum_inl hno he _ ihl =>
    exact .caseSum_inl (by rw [renExpr_noExecOpLoop_loc _ hf]; exact hno)
      (by rw [renExpr_eval_env_loc _ hf]; exact he) (ihl _ (get_liftRen_asb_loc hf _))
  | caseSum_inr hno he _ ihr =>
    exact .caseSum_inr (by rw [renExpr_noExecOpLoop_loc _ hf]; exact hno)
      (by rw [renExpr_eval_env_loc _ hf]; exact he) (ihr _ (get_liftRen_asb_loc hf _))

private theorem isQueryBoundP_liftC_reSampC_of_compQBound1_loc {S₀ : Sig} {O : Ops S₀}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T}
    (fn : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    (Emb : Computational.Proofs.ReductionDsl.OpQuery.TEmbed T T')
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T')
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) T')
    (P_q : T'.Domain → Prop) [DecidablePred P_q]
    (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (hwTag : ∀ g z, P_q ((Computational.Proofs.ReductionDsl.OpQuery.withOpQ
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) Emb tbl stbl).enc g z) →
      1 ≤ Computational.Proofs.WordRAM.Form1.LiftModelCaps.wOp
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) Emb tbl stbl g)
    (hU : ∀ m', ((Computational.Proofs.ReductionDsl.OpQuery.withOpQ
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) Emb tbl stbl).fwdU m').IsQueryBoundP P_q 0)
    {Γ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ u} {ρ : Env Γ} {D : Nat}
    (h : CompQBound1_loc c ρ D) :
    IsQueryBoundP ((Computational.Proofs.ReductionDsl.OpQuery.liftC
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) Emb tbl stbl (reSampC fn c)).eval ρ) P_q D := by
  have hStatic : ∀ {Γ' : List (Ty S₀)} {u' : Ty S₀} (c0 : Comp O I Γ' u') (ρ0 : Env Γ'),
      IsQueryBoundP ((Computational.Proofs.ReductionDsl.OpQuery.liftC
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) Emb tbl stbl (reSampC fn c0)).eval ρ0)
        P_q c0.cost := by
    intro Γ' u' c0 ρ0
    exact (Comp.queryBound_eval P_q
      (Computational.Proofs.WordRAM.Form1.LiftModelCaps.wOp
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) Emb tbl stbl)
      (fun _ => 0) hwTag hU
      (Computational.Proofs.ReductionDsl.OpQuery.liftC
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) Emb tbl stbl (reSampC fn c0)) ρ0).mono
      ((Computational.Proofs.WordRAM.Form1.LiftModelCaps.liftC_queries_wOp_le_cost hcost (reSampC fn c0)).trans
        (Computational.Proofs.WordRAM.Compile.ReSamp.cost_reSampC fn c0).le)
  induction h with
  | static c ρ hD => exact (hStatic c ρ).mono hD
  | @bind_ret _ _ _ e k ρ0 _ hno _ ihk =>
    have hev := comp_eval_eq_pure_of_pureEval?_loc _ ρ0
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.liftE_noExecOpLoop
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) Emb tbl stbl e ρ0 hno).1
    dsimp only [reSampC, Computational.Proofs.ReductionDsl.OpQuery.liftC, Comp.eval]
    rw [hev, pure_bind]; exact ihk
  | @bind_cost _ _ _ c0 k0 ρ0 _ _ _ hD ihc =>
    dsimp only [reSampC, Computational.Proofs.ReductionDsl.OpQuery.liftC, Comp.eval]
    exact (isQueryBoundP_bind ihc (fun x _ => hStatic k0 (.cons x ρ0))).mono hD
  | @ite Γ0 _ b0 c₁ c₂ ρ0 D₁ D₂ D0 hno _ _ hD ih₁ ih₂ =>
    have hev := comp_eval_eq_pure_of_pureEval?_loc _ ρ0
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.liftE_noExecOpLoop
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) Emb tbl stbl b0 ρ0 hno).1
    dsimp only [reSampC, Computational.Proofs.ReductionDsl.OpQuery.liftC]
    split_ifs with hqf
    · dsimp only [Comp.eval]
      cases hbv : b0.eval ρ0
      · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hD ⊢; exact (ih₂ hbv).mono hD
      · simp only [hbv, ↓reduceIte] at hD ⊢; exact (ih₁ hbv).mono hD
    · dsimp only [Comp.eval]; rw [hev, pure_bind]
      cases hbv : b0.eval ρ0
      · simp only [hbv, Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte] at hD ⊢
        dsimp only [Comp.wk1]
        have hren : ∀ ⦃w0⦄ (v : _root_.ReductionDsl.Var Γ0 w0),
            (Env.cons (t := Ty.bool) false ρ0).get (_root_.ReductionDsl.Var.succ v) = ρ0.get v :=
          fun ⦃_⦄ _ => rfl
        rw [comp_renameM_eval_env_loc _ hren]; exact (ih₂ hbv).mono hD
      · simp only [hbv, Expr.eval, Env.get, ↓reduceIte] at hD ⊢
        dsimp only [Comp.wk1]
        have hren : ∀ ⦃w0⦄ (v : _root_.ReductionDsl.Var Γ0 w0),
            (Env.cons (t := Ty.bool) true ρ0).get (_root_.ReductionDsl.Var.succ v) = ρ0.get v :=
          fun ⦃_⦄ _ => rfl
        rw [comp_renameM_eval_env_loc _ hren]; exact (ih₁ hbv).mono hD
  | @caseSum_inl Γ0 t₁ t₂ _ e0 l0 r0 ρ0 x0 D0 hno he _ ihl =>
    have hev := comp_eval_eq_pure_of_pureEval?_loc _ ρ0
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.liftE_noExecOpLoop
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) Emb tbl stbl e0 ρ0 hno).1
    dsimp only [reSampC, Computational.Proofs.ReductionDsl.OpQuery.liftC]
    split_ifs with hqf
    · dsimp only [Comp.eval]; rw [he]; exact ihl
    · dsimp only [Comp.eval]; rw [hev, pure_bind, he]; simp only [Expr.eval, Env.get]
      have hren : ∀ ⦃w0⦄ (v : _root_.ReductionDsl.Var (t₁ :: Γ0) w0),
          (Env.cons (t := t₁) x0 (Env.cons (t := Ty.sum t₁ t₂) (Sum.inl x0) ρ0)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (z : _root_.ReductionDsl.Var Γ0 _) =>
              _root_.ReductionDsl.Var.succ z) v) = (Env.cons x0 ρ0).get v := by
        intro w0 v; cases v <;> rfl
      rw [comp_renameM_eval_env_loc _ hren]; exact ihl
  | @caseSum_inr Γ0 t₁ t₂ _ e0 l0 r0 ρ0 y0 D0 hno he _ ihr =>
    have hev := comp_eval_eq_pure_of_pureEval?_loc _ ρ0
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.liftE_noExecOpLoop
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I fn) Emb tbl stbl e0 ρ0 hno).1
    dsimp only [reSampC, Computational.Proofs.ReductionDsl.OpQuery.liftC]
    split_ifs with hqf
    · dsimp only [Comp.eval]; rw [he]; exact ihr
    · dsimp only [Comp.eval]; rw [hev, pure_bind, he]; simp only [Expr.eval, Env.get]
      have hren : ∀ ⦃w0⦄ (v : _root_.ReductionDsl.Var (t₂ :: Γ0) w0),
          (Env.cons (t := t₂) y0 (Env.cons (t := Ty.sum t₁ t₂) (Sum.inr y0) ρ0)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (z : _root_.ReductionDsl.Var Γ0 _) =>
              _root_.ReductionDsl.Var.succ z) v) = (Env.cons y0 ρ0).get v := by
        intro w0 v; cases v <;> rfl
      rw [comp_renameM_eval_env_loc _ hren]; exact ihr

private theorem liftE2EExpr_kiQueryOkE_roQuery_noExecOpLoop_loc
    {S : Setup} {Pt : Type} {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins nInst : ℕ)
    (d : (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt).denote)
    (sec : _root_.SignalPqxdh.Bytes) :
    let τ0 : Ty (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ) :=
      .prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
        (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)
    let e := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (Γ := [τ0])
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE (S := S) (ℓ := ℓ) (P := P) (C := C)
        (K := K) (decT := decT) (encT := encT) nPrins nInst (Γ := [τ0])
        (.fst (.var .zero)) (.snd (.var .zero)))
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop e
      (.cons (d, _root_.ReductionDsl.keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil) =
      true := by
  dsimp only
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE
    Computational.Proofs.E2E.Dsl.E2EStateRepr.bhDrvKiQueryOkE
  simp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAcceptHdr?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsTestSession?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsRevealDhSecrets?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsAcceptNoOPK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqAsCorruptIK?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR2,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR3, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR4,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR5, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR6,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR7, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR8,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR9, Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR10,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInstMeta,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft?,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isNoneE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    _root_.ReductionDsl.keyIndQenc, Expr.v0, Expr.eval, Env.get,
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop,
    Bool.not_false, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

private theorem pqxdh1KeyRealStepClampedC_roQuery_compQBound1_loc {S : Setup}
    {Pt : Type} {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (qTot : ℕ)
    (σv : (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)).denote)
    (sec : _root_.SignalPqxdh.Bytes) :
    CompQBound1_loc
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K
          decT encT
          (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ)
          qTot
          (Γ := [.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
            (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)])
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt (.fst .v0)) (.snd .v0)))
      (.cons (σv, _root_.ReductionDsl.keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil :
        Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt)
          [.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
            (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)]))
      200 := by
  unfold Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedG
    Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG
  simp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt, Expr.v0,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  refine .bind_ret rfl (.bind_ret rfl ?_)
  refine .caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl ?_))
  refine .caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl ?_))
  refine .caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl ?_))
  refine .caseSum_inl rfl rfl (.static _ _ ?_)
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimBranches.ro1KeyRealB,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.rsE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.rDrKeyE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2eCryptoOp]
  rw [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp_cost]
  dsimp only [Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePrimOps,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eCryptoOps,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp.cost, Ops.sum,
    Sum.elim, Comp.cost, Expr.cost]
  omega

private theorem kiStepHaltedClampedC_roQuery_compQBound1_loc {S : Setup} {Pt : Type} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart : ℕ) (b : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (sec : _root_.SignalPqxdh.Bytes)
    (hσ : Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop σE ρ = true)
    (hkq0 : Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop kqE ρ = true)
    (hkq : kqE.eval ρ = _root_.ReductionDsl.keyIndQenc (.roQuery sec)) :
    CompQBound1_loc
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC
        (S := S) (Pt := Pt) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        qStart b σE kqE)
      ρ 1520 := by
  let nInst := min qStart (min b.q_total S.N_send_tot)
  let τ0 : Ty (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ) :=
    .prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)
  let τr : Ty (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ) :=
    .prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndRT
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)
  let ρ_b : Env
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) [τ0]) :=
    .cons (σE.eval ρ, _root_.ReductionDsl.keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil
  have hOkNo := liftE2EExpr_kiQueryOkE_roQuery_noExecOpLoop_loc
    (S := S) (Pt := Pt) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
    b.q_total nInst (σE.eval ρ) sec
  let kMir : Comp
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT)
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ)
      [τr, τ0]
      (.prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndRT
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)) :=
    .ret (.pair (.fst .v0)
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EMirrorE
        (Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetStE (.fst (.var (.succ .zero))) (.snd .v0))
        (.snd (.var (.succ .zero))) (.fst .v0)))
  have hset := Computational.Proofs.E2E.Dsl.M3Interfaces.cost_drvSetStE
    (O := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT)
    (S := S) (ℓ := ℓ) (Γ := [τr, τ0]) (.fst (.var (.succ .zero))) (.snd .v0)
  have hmir := Computational.Proofs.E2E.Dsl.E2EStateRepr.cost_bhE2EMirrorE
    (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := [τr, τ0])
    (Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetStE (.fst (.var (.succ .zero))) (.snd .v0))
    (.snd (.var (.succ .zero))) (.fst .v0)
  have hkMir : (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
      kMir).cost ≤ 1250 := by
    rw [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp_cost]
    dsimp only [kMir, Comp.cost, Expr.cost, Expr.v0] at hset hmir ⊢; omega
  have hBody : CompQBound1_loc
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
          (P := P) (C := C) (K := K) (decT := decT) (encT := encT) qStart b))
      ρ_b 1470 := by
    change CompQBound1_loc
      (Comp.ite
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE b.q_total nInst (.fst .v0) (.snd .v0)))
        (Comp.bind
          (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
            (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K
              decT encT
              (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ)
              b.q_total (Γ := [τ0])
              (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt (.fst .v0)) (.snd .v0)))
          (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt) kMir))
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
          (Comp.ret
            (O := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT)
            (I := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ)
            (Γ := [τ0])
            (t := .prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndRT
              (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))
            (.pair (.inl .unit) (.fst .v0)))))
      ρ_b 1470
    refine .ite hOkNo
      (fun _ => .bind_cost (pqxdh1KeyRealStepClampedC_roQuery_compQBound1_loc b.q_total (σE.eval ρ) sec)
        (D := 1450) (by omega))
      (fun _ => .static _ _ (D := 20) (by
        rw [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp_cost]
        simp only [Comp.cost, Expr.cost, Expr.v0]; omega))
      (by split_ifs <;> omega)
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp]
  refine .bind_cost (Dc := 1470)
    (.bind_ret (by simp [Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.noExecOpLoop, hσ, hkq0]) ?_)
    (by simp only [Comp.cost, Expr.cost, Expr.v0]; omega)
  dsimp only [Expr.eval]; rw [hkq]
  exact hBody.renComp
    (fun {v} x => Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Ren x)
    (fun {v} x => by cases x with | zero => rfl | succ w => nomatch w)

private theorem redsHalted_prefixRed_roQuery_compQBound1_loc (S : Setup) (ℓ : ℕ) (Pt : Type)
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).σ.denote)
    (sec : _root_.SignalPqxdh.Bytes) :
    CompQBound1_loc
        ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePre
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) 1689 ∧
      CompQBound1_loc
        ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePost
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) 1689 := by
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted]
  constructor
  · dsimp only [Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixHandlePreHalted,
      Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC,
      Computational.Proofs.E2E.Dsl.CompositionHaltedReds.prefixSubprogramsHalted]
    refine .caseSum_inl rfl rfl (.caseSum_inl rfl rfl ?_)
    refine .bind_cost (Dc := 1570)
      (.bind_ret rfl
        (.bind_cost
          (kiStepHaltedClampedC_roQuery_compQBound1_loc qStart b_on (.fst (.fst .v0)) (.snd .v0) _
            sec rfl rfl rfl)
          (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; omega)))
      (by simp only [Comp.cost, Expr.cost, Expr.v0]; omega)
  · dsimp only [Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixHandlePostHalted,
      Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC,
      Computational.Proofs.E2E.Dsl.CompositionHaltedReds.prefixSubprogramsHalted]
    refine .caseSum_inl rfl rfl (.caseSum_inl rfl rfl ?_)
    exact .bind_ret rfl
      (.bind_cost
        (kiStepHaltedClampedC_roQuery_compQBound1_loc qStart b_on (.fst (.fst .v0)) (.snd .v0) _
          sec rfl rfl rfl)
        (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; omega))

private theorem haltedPurePrefixRed2Guarded_phase_mprimQB_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ}
    (R0 : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hR0 : R0 = (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).prefixRed k) :
    let Rp' := guardPurePrefixRed2 S ℓ w
      (liftPureRed2 MP (Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.withCodec2Sat w
        (reSampR2 (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionReSampFn ℓ Pt w hw0) R0)))
    let P1 := fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
    (∀ ρ, IsQueryBoundP (Rp'.init.eval ρ) P1 R0.init.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.chDone.eval ρ) P1 R0.chDone.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.resume.eval ρ) P1 R0.resume.cost) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePre.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePre.cost 1689 else R0.handlePre.cost)) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePost.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePost.cost 1689 else R0.handlePost.cost)) := by
  intro Rp' P1
  let fn := Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionReSampFn ℓ Pt w hw0
  let I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) fn
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  have hcost : ∀ o io, Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP o = some io →
      1 ≤ (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost o :=
    fun o io hio => (htbl o io hio).1
  have hM1F : ∀ i : ℕ ⊕ (SessG ℓ).Domain,
      modelCls ℓ Pt (SessG ℓ).Domain 1
        ((Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ)).emb i) = false := by
    intro i; cases i <;> rfl
  have hwTag_op : ∀ g z,
      P1 ((Computational.Proofs.ReductionDsl.OpQuery.withOpQ I
        (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
        (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I)).enc g z) →
      1 ≤ Computational.Proofs.WordRAM.Form1.LiftModelCaps.wOp I
        (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
        (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) g := by
    rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
    · exact le_rfl
    · cases hs
    · change modelCls ℓ Pt (SessG ℓ).Domain 1
        ((Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ)).emb (I.enc g z)) = true at hp
      exact absurd hp (by simp [hM1F])
  have hF0 : ∀ {ι₀ : Type} {spec₀ : OracleSpec ι₀} {α : Type} (X : OracleComp spec₀ α),
      X.IsQueryBoundP (fun _ => False) 0 := by
    intro ι₀ spec₀ α X
    induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind t _ ih =>
      rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl id, fun u => by simp [ih u]⟩
  have hU_op : ∀ m', ((Computational.Proofs.ReductionDsl.OpQuery.withOpQ I
      (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
      (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
      (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I)).fwdU m').IsQueryBoundP P1 0 :=
    Computational.Proofs.WordRAM.Form1.LiftModelCaps.fwdU_withOpQ_isQueryBoundP_zero P1
      (fun m'' => by dsimp only [P1]; simp only [hM1F, Bool.false_eq_true]; exact hF0 (I.fwdU m''))
  have hLiftedStatic : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (c0 : Comp _ (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ u) (ρ : Env Γ),
      IsQueryBoundP
        ((Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _
          (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (SessG ℓ))
          (Computational.Proofs.ReductionDsl.OpQuery.liftC I
            (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
            (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
            (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I)
            (reSampC fn c0))).eval ρ)
        P1 c0.cost := by
    intro Γ u c0 ρ; rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_eval]
    exact isQueryBoundP_liftC_reSampC_of_compQBound1_loc fn
      (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
      (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
      (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) P1 hcost hwTag_op hU_op (.static c0 ρ le_rfl)
  have hKind01_t : ∀ t : (BhG S ℓ).Domain,
      bhQueryKind t = 0 ∨ ∃ sec, t = .inl (.inl (.roQuery sec)) := by
    rintro ((kq | _) | _)
    · cases kq with | roQuery sec => exact Or.inr ⟨sec, rfl⟩ | _ => exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  have hUnInl : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      {O₁ O₂ : Ops (atomicSig ℓ Pt)} {I₀ : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
      (c0 : Comp (O₁.sum O₂) I₀ Γ u)
      (h : CompOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp c0)
      (ρ : Env Γ) {n0 : ℕ},
      IsQueryBoundP (c0.eval ρ) P1 n0 →
      IsQueryBoundP ((Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compUnInl c0 h).eval ρ) P1 n0 := by
    intro Γ u O₁ O₂ I₀ c0 h ρ n0 hc
    rw [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compUnInl_eval]
    exact hc
  have hIteQB : ∀ {α : Type} (cond : Bool) (c₁ c₂ : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α) {n0 : ℕ},
      IsQueryBoundP c₁ P1 n0 → IsQueryBoundP c₂ P1 n0 →
      IsQueryBoundP (if cond then c₁ else c₂) P1 n0 := by
    intro α cond c₁ c₂ n0 h1 h2; cases cond <;> assumption
  have hInlR_qb : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (c0 : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
          (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I)) Γ u)
      (ρ : Env Γ) {n0 : ℕ},
      IsQueryBoundP (c0.eval ρ) P1 n0 →
      IsQueryBoundP ((Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (SessG ℓ)) c0).eval ρ) P1 n0 := by
    intro Γ u c0 ρ n0 hc
    rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_eval]
    exact hc
  refine ⟨fun ρ => hUnInl _ _ ρ (hUnInl _ _ ρ (hLiftedStatic R0.init ρ)),
    fun ρ => hUnInl _ _ ρ (hUnInl _ _ ρ (hLiftedStatic R0.chDone ρ)),
    fun ρ => hUnInl _ _ ρ (hUnInl _ _ ρ (hLiftedStatic R0.resume ρ)),
    fun t s => ?_, fun t s => ?_⟩
  · refine hIteQB _ _ _ ?_ ((isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _))
    refine hUnInl _ _ _ (hUnInl _ _ _ ?_)
    rcases hKind01_t t with hk0 | ⟨sec, rfl⟩
    · have hne : bhQueryKind t ≠ 1 := by rw [hk0]; decide
      simp only [hne, ↓reduceIte]; exact hLiftedStatic R0.handlePre _
    · have hk1 : bhQueryKind (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain) = 1 := rfl
      simp only [hk1, ↓reduceIte]
      rcases le_total R0.handlePre.cost 1689 with hle | hle
      · rw [min_eq_left hle]; exact hLiftedStatic R0.handlePre _
      · rw [min_eq_right hle]
        rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.e2eTargetGameCodecSat_qenc_inl]
        refine hInlR_qb _ _ ?_
        have hRo := (show
          CompQBound1_loc R0.handlePre (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) 1689 ∧
          CompQBound1_loc R0.handlePost (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) 1689 by
          subst hR0
          exact redsHalted_prefixRed_roQuery_compQBound1_loc S ℓ Pt MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT qep b qStart (∑ i ∈ Finset.range qStart, qs i)
            (Finset.sup (Finset.range qStart) qs) k s sec).1
        exact isQueryBoundP_liftC_reSampC_of_compQBound1_loc fn
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
          (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) P1 hcost hwTag_op hU_op hRo
  · refine hIteQB _ _ _ ?_ ((isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _))
    refine hUnInl _ _ _ (hUnInl _ _ _ ?_)
    rcases hKind01_t t with hk0 | ⟨sec, rfl⟩
    · have hne : bhQueryKind t ≠ 1 := by rw [hk0]; decide
      simp only [hne, ↓reduceIte]; exact hLiftedStatic R0.handlePost _
    · have hk1 : bhQueryKind (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain) = 1 := rfl
      simp only [hk1, ↓reduceIte]
      rcases le_total R0.handlePost.cost 1689 with hle | hle
      · rw [min_eq_left hle]; exact hLiftedStatic R0.handlePost _
      · rw [min_eq_right hle]
        rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.e2eTargetGameCodecSat_qenc_inl]
        refine hInlR_qb _ _ ?_
        have hRo := (show
          CompQBound1_loc R0.handlePre (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) 1689 ∧
          CompQBound1_loc R0.handlePost (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) 1689 by
          subst hR0
          exact redsHalted_prefixRed_roQuery_compQBound1_loc S ℓ Pt MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT qep b qStart (∑ i ∈ Finset.range qStart, qs i)
            (Finset.sup (Finset.range qStart) qs) k s sec).2
        exact isQueryBoundP_liftC_reSampC_of_compQBound1_loc fn
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
          (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) P1 hcost hwTag_op hU_op hRo

private theorem hndlPrefixRedGuarded_heq_15_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let Rp_c := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    HEq Rp'.init Rp_c.init ∧
    HEq Rp'.handlePre Rp_c.handlePre ∧
    HEq Rp'.chDone Rp_c.chDone ∧
    HEq Rp'.resume Rp_c.resume ∧
    HEq Rp'.handlePost Rp_c.handlePost := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds.hndlPrefixRedGuarded_init_congr
      S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ c => (⟨σ, c⟩ : Σ σ : Ty (atomicSig ℓ Pt),
        Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) [.unit] (.prod .unit σ)))
    exact (Sigma.mk.inj_iff.mp h).2
  · have h := Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds.hndlPrefixRedGuarded_handlePre_congr
      S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ π c => (⟨⟨σ, π⟩, c⟩ : Σ p : Ty (atomicSig ℓ Pt) × Ty (atomicSig ℓ Pt),
        Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
          [p.1, (e2eTargetGameCodecSat S ℓ Pt w).Q]
          (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R p.1)
            (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod p.2 p.1)))))
    exact (Sigma.mk.inj_iff.mp h).2
  · have h := Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds.hndlPrefixRedGuarded_chDone_congr
      S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ c => (⟨σ, c⟩ : Σ σ : Ty (atomicSig ℓ Pt),
        Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
          [σ, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt))))
    exact (Sigma.mk.inj_iff.mp h).2
  · have h := Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds.hndlPrefixRedGuarded_resume_congr
      S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ π c => (⟨⟨σ, π⟩, c⟩ : Σ p : Ty (atomicSig ℓ Pt) × Ty (atomicSig ℓ Pt),
        Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
          [p.1, p.2, .bool] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R p.1)))
    exact (Sigma.mk.inj_iff.mp h).2
  · have h := Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds.hndlPrefixRedGuarded_handlePost_congr
      S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ c => (⟨σ, c⟩ : Σ σ : Ty (atomicSig ℓ Pt),
        Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
          [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)))
    exact (Sigma.mk.inj_iff.mp h).2

private abbrev HndlPhase15Prop {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (E : ExtCode (atomicPureOps ℓ Pt))
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp.σ = PrefixExecSigmaTy S ℓ Pt) (hπ : Rp.π = .opt .nat) : Prop :=
  let hw0 := hwPos hWin
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let PausedT : (BhG S ℓ).Domain → Prop := fun t => ∃ sid, t = .inl (.inr (.startDR sid))
  let Reach1 : ℕ → Rp.σ.denote → Prop := fun m s =>
    hndlPrefixReach1 S ℓ qep n b qStart qs k m (cast (congrArg Ty.denote hσ) s)
  let ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop := fun t pv s =>
    hndlPrefixReachP S ℓ qep n b qStart qs t (cast (congrArg Ty.denote hπ) pv) (cast (congrArg Ty.denote hσ) s)
  let Reach2 : ℕ → Rp.σ.denote → Prop := fun m s =>
    hndlPrefixReach2 S ℓ qep n b qStart qs m (cast (congrArg Ty.denote hσ) s)
  let R0_c := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k
  let MO := hndlPrefixMO S ℓ MP qep b qStart qs k
  let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let P1 := fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
  ((∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.init (.cons () .nil)), Reach1 qTot z.2) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      (∀ r s', .inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
          (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → Reach1 m s') ∧
      (∀ ch pv s', .inr (ch, pv, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
          (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → ReachP t pv s')) ∧
    (∀ m s (bOut : Bool), m ≤ qTot → Reach1 m s →
      ∀ ch ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.chDone (.cons s (.cons bOut .nil))),
        Reach2 qTot s) ∧
    (∀ t pv s (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s →
      ∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot z.2) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m z.2)) ∧
  (compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.init (.cons () .nil) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ m s bOut, m ≤ qTot → Reach1 m s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.chDone (.cons s (.cons bOut .nil))) ∧
    (∀ t pv s (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO → ReachP t pv s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)))) ∧
  ((∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      ∀ ctx pv s', .inr (ctx, pv, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → PausedT t) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      ∀ r s', .inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t r) ∧ BhAnsWordWFSat w S ℓ t (Cd.rdec t r)) ∧
    (∀ t pv s (y : Bool), PausedT t → ReachP t pv s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))),
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧ BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1)) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time (Cd.qenc t, v.1) + 5) ≤ guardedTSO nIO) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ v ∈ support (simulateQ
          (Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest
            (spec := MPrimG ℓ Pt + SessG ℓ)
            (Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink.MPrimSessHonest ℓ) ∘ₛ eW.impl)
          (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)))),
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧ BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1))) ∧
  ((Rp.init.cost ≤ 7500 ∧ Rp.chDone.cost ≤ 20000 ∧ Rp.resume.cost ≤ 13000) ∧
    (exactX A E EC Rp.init (.cons () .nil) = 0) ∧
    (∀ s bOut, exactX A E EC Rp.chDone (.cons s (.cons bOut .nil)) ≤ 250000) ∧
    (∀ s pv y, exactX A E EC Rp.resume (.cons s (.cons pv (.cons y .nil))) = 0) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot → Reach1 (m + 1) s →
      exactX A E EC Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤ 22000 * MO + 486 * (nIO + 1)) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot → Reach2 (m + 1) s →
      exactX A E EC Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤ 22000 * MO + 486 * (nIO + 1)) ∧
    (∀ s sec, compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ 122 * 1690 ∧
      compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ 122 * 1690) ∧
    (∀ s sec, (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length ≤ nIO →
      exactX A E EC Rp.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * nIO + 10 * w + 1600000 ∧
      exactX A E EC Rp.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * nIO + 10 * w + 1600000) ∧
    (∀ t s, compQFit A
      (prefixNoSessQDom ℓ Pt MP w hw0) Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ t s, (BitCodec.encode t).length ≤ nIO →
      compQFit A
        (prefixStage2QDom ℓ Pt MP w nIO hw0) Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
    ((∀ ρ, IsQueryBoundP (Rp.init.eval ρ) P1 R0_c.init.cost) ∧
      (∀ ρ, IsQueryBoundP (Rp.chDone.eval ρ) P1 R0_c.chDone.cost) ∧
      (∀ ρ, IsQueryBoundP (Rp.resume.eval ρ) P1 R0_c.resume.cost) ∧
      (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
        IsQueryBoundP (Rp.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil)))
          P1 (if bhQueryKind t = 1 then min R0_c.handlePre.cost 1689 else R0_c.handlePre.cost)) ∧
      (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
        IsQueryBoundP (Rp.handlePost.eval (.cons s (.cons (Cd.qenc t) .nil)))
          P1 (if bhQueryKind t = 1 then min R0_c.handlePost.cost 1689 else R0_c.handlePost.cost))))

private theorem hndlRp_phase15_heq_loc {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (E : ExtCode (atomicPureOps ℓ Pt))
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (Rp' Rp_c : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ' : Rp'.σ = PrefixExecSigmaTy S ℓ Pt) (hπ' : Rp'.π = .opt .nat)
    (hσc : Rp_c.σ = PrefixExecSigmaTy S ℓ Pt) (hπc : Rp_c.π = .opt .nat)
    (hI : HEq Rp'.init Rp_c.init) (hP' : HEq Rp'.handlePre Rp_c.handlePre)
    (hC : HEq Rp'.chDone Rp_c.chDone) (hR : HEq Rp'.resume Rp_c.resume)
    (hO : HEq Rp'.handlePost Rp_c.handlePost)
    (hCl : HndlPhase15Prop S ℓ MP qep w n hWin b qStart qs k A E EC Rp_c hσc hπc) :
    (Rp'.init.cost = Rp_c.init.cost ∧ Rp'.handlePre.cost = Rp_c.handlePre.cost ∧
      Rp'.chDone.cost = Rp_c.chDone.cost ∧ Rp'.resume.cost = Rp_c.resume.cost ∧
      Rp'.handlePost.cost = Rp_c.handlePost.cost ∧
      compNodes Rp'.init = compNodes Rp_c.init ∧ compNodes Rp'.handlePre = compNodes Rp_c.handlePre ∧
      compNodes Rp'.chDone = compNodes Rp_c.chDone ∧ compNodes Rp'.resume = compNodes Rp_c.resume ∧
      compNodes Rp'.handlePost = compNodes Rp_c.handlePost) ∧
    HndlPhase15Prop S ℓ MP qep w n hWin b qStart qs k A E EC Rp' hσ' hπ' := by
  cases Rp'; cases Rp_c
  dsimp only at hσ' hπ' hσc hπc hI hP' hC hR hO hCl ⊢
  subst hσ'; subst hπ'; subst hσc; subst hπc
  have eI := eq_of_heq hI; subst eI
  have eP := eq_of_heq hP'; subst eP
  have eC := eq_of_heq hC; subst eC
  have eR := eq_of_heq hR; subst eR
  have eO := eq_of_heq hO; subst eO
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hCl⟩

private theorem hndlReach_combine_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp.σ = PrefixExecSigmaTy S ℓ Pt) (hπ : Rp.π = .opt .nat)
    (hReachT : Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose.GuardedPrefixReachTightOKFor
      S ℓ MP w (sessionIOBound ℓ qep n) hw0 A b qStart k (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (hσ ▸ Rp.init) (hσ ▸ hπ ▸ Rp.handlePre) (hσ ▸ hπ ▸ Rp.resume) (hσ ▸ Rp.handlePost))
    (hShort : Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys.PrefixRed2ShortKeysInvG
      S ℓ w b qStart A Rp hσ) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let PausedT : (BhG S ℓ).Domain → Prop := fun t => ∃ sid, t = .inl (.inr (.startDR sid))
    (∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.init (.cons () .nil)),
        hndlPrefixReach1 S ℓ qep n b qStart qs k qTot (cast (congrArg Ty.denote hσ) z.2)) ∧
      (∀ m t (s : Rp.σ.denote), (BitCodec.encode t).length ≤ nIO → m < qTot →
        hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) (cast (congrArg Ty.denote hσ) s) →
        (∀ r s', .inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
            (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
          hndlPrefixReach1 S ℓ qep n b qStart qs k m (cast (congrArg Ty.denote hσ) s')) ∧
        (∀ ch pv s', .inr (ch, pv, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
            (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
          hndlPrefixReachP S ℓ qep n b qStart qs t (cast (congrArg Ty.denote hπ) pv)
            (cast (congrArg Ty.denote hσ) s'))) ∧
      (∀ m (s : Rp.σ.denote) (bOut : Bool), m ≤ qTot →
        hndlPrefixReach1 S ℓ qep n b qStart qs k m (cast (congrArg Ty.denote hσ) s) →
        ∀ ch ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.chDone (.cons s (.cons bOut .nil))),
          hndlPrefixReach2 S ℓ qep n b qStart qs qTot (cast (congrArg Ty.denote hσ) s)) ∧
      (∀ t (pv : Rp.π.denote) (s : Rp.σ.denote) (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO →
        hndlPrefixReachP S ℓ qep n b qStart qs t (cast (congrArg Ty.denote hπ) pv)
          (cast (congrArg Ty.denote hσ) s) →
        ∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
          (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))),
          hndlPrefixReach2 S ℓ qep n b qStart qs qTot (cast (congrArg Ty.denote hσ) z.2)) ∧
      (∀ m t (s : Rp.σ.denote), (BitCodec.encode t).length ≤ nIO → m < qTot →
        hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) (cast (congrArg Ty.denote hσ) s) →
        ∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
          (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
          hndlPrefixReach2 S ℓ qep n b qStart qs m (cast (congrArg Ty.denote hσ) z.2)) := by
  cases Rp
  dsimp only at hσ hπ hReachT hShort ⊢
  subst hσ; subst hπ
  obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := hReachT
  obtain ⟨hS1, hS2, hS3, hS4⟩ := hShort
  refine ⟨fun z hz => ⟨hR1 z hz, hS1 z hz⟩,
    fun m t s ht hm h1 =>
      ⟨fun r s' hr => ⟨hR2 m s hm h1.1 t ht (.inl (r, s')) hr, hS2 s _ h1.2 (.inl (r, s')) hr⟩,
       fun ch pv s' hr => ⟨hR2 m s hm h1.1 t ht (.inr (ch, pv, s')) hr, hS2 s _ h1.2 (.inr (ch, pv, s')) hr⟩⟩,
    fun m s bOut hm h1 _ _ => ⟨hR3 m s hm h1.1, h1.2⟩,
    fun t pv s y hp ht hP1 z hz =>
      let ⟨sid, hsid⟩ := hp
      ⟨hR4 t pv s ⟨.startDR sid, hsid⟩ ht hP1.1 y z hz, hS3 s pv y hP1.2 z hz⟩,
    fun m t s ht hm h2 z hz => ⟨hR5 m s hm h2.1 t ht z hz, hS4 s _ h2.2 z hz⟩⟩

private theorem hndlFits_combine_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp.σ = PrefixExecSigmaTy S ℓ Pt) (hπ : Rp.π = .opt .nat)
    (hFitsT :
      let nIO := sessionIOBound ℓ qep n
      let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose.PrefixPhasesCompFitsWFor
        S ℓ w nIO hw0 MP A qTot
        (PrefixReach1Tight S ℓ nIO b qStart qTot k)
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose.PrefixReachPTightEx
          S ℓ nIO b qStart qTot)
        (PrefixReach2Tight S ℓ nIO b qStart qTot)
        (hσ ▸ Rp.init) (hσ ▸ hπ ▸ Rp.handlePre) (hσ ▸ Rp.chDone)
        (hσ ▸ hπ ▸ Rp.resume) (hσ ▸ Rp.handlePost) (hσ ▸ Rp.finish)) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let PausedT : (BhG S ℓ).Domain → Prop := fun t => ∃ sid, t = .inl (.inr (.startDR sid))
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.init (.cons () .nil) ∧
      (∀ m t (s : Rp.σ.denote), (BitCodec.encode t).length ≤ nIO → m < qTot →
        hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) (cast (congrArg Ty.denote hσ) s) →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ m (s : Rp.σ.denote) bOut, m ≤ qTot →
        hndlPrefixReach1 S ℓ qep n b qStart qs k m (cast (congrArg Ty.denote hσ) s) →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.chDone (.cons s (.cons bOut .nil))) ∧
      (∀ t (pv : Rp.π.denote) (s : Rp.σ.denote) (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO →
        hndlPrefixReachP S ℓ qep n b qStart qs t (cast (congrArg Ty.denote hπ) pv)
          (cast (congrArg Ty.denote hσ) s) →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ m t (s : Rp.σ.denote), (BitCodec.encode t).length ≤ nIO → m < qTot →
        hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) (cast (congrArg Ty.denote hσ) s) →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))) := by
  cases Rp
  dsimp only at hσ hπ hFitsT ⊢
  subst hσ; subst hπ
  exact
    ⟨hFitsT.1,
     fun m t s ht hm h1 => hFitsT.2.1 m t s ht hm h1.1,
     fun m s bOut hm h1 => hFitsT.2.2.1 m s bOut hm h1.1,
     fun t pv s y _ _ hP1 => hFitsT.2.2.2.1 pv s y ⟨⟨⟨t, hP1.1.1.1⟩, hP1.1.1.2⟩, hP1.1.2⟩,
     fun m t s ht hm h2 => hFitsT.2.2.2.2.1 m t s ht hm h2.1⟩

private theorem hndlResInv_apply_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp.σ = PrefixExecSigmaTy S ℓ Pt) (hπ : Rp.π = .opt .nat)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hResInv :
      let nIO := sessionIOBound ℓ qep n
      let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit.PrefixResumeInvOKFor
        S ℓ MP w nIO (hwPos hWin) b qStart qTot
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem.PrefixCanonicalInv S ℓ b qStart)
        (hσ ▸ hπ ▸ Rp.resume)) :
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let PausedT : (BhG S ℓ).Domain → Prop := fun t => ∃ sid, t = .inl (.inr (.startDR sid))
    ∀ (t : (BhG S ℓ).Domain) (pv : Rp.π.denote) (s : Rp.σ.denote) (y : Bool),
      PausedT t →
      hndlPrefixReachP S ℓ qep n b qStart qs t (cast (congrArg Ty.denote hπ) pv)
        (cast (congrArg Ty.denote hσ) s) →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
        (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))),
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧
          BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1) := by
  have huW :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK.two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK
      hWin hW
  cases Rp
  dsimp only at hσ hπ hResInv ⊢
  subst hσ; subst hπ
  intro t pv s y _ hP1 v hv
  exact Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK.bhAns_of_prefixHandleAnsPost
    S ℓ w (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) hWin
    (by clear * - huW; omega) t v.1
    (hResInv A t pv s y hP1.1.1 v hv).2

private theorem hndlPostHon_apply_loc {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp.σ = PrefixExecSigmaTy S ℓ Pt) (hπ : Rp.π = .opt .nat)
    (hPostHon :
      let nIO := sessionIOBound ℓ qep n
      let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      ∀ m (s : (PrefixExecSigmaTy S ℓ Pt).denote) t,
        m < qTot →
        Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat.PrefixReach2Inv
          S ℓ nIO b qStart qTot
          (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem.PrefixCanonicalInv S ℓ b qStart)
          (m + 1) s →
        (BitCodec.encode t).length ≤ nIO →
        ∀ rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
          (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem.prefixHonestAnsPred
            ℓ Pt MP w (hwPos hWin))
          (wireEval (hσ ▸ Rp.handlePost) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
          ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
              ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1) ∧
            BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1)) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w (hwPos hWin))
    ∀ m t (s : Rp.σ.denote), (BitCodec.encode t).length ≤ nIO → m < qTot →
      hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) (cast (congrArg Ty.denote hσ) s) →
      ∀ v ∈ support (simulateQ
          (Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest
            (spec := MPrimG ℓ Pt + SessG ℓ)
            (Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink.MPrimSessHonest ℓ) ∘ₛ eW.impl)
          (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)))),
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧
          BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1) := by
  cases Rp
  dsimp only at hσ hπ hPostHon ⊢
  subst hσ; subst hπ
  intro m t s ht hm h2 v hv
  exact hPostHon m s t hm h2.1.1 ht v
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem.mem_gsupp_prefixHonestAnsPred_of_support_restrictHonest
      ℓ Pt MP w (hwPos hWin) _ hv)

private theorem hndlPrePause_apply_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp.σ = PrefixExecSigmaTy S ℓ Pt) (hπ : Rp.π = .opt .nat)
    (hReachT : Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose.GuardedPrefixReachTightOKFor
      S ℓ MP w (sessionIOBound ℓ qep n) hw0 A b qStart k (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (hσ ▸ Rp.init) (hσ ▸ hπ ▸ Rp.handlePre) (hσ ▸ hπ ▸ Rp.resume) (hσ ▸ Rp.handlePost)) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ m t (s : Rp.σ.denote), (BitCodec.encode t).length ≤ nIO → m < qTot →
      hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) (cast (congrArg Ty.denote hσ) s) →
      ∀ ctx pv s', .inr (ctx, pv, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
      ∃ sid, t = .inl (.inr (.startDR sid)) := by
  cases Rp
  dsimp only at hσ hπ hReachT ⊢
  subst hσ; subst hπ
  intro m t s ht hm h1 ctx pv s' hInr
  rcases ((Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit.prefixReachP_iff
    S ℓ (sessionIOBound ℓ qep n) b qStart (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) t pv s').1
    (hReachT.2.1 m s hm h1.1 t ht (.inr (ctx, pv, s')) hInr).1.1).2.1 with ⟨ctl, hctl⟩
  cases ctl with
  | startDR sid => exact ⟨sid, hctl⟩

private theorem hndlICR_exactX_guard_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (E : ExtCode (atomicPureOps ℓ Pt))
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0))
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hXI : exactX A E EC Rp.init (.cons () .nil) = 0)
    (hXC : ∀ s bOut, exactX A E EC Rp.chDone (.cons s (.cons bOut .nil)) ≤ 250000)
    (hXR : ∀ s pv y, exactX A E EC Rp.resume (.cons s (.cons pv (.cons y .nil))) = 0) :
    let RpG := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.guardPurePrefixRed2 S ℓ w Rp
    exactX A E EC RpG.init (.cons () .nil) = 0 ∧
      (∀ s bOut, exactX A E EC RpG.chDone (.cons s (.cons bOut .nil)) ≤ 250000) ∧
      (∀ s pv y, exactX A E EC RpG.resume (.cons s (.cons pv (.cons y .nil))) = 0) :=
  ⟨hXI, hXC, hXR⟩

set_option maxHeartbeats 800000 in
private theorem hndlRp_phase15_classical_loc {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let hw0 := hwPos hWin
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin))
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    HndlPhase15Prop S ℓ MP qep w n hWin b qStart qs k qcs.A E EC
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) rfl rfl := by
  let hw0 := hwPos hWin
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  let H := prefixHeadroom_of_hyps S ℓ qep w n hS hWin b qStart qs hPtW hW
  have hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ nIO :=
    le_trans (by omega : 18 * ℓ + 2 ^ 26 ≤ 18 * ℓ + 2 ^ 28 + 2 ^ 23) H.hnIO_18
  have hu144 : 2 * qTot + 2 ≤ 2 ^ 144 :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem.two_prefixQTot_add_two_le_144
      S ℓ qep w n b qStart qs hWin hW
  have hqStart_le :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed.qStart_le_two_pow_32_add_prefixQTot_succ
      b qStart qs
  have hMPrimA :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem.mprimGuardOn_prefixLiftAnsPred
      ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO
  have huW :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK.two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK
      hWin hW
  have hReachT :=
    (prefixReachTight_reach_ok S ℓ MP qep w n nIO hS hWin b qStart qs k hPtW hW hℓ
      hcap8ℓ H.hnIO_fit (A := qcs.A) (fun _ _ _ _ h => h)).1
  have hShort :=
    haltedPurePrefixRed2Guarded_phases_pres_shortKeys S ℓ MP qep w hw0 b qStart qDR qInst k qcs.A
  have hFitsT := tight_bundle_qcs S ℓ MP qep w n hS hWin hLaw hPtW hP hSpqr b qStart qs k hW hℓ
  have hPreAns :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem.guardedPreAns_closed
      S ℓ MP qep w nIO hWin hMPrimA b qStart qDR qInst k qTot (by clear * - hu144; omega)
  have hResInv :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit.guarded_resume_reach2_and_ansPost_with_inv
      S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot hqStart_le
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem.drvFlipPres_canonicalInv S ℓ b qStart)
  have hPostSer := @guarded_handlePost_ser_time_le Pt _ _ _ S ℓ MP qep w n hWin b qStart qs k hW
  have hPostHon :=
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem.prefixAnsOKWithInv_and_ex_honest
      S ℓ MP qep w n hWin b qStart qs k hW).1.2.2
  have hICR := haltedPurePrefixRed2Guarded_init_cd_res_cost_le S ℓ MP qep w hw0 b qStart qDR qInst k
  have hXI0 := prefix_XI_eq_zero S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qDR qInst k
  have hXC := prefix_XC_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qDR qInst k
  have hXR0 := prefix_XR_eq_zero S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qDR qInst k
  have hPreX := guarded_XS1_online_trackA_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k hW
  have hPostX := guarded_XS2_online_trackA_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k hW
  have hRoC := guarded_roQuery_compCostAtL_le S ℓ MP qep w hw0 b qStart qDR qInst k
  have hRoX := guarded_XS1_XS2_roQuery_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qDR qInst k
  have hQF1 :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit.haltedPrefixGuarded_stage1_compQFit
      S ℓ MP qep w hWin b qStart qDR qInst k qcs.A
  have hQF2 :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit.haltedPrefixGuarded_stage2_compQFit
      S ℓ MP qep w n hWin b qStart qDR qInst k qcs.A
  have hQB := haltedPurePrefixRed2Guarded_phase_mprimQB_loc S ℓ MP qep w hw0 b qStart qs
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
    rfl
  refine ⟨hndlReach_combine_loc S ℓ MP qep w n hw0 b qStart qs k qcs.A
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) rfl rfl hReachT hShort,
    hndlFits_combine_loc S ℓ MP qep w n hw0 b qStart qs k qcs.A
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) rfl rfl hFitsT,
    ?_, ?_⟩
  · exact ⟨hndlPrePause_apply_loc S ℓ MP qep w n hw0 b qStart qs k qcs.A
        (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) rfl rfl hReachT,
      fun m t s ht hm h1 r s' hr =>
        Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK.bhAns_of_prefixHandleAnsPost
          S ℓ w (qTot - m) hWin (by clear * - huW; omega) t r
          (hPreAns m s t hm h1.1.1 ht (.inl (r, s')) hr (r, s') rfl),
      hndlResInv_apply_loc S ℓ MP qep w n hWin b qStart qs qcs.A
        (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) rfl rfl hW hResInv,
      fun m t s ht hm h2 v hv => hPostSer hm h2.1.1 ht v hv,
      hndlPostHon_apply_loc S ℓ MP qep w n hWin b qStart qs
        (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) rfl rfl hPostHon⟩
  · obtain ⟨hXI0', hXC', hXR0'⟩ := hndlICR_exactX_guard_loc S ℓ MP w hw0 qcs.A
      (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc)
      (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)
      hXI0 hXC hXR0
    exact
      ⟨hICR, hXI0', hXC', hXR0',
       fun m t s ht hk0 hm h1 => hPreX m t s ht hk0 hm ⟨h1.1.1.1, ⟨h1.1.1.2.1, h1.2.2⟩, h1.1.1.2.2⟩,
       fun m t s ht hk0 hm h2 => hPostX m t s ht hk0 hm ⟨h2.1.1.1, ⟨h2.1.1.2, h2.2.2⟩⟩,
       hRoC,
       fun s sec hlen =>
         ⟨(hRoX s sec).1.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 98 hlen) _) _),
          (hRoX s sec).2.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 98 hlen) _) _)⟩,
       hQF1.2.1, hQF2.2.1, hQB⟩

private theorem hndlRp_phase15_transport_loc {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (E : ExtCode (atomicPureOps ℓ Pt)) (hE : E = compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (hEC : EC = concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc)
    (Rp' Rp_c : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ' : Rp'.σ = PrefixExecSigmaTy S ℓ Pt) (hπ' : Rp'.π = .opt .nat)
    (hσc : Rp_c.σ = PrefixExecSigmaTy S ℓ Pt) (hπc : Rp_c.π = .opt .nat)
    (hI : HEq Rp'.init Rp_c.init) (hP' : HEq Rp'.handlePre Rp_c.handlePre)
    (hC : HEq Rp'.chDone Rp_c.chDone) (hR : HEq Rp'.resume Rp_c.resume)
    (hO : HEq Rp'.handlePost Rp_c.handlePost)
    (hRpcEq : Rp_c = haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    (Rp'.init.cost = Rp_c.init.cost ∧ Rp'.handlePre.cost = Rp_c.handlePre.cost ∧
      Rp'.chDone.cost = Rp_c.chDone.cost ∧ Rp'.resume.cost = Rp_c.resume.cost ∧
      Rp'.handlePost.cost = Rp_c.handlePost.cost ∧
      compNodes Rp'.init = compNodes Rp_c.init ∧ compNodes Rp'.handlePre = compNodes Rp_c.handlePre ∧
      compNodes Rp'.chDone = compNodes Rp_c.chDone ∧ compNodes Rp'.resume = compNodes Rp_c.resume ∧
      compNodes Rp'.handlePost = compNodes Rp_c.handlePost) ∧
    HndlPhase15Prop S ℓ MP qep w n hWin b qStart qs k qcs.A E EC Rp' hσ' hπ' := by
  have hCl : HndlPhase15Prop S ℓ MP qep w n hWin b qStart qs k
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A E EC Rp_c hσc hπc := by
    subst hE; subst hEC; subst hRpcEq
    exact hndlRp_phase15_classical_loc S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k hW
  exact hndlRp_phase15_heq_loc S ℓ MP qep w n hWin b qStart qs k _ E EC Rp' Rp_c
    hσ' hπ' hσc hπc hI hP' hC hR hO hCl

end LocalHelpers

/-! ## §3. Exported Transparent `HndlPrefixCompiledPack` & Closed Assembly -/

/-- Complete transparent compilation & execution certificate for `hndlPrefixTransducer` (`R_h`),
exposing every phase's `RAMPhaseHaltsStepAt`, `RAMPhaseMPrimCountAt`, `RAMPhaseMPrimWordsAt`,
`RAMPhaseCanonQueriesWhere` (with `flatPrefixQBufOK2NoCorr` on `handlePostP` for non-`SM.corr`
queries), and `DesSerOK` / `DesSerOKG` over the transparent `(FB, HB, Δ, Inv1, InvP, Inv2, Reach1,
ReachP, Reach2)` invariants, ready for `HndlPrefixWrap`. -/
structure HndlPrefixCompiledPack {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : Type where
  S_R : ℕ
  T_unif : ℕ
  T_split : ℕ
  W_R_exec : ℕ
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
  hSR_le :
    let nIO := sessionIOBound ℓ qep n
    S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
  hFitsSR : Fits w S_R
  hHB_le : compNatHB (sessionIOBound ℓ qep n) ≤ S_R
  hDelta_ge : 120 * sessionIOBound ℓ qep n + 10000000 ≤
    hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k
  hHmax_le :
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let nIO := sessionIOBound ℓ qep n
    Hmax (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
      (qTot + qTot + 1) + 60 * nIO + 10000000 ≤ S_R
  hFuelA1_ge :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    120 * sessionIOBound ℓ qep n + 10000000 ≤
      stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game (.inl (.inl .revealDhSecrets))
  hFuelA2_ge :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    120 * sessionIOBound ℓ qep n + 10000000 ≤
      stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game (.inl (.inl .revealDhSecrets))
  hStatic :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let Rw0 := wrapHaltCap2 ℓ R
    R.r ≤ 252 ∧ Rw0.r ≤ 256 ∧ R.descBits ≤ 240000000 ∧
    relocTransducer2BitsTight Rw0 ≤ 1400000000 ∧
    Rw0.initP.length + Rw0.handlePreP.length + Rw0.chDoneP.length +
      Rw0.resumeP.length + Rw0.handlePostP.length + Rw0.finishP.length ≤ 2320000
  hTotTime :
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    RAMTwoStageTotalTime R qTot T_unif
  hKB2 :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    RAMKindBudget2 R w (sessionIOBound ℓ qep n) 2 (bhKindCounts b qStart qDR) T_split
  hSplitSlack :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let nIO := sessionIOBound ℓ qep n
    2 * T_split + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min
  hQSum :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    (qI + qTot * max (qPreM 0) (qPreM 1) + max qC (qR + qTot * max (qPostM 0) (qPostM 1)) + qF ≤ 2 * c_min) ∨
    (qI + counts 0 * max (qPreM 0) (qPostM 0) + counts 1 * max (qPreM 1) (qPostM 1) + max qC qR + qF ≤ 2 * c_min)
  hWSum :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let counts := bhKindCounts b qStart qDR
    wI + counts 0 * max (wPreM 0) (wPostM 0) + counts 1 * max (wPreM 1) (wPostM 1) + max wC wR + wF ≤ W_R_exec
  hInit :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    (∃ Q ≤ R.tInit, RAMPhaseHaltsStepAt W w R.initP R.tInit Q S_R ansW memOK
      (fun _ snap₀ => ∃ s₀,
        hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k qTot snap₀ s₀ ∧
        hndlPrefixReach1 S ℓ qep n b qStart qs k qTot s₀)
      (RAMSnapshot.empty R.r) []) ∧
    RAMPhaseMPrimCountAt W w R.initP R.tInit qI ansW (RAMSnapshot.empty R.r) [] ∧
    RAMPhaseMPrimWordsAt W w R.initP R.tInit wI ansW (RAMSnapshot.empty R.r) [] ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.initP R.tInit ansW
      (RAMSnapshot.empty R.r) []
  hPre :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote)
      (gq : (BhG S ℓ).Domain),
      m < qTot →
      hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) s →
      memOK snap.touched →
      (BitCodec.encode gq).length ≤ nIO →
      let ki := bhQueryKind gq
      let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
      (∃ Q ≤ tPre, RAMPhaseHaltsStepAt W w R.handlePreP tPre Q S_R ansW memOK
        (fun outBits snap' =>
          match outBits with
          | true :: chBits =>
              (∃ sid, gq = .inl (.inr (.startDR sid))) ∧
              chBits.length = 768 ∧
              (∃ ctx remC, (prefixWire S ℓ Pt).cCh.decode chBits = some (ctx, remC)) ∧
              ∃ pv s',
                hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k gq snap' pv s' ∧
                hndlPrefixReachP S ℓ qep n b qStart qs gq pv s'
          | false :: respBits =>
              respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
              (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) gq ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
                BhAnsWordWFSat w S ℓ gq ((prefixWire S ℓ Pt).game.decR gq respBits)) ∧
              ∃ s',
                hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m snap' s' ∧
                hndlPrefixReach1 S ℓ qep n b qStart qs k m s'
          | [] => True)
        snap (BitCodec.encode gq)) ∧
      RAMPhaseMPrimCountAt W w R.handlePreP tPre (qPreM ki) ansW snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt W w R.handlePreP tPre (wPreM ki) ansW snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.handlePreP tPre ansW
        snap (BitCodec.encode gq)
  hCD :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut : Bool),
      m ≤ qTot →
      hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m snap s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k m s →
      memOK snap.touched →
      (∃ Q ≤ R.tCD, RAMPhaseHaltsStepAt W w R.chDoneP R.tCD Q S_R ansW memOK
        (fun chBits snap' =>
          (∃ ctx remC, (prefixWire S ℓ Pt).cCh.decode chBits = some (ctx, remC)) ∧
          ∃ s₂,
            hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k qTot snap' s₂ ∧
            hndlPrefixReach2 S ℓ qep n b qStart qs qTot s₂)
        snap [bOut]) ∧
      RAMPhaseMPrimCountAt W w R.chDoneP R.tCD qC ansW snap [bOut] ∧
      RAMPhaseMPrimWordsAt W w R.chDoneP R.tCD wC ansW snap [bOut] ∧
      RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.chDoneP R.tCD ansW snap [bOut]
  hRes :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ (gq : (BhG S ℓ).Domain) (snap : RAMSnapshot R.r) (pv : (Ty.opt (S := atomicSig ℓ Pt) .nat).denote)
      (s : (PrefixExecSigmaTy S ℓ Pt).denote) (x₂ : Bool),
      (∃ sid, gq = .inl (.inr (.startDR sid))) →
      (BitCodec.encode gq).length ≤ nIO →
      hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k gq snap pv s →
      hndlPrefixReachP S ℓ qep n b qStart qs gq pv s →
      memOK snap.touched →
      (∃ Q ≤ R.tRes, RAMPhaseHaltsStepAt W w R.resumeP R.tRes Q S_R ansW memOK
        (fun respBits snap₁ =>
          respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
          (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) gq ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
            BhAnsWordWFSat w S ℓ gq ((prefixWire S ℓ Pt).game.decR gq respBits)) ∧
          ∃ s₂,
            hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k qTot snap₁ s₂ ∧
            hndlPrefixReach2 S ℓ qep n b qStart qs qTot s₂)
        snap [x₂]) ∧
      RAMPhaseMPrimCountAt W w R.resumeP R.tRes qR ansW snap [x₂] ∧
      RAMPhaseMPrimWordsAt W w R.resumeP R.tRes wR ansW snap [x₂] ∧
      RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.resumeP R.tRes ansW snap [x₂]
  hPost :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote)
      (gq : (BhG S ℓ).Domain),
      m < qTot →
      hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s →
      hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s →
      memOK snap.touched →
      (BitCodec.encode gq).length ≤ nIO →
      let ki := bhQueryKind gq
      let tPost := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
      (∃ Q ≤ tPost, RAMPhaseHaltsStepAt W w R.handlePostP tPost Q S_R ansW memOK
        (fun respBits snap' =>
          respBits = [] ∨
            (respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
              (isBhDlOrIj gq → respBits.length ≤ 8 * ℓ + 1024) ∧
              ∃ s',
                hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m snap' s' ∧
                hndlPrefixReach2 S ℓ qep n b qStart qs m s'))
        snap (BitCodec.encode gq)) ∧
      RAMPhaseMPrimCountAt W w R.handlePostP tPost (qPostM ki) ansW snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt W w R.handlePostP tPost (wPostM ki) ansW snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) R.handlePostP tPost ansW
        snap (BitCodec.encode gq)
  hPostHonAns :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w (hwPos hWin))
    ∀ (m : ℕ) (t : (BhG S ℓ).Domain) (s : (PrefixExecSigmaTy S ℓ Pt).denote),
      (BitCodec.encode t).length ≤ nIO → m < qTot →
      hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s →
      ∀ v ∈ support (simulateQ
          (Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest
            (spec := MPrimG ℓ Pt + SessG ℓ)
            (Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink.MPrimSessHonest ℓ) ∘ₛ eW.impl)
          (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)))),
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧
          BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1)
  hFin :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut x₂ : Bool),
      m ≤ qTot →
      hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m snap s →
      hndlPrefixReach2 S ℓ qep n b qStart qs m s →
      memOK snap.touched →
      (∃ Q ≤ R.tFin, RAMPhaseHaltsStepAt W w R.finishP R.tFin Q S_R ansW memOK
        (fun _ _ => True) snap [bOut, x₂]) ∧
      RAMPhaseMPrimCountAt W w R.finishP R.tFin qF ansW snap [bOut, x₂] ∧
      RAMPhaseMPrimWordsAt W w R.finishP R.tFin wF ansW snap [bOut, x₂] ∧
      RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.finishP R.tFin ansW
        snap [bOut, x₂]
  hReach :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach1 := hndlPrefixReach1 S ℓ qep n b qStart qs k
    let ReachP := hndlPrefixReachP S ℓ qep n b qStart qs
    let Reach2 := hndlPrefixReach2 S ℓ qep n b qStart qs
    (∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A (wireEval Rp'.init (.cons () .nil)),
      Reach1 qTot z.2) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      (∀ r s', .inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
          (wireEval Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → Reach1 m s') ∧
      (∀ ch pv s', .inr (ch, pv, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
          (wireEval Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → ReachP t pv s')) ∧
    (∀ m s (bOut : Bool), m ≤ qTot → Reach1 m s →
      ∀ ch ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
        (wireEval Rp'.chDone (.cons s (.cons bOut .nil))), Reach2 qTot s) ∧
    (∀ t pv s (y : Bool), (∃ sid, t = .inl (.inr (.startDR sid))) →
      (BitCodec.encode t).length ≤ nIO → ReachP t pv s →
      ∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
        (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot z.2) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
        (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m z.2)
  hCoupInit :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    Computational.Proofs.WordRAM.Compile.Transducer.PhaseOK w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _) qcs.A R.initP R.tInit (RAMSnapshot.empty numRegs)
      (ws.cIn₁.encode ()) Rp'.init (.cons () .nil) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧
        hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k qTot p.2 q.2)
  hCoupPre :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ (m : ℕ) (t : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs)
      (s : (PrefixExecSigmaTy S ℓ Pt).denote),
      (BitCodec.encode t).length ≤ nIO → m < qTot →
      hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game t) snap (ws.game.encQ t)
        Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
        (PreRelCanon Rp' t ws.game ws.cCh (fun t' => ∃ sid, t' = .inl (.inr (.startDR sid)))
          (fun t' a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t' a ∧ BhAnsWordWFSat w S ℓ t' a)
          (hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m)
          (hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k t))
  hCoupCD :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    ∀ (m : ℕ) (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut : Bool),
      m ≤ qTot →
      hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m snap s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k m s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A R.chDoneP R.tCD snap (ws.cAOut.encode bOut)
        Rp'.chDone (.cons s (.cons bOut .nil)) id
        (fun p ch => ws.cCh.decodeOut p.1 = ch ∧
          hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k qTot p.2 s)
  hCoupRes :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ (snap : RAMSnapshot numRegs) (pv : (Ty.opt (S := atomicSig ℓ Pt) .nat).denote)
      (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain) (y : Bool),
      (∃ sid, t = .inl (.inr (.startDR sid))) → (BitCodec.encode t).length ≤ nIO →
      hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k t snap pv s →
      hndlPrefixReachP S ℓ qep n b qStart qs t pv s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A R.resumeP R.tRes snap (ws.cIn₂.encode y)
        Rp'.resume (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧ ws.game.decR t p.1 = q.1 ∧
          (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t q.1 ∧ BhAnsWordWFSat w S ℓ t q.1) ∧
          hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k qTot p.2 q.2)
  hCoupPost :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ (m : ℕ) (t : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs)
      (s : (PrefixExecSigmaTy S ℓ Pt).denote),
      (BitCodec.encode t).length ≤ nIO → m < qTot →
      hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s →
      hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game t) snap (ws.game.encQ t)
        Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧ ws.game.decR t p.1 = q.1 ∧
          hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m p.2 q.2)
  hCoupFin :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    ∀ (m : ℕ) (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut y : Bool),
      m ≤ qTot →
      hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m snap s →
      hndlPrefixReach2 S ℓ qep n b qStart qs m s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A R.finishP R.tFin snap
        (ws.cAOut.encode bOut ++ ws.cIn₂.encode y)
        Rp'.finish (.cons s (.cons bOut (.cons y .nil))) id
        (fun p o => ws.cOut.decodeOut p.1 = o)

/-! ### Phase `DesSerOK` / `DesSerOKG` & Full Assembly -/

private theorem compilePhase_compPreSaveQPC_congr {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    (hw4 : 4 ≤ w) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB room xMax lB tD₁ tD₂ tS dst : ℕ) (c : Comp O I Γ u) :
    compilePhase w E EC (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD₁ tS dst) c =
    compilePhase w E EC (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD₂ tS dst) c := rfl

private theorem compilePhase_compHandlePC_congr {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    (hw4 : 4 ≤ w) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB room xMax lB tD₁ tD₂ tS dst : ℕ) (c : Comp O I Γ u) :
    compilePhase w E EC (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD₁ tS dst) c =
    compilePhase w E EC (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD₂ tS dst) c := rfl

private theorem hndl_arith_hsum_loc : ∀ x, 2 ^ 28 ≤ x →
    8 * (x + 1) + (2 * x + 30000) ≤ 11 * (x + 1) := fun x hx => by
  have h1 : 30000 ≤ x + 1 := le_trans (by decide : 30000 ≤ 2 ^ 28) (hx.trans (Nat.le_succ x))
  have h2 : 8 * (x + 1) + (2 * x + 30000) ≤ 8 * (x + 1) + (2 * (x + 1) + (x + 1)) :=
    Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_succ x)) h1) _
  exact h2.trans (by rw [show 8 * (x + 1) + (2 * (x + 1) + (x + 1)) = 11 * (x + 1) by ring])

private theorem hndl_arith_hTD_loc : ∀ x y, y ≤ 192 → 2 ^ 28 ≤ x →
    (215 * x + y + 2200) + 486 * (x + 1) + 1000000 ≤ 702 * (x + 1) := fun x y hy hx => by
  have h1 : y + 2200 + 1000000 ≤ x + 1 :=
    (Nat.add_le_add_right (Nat.add_le_add_right hy 2200) 1000000).trans
      ((by decide : 192 + 2200 + 1000000 ≤ 2 ^ 28).trans (hx.trans (Nat.le_succ x)))
  have h2 : (215 * x + y + 2200) + 486 * (x + 1) + 1000000 =
      215 * x + 486 * (x + 1) + (y + 2200 + 1000000) := by ring
  rw [h2]
  have h3 : 215 * x + 486 * (x + 1) + (y + 2200 + 1000000) ≤
      215 * (x + 1) + 486 * (x + 1) + (x + 1) :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 215 (Nat.le_succ x)) _) h1
  exact h3.trans (by rw [show 215 * (x + 1) + 486 * (x + 1) + (x + 1) = 702 * (x + 1) by ring])

set_option maxHeartbeats 600000 in
private theorem hndlPrefix_budgets_loc {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (hLam : MP.sp.lam = 0)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {k : ℕ} (hk : k < qStart)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w) (hTwoEq : twoOps = compTwoOpsInst ℓ Pt w hWin)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hQcsEq : qcs = prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (hRpEq : Rp' = hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (hEqCN :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let Rp_c := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
      Rp'.init.cost = Rp_c.init.cost ∧ Rp'.handlePre.cost = Rp_c.handlePre.cost ∧
      Rp'.chDone.cost = Rp_c.chDone.cost ∧ Rp'.resume.cost = Rp_c.resume.cost ∧
      Rp'.handlePost.cost = Rp_c.handlePost.cost ∧
      compNodes Rp'.init = compNodes Rp_c.init ∧ compNodes Rp'.handlePre = compNodes Rp_c.handlePre ∧
      compNodes Rp'.chDone = compNodes Rp_c.chDone ∧ compNodes Rp'.resume = compNodes Rp_c.resume ∧
      compNodes Rp'.handlePost = compNodes Rp_c.handlePost)
    (hCdCost : Rp'.chDone.cost ≤ 20000) :
    let hw0 : 0 < w := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let c_K := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let R0_c := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let xPO := hndlPrefixXPO S ℓ MP qep n b qStart qs k
    let xF := hndlPrefixXF S ℓ qep b qStart qs
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let rc := guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xPO xPO xF
    let a₁ := phaseFuel 35 rc.pre Rp'.handlePre
    let a₂ := phaseFuel 35 rc.post Rp'.handlePost
    let b₁ := rc.pre.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.pre.tSuf + 1
    let b₂ := rc.post.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.post.tSuf + 1
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    let ws := prefixWire S ℓ Pt
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    let T_unif := 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    let T_split := 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    let W_R_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
      3906 + xF / 64
    let FB := compNatFB nIO
    let HB := compNatHB nIO
    let Δ := bhQueryTightTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
    let Δ_tch := bhQueryTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
    let qPreK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp'.handlePre.cost else min Rp'.handlePre.cost (122 * 1690)
    let qPostK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp'.handlePost.cost else min Rp'.handlePost.cost (122 * 1690)
    let qPreM : Fin 2 → ℕ := fun ki =>
      if ki.val = 0 then R0_c.handlePre.cost else min R0_c.handlePre.cost 1689
    let qPostM : Fin 2 → ℕ := fun ki =>
      if ki.val = 0 then R0_c.handlePost.cost else min R0_c.handlePost.cost 1689
    let wPreM : Fin 2 → ℕ := fun ki =>
      if ki.val = 0 then xPO / 64 else (98 * nIO + 10 * w + 1600000) / 64
    (R.r ≤ 252 ∧ (wrapHaltCap2 ℓ R).r ≤ 256 ∧ R.descBits ≤ 240000000 ∧
      relocTransducer2BitsTight (wrapHaltCap2 ℓ R) ≤ 1400000000 ∧
      (wrapHaltCap2 ℓ R).initP.length + (wrapHaltCap2 ℓ R).handlePreP.length +
        (wrapHaltCap2 ℓ R).chDoneP.length + (wrapHaltCap2 ℓ R).resumeP.length +
        (wrapHaltCap2 ℓ R).handlePostP.length + (wrapHaltCap2 ℓ R).finishP.length ≤ 2320000) ∧
    (Fits w nIO ∧ Fits w S_R ∧ HB ≤ S_R) ∧
    (compReq E EC Rp'.init ≤ rc.init.room ∧ compReq E EC Rp'.handlePre ≤ rc.pre.room ∧
      compReq E EC Rp'.chDone ≤ rc.cd.room ∧ compReq E EC Rp'.resume ≤ rc.res.room ∧
      compReq E EC Rp'.handlePost ≤ rc.post.room ∧ compReq E EC Rp'.finish ≤ rc.fin.room) ∧
    (LayoutOK FB HB 3 (compReq E EC Rp'.init) ∧ LayoutOK FB HB 3 (compReq E EC Rp'.handlePre) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.chDone) ∧ LayoutOK FB HB 4 (compReq E EC Rp'.resume) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.handlePost) ∧ LayoutOK FB HB 3 (compReq E EC Rp'.finish)) ∧
    RAMTwoStageTotalTime R qTot T_unif ∧
    RAMKindBudget2 R w nIO 2 counts T_split ∧
    (2 * T_split + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min) ∧
    (Δ ≤ Δ_tch ∧ 120 * nIO + 10000000 ≤ Δ ∧
      120 * nIO + 10000000 ≤ stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)) ∧
      120 * nIO + 10000000 ≤ stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets))) ∧
    ((Hmax HB Δ_tch (2 * qTot + 1) +
        max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) ≤ S_R ∧
      Hmax HB Δ (2 * qTot + 1) + (compNatTDF w + 35 * Rp'.finish.cost + xF + compNatTSF + 1) ≤ S_R) ∧
      Hmax HB Δ (qTot + qTot + 1) + 60 * nIO + 10000000 ≤ S_R) ∧
    (((R0_c.init.cost + qTot * max (qPreM 0) (qPreM 1) +
        max R0_c.chDone.cost (R0_c.resume.cost + qTot * max (qPostM 0) (qPostM 1)) + R0_c.finish.cost ≤ 2 * c_min) ∨
      (R0_c.init.cost + counts 0 * max (qPreM 0) (qPostM 0) +
        counts 1 * max (qPreM 1) (qPostM 1) + max R0_c.chDone.cost R0_c.resume.cost + R0_c.finish.cost ≤ 2 * c_min)) ∧
      0 + counts 0 * max (wPreM 0) (wPreM 0) + counts 1 * max (wPreM 1) (wPreM 1) +
        max 3906 0 + xF / 64 ≤ W_R_exec) ∧
    (Rp'.init.cost ≤ R.tInit ∧ (∀ gq, qPreK (bhQueryKind gq) ≤ stepFuel w R.tPre R.tPreK ws.game gq) ∧
      Rp'.chDone.cost ≤ R.tCD ∧ Rp'.resume.cost ≤ R.tRes ∧
      (∀ gq, qPostK (bhQueryKind gq) ≤ stepFuel w R.tPost R.tPostK ws.game gq) ∧
      Rp'.finish.cost ≤ R.tFin) := by
  let hw0 : 0 < w := hwPos hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let counts := bhKindCounts b qStart qDR
  let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let c_K := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  let c_min := modelStepCostMin S ℓ qep b qStart qs
  let Rp'_c := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
  have hEqCN' : Rp'.init.cost = Rp'_c.init.cost ∧ Rp'.handlePre.cost = Rp'_c.handlePre.cost ∧
      Rp'.chDone.cost = Rp'_c.chDone.cost ∧ Rp'.resume.cost = Rp'_c.resume.cost ∧
      Rp'.handlePost.cost = Rp'_c.handlePost.cost ∧
      compNodes Rp'.init = compNodes Rp'_c.init ∧ compNodes Rp'.handlePre = compNodes Rp'_c.handlePre ∧
      compNodes Rp'.chDone = compNodes Rp'_c.chDone ∧ compNodes Rp'.resume = compNodes Rp'_c.resume ∧
      compNodes Rp'.handlePost = compNodes Rp'_c.handlePost := hEqCN
  let R0_c := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let MO := hndlPrefixMO S ℓ MP qep b qStart qs k
  let xPO := hndlPrefixXPO S ℓ MP qep n b qStart qs k
  let xF := hndlPrefixXF S ℓ qep b qStart qs
  let extraTbl := extraTblOfTwoOps twoOps
  let E := compFullEMF ℓ Pt w extraTbl
  let sc := prefixSampCode ℓ Pt MP w hw0
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qcs.qc
  let rc := guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xPO xPO xF
  let a₁ := phaseFuel 35 rc.pre Rp'.handlePre
  let a₂ := phaseFuel 35 rc.post Rp'.handlePost
  let b₁ := rc.pre.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.pre.tSuf + 1
  let b₂ := rc.post.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.post.tSuf + 1
  let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
  let ws := prefixWire S ℓ Pt
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
    modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
  let T_unif := 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
  let T_split := 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
  let W_R_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
    3906 + xF / 64
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ := bhQueryTightTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
  let Δ_tch := bhQueryTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
  have hFinCostLe : Rp'.finish.cost ≤ 122 * R0_c.finish.cost := by
    rw [hRpEq]; exact hndlPrefixRedGuarded_finish_cost_le S ℓ MP qep w hw0 b qStart qDR qInst k
  have hStatic :
      R.r ≤ 252 ∧ (wrapHaltCap2 ℓ R).r ≤ 256 ∧ R.descBits ≤ 240000000 ∧
      relocTransducer2BitsTight (wrapHaltCap2 ℓ R) ≤ 1400000000 ∧
      (wrapHaltCap2 ℓ R).initP.length + (wrapHaltCap2 ℓ R).handlePreP.length +
        (wrapHaltCap2 ℓ R).chDoneP.length + (wrapHaltCap2 ℓ R).resumeP.length +
        (wrapHaltCap2 ℓ R).handlePostP.length + (wrapHaltCap2 ℓ R).finishP.length ≤ 2320000 := by
    dsimp only [R, rc, E, extraTbl, EC, sc, a₁, a₂, b₁, b₂]
    subst hRpEq; subst hTwoEq; subst hQcsEq
    exact hndlPrefixWrap0_static_bounds S ℓ MP hLam qep w n hWin hS hℓ hLaw hPtW hP hSpqr
      b qStart qs hW hk xPO xPO xF _ _ _ _
  obtain ⟨hFitsIO, hFitsSR, hHB_MR_lt⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  have hHB_le : HB ≤ S_R := Nat.le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hHB_MR_lt)
  have hnIO_28 : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound
      CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  have hq1 : 1 ≤ qTot := by dsimp only [qTot]; omega
  have hcnt_le : counts 0 ≤ qTot ∧ counts 1 ≤ qTot := by
    dsimp only [counts, qTot]; unfold bhKindCounts; dsimp only; omega
  have hℓ193 : 9 * ℓ + 2 ≤ 2 ^ 193 := nine_ell_le_of_ramWidthOK hw192 hW
  obtain ⟨hER, _, _⟩ := compFullEMF_extBounds_193 ℓ Pt w hw64 hw192 hℓ193 extraTbl
    (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)
  have hscR : SampR 7 sc := atomicSampCodeR_R hw0 (by decide) rfl
  obtain ⟨_, hNodes_c⟩ :=
    haltedPurePrefixRed2Guarded_tight_size_and_nodes_le S ℓ MP qep w nIO hWin b qStart qs hk hW
  have hFinNodes : compNodes Rp'.finish ≤ 15000 := by
    rw [hRpEq]
    exact (Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds.hndlPrefixFinishP_raw_stats
      S ℓ MP qep w n hWin hS hLaw hPtW hP hSpqr b qStart qs hW hk xPO xPO xF).1
  have hReqLe : ∀ {Γ u} (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ u),
      compReq E EC cm ≤ 7 * compNodes cm := fun cm =>
    compReq_concreteExtCodeC_le_nodes E sc qcs.qc (le_refl 7) hER hscR qcs.qc_r cm
  have hRoom :
      compReq E EC Rp'.init ≤ rc.init.room ∧
      compReq E EC Rp'.handlePre ≤ rc.pre.room ∧
      compReq E EC Rp'.chDone ≤ rc.cd.room ∧
      compReq E EC Rp'.resume ≤ rc.res.room ∧
      compReq E EC Rp'.handlePost ≤ rc.post.room ∧
      compReq E EC Rp'.finish ≤ rc.fin.room :=
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hLay :
      LayoutOK FB HB 3 (compReq E EC Rp'.init) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.handlePre) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.chDone) ∧
      LayoutOK FB HB 4 (compReq E EC Rp'.resume) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.handlePost) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.finish) := by
    have hNodes15 : compNodes Rp'.init ≤ 108000000 ∧ compNodes Rp'.handlePre ≤ 108000000 ∧
        compNodes Rp'.chDone ≤ 108000000 ∧ compNodes Rp'.resume ≤ 108000000 ∧
        compNodes Rp'.handlePost ≤ 108000000 := by
      rw [hEqCN'.2.2.2.2.2.1, hEqCN'.2.2.2.2.2.2.1, hEqCN'.2.2.2.2.2.2.2.1,
        hEqCN'.2.2.2.2.2.2.2.2.1, hEqCN'.2.2.2.2.2.2.2.2.2]
      have hnc : compNodes Rp'_c.init + compNodes Rp'_c.handlePre + compNodes Rp'_c.chDone +
          compNodes Rp'_c.resume + compNodes Rp'_c.handlePost + compNodes Rp'_c.finish ≤ 108000000 := hNodes_c
      clear * - hnc
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    have hR1 := (hReqLe Rp'.init).trans (Nat.mul_le_mul_left 7 hNodes15.1)
    have hR2 := (hReqLe Rp'.handlePre).trans (Nat.mul_le_mul_left 7 hNodes15.2.1)
    have hR3 := (hReqLe Rp'.chDone).trans (Nat.mul_le_mul_left 7 hNodes15.2.2.1)
    have hR4 := (hReqLe Rp'.resume).trans (Nat.mul_le_mul_left 7 hNodes15.2.2.2.1)
    have hR5 := (hReqLe Rp'.handlePost).trans (Nat.mul_le_mul_left 7 hNodes15.2.2.2.2)
    have hR6 := (hReqLe Rp'.finish).trans (Nat.mul_le_mul_left 7 hFinNodes)
    have hMk : ∀ d req, 1 < d → d ≤ 4 → req ≤ 7 * 108000000 → LayoutOK FB HB d req :=
      fun d req hd1 hd hreq => by
        have hFBeq : FB = nIO + 8 := rfl
        have hHBeq : HB = nIO + 756000016 := rfl
        refine ⟨hd1, ?_, ?_⟩
        · rw [hHBeq]; exact Nat.add_pos_right _ (by decide)
        · rw [hFBeq, hHBeq]
          exact (by clear * -; intro x d' r' hd' hr'; omega : ∀ x d' r', d' ≤ 4 → r' ≤ 7 * 108000000 →
            (x + 8) + d' + r' ≤ x + 756000016) nIO d req hd hreq
    exact ⟨hMk 3 _ (by decide) (by decide) hR1, hMk 3 _ (by decide) (by decide) hR2,
      hMk 3 _ (by decide) (by decide) hR3, hMk 4 _ (by decide) (by decide) hR4,
      hMk 3 _ (by decide) (by decide) hR5,
      hMk 3 _ (by decide) (by decide) (hR6.trans (by decide))⟩
  have hCostO_U :=
    redsHalted_prefixRed_totalCost_le_min (Pt := Pt) S ℓ
      MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qs k
  have hCostO_full :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.redsHalted_prefixRed_unlifted_costs_le
      (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qs hk
  have hCost15_U :
      Rp'.init.cost + qTot * max Rp'.handlePre.cost Rp'.handlePost.cost +
        max Rp'.chDone.cost Rp'.resume.cost ≤ 123 * c := by
    have hC := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded_totalCost_le
      S ℓ MP qep w hw0 b qStart qs hk
    change Rp'_c.totalCost qTot ≤ 123 * c at hC
    rw [hEqCN'.1, hEqCN'.2.1, hEqCN'.2.2.1, hEqCN'.2.2.2.1, hEqCN'.2.2.2.2.1]
    unfold TwoStageCostedReduction.totalCost at hC
    have h1 : max Rp'_c.handlePre.cost Rp'_c.handlePost.cost ≤
        max (prefixLiftIface ℓ Pt MP w hw0).uCost
          (max Rp'_c.handlePre.cost Rp'_c.handlePost.cost + Cd.codecCost) :=
      (Nat.le_add_right _ _).trans (le_max_right _ _)
    have hmul := Nat.mul_le_mul_left qTot h1
    dsimp only [Cd] at hmul
    clear * - hC hmul
    omega
  have hFinC_u : Rp'.finish.cost ≤ 122 * c := by
    have hR0f : R0_c.finish.cost ≤ c := by
      change R0_c.totalCost qTot ≤ c at hCostO_U
      unfold TwoStageCostedReduction.totalCost at hCostO_U
      clear * - hCostO_U; omega
    exact hFinCostLe.trans (Nat.mul_le_mul_left 122 hR0f)
  have hCostL_U :
      Rp'.init.cost + qTot * max Rp'.handlePre.cost Rp'.handlePost.cost +
        max Rp'.chDone.cost Rp'.resume.cost + Rp'.finish.cost ≤ 245 * c := by
    clear * - hCost15_U hFinC_u; omega
  have hCostK_L : (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      counts 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + counts 1 * (122 * 1690) ≤ 245 * c_K := by
    let b_on := Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.onlineClampedBudget b
    let c_on := bhE2ECostBudget S b_on qStart qDR qInst qep ℓ
    let Rp_sat := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
    have hGuardICR : ∀ (R_g : TwoStageCostedReduction (atomicPureOps ℓ Pt)
        (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
        .unit .unit .bool prefixCtxT .bool .bool),
        (guardPurePrefixRed2 S ℓ w R_g).init.cost = R_g.init.cost ∧
        (guardPurePrefixRed2 S ℓ w R_g).chDone.cost = R_g.chDone.cost ∧
        (guardPurePrefixRed2 S ℓ w R_g).resume.cost = R_g.resume.cost :=
      fun _ => ⟨rfl, rfl, rfl⟩
    have hGeq := hGuardICR Rp_sat
    have hR0_on : R0_c.totalCost (counts 0) ≤ c_on := by
      have hFam := ((Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted_familyBounded
        (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b_on qStart qs).1.2 k hk).1
      have hEq : (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b_on qStart qDR qInst).prefixRed k = R0_c := by
        dsimp only [R0_c, redsHalted, b_on,
          Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.onlineClampedBudget]
        cases b; simp
      dsimp only [counts, c_on, qDR, qInst] at hFam ⊢
      rw [Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.bhKindCounts_zero, ← hEq]
      exact hFam
    have hFin_on : Rp'.finish.cost ≤ 122 * c_on := by
      have hR0f : R0_c.finish.cost ≤ c_on := by
        unfold TwoStageCostedReduction.totalCost at hR0_on
        clear * - hR0_on; omega
      exact hFinCostLe.trans (Nat.mul_le_mul_left 122 hR0f)
    have hcc64 : Cd.codecCost ≤ 64 := by
      dsimp only [Cd, e2eTargetGameCodecSat, e2eTargetGameCodec]; decide
    have hSat_on : Rp_sat.totalCost (counts 0) ≤ 122 * c_on := by
      have hCd := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.haltedPurePrefixRed2Cd_online_totalCost_le
        S ℓ Pt MP qep w hw0 b qStart qs hk Cd rfl rfl hcc64
      have hEq := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.haltedPurePrefixRed2Sat_eq_cd
        S ℓ MP qep w hw0 b qStart qDR qInst k
      dsimp only [Rp_sat, counts, c_on, b_on, qDR, qInst, Cd] at hCd hEq ⊢
      rw [hEq]; exact hCd
    have hSat_pre : Rp_sat.init.cost + Rp_sat.chDone.cost + Rp_sat.resume.cost +
        counts 0 * max Rp_sat.handlePre.cost Rp_sat.handlePost.cost ≤ 122 * c_on + 20000 := by
      have h1 : max Rp_sat.handlePre.cost Rp_sat.handlePost.cost ≤
          max (prefixLiftIface ℓ Pt MP w hw0).uCost
            (max Rp_sat.handlePre.cost Rp_sat.handlePost.cost + Cd.codecCost) :=
        (Nat.le_add_right _ _).trans (le_max_right _ _)
      have hmul := Nat.mul_le_mul_left (counts 0) h1
      dsimp only [Cd] at hmul
      have hCdSat : Rp_sat.chDone.cost ≤ 20000 := by
        rw [← hGeq.2.1]; change Rp'_c.chDone.cost ≤ 20000; rw [← hEqCN'.2.2.1]; exact hCdCost
      unfold TwoStageCostedReduction.totalCost at hSat_on
      clear * - hSat_on hmul hCdSat
      omega
    have hPreG := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.guardPurePrefixRed2_handlePre_cost_le
      S ℓ w Rp_sat
    have hPostG := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.guardPurePrefixRed2_handlePost_cost_le
      S ℓ w Rp_sat
    have hMaxG : counts 0 * max Rp'.handlePre.cost Rp'.handlePost.cost ≤
        counts 0 * max Rp_sat.handlePre.cost Rp_sat.handlePost.cost + 110 * counts 0 := by
      rw [hEqCN'.2.1, hEqCN'.2.2.2.2.1]
      have hm : max Rp'_c.handlePre.cost Rp'_c.handlePost.cost ≤
          max Rp_sat.handlePre.cost Rp_sat.handlePost.cost + 110 := by
        change max (guardPurePrefixRed2 S ℓ w Rp_sat).handlePre.cost
            (guardPurePrefixRed2 S ℓ w Rp_sat).handlePost.cost ≤ _
        clear * - hPreG hPostG; omega
      calc counts 0 * max Rp'_c.handlePre.cost Rp'_c.handlePost.cost
          ≤ counts 0 * (max Rp_sat.handlePre.cost Rp_sat.handlePost.cost + 110) := Nat.mul_le_mul_left _ hm
        _ = counts 0 * max Rp_sat.handlePre.cost Rp_sat.handlePost.cost + 110 * counts 0 := by ring
    have hInitSat : Rp'.init.cost = Rp_sat.init.cost := hEqCN'.1.trans hGeq.1
    have hCdSatEq : Rp'.chDone.cost = Rp_sat.chDone.cost := hEqCN'.2.2.1.trans hGeq.2.1
    have hResSatEq : Rp'.resume.cost = Rp_sat.resume.cost := hEqCN'.2.2.2.1.trans hGeq.2.2
    have hRo := Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.roStep_mul_le_roTableTerm
      (min b.q_on b.q_total) (min b.q_ro b.q_total) qStart qDR 1689 (by omega)
    dsimp only at hRo
    have hcnt1 : counts 1 = min b.q_ro b.q_total := rfl
    have hRo122 : counts 1 * (122 * 1690) ≤
        122 * (2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
          (_root_.ReductionDsl.bits (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 4)) +
        122 * counts 1 := by
      have hEq1 : counts 1 * (122 * 1690) = 122 * (min b.q_ro b.q_total * 1689) + 122 * counts 1 := by
        rw [hcnt1]; ring
      rw [hEq1]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 122 hRo) _
    have hBud := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.bhE2ECostBudgetByKindN_ge_counts
      S b qStart qDR qInst qep ℓ
    have hBud' : 20000 + 110 * counts 0 + 122 * counts 1 ≤ c_K := by
      dsimp only [counts, c_K]
      clear * - hBud; omega
    have hcK_split : c_K = c_on +
        2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
          (_root_.ReductionDsl.bits (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 4) := by
      change CryptoVerification.E2E.bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ = _
      exact Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.bhE2ECostBudgetByKind_eq_online_add_roTable
        S b qStart qDR qInst qep ℓ
    rw [hInitSat, hCdSatEq, hResSatEq]
    clear * - hSat_pre hFin_on hMaxG hRo122 hBud' hcK_split
    omega
  have hqMO : qTot * MO ≤ c := by
    have hSum : qTot * MO ≤ R0_c.totalCost qTot := by
      unfold TwoStageCostedReduction.totalCost
      have h1 : MO ≤
          max (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt).uCost
            (max R0_c.handlePre.cost R0_c.handlePost.cost + (e2eTargetGameCodec S ℓ Pt).codecCost) :=
        (Nat.le_add_right _ _).trans (le_max_right _ _)
      have hmul := Nat.mul_le_mul_left qTot h1
      clear * - hmul; omega
    exact hSum.trans hCostO_U
  have hCostO_K : counts 0 * MO + counts 1 * 1689 ≤ 2 * c_K := by
    change counts 0 * max R0_c.handlePre.cost R0_c.handlePost.cost + counts 1 * 1689 ≤ 2 * c_K
    have hFull : R0_c.init.cost + R0_c.chDone.cost + R0_c.resume.cost + R0_c.finish.cost +
        counts 0 * max R0_c.handlePre.cost R0_c.handlePost.cost + counts 1 * 1689 ≤ 2 * c_K := hCostO_full
    clear * - hFull; omega
  have hOv_bounds :
      phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin ≤
        xF + 20000000 + 200 * w ∧
      phaseOverhead rc.pre ≤ xPO + 165 * (nIO + 1) ∧
      phaseOverhead rc.post ≤ xPO + 165 * (nIO + 1) := by
    have hInitOv : phaseOverhead rc.init = (1 + ((w + 25) + 5)) + (7 + (2 + 2 * 10)) + 0 + 1 := rfl
    have hCdOv : phaseOverhead rc.cd = ((w + 50) + 5) + (4 + (2 + 2 * 37210)) + 250000 + 1 := rfl
    have hResOv : phaseOverhead rc.res = ((w + 50) + 18) + (14 + (3 + 2 * 9000000)) + 0 + 1 := rfl
    have hFinOv : phaseOverhead rc.fin = ((w + 90) + 11) + (3 + (2 + 2 * 23)) + xF + 1 := rfl
    have hPreOv : phaseOverhead rc.pre =
        ((68 * nIO + w + 2200) + 5) + (25 + (3 + 2 * (48 * nIO + 9000000))) + xPO + 1 := rfl
    have hPostOv : phaseOverhead rc.post =
        ((68 * nIO + w + 2200) + 5) + (14 + (3 + 2 * (48 * nIO + 9000000))) + xPO + 1 := rfl
    rw [hInitOv, hCdOv, hResOv, hFinOv, hPreOv, hPostOv]
    refine ⟨?_, ?_, ?_⟩
    · exact (by clear * -; intro xf y; omega : ∀ xf y,
        ((1 + ((y + 25) + 5)) + (7 + (2 + 2 * 10)) + 0 + 1) +
        (((y + 50) + 5) + (4 + (2 + 2 * 37210)) + 250000 + 1) +
        (((y + 50) + 18) + (14 + (3 + 2 * 9000000)) + 0 + 1) +
        (((y + 90) + 11) + (3 + (2 + 2 * 23)) + xf + 1) ≤ xf + 20000000 + 200 * y) xF w
    · exact (by clear * -; intro x y z hy hx; omega : ∀ x y z, y ≤ 192 → 2 ^ 28 ≤ x →
        ((68 * x + y + 2200) + 5) + (25 + (3 + 2 * (48 * x + 9000000))) + z + 1 ≤ z + 165 * (x + 1))
        nIO w xPO hw192 hnIO_28
    · exact (by clear * -; intro x y z hy hx; omega : ∀ x y z, y ≤ 192 → 2 ^ 28 ≤ x →
        ((68 * x + y + 2200) + 5) + (14 + (3 + 2 * (48 * x + 9000000))) + z + 1 ≤ z + 165 * (x + 1))
        nIO w xPO hw192 hnIO_28
  have hPF_eq : ∀ (pc : PhaseCode) {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ u),
      phaseFuel 35 pc cm = 35 * cm.cost + phaseOverhead pc := fun pc cm => by
    unfold phaseFuel phaseOverhead; clear * -; omega
  have hR_fields :
      R.tInit = 35 * Rp'.init.cost + phaseOverhead rc.init ∧
      R.tPre = a₁ ∧ R.tPost = a₂ ∧
      R.tCD = 35 * Rp'.chDone.cost + phaseOverhead rc.cd ∧
      R.tRes = 35 * Rp'.resume.cost + phaseOverhead rc.res ∧
      R.tFin = 35 * Rp'.finish.cost + phaseOverhead rc.fin ∧
      a₁ = 35 * Rp'.handlePre.cost + phaseOverhead rc.pre ∧
      a₂ = 35 * Rp'.handlePost.cost + phaseOverhead rc.post :=
    ⟨hPF_eq rc.init Rp'.init, rfl, rfl, hPF_eq rc.cd Rp'.chDone, hPF_eq rc.res Rp'.resume,
      hPF_eq rc.fin Rp'.finish, hPF_eq rc.pre Rp'.handlePre, hPF_eq rc.post Rp'.handlePost⟩
  have hTotTime : RAMTwoStageTotalTime R qTot T_unif := by
    unfold RAMTwoStageTotalTime
    rw [hR_fields.1, hR_fields.2.1, hR_fields.2.2.1, hR_fields.2.2.2.1, hR_fields.2.2.2.2.1,
      hR_fields.2.2.2.2.2.1, hR_fields.2.2.2.2.2.2.1, hR_fields.2.2.2.2.2.2.2]
    have hxPO_mul : qTot * xPO = 22000 * (qTot * MO) + qTot * (486 * (nIO + 1)) := by
      dsimp only [xPO, hndlPrefixXPO]; ring
    have hxF_c : xF ≤ 2000 * c := Nat.mul_le_mul_left 2000 (Nat.min_le_right _ _)
    have hPreOv := hOv_bounds.2.1
    have hPostOv := hOv_bounds.2.2
    have hStepMax : max (35 * Rp'.handlePre.cost + phaseOverhead rc.pre)
        (35 * Rp'.handlePost.cost + phaseOverhead rc.post) ≤
        35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 165 * (nIO + 1) := by
      refine max_le ?_ ?_
      · have h1 := Nat.mul_le_mul_left 35 (le_max_left Rp'.handlePre.cost Rp'.handlePost.cost)
        clear * - h1 hPreOv; omega
      · have h1 := Nat.mul_le_mul_left 35 (le_max_right Rp'.handlePre.cost Rp'.handlePost.cost)
        clear * - h1 hPostOv; omega
    have hqMax : qTot * max (35 * Rp'.handlePre.cost + phaseOverhead rc.pre)
        (35 * Rp'.handlePost.cost + phaseOverhead rc.post) ≤
        35 * (qTot * max Rp'.handlePre.cost Rp'.handlePost.cost) +
        22000 * c + qTot * (651 * (nIO + 1)) := by
      have hMul := Nat.mul_le_mul_left qTot hStepMax
      have hDist : qTot * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 165 * (nIO + 1)) =
          35 * (qTot * max Rp'.handlePre.cost Rp'.handlePost.cost) + qTot * xPO + qTot * (165 * (nIO + 1)) := by
        ring
      have h651 : qTot * (486 * (nIO + 1)) + qTot * (165 * (nIO + 1)) = qTot * (651 * (nIO + 1)) := by
        have h1 : 486 * (nIO + 1) + 165 * (nIO + 1) = 651 * (nIO + 1) := by ring
        calc qTot * (486 * (nIO + 1)) + qTot * (165 * (nIO + 1))
            = qTot * (486 * (nIO + 1) + 165 * (nIO + 1)) := by ring
          _ = qTot * (651 * (nIO + 1)) := by rw [h1]
      clear * - hMul hDist hxPO_mul hqMO h651; omega
    have hqTot651 : qTot * (651 * (nIO + 1)) + (35 * 20000 + 20000000 + 200 * w) ≤
        1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
      have h1 : qTot * (651 * (nIO + 1)) ≤ qTot * (1024 * (nIO + 1)) :=
        Nat.mul_le_mul_left qTot (Nat.mul_le_mul_right (nIO + 1) (by decide))
      have h2 : 35 * 20000 + 20000000 + 200 * w ≤ 1024 * (nIO + 1) :=
        (by clear * -; intro x y hy hx; omega : ∀ x y, y ≤ 192 → 2 ^ 28 ≤ x →
          35 * 20000 + 20000000 + 200 * y ≤ 1024 * (x + 1)) nIO w hw192 hnIO_28
      have h3 : qTot * (1024 * (nIO + 1)) + 1024 * (nIO + 1) = 1024 * ((qTot + 1) * (nIO + 1)) := by
        ring
      exact (Nat.add_le_add h1 h2).trans (by rw [h3]; exact Nat.le_add_right _ _)
    have hCR_sum : Rp'.chDone.cost + Rp'.resume.cost ≤
        max Rp'.chDone.cost Rp'.resume.cost + 20000 := by
      have hm1 := le_max_left Rp'.chDone.cost Rp'.resume.cost
      have hm2 := le_max_right Rp'.chDone.cost Rp'.resume.cost
      clear * - hm1 hm2 hCdCost; omega
    have hT : 35 * (Rp'.init.cost + qTot * max Rp'.handlePre.cost Rp'.handlePost.cost +
        max Rp'.chDone.cost Rp'.resume.cost + Rp'.finish.cost) ≤ 35 * (245 * c) :=
      Nat.mul_le_mul_left 35 hCostL_U
    have hOv1 := hOv_bounds.1
    have hTunif_eq : T_unif = 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := rfl
    rw [hTunif_eq]
    clear * - hOv1 hqMax hqTot651 hCR_sum hT hxF_c
    omega
  have hKB2 : RAMKindBudget2 R w nIO 2 counts T_split := by
    unfold RAMKindBudget2
    refine ⟨rfl, rfl, ?_⟩
    rw [Fin.sum_univ_two, hR_fields.1, hR_fields.2.2.2.1, hR_fields.2.2.2.2.1, hR_fields.2.2.2.2.2.1]
    have hG0P : R.tPreK.getD 0 0 = a₁ := rfl
    have hG1P : R.tPreK.getD 1 0 = b₁ := rfl
    have hG0O : R.tPostK.getD 0 0 = a₂ := rfl
    have hG1O : R.tPostK.getD 1 0 = b₂ := rfl
    simp only [Fin.val_zero, Fin.val_one, hG0P, hG1P, hG0O, hG1O]
    have hPreOv := hOv_bounds.2.1
    have hPostOv := hOv_bounds.2.2
    have ha1Eq := hR_fields.2.2.2.2.2.2.1
    have ha2Eq := hR_fields.2.2.2.2.2.2.2
    have haMax : max a₁ a₂ ≤ 35 * max Rp'.handlePre.cost Rp'.handlePost.cost +
        22000 * MO + 651 * (nIO + 1) := by
      rw [ha1Eq, ha2Eq]
      have hxPOeq : xPO = 22000 * MO + 486 * (nIO + 1) := rfl
      refine max_le ?_ ?_
      · have h1 := Nat.mul_le_mul_left 35 (le_max_left Rp'.handlePre.cost Rp'.handlePost.cost)
        clear * - h1 hPreOv hxPOeq; omega
      · have h1 := Nat.mul_le_mul_left 35 (le_max_right Rp'.handlePre.cost Rp'.handlePost.cost)
        clear * - h1 hPostOv hxPOeq; omega
    have hbMax : max b₁ b₂ ≤ 35 * (122 * 1690) + 22000 * 1689 + 263 * (nIO + 1) := by
      have hb1 : b₁ = ((68 * nIO + w + 2200) + 5) +
          (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) +
          (25 + (3 + 2 * (48 * nIO + 9000000))) + 1 := rfl
      have hb2 : b₂ = ((68 * nIO + w + 2200) + 5) +
          (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) +
          (14 + (3 + 2 * (48 * nIO + 9000000))) + 1 := rfl
      rw [hb1, hb2]
      exact (by clear * -; intro x y hy hx; omega : ∀ x y, y ≤ 192 → 2 ^ 28 ≤ x →
        max (((68 * x + y + 2200) + 5) + (35 * (122 * 1690) + (98 * x + 10 * y + 1600000)) +
            (25 + (3 + 2 * (48 * x + 9000000))) + 1)
          (((68 * x + y + 2200) + 5) + (35 * (122 * 1690) + (98 * x + 10 * y + 1600000)) +
            (14 + (3 + 2 * (48 * x + 9000000))) + 1) ≤
        35 * (122 * 1690) + 22000 * 1689 + 263 * (x + 1)) nIO w hw192 hnIO_28
    have hIOw : _root_.MainSecurity.RAMBound.ramKindIO w nIO ≤ 17 * (nIO + 1) := by
      have hDef : _root_.MainSecurity.RAMBound.ramKindIO w nIO = 1024 * (nIO / w + 1) := rfl
      have hDiv : nIO / w ≤ nIO / 64 := Nat.div_le_div_left hw64 (by decide)
      rw [hDef]
      exact (by clear * -; intro x d hd hx; omega : ∀ x d, d ≤ x / 64 → 2 ^ 28 ≤ x →
        1024 * (d + 1) ≤ 17 * (x + 1)) nIO (nIO / w) hDiv hnIO_28
    have h0 : counts 0 * (max a₁ a₂ + _root_.MainSecurity.RAMBound.ramKindIO w nIO) ≤
        35 * (counts 0 * max Rp'.handlePre.cost Rp'.handlePost.cost) +
        22000 * (counts 0 * MO) + counts 0 * (668 * (nIO + 1)) := by
      have hm : max a₁ a₂ + _root_.MainSecurity.RAMBound.ramKindIO w nIO ≤
          35 * max Rp'.handlePre.cost Rp'.handlePost.cost + 22000 * MO + 668 * (nIO + 1) := by
        clear * - haMax hIOw; omega
      calc counts 0 * (max a₁ a₂ + _root_.MainSecurity.RAMBound.ramKindIO w nIO)
          ≤ counts 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost +
              22000 * MO + 668 * (nIO + 1)) := Nat.mul_le_mul_left _ hm
        _ = 35 * (counts 0 * max Rp'.handlePre.cost Rp'.handlePost.cost) +
              22000 * (counts 0 * MO) + counts 0 * (668 * (nIO + 1)) := by ring
    have h1 : counts 1 * (max b₁ b₂ + _root_.MainSecurity.RAMBound.ramKindIO w nIO) ≤
        35 * (counts 1 * (122 * 1690)) + 22000 * (counts 1 * 1689) + counts 1 * (320 * (nIO + 1)) := by
      have hm : max b₁ b₂ + _root_.MainSecurity.RAMBound.ramKindIO w nIO ≤
          35 * (122 * 1690) + 22000 * 1689 + 320 * (nIO + 1) := by
        clear * - hbMax hIOw; omega
      calc counts 1 * (max b₁ b₂ + _root_.MainSecurity.RAMBound.ramKindIO w nIO)
          ≤ counts 1 * (35 * (122 * 1690) + 22000 * 1689 + 320 * (nIO + 1)) :=
            Nat.mul_le_mul_left _ hm
        _ = 35 * (counts 1 * (122 * 1690)) + 22000 * (counts 1 * 1689) +
              counts 1 * (320 * (nIO + 1)) := by ring
    have hxF_K : xF ≤ 2000 * c_K := Nat.mul_le_mul_left 2000 (Nat.min_le_left _ _)
    have hCostK35 : 35 * ((Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
        counts 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + counts 1 * (122 * 1690)) ≤
        35 * (245 * c_K) := Nat.mul_le_mul_left 35 hCostK_L
    have h22k : 22000 * (counts 0 * MO + counts 1 * 1689) ≤ 22000 * (2 * c_K) :=
      Nat.mul_le_mul_left 22000 hCostO_K
    have hIOsum : counts 0 * (668 * (nIO + 1)) + counts 1 * (320 * (nIO + 1)) +
        (20000000 + 200 * w) ≤ 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
      have hc0 := Nat.mul_le_mul_right (668 * (nIO + 1)) hcnt_le.1
      have hc1 := Nat.mul_le_mul_right (320 * (nIO + 1)) hcnt_le.2
      have hq988 : qTot * (668 * (nIO + 1)) + qTot * (320 * (nIO + 1)) ≤ qTot * (1024 * (nIO + 1)) := by
        calc qTot * (668 * (nIO + 1)) + qTot * (320 * (nIO + 1))
            = qTot * (988 * (nIO + 1)) := by ring
          _ ≤ qTot * (1024 * (nIO + 1)) :=
              Nat.mul_le_mul_left qTot (Nat.mul_le_mul_right (nIO + 1) (by decide))
      have hConst : 20000000 + 200 * w ≤ 1024 * (nIO + 1) :=
        (by clear * -; intro x y hy hx; omega : ∀ x y, y ≤ 192 → 2 ^ 28 ≤ x →
          20000000 + 200 * y ≤ 1024 * (x + 1)) nIO w hw192 hnIO_28
      have hRing : qTot * (1024 * (nIO + 1)) + 1024 * (nIO + 1) = 1024 * ((qTot + 1) * (nIO + 1)) := by
        ring
      exact (Nat.add_le_add (Nat.add_le_add hc0 hc1) hConst).trans
        ((Nat.add_le_add_right hq988 _).trans (by rw [hRing]; exact Nat.le_add_right _ _))
    have hOv1 := hOv_bounds.1
    have hTsp_eq : T_split = 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := rfl
    rw [hTsp_eq]
    clear * - hOv1 h0 h1 hCostK35 h22k hIOsum hxF_K
    omega
  have hSplitSlack :
      2 * T_split + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
        4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := by
    have h3q : 3 * qTot + 1 < 2 ^ w := by
      have hMR_u : modelRAMTime S ℓ qep b qStart qs nIO =
          65536 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := rfl
      have hSR_eq : S_R = 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
          modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 := rfl
      have h1 : qTot + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos nIO)
      have h3le : 3 * qTot + 1 ≤ S_R := by
        rw [hSR_eq, hMR_u]; clear * - h1; omega
      exact lt_of_le_of_lt h3le hFitsSR
    have hcK_le_c : c_K ≤ 2 * c :=
      bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetMin_loc S b qStart qDR qInst qep ℓ w hw192 h3q
    have hc_K_le_min : c_K ≤ 2 * c_min := by
      have hmin : c_min = min c c_K := rfl
      rw [hmin]
      rcases le_total c c_K with h | h
      · rw [min_eq_left h]; exact hcK_le_c
      · rw [min_eq_right h]; clear * -; omega
    have hW_bound : 12 * W_R_exec ≤ 12 * (counts 0 * (22000 * MO / 64) +
        counts 0 * (8 * (nIO + 1)) + counts 1 * (2 * nIO + 30000) + 3906 + 32 * c_min) := by
      have hD0 : xPO / 64 ≤ 22000 * MO / 64 + 8 * (nIO + 1) := by
        have hxPOeq : xPO = 22000 * MO + 486 * (nIO + 1) := rfl
        rw [hxPOeq]; exact (by clear * -; intro a b; omega : ∀ a b,
          (22000 * a + 486 * (b + 1)) / 64 ≤ 22000 * a / 64 + 8 * (b + 1)) MO nIO
      have hD1 : (98 * nIO + 10 * w + 1600000) / 64 ≤ 2 * nIO + 30000 :=
        (by clear * -; intro x y hy; omega : ∀ x y, y ≤ 192 →
          (98 * x + 10 * y + 1600000) / 64 ≤ 2 * x + 30000) nIO w hw192
      have hDF : xF / 64 ≤ 32 * c_min := by
        have h1 : xF ≤ 2000 * c_min := by
          have hxf : xF = 2000 * min c_K c := rfl
          have hcm : c_min = min c c_K := rfl
          rw [hxf, hcm, min_comm]
        clear * - h1; omega
      have hm0 : counts 0 * (xPO / 64) ≤ counts 0 * (22000 * MO / 64) + counts 0 * (8 * (nIO + 1)) := by
        calc counts 0 * (xPO / 64)
            ≤ counts 0 * (22000 * MO / 64 + 8 * (nIO + 1)) := Nat.mul_le_mul_left _ hD0
          _ = counts 0 * (22000 * MO / 64) + counts 0 * (8 * (nIO + 1)) := Nat.mul_add _ _ _
      have hm1 := Nat.mul_le_mul_left (counts 1) hD1
      have hWeq : W_R_exec = counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
          3906 + xF / 64 := rfl
      rw [hWeq]; clear * - hm0 hm1 hDF; omega
    have hMO_cmin : counts 0 * (22000 * MO / 64) ≤ 344 * (counts 0 * MO) := by
      have h1 : 22000 * MO / 64 ≤ 344 * MO := (by clear * -; intro a; omega : ∀ a, 22000 * a / 64 ≤ 344 * a) MO
      calc counts 0 * (22000 * MO / 64) ≤ counts 0 * (344 * MO) := Nat.mul_le_mul_left _ h1
        _ = 344 * (counts 0 * MO) := by ring
    have hc0MO_le : counts 0 * MO ≤ 2 * c_K := (Nat.le_add_right _ _).trans hCostO_K
    have hW_IO : counts 0 * (8 * (nIO + 1)) + counts 1 * (2 * nIO + 30000) + 3906 ≤
        11 * ((qTot + 1) * (nIO + 1)) := by
      have hc0 := Nat.mul_le_mul_right (8 * (nIO + 1)) hcnt_le.1
      have hc1 := Nat.mul_le_mul_right (2 * nIO + 30000) hcnt_le.2
      have h1 : qTot * (8 * (nIO + 1)) + qTot * (2 * nIO + 30000) ≤ qTot * (11 * (nIO + 1)) := by
        have hsum : 8 * (nIO + 1) + (2 * nIO + 30000) ≤ 11 * (nIO + 1) :=
          hndl_arith_hsum_loc nIO hnIO_28
        calc qTot * (8 * (nIO + 1)) + qTot * (2 * nIO + 30000)
            = qTot * (8 * (nIO + 1) + (2 * nIO + 30000)) := by ring
          _ ≤ qTot * (11 * (nIO + 1)) := Nat.mul_le_mul_left qTot hsum
      have h2 : 3906 ≤ 11 * (nIO + 1) :=
        (by clear * -; intro x hx; omega : ∀ x, 2 ^ 28 ≤ x → 3906 ≤ 11 * (x + 1)) nIO hnIO_28
      have h3 : qTot * (11 * (nIO + 1)) + 11 * (nIO + 1) = 11 * ((qTot + 1) * (nIO + 1)) := by ring
      exact (Nat.add_le_add (Nat.add_le_add hc0 hc1) h2).trans
        ((Nat.add_le_add_right h1 _).trans (by rw [h3]))
    have hRT_def : ramTime c_min qTot nIO =
        65536 * c_min + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := rfl
    have hTsp_eq : T_split = 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := rfl
    rw [hTsp_eq, hRT_def]
    clear * - hc_K_le_min hW_bound hMO_cmin hc0MO_le hW_IO
    omega
  have hDeltaLe : Δ ≤ Δ_tch := by
    have h1 : Δ = (68 * nIO + w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000 := rfl
    have h2 : Δ_tch = (215 * nIO + w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000 := rfl
    rw [h1, h2]
    exact (by clear * -; intro x y m z; omega : ∀ x y m z,
      (68 * x + y + 2200) + 35 * m + z + 1000000 ≤ (215 * x + y + 2200) + 35 * m + z + 1000000)
      nIO w (max Rp'.handlePre.cost Rp'.handlePost.cost) xPO
  have hDelta_ge : 120 * nIO + 10000000 ≤ Δ := by
    have h1 : Δ = (68 * nIO + w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost +
        (22000 * MO + 486 * (nIO + 1)) + 1000000 := rfl
    rw [h1]
    exact (by clear * -; intro x y m mo hx; omega : ∀ x y m mo, 2 ^ 28 ≤ x →
      120 * x + 10000000 ≤ (68 * x + y + 2200) + 35 * m + (22000 * mo + 486 * (x + 1)) + 1000000)
      nIO w (max Rp'.handlePre.cost Rp'.handlePost.cost) MO hnIO_28
  have hFuelA1_ge : 120 * nIO + 10000000 ≤
      stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)) := by
    have hEq : stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)) =
        min a₁ (a₁ + _root_.MainSecurity.runnerIOK * ((ws.game.encQ (.inl (.inl .revealDhSecrets))).length / w + 1)) := rfl
    rw [hEq, Nat.min_eq_left (Nat.le_add_right _ _)]
    have ha1 : a₁ = ((68 * nIO + w + 2200) + 5) + (35 * Rp'.handlePre.cost +
        (22000 * MO + 486 * (nIO + 1))) + (25 + (3 + 2 * (48 * nIO + 9000000))) + 1 := rfl
    rw [ha1]
    exact (by clear * -; intro x y pc mo hx; omega : ∀ x y pc mo, 2 ^ 28 ≤ x →
      120 * x + 10000000 ≤ ((68 * x + y + 2200) + 5) + (35 * pc + (22000 * mo + 486 * (x + 1))) +
        (25 + (3 + 2 * (48 * x + 9000000))) + 1) nIO w Rp'.handlePre.cost MO hnIO_28
  have hFuelA2_ge : 120 * nIO + 10000000 ≤
      stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets)) := by
    have hEq : stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets)) =
        min a₂ (a₂ + _root_.MainSecurity.runnerIOK * ((ws.game.encQ (.inl (.inl .revealDhSecrets))).length / w + 1)) := rfl
    rw [hEq, Nat.min_eq_left (Nat.le_add_right _ _)]
    have ha2 : a₂ = ((68 * nIO + w + 2200) + 5) + (35 * Rp'.handlePost.cost +
        (22000 * MO + 486 * (nIO + 1))) + (14 + (3 + 2 * (48 * nIO + 9000000))) + 1 := rfl
    rw [ha2]
    exact (by clear * -; intro x y pc mo hx; omega : ∀ x y pc mo, 2 ^ 28 ≤ x →
      120 * x + 10000000 ≤ ((68 * x + y + 2200) + 5) + (35 * pc + (22000 * mo + 486 * (x + 1))) +
        (14 + (3 + 2 * (48 * x + 9000000))) + 1) nIO w Rp'.handlePost.cost MO hnIO_28
  have hHmax_core : Hmax HB Δ_tch (2 * qTot + 1) + 100 * (nIO + 1) + 35 * Rp'.finish.cost + xF ≤ S_R := by
    have hMR_u : modelRAMTime S ℓ qep b qStart qs nIO =
        65536 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := rfl
    have hMR_k : modelRAMTimeByKind S ℓ qep b qStart qs nIO =
        65536 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := rfl
    have hSR_expand : S_R = 2 * (65536 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 +
        (65536 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)) + nIO + 2 := by
      change 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
          modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 = _
      rw [hMR_u, hMR_k]
    have hHBeq : HB = nIO + 756000016 := rfl
    have hHmax_eq : Hmax HB Δ_tch (2 * qTot + 1) = HB + (2 * qTot + 3) * Δ_tch := rfl
    have hqMaxPO : qTot * max Rp'.handlePre.cost Rp'.handlePost.cost ≤ 123 * c := by
      clear * - hCost15_U; omega
    have hMaxPO_le : max Rp'.handlePre.cost Rp'.handlePost.cost ≤ 123 * c := by
      have h1 := Nat.le_mul_of_pos_left (max Rp'.handlePre.cost Rp'.handlePost.cost) hq1
      clear * - h1 hqMaxPO; omega
    have hcnt0_pos : 1 ≤ counts 0 := by
      change 1 ≤ min b.q_on b.q_total + qStart + qDR; clear * - hk; omega
    have hMO_le_cK : MO ≤ 2 * c_K := by
      have h1 : 1 * MO ≤ counts 0 * MO := Nat.mul_le_mul_right MO hcnt0_pos
      clear * - h1 hCostO_K; omega
    have hMO_le_c : MO ≤ c := by
      have h1 := Nat.le_mul_of_pos_left MO hq1
      clear * - h1 hqMO; omega
    have hxF_K : xF ≤ 2000 * c_K := Nat.mul_le_mul_left 2000 (Nat.min_le_left _ _)
    have h35ML : (2 * qTot + 3) * max Rp'.handlePre.cost Rp'.handlePost.cost ≤ 5 * (123 * c) := by
      have h1 : (2 * qTot + 3) * max Rp'.handlePre.cost Rp'.handlePost.cost =
          2 * (qTot * max Rp'.handlePre.cost Rp'.handlePost.cost) +
            3 * max Rp'.handlePre.cost Rp'.handlePost.cost := by ring
      clear * - h1 hqMaxPO hMaxPO_le; omega
    have hBMO : (2 * qTot + 3) * MO ≤ 3 * c + 4 * c_K := by
      have h1 : (2 * qTot + 3) * MO = 2 * (qTot * MO) + MO + 2 * MO := by ring
      clear * - h1 hqMO hMO_le_c hMO_le_cK; omega
    have hTD : (215 * nIO + w + 2200) + 486 * (nIO + 1) + 1000000 ≤ 702 * (nIO + 1) :=
      hndl_arith_hTD_loc nIO w hw192 hnIO_28
    have hq3 : 2 * qTot + 3 ≤ 3 * (qTot + 1) := by clear * -; omega
    have hIOPart : (2 * qTot + 3) * ((215 * nIO + w + 2200) + 486 * (nIO + 1) + 1000000) ≤
        3 * (1024 * ((qTot + 1) * (nIO + 1))) := by
      calc (2 * qTot + 3) * ((215 * nIO + w + 2200) + 486 * (nIO + 1) + 1000000)
          ≤ (3 * (qTot + 1)) * (702 * (nIO + 1)) := Nat.mul_le_mul hq3 hTD
        _ = 2106 * ((qTot + 1) * (nIO + 1)) := by ring
        _ ≤ 3 * (1024 * ((qTot + 1) * (nIO + 1))) := by clear * -; omega
    have hDtch_eq : (2 * qTot + 3) * Δ_tch =
        35 * ((2 * qTot + 3) * max Rp'.handlePre.cost Rp'.handlePost.cost) +
        22000 * ((2 * qTot + 3) * MO) +
        (2 * qTot + 3) * ((215 * nIO + w + 2200) + 486 * (nIO + 1) + 1000000) := by
      have hDef : Δ_tch = (215 * nIO + w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost +
          (22000 * MO + 486 * (nIO + 1)) + 1000000 := rfl
      rw [hDef]; ring
    have hHB_io : HB + 100 * (nIO + 1) ≤ 1024 * ((qTot + 1) * (nIO + 1)) := by
      have hq2 : 2 * (nIO + 1) ≤ (qTot + 1) * (nIO + 1) :=
        Nat.mul_le_mul_right _ (by clear * - hq1; omega)
      rw [hHBeq]
      exact (by clear * -; intro x qm hqm hx; omega : ∀ x qm, 2 * (x + 1) ≤ qm → 2 ^ 28 ≤ x →
        (x + 756000016) + 100 * (x + 1) ≤ 1024 * qm)
        nIO ((qTot + 1) * (nIO + 1)) hq2 hnIO_28
    rw [hHmax_eq, hSR_expand, hDtch_eq]
    clear * - h35ML hBMO hIOPart hHB_io hFinC_u hxF_K
    omega
  have hHmax_tch_le :
      Hmax HB Δ_tch (2 * qTot + 1) +
        max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) ≤
        S_R ∧
      Hmax HB Δ (2 * qTot + 1) + (compNatTDF w + 35 * Rp'.finish.cost + xF + compNatTSF + 1) ≤ S_R := by
    have hTail : max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) ≤
        100 * (nIO + 1) := by
      change max 10 (max 37210 (max 9000000 (max (48 * nIO + 9000000) (48 * nIO + 9000000)))) ≤ 100 * (nIO + 1)
      exact (by clear * -; intro x hx; omega : ∀ x, 2 ^ 28 ≤ x →
        max 10 (max 37210 (max 9000000 (max (48 * x + 9000000) (48 * x + 9000000)))) ≤ 100 * (x + 1))
        nIO hnIO_28
    have hHmaxD_le : Hmax HB Δ (2 * qTot + 1) ≤ Hmax HB Δ_tch (2 * qTot + 1) := by
      unfold Hmax; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hDeltaLe) _
    have hFinConst : compNatTDF w + compNatTSF + 1 ≤ 100 * (nIO + 1) := by
      change (w + 90) + 23 + 1 ≤ 100 * (nIO + 1)
      exact (by clear * -; intro x y hy hx; omega : ∀ x y, y ≤ 192 → 2 ^ 28 ≤ x →
        (y + 90) + 23 + 1 ≤ 100 * (x + 1)) nIO w hw192 hnIO_28
    exact ⟨by clear * - hHmax_core hTail; omega,
           by clear * - hHmax_core hHmaxD_le hFinConst; omega⟩
  have hHmax_le : Hmax HB Δ (qTot + qTot + 1) + 60 * nIO + 10000000 ≤ S_R := by
    have hq2 : qTot + qTot + 1 = 2 * qTot + 1 := by clear * -; omega
    rw [hq2]
    have hHmaxD_le : Hmax HB Δ (2 * qTot + 1) ≤ Hmax HB Δ_tch (2 * qTot + 1) := by
      unfold Hmax; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hDeltaLe) _
    have hExtra : 60 * nIO + 10000000 ≤ 100 * (nIO + 1) :=
      (by clear * -; intro x hx; omega : ∀ x, 2 ^ 28 ≤ x → 60 * x + 10000000 ≤ 100 * (x + 1))
        nIO hnIO_28
    clear * - hHmax_core hHmaxD_le hExtra; omega
  let qPreK : Fin 2 → ℕ := fun i =>
    if i.val = 0 then Rp'.handlePre.cost else min Rp'.handlePre.cost (122 * 1690)
  let qPostK : Fin 2 → ℕ := fun i =>
    if i.val = 0 then Rp'.handlePost.cost else min Rp'.handlePost.cost (122 * 1690)
  let qPreM : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then R0_c.handlePre.cost else min R0_c.handlePre.cost 1689
  let qPostM : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then R0_c.handlePost.cost else min R0_c.handlePost.cost 1689
  let wPreM : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then xPO / 64 else (98 * nIO + 10 * w + 1600000) / 64
  have hQSum :
      (R0_c.init.cost + qTot * max (qPreM 0) (qPreM 1) +
        max R0_c.chDone.cost (R0_c.resume.cost + qTot * max (qPostM 0) (qPostM 1)) + R0_c.finish.cost ≤ 2 * c_min) ∨
      (R0_c.init.cost + counts 0 * max (qPreM 0) (qPostM 0) +
        counts 1 * max (qPreM 1) (qPostM 1) + max R0_c.chDone.cost R0_c.resume.cost + R0_c.finish.cost ≤ 2 * c_min) := by
    have hmin : c_min = min c c_K := rfl
    rw [hmin]
    rcases le_total c c_K with h | h
    · rw [min_eq_left h]; left
      have hm1 : max (qPreM 0) (qPreM 1) = R0_c.handlePre.cost := by
        dsimp only [qPreM]; simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
        exact max_eq_left (Nat.min_le_left _ _)
      have hm2 : max (qPostM 0) (qPostM 1) = R0_c.handlePost.cost := by
        dsimp only [qPostM]; simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
        exact max_eq_left (Nat.min_le_left _ _)
      rw [hm1, hm2]
      have h1 : R0_c.handlePre.cost ≤
          max (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt).uCost
            (max R0_c.handlePre.cost R0_c.handlePost.cost + (e2eTargetGameCodec S ℓ Pt).codecCost) :=
        ((le_max_left _ _).trans (Nat.le_add_right _ _)).trans (le_max_right _ _)
      have h2 : R0_c.handlePost.cost ≤
          max (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt).uCost
            (max R0_c.handlePre.cost R0_c.handlePost.cost + (e2eTargetGameCodec S ℓ Pt).codecCost) :=
        ((le_max_right _ _).trans (Nat.le_add_right _ _)).trans (le_max_right _ _)
      have hmA := Nat.mul_le_mul_left qTot h1
      have hmB := Nat.mul_le_mul_left qTot h2
      have hU : R0_c.totalCost qTot ≤ c := hCostO_U
      unfold TwoStageCostedReduction.totalCost at hU
      clear * - hU hmA hmB; omega
    · rw [min_eq_right h]; right
      have hm0 : max (qPreM 0) (qPostM 0) = max R0_c.handlePre.cost R0_c.handlePost.cost := rfl
      have hm1 : max (qPreM 1) (qPostM 1) ≤ 1689 := by
        dsimp only [qPreM, qPostM]; simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
        exact max_le (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      rw [hm0]
      have hMul := Nat.mul_le_mul_left (counts 1) hm1
      have hFull : R0_c.init.cost + R0_c.chDone.cost + R0_c.resume.cost + R0_c.finish.cost +
          counts 0 * max R0_c.handlePre.cost R0_c.handlePost.cost + counts 1 * 1689 ≤ 2 * c_K := hCostO_full
      clear * - hFull hMul; omega
  have hWSum :
      0 + counts 0 * max (wPreM 0) (wPreM 0) + counts 1 * max (wPreM 1) (wPreM 1) +
        max 3906 0 + xF / 64 ≤ W_R_exec := by
    dsimp only [W_R_exec, wPreM]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, max_self, Nat.zero_add]
    clear * -; omega
  have hKind01 : ∀ t : (BhG S ℓ).Domain, bhQueryKind t = 0 ∨ ∃ sec, t = .inl (.inl (.roQuery sec)) := by
    rintro ((kq | _) | _)
    · cases kq with | roQuery sec => exact Or.inr ⟨sec, rfl⟩ | _ => exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  have hQLe6 : Rp'.init.cost ≤ R.tInit ∧ (∀ gq, qPreK (bhQueryKind gq) ≤ stepFuel w R.tPre R.tPreK ws.game gq) ∧
      Rp'.chDone.cost ≤ R.tCD ∧ Rp'.resume.cost ≤ R.tRes ∧
      (∀ gq, qPostK (bhQueryKind gq) ≤ stepFuel w R.tPost R.tPostK ws.game gq) ∧
      Rp'.finish.cost ≤ R.tFin := by
    have hCL : ∀ {Γ u} (pc : PhaseCode) (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ u),
        cm.cost ≤ phaseFuel 35 pc cm := fun pc cm => by unfold phaseFuel; omega
    refine ⟨hCL _ _, fun gq => ?_, hCL _ _, hCL _ _, fun gq => ?_, hCL _ _⟩
    · rcases hKind01 gq with hk0 | ⟨_, rfl⟩
      · have hgk : ws.game.kind gq = 0 := by change (bhQueryKind gq).val = 0; rw [hk0]; rfl
        dsimp only [qPreK, R, withKindFuels2, stepFuel]
        rw [hk0, hgk]; simp only [Fin.val_zero, ↓reduceIte, List.getD_cons_zero]
        exact le_min (hCL _ _) ((hCL _ _).trans (Nat.le_add_right _ _))
      · dsimp only [qPreK, R, withKindFuels2, stepFuel]
        change min Rp'.handlePre.cost (122 * 1690) ≤
          min a₁ (b₁ + _root_.MainSecurity.runnerIOK * ((ws.game.encQ _).length / w + 1))
        exact le_min ((Nat.min_le_left _ _).trans (hCL _ _))
          ((Nat.min_le_right _ _).trans (by dsimp only [b₁]; omega))
    · rcases hKind01 gq with hk0 | ⟨_, rfl⟩
      · have hgk : ws.game.kind gq = 0 := by change (bhQueryKind gq).val = 0; rw [hk0]; rfl
        dsimp only [qPostK, R, withKindFuels2, stepFuel]
        rw [hk0, hgk]; simp only [Fin.val_zero, ↓reduceIte, List.getD_cons_zero]
        exact le_min (hCL _ _) ((hCL _ _).trans (Nat.le_add_right _ _))
      · dsimp only [qPostK, R, withKindFuels2, stepFuel]
        change min Rp'.handlePost.cost (122 * 1690) ≤
          min a₂ (b₂ + _root_.MainSecurity.runnerIOK * ((ws.game.encQ _).length / w + 1))
        exact le_min ((Nat.min_le_left _ _).trans (hCL _ _))
          ((Nat.min_le_right _ _).trans (by dsimp only [b₂]; omega))
  exact ⟨hStatic, ⟨hFitsIO, hFitsSR, hHB_le⟩, hRoom, hLay, hTotTime, hKB2, hSplitSlack,
    ⟨hDeltaLe, hDelta_ge, hFuelA1_ge, hFuelA2_ge⟩, ⟨hHmax_tch_le, hHmax_le⟩, ⟨hQSum, hWSum⟩, hQLe6⟩

set_option maxHeartbeats 600000 in
private theorem hndlPrefix_finish_mprimQB_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (hRpEq : Rp' = hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k) :
    let R0_c := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    ∀ ρ, IsQueryBoundP (Rp'.finish.eval ρ)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) R0_c.finish.cost := by
  subst hRpEq
  intro R0_c ρ
  let R0_h := hndlPrefixRedRaw S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst k
  have hFinRawCostLe : R0_h.finish.cost ≤ R0_c.finish.cost :=
    hndlPrefixRedRaw_finish_cost_le S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst k
  let fn := Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionReSampFn ℓ Pt w hw0
  let I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) fn
  let P1 : (ℕ ⊕ ((MPrimG ℓ Pt).Domain ⊕ (SessG ℓ).Domain)) → Prop :=
    fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  have hcost : ∀ o io, Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP o = some io →
      1 ≤ (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost o :=
    fun o io hio => (htbl o io hio).1
  have hM1F : ∀ i : ℕ ⊕ (SessG ℓ).Domain,
      modelCls ℓ Pt (SessG ℓ).Domain 1
        ((Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ)).emb i) = false := by
    intro i; cases i <;> rfl
  have hwTag : ∀ g z,
      P1 ((Computational.Proofs.ReductionDsl.OpQuery.withOpQ I
        (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
        (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I)).enc g z) →
      1 ≤ Computational.Proofs.WordRAM.Form1.LiftModelCaps.wOp I
        (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
        (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) g := by
    rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
    · exact le_rfl
    · cases hs
    · change modelCls ℓ Pt (SessG ℓ).Domain 1
        ((Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ)).emb (I.enc g z)) = true at hp
      exact absurd hp (by simp [hM1F])
  have hF0 : ∀ {ι₀ : Type} {spec₀ : OracleSpec ι₀} {α : Type} (X : OracleComp spec₀ α),
      X.IsQueryBoundP (fun _ => False) 0 := by
    intro ι₀ spec₀ α X
    induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind t _ ih =>
      rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl id, fun u => by simp [ih u]⟩
  have hU_op : ∀ m', ((Computational.Proofs.ReductionDsl.OpQuery.withOpQ I
      (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
      (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
      (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I)).fwdU m').IsQueryBoundP P1 0 :=
    Computational.Proofs.WordRAM.Form1.LiftModelCaps.fwdU_withOpQ_isQueryBoundP_zero P1
      (fun m'' => by dsimp only [P1]; simp only [hM1F, Bool.false_eq_true]; exact hF0 (I.fwdU m''))
  have hEv : (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).finish.eval ρ =
      (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (SessG ℓ))
        (Computational.Proofs.ReductionDsl.OpQuery.liftC I
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
          (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I)
          (reSampC fn R0_h.finish))).eval ρ :=
    Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds.hndlPrefixRedGuarded_finish_eval
      S ℓ MP qep w hw0 b qStart qDR qInst k ρ
  rw [hEv]
  have hInl : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (c0 : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
          (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I)) Γ u)
      (ρ' : Env Γ),
      IsQueryBoundP (c0.eval ρ') P1 R0_c.finish.cost →
      IsQueryBoundP ((Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (SessG ℓ)) c0).eval ρ')
        P1 R0_c.finish.cost := fun c0 ρ' hc => by
    rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_eval]; exact hc
  exact hInl _ ρ ((isQueryBoundP_liftC_reSampC_of_compQBound1_loc fn
    (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
    (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP)
    (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) P1 hcost hwTag hU_op
    (.static R0_h.finish ρ le_rfl)).mono hFinRawCostLe)

set_option maxHeartbeats 600000 in
private theorem hndlPrefix_pre_abs_loc {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (w nIO nAns qTot S_R xPO qPreCost : ℕ)
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hnAns_le : nAns ≤ nIO)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) nIO)
    (hA_qcs : qcs.A = prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) nIO)
    (hqc_qcs : qcs.qc = prefixLiftQueryCode ℓ Pt MP w (hwPos hWin) (hwFour hWin) (9 * ℓ + 2 ^ 23) nIO)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ)
    (qPreK : Fin 2 → ℕ)
    (XS₁ : Env [Rp'.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (Inv1 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp'.π.denote → Rp'.σ.denote → Prop)
    (Reach1 : ℕ → Rp'.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp'.π.denote → Rp'.σ.denote → Prop)
    (hNonempty : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt
      (MPrimG ℓ Pt + SessG ℓ) (ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)))
    (hE_okOn : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E)
    (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt) qcs.A 35
      (prefixSampCode ℓ Pt MP w (hwPos hWin)))
    (hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt)
      (prefixLiftWireShortAns ℓ Pt MP w (hwPos hWin) nAns) w RAMMacros.none (aEnc ℓ Pt)
      qcs.A 35 e2eActiveTag qcs.qc)
    (hqc_canon : ∀ (Q : ∀ g : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
      ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop),
      QueryCodeCanonOn (O := atomicPureOps ℓ Pt)
        (prefixLiftWireShortAns ℓ Pt MP w (hwPos hWin) nAns) Q
        (prefixLiftExactBuf MP (hwPos hWin) Q) w (aEnc ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc)
    (hXBP : CompXB qcs.A E (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc)
      Rp'.handlePre XS₁)
    (hOpsPre : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp'.handlePre)
    (hActPre : QueriesIn e2eActiveTag Rp'.handlePre)
    (hRoomPre : compReq E (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc)
      Rp'.handlePre ≤ rc.pre.room)
    (hQLePre : ∀ gq : (BhG S ℓ).Domain,
      let R := withKindFuels2
        (compileRed2B 35 w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc) Rp' rc)
        [a₁, b₁] [a₂, b₂]
      qPreK (bhQueryKind gq) ≤ stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq)
    (hQCapPre : ∀ (s : Rp'.σ.denote) (gq : (BhG S ℓ).Domain),
      compCostAtL Rp'.handlePre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) ≤
        qPreK (bhQueryKind gq))
    (hQBPre : ∀ (gq : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePre.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)))
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true)
        (if bhQueryKind gq = 1 then min qPreCost 1689 else qPreCost))
    (hXS1_le : ∀ m (gq : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      (BitCodec.encode gq).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      XS₁ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) ≤ xPO)
    (hRoX1 : ∀ (s : Rp'.σ.denote) (sec : SignalPqxdh.Bytes),
      (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length ≤ nIO →
      XS₁ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * nIO + 10 * w + 1600000)
    (hFitsPre : ∀ m (gq : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      (BitCodec.encode gq).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)))
    (hQFit1 : ∀ (gq : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      compQFit qcs.A (prefixNoSessQDom ℓ Pt MP w (hwPos hWin)) Rp'.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)))
    (hReachPre : ∀ m (gq : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      (BitCodec.encode gq).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      (∀ r s', .inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
          (wireEval Rp'.handlePre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil))) →
        Reach1 m s') ∧
      (∀ ch pv s', .inr (ch, pv, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
          (wireEval Rp'.handlePre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil))) →
        ReachP gq pv s'))
    (hDSPre : ∀ m (gq : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs) (s : Rp'.σ.denote),
      (BitCodec.encode gq).length ≤ nIO → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
      let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
      let ws := prefixWire S ℓ Pt
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      rc.pre.tPre + (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc gq) .nil)) +
        XS₁ (.cons s (.cons (Cd.qenc gq) .nil))) + rc.pre.tSuf + 1 ≤
          stepFuel w R.tPre R.tPreK ws.game gq ∧
      DesSerOKG (prefixLiftIface ℓ Pt MP w (hwPos hWin)) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
        qcs.A rc.pre (compilePhase w E EC rc.pre Rp'.handlePre) (compLen E EC Rp'.handlePre)
        (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc gq) .nil)) +
          XS₁ (.cons s (.cons (Cd.qenc gq) .nil)))
        snap (BitCodec.encode gq) Rp'.handlePre (.cons s (.cons (Cd.qenc gq) .nil)) id
        (fun p v => match v with
          | .inl (r, s') =>
              ∃ resp : List Bool, p.1 = false :: resp ∧
                resp = BitCodec.encode (ws.game.decR gq resp) ∧
                ws.game.decR gq resp = Cd.rdec gq r ∧
                (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) gq (Cd.rdec gq r) ∧
                  BhAnsWordWFSat w S ℓ gq (Cd.rdec gq r)) ∧
                Inv1 m p.2 s'
          | .inr (ch, pv, s') =>
              (∃ sid, gq = .inl (.inr (.startDR sid))) ∧
              ∃ chBits : List Bool, p.1 = true :: chBits ∧
                chBits.length = 768 ∧
                ws.cCh.decode chBits = some (ch, []) ∧
                ws.cCh.decodeOut chBits = ch ∧
                InvP gq p.2 pv s'))
    (hTchPre : ∀ m (snap : RAMSnapshot numRegs) (s : Rp'.σ.denote) (gq : (BhG S ℓ).Domain),
      m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (prefixLiftWireShortAns ℓ Pt MP w (hwPos hWin) nAns)
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w (hwPos hWin))) w RAMMacros.none
            (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc)
              rc.pre Rp'.handlePre) fuel snap (BitCodec.encode gq)) →
        ∀ a ∈ c_end.touched, a < S_R) :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    let ws := prefixWire S ℓ Pt
    let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qPreM : Fin 2 → ℕ := fun ki => if ki.val = 0 then qPreCost else min qPreCost 1689
    let wPreM : Fin 2 → ℕ := fun ki =>
      if ki.val = 0 then xPO / 64 else (98 * nIO + 10 * w + 1600000) / 64
    ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : Rp'.σ.denote) (gq : (BhG S ℓ).Domain),
      m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s → memOK snap.touched →
      (BitCodec.encode gq).length ≤ nIO →
      let ki := bhQueryKind gq
      let tPre := stepFuel w R.tPre R.tPreK ws.game gq
      (∃ Q ≤ tPre, RAMPhaseHaltsStepAt (MPrimG ℓ Pt + SessG ℓ) w R.handlePreP tPre Q S_R ansChal memOK
        (fun outBits snap' =>
          match outBits with
          | true :: chBits =>
              (∃ sid, gq = .inl (.inr (.startDR sid))) ∧
              chBits.length = 768 ∧
              (∃ ctx remC, ws.cCh.decode chBits = some (ctx, remC)) ∧
              ∃ pv s', InvP gq snap' pv s' ∧ ReachP gq pv s'
          | false :: respBits =>
              respBits = BitCodec.encode (ws.game.decR gq respBits) ∧
              (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) gq (ws.game.decR gq respBits) ∧
                BhAnsWordWFSat w S ℓ gq (ws.game.decR gq respBits)) ∧
              ∃ s', Inv1 m snap' s' ∧ Reach1 m s'
          | [] => True)
        snap (BitCodec.encode gq)) ∧
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.handlePreP tPre (qPreM ki) ansChal
        snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt (MPrimG ℓ Pt + SessG ℓ) w R.handlePreP tPre (wPreM ki) ansChal
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK1 Pt ℓ) R.handlePreP tPre
        ansChal snap (BitCodec.encode gq) := by
  intro _ EC R ws ansChal memOK qPreM wPreM m snap s gq hm hI1 hR1 hMem hLen ki tPre
  let hw0 : 0 < w := hwPos hWin
  let hw4 : 4 ≤ w := hwFour hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by clear * - hw192; omega
  let sc := prefixSampCode ℓ Pt MP w hw0
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  have hKind01 : ∀ t : (BhG S ℓ).Domain, bhQueryKind t = 0 ∨ ∃ sec, t = .inl (.inl (.roQuery sec)) := by
    rintro ((kq | _) | _)
    · cases kq with
      | roQuery sec => exact Or.inr ⟨sec, rfl⟩
      | _ => exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  obtain ⟨hFuel, hdsP⟩ := hDSPre m gq snap s hLen hm hI1 hR1
  rw [sEnc_eq_aEnc ℓ Pt] at hdsP
  have hGenCl := concreteCompileComp_cleanAtL_on P_wire E sc qcs.qc hE_okOn hsc_ok hqc_clean
    (by decide) hw35 hXBP hOpsPre hActPre
  let postPre : List Bool → RAMSnapshot numRegs → Prop := fun outBits snap' =>
    match outBits with
    | true :: chBits =>
        (∃ sid, gq = .inl (.inr (.startDR sid))) ∧
        chBits.length = 768 ∧
        (∃ ctx remC, ws.cCh.decode chBits = some (ctx, remC)) ∧
        ∃ pv s', InvP gq snap' pv s' ∧ ReachP gq pv s'
    | false :: respBits =>
        respBits = BitCodec.encode (ws.game.decR gq respBits) ∧
        (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) gq (ws.game.decR gq respBits) ∧
          BhAnsWordWFSat w S ℓ gq (ws.game.decR gq respBits)) ∧
        ∃ s', Inv1 m snap' s' ∧ Reach1 m s'
    | [] => True
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hHaltP := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.ramPhaseHaltsAt_of_clean_wireIso_q
      e_iso w RAMMacros.none (aEnc ℓ Pt) qcs.A rc.pre Rp'.handlePre
      (.cons s (.cons (Cd.qenc gq) .nil)) id _
      tPre (qPreK (bhQueryKind gq)) S_R ansChal
      snap (BitCodec.encode gq) postPre hGenCl hRoomPre le_rfl (hQCapPre s gq) hFuel
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsPre m gq s hLen hm hR1)
      hdsP (fun ho => hTchPre m snap s gq hm hI1 hR1 hLen hMem tPre ho) (fun _ _ => trivial)
      (fun outBits snap' v _ hv hRel => by
        dsimp only [postPre]
        rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
        · obtain ⟨resp, hp1, hEnc, hDec, hROK, hI1'⟩ := hRel
          dsimp only at hp1 hI1'
          rw [hp1]
          exact ⟨hEnc, hDec.symm ▸ hROK, s', hI1', (hReachPre m gq s hLen hm hR1).1 r s' hv⟩
        · obtain ⟨hpau, chBits, hp1, h768, hDec, _, hIP'⟩ := hRel
          dsimp only at hp1 hIP'
          rw [hp1]
          exact ⟨hpau, h768, ⟨ch, [], hDec⟩, pv, s', hIP', (hReachPre m gq s hLen hm hR1).2 ch pv s' hv⟩)
    exact ⟨qPreK (bhQueryKind gq), hQLePre gq,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose.ramPhaseHaltsStepAt_mono_post
        (MPrimG ℓ Pt + SessG ℓ) (fun _ _ h => h.1)
        (Computational.Proofs.WordRAM.Compile.Touched.NativePhase.ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
          (MPrimG ℓ Pt + SessG ℓ) hw0 hNonempty le_rfl hHaltP
          (fun hm' => Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose.touched_wireIso
            e_iso ansChal (fun ho => hTchPre m snap s gq hm hI1 hR1 hLen hMem tPre ho) hm'))⟩
  · rw [show qPreM ki = (if bhQueryKind gq = 1 then min qPreCost 1689 else qPreCost) by
        rcases hKind01 gq with hk0 | ⟨_, rfl⟩
        · dsimp only [ki, qPreM]; rw [hk0]; rfl
        · rfl]
    exact prefixPhase_mprimCountAt_loc MP hw0 hw4 hw192 hA_qcs hqc_qcs E hE_okOn hsc_ok hqc_clean
      rc.pre Rp'.handlePre (.cons s (.cons (Cd.qenc gq) .nil)) hXBP (hQBPre gq s)
      hOpsPre hActPre hRoomPre le_rfl hFuel snap (BitCodec.encode gq) hdsP
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsPre m gq s hLen hm hR1)
  · rcases hKind01 gq with hk0 | ⟨sec, rfl⟩
    · have hwEq : wPreM ki = xPO / 64 := by dsimp only [ki, wPreM]; rw [hk0]; rfl
      rw [hwEq]
      exact prefixPhase_mprimWordsAt_loc hLaw MP hw0 hw4 hw64 hw192 hnAns_le hA_qcs hqc_qcs
        E hE_okOn hsc_ok hqc_clean (hqc_canon (fun _ _ => True)) rc.pre Rp'.handlePre
        (.cons s (.cons (Cd.qenc gq) .nil)) (xCap := xPO) hXBP
        (hXS1_le m gq s hLen hm hR1) hOpsPre hActPre hRoomPre le_rfl hFuel snap
        (BitCodec.encode gq) hdsP
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsPre m gq s hLen hm hR1)
    · exact prefixPhase_mprimWordsAt_loc hLaw MP hw0 hw4 hw64 hw192 hnAns_le hA_qcs hqc_qcs
        E hE_okOn hsc_ok hqc_clean (hqc_canon (fun _ _ => True)) rc.pre Rp'.handlePre
        (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil))
        (xCap := 98 * nIO + 10 * w + 1600000) hXBP
        (hRoX1 s sec hLen) hOpsPre hActPre hRoomPre le_rfl hFuel snap
        (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)) hdsP
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsPre m _ s hLen hm hR1)
  · have hGenCan := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon.concreteCompileComp_canonAtL_on
      E sc qcs.qc hE_okOn hsc_ok (hqc_canon (prefixNoSessQDom ℓ Pt MP w hw0)) (by decide) hw35
      hXBP hOpsPre hActPre
    exact ramPhaseCanonQueriesWhere_mono (MPrimG ℓ Pt + SessG ℓ)
      (fun _ _ h => prefixLiftExactBuf_imp_flat1_hndl h)
      (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso ansChal w (aEnc ℓ Pt) qcs.A
        (prefixNoSessQDom ℓ Pt MP w hw0) (prefixLiftExactBuf MP hw0 (prefixNoSessQDom ℓ Pt MP w hw0))
        rc.pre Rp'.handlePre hGenCan hRoomPre
        (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc gq) .nil)) +
          XS₁ (.cons s (.cons (Cd.qenc gq) .nil)))
        tPre snap (BitCodec.encode gq) (.cons s (.cons (Cd.qenc gq) .nil)) le_rfl id _
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsPre m gq s hLen hm hR1)
        (wireQDom_of_compQFit _ _ _ (hQFit1 gq s)) hdsP)

set_option maxHeartbeats 600000 in
private theorem hndlPrefix_post_abs_loc {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (w nIO nAns qTot S_R xPO qPostCost : ℕ)
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hnAns_le : nAns ≤ nIO)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) nIO)
    (hA_qcs : qcs.A = prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) nIO)
    (hqc_qcs : qcs.qc = prefixLiftQueryCode ℓ Pt MP w (hwPos hWin) (hwFour hWin) (9 * ℓ + 2 ^ 23) nIO)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ)
    (qPostK : Fin 2 → ℕ)
    (XS₂ : Env [Rp'.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (Inv2 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop)
    (Reach2 : ℕ → Rp'.σ.denote → Prop)
    (hNonempty : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt
      (MPrimG ℓ Pt + SessG ℓ) (ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)))
    (hE_okOn : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E)
    (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt) qcs.A 35
      (prefixSampCode ℓ Pt MP w (hwPos hWin)))
    (hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt)
      (prefixLiftWireShortAns ℓ Pt MP w (hwPos hWin) nAns) w RAMMacros.none (aEnc ℓ Pt)
      qcs.A 35 e2eActiveTag qcs.qc)
    (hqc_canon : ∀ (Q : ∀ g : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
      ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop),
      QueryCodeCanonOn (O := atomicPureOps ℓ Pt)
        (prefixLiftWireShortAns ℓ Pt MP w (hwPos hWin) nAns) Q
        (prefixLiftExactBuf MP (hwPos hWin) Q) w (aEnc ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc)
    (hXBO : CompXB qcs.A E (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc)
      Rp'.handlePost XS₂)
    (hOpsPost : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp'.handlePost)
    (hActPost : QueriesIn e2eActiveTag Rp'.handlePost)
    (hRoomPost : compReq E (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc)
      Rp'.handlePost ≤ rc.post.room)
    (hQLePost : ∀ gq : (BhG S ℓ).Domain,
      let R := withKindFuels2
        (compileRed2B 35 w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc) Rp' rc)
        [a₁, b₁] [a₂, b₂]
      qPostK (bhQueryKind gq) ≤ stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq)
    (hQCapPost : ∀ (s : Rp'.σ.denote) (gq : (BhG S ℓ).Domain),
      compCostAtL Rp'.handlePost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) ≤
        qPostK (bhQueryKind gq))
    (hQBPost : ∀ (gq : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePost.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)))
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true)
        (if bhQueryKind gq = 1 then min qPostCost 1689 else qPostCost))
    (hXS2_le : ∀ m (gq : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      (BitCodec.encode gq).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      XS₂ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) ≤ xPO)
    (hRoX2 : ∀ (s : Rp'.σ.denote) (sec : SignalPqxdh.Bytes),
      (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length ≤ nIO →
      XS₂ (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * nIO + 10 * w + 1600000)
    (hFitsPost : ∀ m (gq : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      (BitCodec.encode gq).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.handlePost
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)))
    (hQFitPost : ∀ (gq : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      (BitCodec.encode gq).length ≤ nIO →
      compQFit qcs.A (prefixStage2QDom ℓ Pt MP w nIO (hwPos hWin)) Rp'.handlePost
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)))
    (hReachPost : ∀ m (gq : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      (BitCodec.encode gq).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
        (wireEval Rp'.handlePost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil))),
        Reach2 m v.2)
    (hDSPost : ∀ m (gq : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs) (s : Rp'.σ.denote),
      (BitCodec.encode gq).length ≤ nIO → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
      let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
      let ws := prefixWire S ℓ Pt
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      rc.post.tPre + (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil)) +
        XS₂ (.cons s (.cons (Cd.qenc gq) .nil))) + rc.post.tSuf + 1 ≤
          stepFuel w R.tPost R.tPostK ws.game gq ∧
      DesSerOKG (prefixLiftIface ℓ Pt MP w (hwPos hWin)) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
        qcs.A rc.post (compilePhase w E EC rc.post Rp'.handlePost) (compLen E EC Rp'.handlePost)
        (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil)) +
          XS₂ (.cons s (.cons (Cd.qenc gq) .nil)))
        snap (BitCodec.encode gq) Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil))
        (fun p => (Cd.rdec gq p.1, p.2))
        (fun p q => p.1 = BitCodec.encode (ws.game.decR gq p.1) ∧ ws.game.decR gq p.1 = q.1 ∧ Inv2 m p.2 q.2))
    (hTchPost : ∀ m (snap : RAMSnapshot numRegs) (s : Rp'.σ.denote) (gq : (BhG S ℓ).Domain),
      m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (prefixLiftWireShortAns ℓ Pt MP w (hwPos hWin) nAns)
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w (hwPos hWin))) w RAMMacros.none
            (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc)
              rc.post Rp'.handlePost) fuel snap (BitCodec.encode gq)) →
        ∀ a ∈ c_end.touched, a < S_R) :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    let ws := prefixWire S ℓ Pt
    let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qPostM : Fin 2 → ℕ := fun ki => if ki.val = 0 then qPostCost else min qPostCost 1689
    let wPreM : Fin 2 → ℕ := fun ki =>
      if ki.val = 0 then xPO / 64 else (98 * nIO + 10 * w + 1600000) / 64
    ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : Rp'.σ.denote) (gq : (BhG S ℓ).Domain),
      m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s → memOK snap.touched →
      (BitCodec.encode gq).length ≤ nIO →
      let ki := bhQueryKind gq
      let tPost := stepFuel w R.tPost R.tPostK ws.game gq
      (∃ Q ≤ tPost, RAMPhaseHaltsStepAt (MPrimG ℓ Pt + SessG ℓ) w R.handlePostP tPost Q S_R ansChal memOK
        (fun respBits snap' =>
          respBits = [] ∨
            (respBits = BitCodec.encode (ws.game.decR gq respBits) ∧
              (isBhDlOrIj gq → respBits.length ≤ 8 * ℓ + 1024) ∧
              ∃ s', Inv2 m snap' s' ∧ Reach2 m s'))
        snap (BitCodec.encode gq)) ∧
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.handlePostP tPost (qPostM ki) ansChal
        snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt (MPrimG ℓ Pt + SessG ℓ) w R.handlePostP tPost (wPreM ki) ansChal
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK2 Pt ℓ nIO)
        R.handlePostP tPost ansChal snap (BitCodec.encode gq) := by
  intro _ EC R ws ansChal memOK qPostM wPreM m snap s gq hm hI2 hR2 hMem hLen ki tPost
  let hw0 : 0 < w := hwPos hWin
  let hw4 : 4 ≤ w := hwFour hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by clear * - hw192; omega
  let sc := prefixSampCode ℓ Pt MP w hw0
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  have hKind01 : ∀ t : (BhG S ℓ).Domain, bhQueryKind t = 0 ∨ ∃ sec, t = .inl (.inl (.roQuery sec)) := by
    rintro ((kq | _) | _)
    · cases kq with
      | roQuery sec => exact Or.inr ⟨sec, rfl⟩
      | _ => exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  obtain ⟨hFuel, hdsO⟩ := hDSPost m gq snap s hLen hm hI2 hR2
  have hdsO_a : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (aEnc ℓ Pt) qcs.A
      rc.post (compilePhase w E EC rc.post Rp'.handlePost) (compLen E EC Rp'.handlePost)
      (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil)) +
        XS₂ (.cons s (.cons (Cd.qenc gq) .nil)))
      snap (BitCodec.encode gq) Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil))
      (fun p => (Cd.rdec gq p.1, p.2))
      (fun p q => p.1 = BitCodec.encode (ws.game.decR gq p.1) ∧ ws.game.decR gq p.1 = q.1 ∧ Inv2 m p.2 q.2) := by
    rw [← sEnc_eq_aEnc ℓ Pt]; exact hdsO
  have hGenCl := concreteCompileComp_cleanAtL_on P_wire E sc qcs.qc hE_okOn hsc_ok hqc_clean
    (by decide) hw35 hXBO hOpsPost hActPost
  let postPost : List Bool → RAMSnapshot numRegs → Prop := fun respBits snap' =>
    respBits = [] ∨
      (respBits = BitCodec.encode (ws.game.decR gq respBits) ∧
        (isBhDlOrIj gq → respBits.length ≤ 8 * ℓ + 1024) ∧
        ∃ s', Inv2 m snap' s' ∧ Reach2 m s')
  have hEnvFitO : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons (Cd.qenc gq) .nil)) :=
    envFitsW_of_desSerOKG_loc hdsO_a
  have hCFitO : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil)) := by
    rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsPost m gq s hLen hm hR2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hHaltO := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.ramPhaseHaltsAt_of_clean_wireIso_q
      e_iso w RAMMacros.none (aEnc ℓ Pt) qcs.A rc.post Rp'.handlePost
      (.cons s (.cons (Cd.qenc gq) .nil)) (fun p => (Cd.rdec gq p.1, p.2))
      (fun p q => p.1 = BitCodec.encode (ws.game.decR gq p.1) ∧ ws.game.decR gq p.1 = q.1 ∧ Inv2 m p.2 q.2)
      tPost (qPostK (bhQueryKind gq)) S_R ansChal
      snap (BitCodec.encode gq) postPost hGenCl hRoomPost le_rfl (hQCapPost s gq) hFuel
      hCFitO
      hdsO_a (fun ho => hTchPost m snap s gq hm hI2 hR2 hLen hMem tPost ho) (fun _ _ => Or.inl rfl)
      (fun _ _ v _ hv hRel =>
        Or.inr ⟨hRel.1, fun hDI => by
          have hVFit := Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w (aEnc ℓ Pt)
            qcs.A Rp'.handlePost _ hEnvFitO hCFitO v hv
          have hDecZ := hRel.2.1
          dsimp only at hDecZ
          have h0 := encode_rdec_dlIj_le_of_valFitsW_loc hw192 gq hDI v.1 hVFit.1
          rwa [← hDecZ, ← hRel.1] at h0,
          v.2, hRel.2.2, hReachPost m gq s hLen hm hR2 v hv⟩)
    exact ⟨qPostK (bhQueryKind gq), hQLePost gq,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose.ramPhaseHaltsStepAt_mono_post
        (MPrimG ℓ Pt + SessG ℓ) (fun _ _ h => h.1)
        (Computational.Proofs.WordRAM.Compile.Touched.NativePhase.ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
          (MPrimG ℓ Pt + SessG ℓ) hw0 hNonempty le_rfl hHaltO
          (fun hm' => Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose.touched_wireIso
            e_iso ansChal (fun ho => hTchPost m snap s gq hm hI2 hR2 hLen hMem tPost ho) hm'))⟩
  · rw [show qPostM ki = (if bhQueryKind gq = 1 then min qPostCost 1689 else qPostCost) by
        rcases hKind01 gq with hk0 | ⟨_, rfl⟩
        · dsimp only [ki, qPostM]; rw [hk0]; rfl
        · rfl]
    exact prefixPhase_mprimCountAt_loc MP hw0 hw4 hw192 hA_qcs hqc_qcs E hE_okOn hsc_ok hqc_clean
      rc.post Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil)) hXBO (hQBPost gq s)
      hOpsPost hActPost hRoomPost le_rfl hFuel snap (BitCodec.encode gq) hdsO_a
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsPost m gq s hLen hm hR2)
  · rcases hKind01 gq with hk0 | ⟨sec, rfl⟩
    · have hwEq : wPreM ki = xPO / 64 := by dsimp only [ki, wPreM]; rw [hk0]; rfl
      rw [hwEq]
      exact prefixPhase_mprimWordsAt_loc hLaw MP hw0 hw4 hw64 hw192 hnAns_le hA_qcs hqc_qcs
        E hE_okOn hsc_ok hqc_clean (hqc_canon (fun _ _ => True)) rc.post Rp'.handlePost
        (.cons s (.cons (Cd.qenc gq) .nil)) (xCap := xPO) hXBO
        (hXS2_le m gq s hLen hm hR2) hOpsPost hActPost hRoomPost le_rfl hFuel snap
        (BitCodec.encode gq) hdsO_a
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsPost m gq s hLen hm hR2)
    · exact prefixPhase_mprimWordsAt_loc hLaw MP hw0 hw4 hw64 hw192 hnAns_le hA_qcs hqc_qcs
        E hE_okOn hsc_ok hqc_clean (hqc_canon (fun _ _ => True)) rc.post Rp'.handlePost
        (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil))
        (xCap := 98 * nIO + 10 * w + 1600000) hXBO
        (hRoX2 s sec hLen) hOpsPost hActPost hRoomPost le_rfl hFuel snap
        (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)) hdsO_a
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsPost m _ s hLen hm hR2)
  · have hGenCan := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon.concreteCompileComp_canonAtL_on
      E sc qcs.qc hE_okOn hsc_ok (hqc_canon (prefixStage2QDom ℓ Pt MP w nIO hw0)) (by decide) hw35
      hXBO hOpsPost hActPost
    exact ramPhaseCanonQueriesWhere_mono (MPrimG ℓ Pt + SessG ℓ)
      (fun _ _ h => prefixLiftExactBuf_imp_flat2_hndl h)
      (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso ansChal w (aEnc ℓ Pt) qcs.A
        (prefixStage2QDom ℓ Pt MP w nIO hw0)
        (prefixLiftExactBuf MP hw0 (prefixStage2QDom ℓ Pt MP w nIO hw0))
        rc.post Rp'.handlePost hGenCan hRoomPost
        (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil)) +
          XS₂ (.cons s (.cons (Cd.qenc gq) .nil)))
        tPost snap (BitCodec.encode gq) (.cons s (.cons (Cd.qenc gq) .nil)) le_rfl
        (fun p => (Cd.rdec gq p.1, p.2)) _
        hCFitO
        (wireQDom_of_compQFit _ _ _ (hQFitPost gq s hLen)) hdsO_a)

set_option maxHeartbeats 800000 in
private theorem hndlPrefix_pack_abs_loc {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (hLam : MP.sp.lam = 0)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (hnMin : modelWireMin ≤ n)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {k : ℕ} (hk : k < qStart)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w) (hTwoEq : twoOps = compTwoOpsInst ℓ Pt w hWin)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hQcsEq : qcs = prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (hRpEq : Rp' = hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    Nonempty (HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k) := by
  let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
  let hw0 : 0 < w := hwPos hWin
  let hw4 : 4 ≤ w := hwFour hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt := (ptWidth_eq_and_le hPtW).1
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let counts := bhKindCounts b qStart qDR
  let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let c_K := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  let c_min := modelStepCostMin S ℓ qep b qStart qs
  let Rp'_c := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
  let R0_c := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let xPO := hndlPrefixXPO S ℓ MP qep n b qStart qs k
  let xF := hndlPrefixXF S ℓ qep b qStart qs
  let extraTbl := extraTblOfTwoOps twoOps
  let E := compFullEMF ℓ Pt w extraTbl
  let sc := prefixSampCode ℓ Pt MP w hw0
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qcs.qc
  let rc := guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xPO xPO xF
  let a₁ := phaseFuel 35 rc.pre Rp'.handlePre
  let a₂ := phaseFuel 35 rc.post Rp'.handlePost
  let b₁ := rc.pre.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.pre.tSuf + 1
  let b₂ := rc.post.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.post.tSuf + 1
  let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
  let ws := prefixWire S ℓ Pt
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
    modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
  let T_unif := 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
  let T_split := 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
  let W_R_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * nIO + 10 * w + 1600000) / 64) +
    3906 + xF / 64
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ := bhQueryTightTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
  let Δ_tch := bhQueryTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
  let PausedT : (BhG S ℓ).Domain → Prop := fun t => ∃ sid, t = .inl (.inr (.startDR sid))
  have hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt :=
    (congrArg TwoStageCostedReduction.σ hRpEq).trans rfl
  have hπ : Rp'.π = .opt .nat :=
    (congrArg TwoStageCostedReduction.π hRpEq).trans rfl
  let Inv1 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop := Inv1N w (aEnc ℓ Pt) HB Δ qTot qTot Rp'.σ
  let InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp'.π.denote → Rp'.σ.denote → Prop :=
    fun t => InvPQT S ℓ w FB HB Δ qTot qTot Pt Rp'.π Rp'.σ t
  let Inv2 : ℕ → RAMSnapshot numRegs → Rp'.σ.denote → Prop := Inv2N w (aEnc ℓ Pt) HB Δ qTot qTot Rp'.σ
  let Reach1 : ℕ → Rp'.σ.denote → Prop := fun m s =>
    hndlPrefixReach1 (Pt := Pt) S ℓ qep n b qStart qs k m (cast (congrArg Ty.denote hσ) s)
  let ReachP : (BhG S ℓ).Domain → Rp'.π.denote → Rp'.σ.denote → Prop := fun t pv s =>
    hndlPrefixReachP (Pt := Pt) S ℓ qep n b qStart qs t (cast (congrArg Ty.denote hπ) pv)
      (cast (congrArg Ty.denote hσ) s)
  let Reach2 : ℕ → Rp'.σ.denote → Prop := fun m s =>
    hndlPrefixReach2 (Pt := Pt) S ℓ qep n b qStart qs m (cast (congrArg Ty.denote hσ) s)
  obtain ⟨hHEqI, hHEqP, hHEqC, hHEqR, hHEqO⟩ :
      HEq Rp'.init Rp'_c.init ∧ HEq Rp'.handlePre Rp'_c.handlePre ∧
      HEq Rp'.chDone Rp'_c.chDone ∧ HEq Rp'.resume Rp'_c.resume ∧
      HEq Rp'.handlePost Rp'_c.handlePost := by
    subst hRpEq; exact hndlPrefixRedGuarded_heq_15_loc S ℓ MP qep w hw0 b qStart qDR qInst k
  have hE_eq : E = compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)) := by
    dsimp only [E, extraTbl]; rw [hTwoEq]
  have hEC_eq : EC = concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP w hw0)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc := by
    dsimp only [EC, sc]; rw [hQcsEq]
  obtain ⟨hEqCN, hReach6, hFits15, ⟨hPrePauseA, hPreAnsA, hResAnsA, hPostSer, hPostHonAns⟩,
      ⟨⟨hInitCost, hCdCost, hResCost⟩, hXI0, hXC, hXR0, hPreX, hPostX, hRoCost, hRoX,
        hQFit1, hQFit2, hQB15⟩⟩ :=
    hndlRp_phase15_transport_loc S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k hW
      E hE_eq EC hEC_eq Rp' Rp'_c hσ hπ rfl rfl hHEqI hHEqP hHEqC hHEqR hHEqO rfl
  rw [← hQcsEq] at hReach6 hFits15 hPrePauseA hPreAnsA hResAnsA hPostSer hXI0 hXC hXR0 hPreX hPostX hRoX hQFit1 hQFit2
  have hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp' := by
    rw [hRpEq]; exact hndlPrefixRedGuarded_opSize_le_cap S ℓ MP qep w nIO hWin b qStart qs hk hW
  have hAct : RedQueriesIn2 e2eActiveTag Rp' := by
    rw [hRpEq]; exact hndlPrefixRedGuarded_queriesIn_active S ℓ MP qep w hw0 b qStart qDR qInst k
  have hPow8 :
      QueriesIn (isPow8Tag (MP := MP) (hw0 := hw0)) Rp'.init ∧
      QueriesIn (isPow8Tag (MP := MP) (hw0 := hw0)) Rp'.chDone ∧
      QueriesIn (isPow8Tag (MP := MP) (hw0 := hw0)) Rp'.resume ∧
      QueriesIn (isPow8Tag (MP := MP) (hw0 := hw0)) Rp'.finish := by
    rw [hRpEq]; exact hndlPrefixRedGuarded_queriesIn_isPow8Tag S ℓ MP qep w hw0 b qStart qDR qInst k
  obtain ⟨hStatic, ⟨hFitsIO, hFitsSR, hHB_le⟩, hRoom, hLay, hTotTime, hKB2, hSplitSlack,
      ⟨hDeltaLe, hDelta_ge, hFuelA1_ge, hFuelA2_ge⟩, ⟨hHmax_tch_le, hHmax_le⟩,
      ⟨hQSum, hWSum⟩, hQLe6⟩ :=
    hndlPrefix_budgets_loc S ℓ MP hLam qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs hW hk
      twoOps hTwoEq qcs hQcsEq Rp' hRpEq hEqCN hCdCost
  have hnIO_28 : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound
      CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  have hnAns_le : nAns ≤ nIO := by
    dsimp only [nAns, nIO]; unfold sessionIOBound; omega
  have hnAns_pos : 1 ≤ nAns := by
    dsimp only [nAns]; unfold sessionGameAnsBound
      CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  have hFitsFin : ∀ m (s : Rp'.σ.denote) (bOut y : Bool), m ≤ qTot →
      PrefixReach2Tight (Pt := Pt) S ℓ nIO b qStart qTot m (cast (congrArg Ty.denote hσ) s) →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp'.finish (.cons s (.cons bOut (.cons y .nil))) := by
    subst hRpEq; subst hQcsEq
    exact fun m s bOut y hm hR2t =>
      hndlPrefixRedGuarded_finish_compFitsW S ℓ MP qep w n hS hWin b qStart qs k hPtW hW
        m s bOut y hm hR2t.1.1
  have hFinX : ∀ (s : Rp'.σ.denote) (bOut y : Bool),
      PrefixKeyKiAndShortInv (min qStart (min (min b.q_on b.q_total) S.N_send_tot))
        (cast (congrArg Ty.denote hσ) s) →
      exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤ xF := by
    dsimp only [E, extraTbl, EC, sc, xF]
    subst hRpEq; subst hTwoEq; subst hQcsEq
    exact fun s bOut y hSh =>
      prefix_XF_hndl_of_tables_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr
        b qStart qDR qInst k s hSh.2.stSess_short hSh.2.stResp_short bOut y
  -- Exact `exactX` bounds on `init`, `chDone`, `resume`, `handlePre`, `handlePost`, `finish`
  let XI := exactX qcs.A E EC Rp'.init
  let XS₁ := exactX qcs.A E EC Rp'.handlePre
  let XC := exactX qcs.A E EC Rp'.chDone
  let XR := exactX qcs.A E EC Rp'.resume
  let XS₂ := exactX qcs.A E EC Rp'.handlePost
  let XF := exactX qcs.A E EC Rp'.finish
  have hAFin : ∀ g, e2eActiveTag g → ∀ x, {y | qcs.A g x y}.Finite := by
    rw [hQcsEq]
    exact prefixLiftAnsPred_active_finite (capM := 9 * ℓ + 2 ^ 23) (capS := nIO) hLaw MP hw0
  have hXBI : CompXB qcs.A E EC Rp'.init XI := compXB_exactX_on qcs.A E EC hAFin _ hAct.init
  have hXBP : CompXB qcs.A E EC Rp'.handlePre XS₁ := compXB_exactX_on qcs.A E EC hAFin _ hAct.handlePre
  have hXBC : CompXB qcs.A E EC Rp'.chDone XC := compXB_exactX_on qcs.A E EC hAFin _ hAct.chDone
  have hXBR : CompXB qcs.A E EC Rp'.resume XR := compXB_exactX_on qcs.A E EC hAFin _ hAct.resume
  have hXBO : CompXB qcs.A E EC Rp'.handlePost XS₂ := compXB_exactX_on qcs.A E EC hAFin _ hAct.handlePost
  have hXBF : CompXB qcs.A E EC Rp'.finish XF := compXB_exactX_on qcs.A E EC hAFin _ hAct.finish
  have hXI_0 : XI (.cons () .nil) ≤ 0 := le_of_eq hXI0
  have hXC_le : ∀ s bOut, XC (.cons s (.cons bOut .nil)) ≤ 250000 := hXC
  have hXR_0 : ∀ s pv y, XR (.cons s (.cons pv (.cons y .nil))) ≤ 0 := fun s pv y => le_of_eq (hXR0 s pv y)
  have hKind01 : ∀ t : (BhG S ℓ).Domain, bhQueryKind t = 0 ∨ ∃ sec, t = .inl (.inl (.roQuery sec)) := by
    rintro ((kq | _) | _)
    · cases kq with
      | roQuery sec => exact Or.inr ⟨sec, rfl⟩
      | _ => exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  have hXS1_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      XS₁ (.cons s (.cons (Cd.qenc t) .nil)) ≤ xPO := by
    intro m t s ht hm hR1
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · exact hPreX m t s ht hk0 hm hR1
    · have hR := (hRoX s sec ht).1
      have hxPOeq : xPO = 22000 * hndlPrefixMO S ℓ MP qep b qStart qs k + 486 * (nIO + 1) := rfl
      rw [hxPOeq]
      exact hR.trans ((by clear * -; intro x y m' hy hx; omega : ∀ x y m', y ≤ 192 → 2 ^ 28 ≤ x →
        98 * x + 10 * y + 1600000 ≤ 22000 * m' + 486 * (x + 1))
        nIO w (hndlPrefixMO S ℓ MP qep b qStart qs k) hw192 hnIO_28)
  have hXS2_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      XS₂ (.cons s (.cons (Cd.qenc t) .nil)) ≤ xPO := by
    intro m t s ht hm hR2
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · exact hPostX m t s ht hk0 hm hR2
    · have hR := (hRoX s sec ht).2
      have hxPOeq : xPO = 22000 * hndlPrefixMO S ℓ MP qep b qStart qs k + 486 * (nIO + 1) := rfl
      rw [hxPOeq]
      exact hR.trans ((by clear * -; intro x y m' hy hx; omega : ∀ x y m', y ≤ 192 → 2 ^ 28 ≤ x →
        98 * x + 10 * y + 1600000 ≤ 22000 * m' + 486 * (x + 1))
        nIO w (hndlPrefixMO S ℓ MP qep b qStart qs k) hw192 hnIO_28)
  have hXF_le : ∀ m s bOut y, m ≤ qTot → Reach2 m s →
      XF (.cons s (.cons bOut (.cons y .nil))) ≤ xF := fun _ s bOut y _ hR2 =>
    hFinX s bOut y hR2.2
  -- Compile-ok witnesses & `DesSerOK` / `DesSerOKG`
  have hTwoOKT : Computational.Proofs.WordRAM.Compile.Touched.Basic.InlineTbl.OKT
      w (@sEnc (atomicSig ℓ Pt) _) 35 (extraTblOfTwoOps twoOps) := by
    rw [hTwoEq]; exact extraTblOfTwoOps_twoUncoveredInlineOps97_OKT ℓ Pt hWin 35
  have hE_okT := compFullEMF_twoOps_extOKOnT_cap_aEnc (B := 35) ℓ Pt hw64 (by decide)
    RAMMacros.none twoOps hTwoOKT
  have hE_okOn : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E :=
    Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compFullEMF_extOKOn_cap ℓ Pt w 35
      hw64 (by decide) RAMMacros.none extraTbl
      (extraTblOfTwoOps_ok twoOps).1 (extraTblOfTwoOps_ok twoOps).2
  have hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt) qcs.A 35 sc :=
    atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := prefixLiftIface ℓ Pt MP w hw0)
      (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) _ hw64 rfl
  have hEC_okT : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.ExtOKCHaltOn
      (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) e2eActiveTag w RAMMacros.none (aEnc ℓ Pt) qcs.A 35 E EC := by
    dsimp only [EC, sc]; rw [hQcsEq]
    exact prefixLiftExtCodeC_extOKCHaltOn (nAns := nAns) (nIO := nIO) MP hWin
      RAMMacros.none E hLaw hPtW hnAns_le
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by clear * - hw192; omega
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  have hgI := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBI hOps.1 hAct.init
  have hgP := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBP hOps.2.1 hAct.handlePre
  have hgC := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBC hOps.2.2.1 hAct.chDone
  have hgR := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBR hOps.2.2.2.1 hAct.resume
  have hgO := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBO hOps.2.2.2.2.1 hAct.handlePost
  have hgF := compileComp_okOnHT P_wire E EC hE_okT hEC_okT (by decide) hw35 hXBF hOps.2.2.2.2.2 hAct.finish
  have hq2 : qTot + qTot + 1 = 2 * qTot + 1 := by clear * -; omega
  have hB_i : Hmax HB Δ_tch (2 * qTot + 1) + compNatTSI ≤ S_R :=
    (Nat.add_le_add_left (le_max_left _ _) _).trans hHmax_tch_le.1
  have hB_c : Hmax HB Δ_tch (qTot + qTot + 1) + compNatTSC ≤ S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _).trans hHmax_tch_le.1
  have hB_r : Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSR ≤ S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) _).trans hHmax_tch_le.1
  have hB_p : Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSP nIO ≤ S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) _).trans hHmax_tch_le.1
  have hB_o : Hmax HB Δ_tch (qTot + qTot + 1) + guardedTSO nIO ≤ S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) _).trans hHmax_tch_le.1
  have hW_of_tch : ∀ tS, Hmax HB Δ_tch (qTot + qTot + 1) + tS ≤ S_R →
      NatWidthOK w HB Δ (qTot + qTot + 1) tS := fun tS h =>
    ⟨hw0, lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ hDeltaLe) _) _) (lt_of_le_of_lt h hFitsSR)⟩
  have hW_i := hW_of_tch compNatTSI (by rw [hq2]; exact hB_i)
  have hW_c := hW_of_tch compNatTSC hB_c
  have hW_r := hW_of_tch guardedTSR hB_r
  have hW_p := hW_of_tch (guardedTSP nIO) hB_p
  have hW_o := hW_of_tch (guardedTSO nIO) hB_o
  have hDeltaI : compNatTDI w + (35 * Rp'.init.cost + 0) ≤ Δ := by
    change (w + 25) + (35 * Rp'.init.cost + 0) ≤
      (68 * nIO + w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
    exact (by clear * -; intro x y ic m xp hi; omega : ∀ x y ic m xp, ic ≤ 7500 →
      (y + 25) + (35 * ic + 0) ≤ (68 * x + y + 2200) + 35 * m + xp + 1000000)
      nIO w Rp'.init.cost (max Rp'.handlePre.cost Rp'.handlePost.cost) xPO hInitCost
  have hDeltaI_tch : compNatTDI w + (35 * Rp'.init.cost + XI (.cons () .nil)) ≤ Δ_tch := by
    dsimp only [XI]; rw [hXI0]; exact hDeltaI.trans hDeltaLe
  have hDeltaC : compNatTDC w + (35 * Rp'.chDone.cost + 250000) ≤ Δ := by
    change (w + 50) + (35 * Rp'.chDone.cost + 250000) ≤
      (68 * nIO + w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
    exact (by clear * -; intro x y cc m xp hc; omega : ∀ x y cc m xp, cc ≤ 20000 →
      (y + 50) + (35 * cc + 250000) ≤ (68 * x + y + 2200) + 35 * m + xp + 1000000)
      nIO w Rp'.chDone.cost (max Rp'.handlePre.cost Rp'.handlePost.cost) xPO hCdCost
  have hDeltaR : compNatTDR w + (35 * Rp'.resume.cost + 0) ≤ Δ := by
    change (w + 50) + (35 * Rp'.resume.cost + 0) ≤
      (68 * nIO + w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
    exact (by clear * -; intro x y rc' m xp hr; omega : ∀ x y rc' m xp, rc' ≤ 13000 →
      (y + 50) + (35 * rc' + 0) ≤ (68 * x + y + 2200) + 35 * m + xp + 1000000)
      nIO w Rp'.resume.cost (max Rp'.handlePre.cost Rp'.handlePost.cost) xPO hResCost
  have hTSP_37250 : 37250 ≤ guardedTSP nIO := by
    change 37250 ≤ 48 * nIO + 9000000
    exact (by clear * -; intro x; omega : ∀ x, 37250 ≤ 48 * x + 9000000) nIO
  have hb_len_fn : ∀ bOut : Bool, (ws.cAOut.encode bOut).length ≤ nIO := fun bOut => by
    have h1 : (ws.cAOut.encode bOut).length ≤ 2 := by
      change (BitCodec.encode bOut).length ≤ 2; cases bOut <;> decide
    exact h1.trans ((by decide : 2 ≤ 2 ^ 28).trans hnIO_28)
  have hy_len_fn : ∀ y : Bool, (ws.cIn₂.encode y).length ≤ nIO := fun y => by
    have h1 : (ws.cIn₂.encode y).length ≤ 2 := by
      change (BitCodec.encode y).length ≤ 2; cases y <;> decide
    exact h1.trans ((by decide : 2 ≤ 2 ^ 28).trans hnIO_28)
  have hby_len_fn : ∀ bOut y : Bool, (ws.cAOut.encode bOut ++ ws.cIn₂.encode y).length ≤ nIO :=
    fun bOut y => by
      have h1 : (ws.cAOut.encode bOut ++ ws.cIn₂.encode y).length ≤ 2 := by
        change (BitCodec.encode bOut ++ BitCodec.encode y).length ≤ 2
        cases bOut <;> cases y <;> decide
      exact h1.trans ((by decide : 2 ≤ 2 ^ 28).trans hnIO_28)
  let fP : (BhG S ℓ).Domain → ℕ := fun t => min a₁ (if ws.game.kind t = 0 then a₁ else b₁)
  let fO : (BhG S ℓ).Domain → ℕ := fun t => min a₂ (if ws.game.kind t = 0 then a₂ else b₂)
  have hfP_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      rc.pre.tPre + (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
        XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t := by
    intro m t s ht hm hR1
    have hA1 : rc.pre.tPre + (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
        XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ a₁ := by
      have hc := compCostAtL_le_cost Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))
      have hx := hXS1_le m t s ht hm hR1
      have ha1 : a₁ = rc.pre.tPre + (35 * Rp'.handlePre.cost + xPO) + rc.pre.tSuf + 1 := rfl
      rw [ha1]; clear * - hc hx; omega
    dsimp only [fP]; refine le_min hA1 ?_
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · have hgk : ws.game.kind t = 0 := by change (bhQueryKind t).val = 0; rw [hk0]; rfl
      rw [hgk]; simp only [↓reduceIte]; exact hA1
    · have hgk : ws.game.kind (.inl (.inl (.roQuery sec))) = 1 := rfl
      rw [hgk]; simp only [Nat.one_ne_zero, ↓reduceIte]
      have hrc1 := (hRoCost s sec).1
      have hrx1 := (hRoX s sec ht).1
      have hb1 : b₁ = rc.pre.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.pre.tSuf + 1 := rfl
      rw [hb1]; dsimp only [XS₁, Cd, nIO]; clear * - hrc1 hrx1; omega
  have hfO_le : ∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      rc.post.tPre + (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
        XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t := by
    intro m t s ht hm hR2
    have hA2 : rc.post.tPre + (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
        XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ a₂ := by
      have hc := compCostAtL_le_cost Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))
      have hx := hXS2_le m t s ht hm hR2
      have ha2 : a₂ = rc.post.tPre + (35 * Rp'.handlePost.cost + xPO) + rc.post.tSuf + 1 := rfl
      rw [ha2]; clear * - hc hx; omega
    dsimp only [fO]; refine le_min hA2 ?_
    rcases hKind01 t with hk0 | ⟨sec, rfl⟩
    · have hgk : ws.game.kind t = 0 := by change (bhQueryKind t).val = 0; rw [hk0]; rfl
      rw [hgk]; simp only [↓reduceIte]; exact hA2
    · have hgk : ws.game.kind (.inl (.inl (.roQuery sec))) = 1 := rfl
      rw [hgk]; simp only [Nat.one_ne_zero, ↓reduceIte]
      have hrc2 := (hRoCost s sec).2
      have hrx2 := (hRoX s sec ht).2
      have hb2 : b₂ = rc.post.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.post.tSuf + 1 := rfl
      rw [hb2]; dsimp only [XS₂, Cd, nIO]; clear * - hrc2 hrx2; omega
  -- 6-phase `DesSerOK` / `DesSerOKG`
  have hDS_init : DesSerOK (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _) rc.init (compilePhase w E EC rc.init Rp'.init)
      (compLen E EC Rp'.init) (35 * Rp'.init.cost + rc.init.xMax)
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (.prod .unit Rp'.σ)
      (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) := by
    rw [sEnc_eq_aEnc ℓ Pt]
    exact compInit_dsInit (I := prefixLiftIface ℓ Pt MP w hw0) (σ := Rp'.σ)
      hw0 RAMMacros.none FB HB 3 (compReq E EC Rp'.init) Δ (qTot + qTot + 1) 0
      (compLen E EC Rp'.init) (35 * Rp'.init.cost + 0) (compNatTDI w) compNatTSI
      (compileComp w E EC Rp'.init rc.init.offs rc.init.dst rc.init.pre.length)
      (hgI.1 _ _ _) ws.cIn₁ ws.cAIn rfl rfl hW_i hLay.1 hDeltaI le_rfl (by decide)
  have hDS_pre_strong :
      ∀ (m : ℕ) (t : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs) (s : Rp'.σ.denote),
        (BitCodec.encode t).length ≤ nIO → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        rc.pre.tPre + (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧
          DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
            qcs.A rc.pre (compilePhase w E EC rc.pre Rp'.handlePre) (compLen E EC Rp'.handlePre)
            (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
              XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
            snap (BitCodec.encode t) Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
            (fun p v => match v with
              | .inl (r, s') =>
                  ∃ resp : List Bool, p.1 = false :: resp ∧
                    resp = BitCodec.encode (ws.game.decR t resp) ∧
                    ws.game.decR t resp = Cd.rdec t r ∧
                    (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t r) ∧
                      BhAnsWordWFSat w S ℓ t (Cd.rdec t r)) ∧
                    Inv1 m p.2 s'
              | .inr (ch, pv, s') =>
                  (∃ sid, t = .inl (.inr (.startDR sid))) ∧
                  ∃ chBits : List Bool, p.1 = true :: chBits ∧
                    chBits.length = 768 ∧
                    ws.cCh.decode chBits = some (ch, []) ∧
                    ws.cCh.decodeOut chBits = ch ∧
                    InvP t p.2 pv s') := by
    intro m t snap s ht hm hI1 hR1
    refine ⟨hfP_le m t s ht hm hR1, ?_⟩
    exact desSerOKG_mono_gsupp
      (compPreSaveQ_dsPre_tight_strong_loc hw4 RAMMacros.none qcs.A Rp' PausedT
        (fun t' a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t' a ∧ BhAnsWordWFSat w S ℓ t' a)
        FB HB 3 (compReq E EC Rp'.handlePre) Δ qTot qTot xPO (compLen E EC Rp'.handlePre)
        (35 * compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
          XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
        (guardedTDS w nIO) (guardedTSP nIO)
        (compileComp w E EC Rp'.handlePre rc.pre.offs rc.pre.dst rc.pre.pre.length)
        (hgP.1 _ _ _) hm
        (fun r s' hr =>
          have hA := hPreAnsA m t s ht hm hR1 r s' hr
          ⟨preSum_inl_time_le_guardedTSP_loc t r hA.1, hA⟩)
        (fun ctx pv s' hr => hPrePauseA m t s ht hm hR1 ctx pv s' hr)
        hTSP_37250 hW_p hLay.2.1 (by decide)
        (by
          have hc := compCostAtL_le_cost Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))
          have hx := hXS1_le m t s ht hm hR1
          have hm1 := le_max_left Rp'.handlePre.cost Rp'.handlePost.cost
          change (68 * nIO + w + 2200) + (35 * compCostAtL Rp'.handlePre _ + XS₁ _) ≤
            (68 * nIO + w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
          clear * - hc hx hm1; omega)
        hI1 (compNat_inOK hw0 hFitsIO ht)
        (by
          change 68 * (BitCodec.encode t).length + w + 2200 ≤ 68 * nIO + w + 2200
          exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 68 ht) w) 2200))
      (fun v _ _ hRel => by rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩ <;> exact hRel)
  have hDS_cd_strong : ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s →
      DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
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
  have hResSerA : ∀ t pv s (y : Bool), PausedT t → ReachP t pv s →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A
        (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time (Cd.qenc t, v.1) + 5) ≤ guardedTSR := by
    intro t pv s y hpau hRP v hv
    obtain ⟨sid, rfl⟩ := hpau
    exact respPair_time_le_of_shortAnsAt_inl_loc _ ⟨.inr (.startDR sid), rfl⟩ v.1
      (hResAnsA _ pv s y ⟨sid, rfl⟩ hRP v hv).1
  have hDS_res :
      ∀ snap pv s t (y : Bool), PausedT t → (BitCodec.encode t).length ≤ nIO →
        InvP t snap pv s → ReachP t pv s →
        DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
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
    refine desSerOKG_mono_gsupp hStr fun v hv pr ⟨⟨hEnc, _, hDec⟩, hI2⟩ =>
      ⟨hDec.symm ▸ hEnc, hDec, hResAnsA t pv s y hpau hRP v hv, hI2⟩
  have hDS_post :
      ∀ m t snap s, (BitCodec.encode t).length ≤ nIO → m < qTot →
        Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        rc.post.tPre + (35 * compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t ∧
          DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
            qcs.A rc.post (compilePhase w E EC rc.post Rp'.handlePost) (compLen E EC Rp'.handlePost)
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
      (hgO.1 _ _ _) Rp'.handlePost hm (hPostSer m t s ht hm hR2) hW_o hLay.2.2.2.2.1
      (by
        have hc := compCostAtL_le_cost Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))
        have hx := hXS2_le m t s ht hm hR2
        have hm2 := le_max_right Rp'.handlePre.cost Rp'.handlePost.cost
        change (68 * nIO + w + 2200) + (35 * compCostAtL Rp'.handlePost _ + XS₂ _) ≤
          (68 * nIO + w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
        clear * - hc hx hm2; omega)
      hI2 (compNat_inOK hw0 hFitsIO ht)
      (by
        change 68 * (BitCodec.encode t).length + w + 2200 ≤ 68 * nIO + w + 2200
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 68 ht) w) 2200)
  have hHm_q2_le : HB + (qTot + qTot + 2) * Δ ≤ Hmax HB Δ (2 * qTot + 1) := by
    unfold Hmax
    exact Nat.add_le_add_left (Nat.mul_le_mul_right Δ (by clear * -; omega)) HB
  have hDS_fin_tch : ∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s →
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.DesSerOKGT
        (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (aEnc ℓ Pt) qcs.A rc.fin
        (compilePhase w E EC rc.fin Rp'.finish) (compLen E EC Rp'.finish)
        (35 * Rp'.finish.cost + rc.fin.xMax) snap
        (ws.cAOut.encode bOut ++ ws.cIn₂.encode y) Rp'.finish
        (.cons s (.cons bOut (.cons y .nil))) id
        (fun p o => p.1 = BitCodec.encode o ∧ p.1 ≠ [] ∧ ws.cOut.decode p.1 = some (o, []) ∧
          ws.cOut.decodeOut p.1 = o) S_R := by
    intro m snap s bOut y hm hI2
    have hFinB : HB + (qTot + qTot + 2) * Δ +
        (compNatTDF w + (35 * Rp'.finish.cost + xF)) + compNatTSF ≤ S_R := by
      have hHm := hHm_q2_le
      have h2 := hHmax_tch_le.2
      dsimp only [HB, Δ, qTot, qDR, nIO, xPO, xF, S_R] at hHm h2 ⊢
      clear * - hHm h2; omega
    exact compFin2_dsFin_touched_add hw0 RAMMacros.none qcs.A FB HB 3
      (compReq E EC Rp'.finish) Δ qTot qTot xF (compLen E EC Rp'.finish)
      (35 * Rp'.finish.cost + xF) (compNatTDF w) compNatTSF S_R
      (compileComp w E EC Rp'.finish rc.fin.offs rc.fin.dst rc.fin.pre.length)
      (hgF.1 _ _ _) Rp'.finish ws.cAOut ws.cIn₂ ws.cOut rfl rfl rfl hm
      (lt_of_le_of_lt hFinB hFitsSR) hLay.2.2.2.2.2 (by decide) le_rfl (by decide) hI2
      (compNat_inOK hw0 hFitsIO (hby_len_fn bOut y)) hFinB
  -- 5. Touched-address bounds `< S_R` for all 6 phases
  have hPackLe : ∀ {bs : List Bool}, bs.length ≤ nIO → (packBits w bs).length + 1 ≤ S_R := fun {bs} hlen => by
    have h1 : (packBits w bs).length ≤ bs.length :=
      (packBits_length_le_wordsFor w bs).trans
        (Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w bs.length)
    have h3 : nIO + 1 ≤ HB := by
      change nIO + 1 ≤ nIO + 756000016
      clear * -; omega
    clear * - hlen h1 h3 hHB_le; omega
  have hTch_init : ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P_wire
        (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
          (compilePhase w E EC rc.init Rp'.init) fuel (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ())) →
      ∀ a ∈ c_end.touched, a < S_R := by
    intro fuel out c_end hmem
    have hfI_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.init (.cons () .nil) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.1
    have hDS := compInit_dsInit_touched
      (I := prefixLiftIface ℓ Pt MP w hw0) (σ := Rp'.σ) hw0 RAMMacros.none FB HB 3
      (compReq E EC Rp'.init) Δ_tch (2 * qTot + 1) 0 (compLen E EC Rp'.init)
      (35 * Rp'.init.cost + XI (.cons () .nil)) (compNatTDI w) compNatTSI S_R
      (compileComp w E EC Rp'.init rc.init.offs rc.init.dst rc.init.pre.length)
      (hgI.1 _ _ _) ws.cIn₁ ws.cAIn rfl rfl ⟨hw0, lt_of_le_of_lt hB_i hFitsSR⟩ hLay.1
      hDeltaI_tch le_rfl (by decide) hB_i
    exact hDS.phaseProg_touched_where P_wire hgI le_rfl fuel hfI_a
      (fun a ha => by simp [RAMSnapshot.empty] at ha)
      (hPackLe (show (ws.cIn₁.encode ()).length ≤ nIO from Nat.zero_le _)) hmem
  have hTch_pre : ∀ m snap s t, m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      (ws.game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.pre Rp'.handlePre) fuel snap (ws.game.encQ t)) →
        ∀ a ∈ c_end.touched, a < S_R := by
    intro m snap s t hm hI1 hR1 hlen hsnap fuel out c_end hmem
    let pcP_tch := compPreSaveQPC S ℓ w Pt hw4 FB (compReq E EC Rp'.handlePre) xPO
      (compLen E EC Rp'.handlePre) (bhQueryTD w nIO) (guardedTSP nIO) 3
    have hprog_p : compilePhase w E EC rc.pre Rp'.handlePre =
        compilePhase w E EC pcP_tch Rp'.handlePre :=
      compilePhase_compPreSaveQPC_congr hw4 E EC FB (compReq E EC Rp'.handlePre) xPO
        (compLen E EC Rp'.handlePre) (guardedTDS w nIO) (bhQueryTD w nIO) (guardedTSP nIO) 3
        Rp'.handlePre
    rw [hprog_p] at hmem
    have hfP_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.2.1 m t s hlen hm hR1
    have hDS := compPreSaveQ_dsPre_touched hw4 RAMMacros.none qcs.A Rp' ws.cCh rfl FB HB 3
      (compReq E EC Rp'.handlePre) Δ_tch qTot qTot xPO (compLen E EC Rp'.handlePre)
      (35 * Rp'.handlePre.cost + XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
      (bhQueryTD w nIO) (guardedTSP nIO) S_R
      (compileComp w E EC Rp'.handlePre pcP_tch.offs pcP_tch.dst pcP_tch.pre.length)
      (hgP.1 _ _ _) hm
      (fun r s' hr => preSum_inl_time_le_guardedTSP_loc t r (hPreAnsA m t s hlen hm hR1 r s' hr).1)
      hTSP_37250 ⟨hw0, lt_of_le_of_lt hB_p hFitsSR⟩ hLay.2.1 (by decide)
      (by
        have hx := hXS1_le m t s hlen hm hR1
        have hm1 := le_max_left Rp'.handlePre.cost Rp'.handlePost.cost
        change (215 * nIO + w + 2200) + (35 * Rp'.handlePre.cost + XS₁ _) ≤
          (215 * nIO + w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
        clear * - hx hm1; omega)
      (InvN_mono_Δ hDeltaLe hI1) (compNat_inOK hw0 hFitsIO hlen)
      (by
        change 215 * (BitCodec.encode t).length + w + 2200 ≤ 215 * nIO + w + 2200
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 215 hlen) w) 2200) hB_p
    exact hDS.phaseProg_touched_where P_wire hgP le_rfl fuel hfP_a hsnap (hPackLe hlen) hmem
  have hTch_cd : ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
      (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.cd Rp'.chDone) fuel snap (ws.cAOut.encode bOut)) →
        ∀ a ∈ c_end.touched, a < S_R := by
    intro m snap s bOut hm hI1 hR1 hsnap fuel out c_end hmem
    have hfC_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.chDone (.cons s (.cons bOut .nil)) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.2.2.1 m s bOut hm hR1
    have hDS := compCd_dsCD_touched hw0 RAMMacros.none qcs.A FB HB 3 (compReq E EC Rp'.chDone)
      Δ_tch qTot qTot 250000 (compLen E EC Rp'.chDone)
      (35 * Rp'.chDone.cost + XC (.cons s (.cons bOut .nil))) (compNatTDC w) compNatTSC S_R
      (compileComp w E EC Rp'.chDone rc.cd.offs rc.cd.dst rc.cd.pre.length)
      (hgC.1 _ _ _) Rp'.chDone ws.cAOut ws.cCh rfl rfl hm ⟨hw0, lt_of_le_of_lt hB_c hFitsSR⟩
      hLay.2.2.1 ((Nat.add_le_add_left (Nat.add_le_add_left (hXC_le s bOut) _) _).trans
        (hDeltaC.trans hDeltaLe)) le_rfl (by decide)
      (InvN_mono_Δ hDeltaLe hI1) (compNat_inOK hw0 hFitsIO (hb_len_fn bOut)) hB_c
    exact hDS.phaseProg_touched_where P_wire hgC le_rfl fuel hfC_a hsnap
      (hPackLe (hb_len_fn bOut)) hmem
  have hTch_res : ∀ snap pv s t x₂, PausedT t → (ws.game.encQ t).length ≤ nIO →
      InvP t snap pv s → ReachP t pv s → (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.res Rp'.resume) fuel snap (ws.cIn₂.encode x₂)) →
        ∀ a ∈ c_end.touched, a < S_R := by
    intro snap pv s t x₂ hpause hlen hIP hRP hsnap fuel out c_end hmem
    have hfR_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.resume (.cons s (.cons pv (.cons x₂ .nil))) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.2.2.2.1 t pv s x₂ hpause hlen hRP
    have hDS := compResPair_dsRes_touched hw0 RAMMacros.none qcs.A FB HB 4
      (compReq E EC Rp'.resume) Δ_tch qTot qTot 0 (compLen E EC Rp'.resume)
      (35 * Rp'.resume.cost + XR (.cons s (.cons pv (.cons x₂ .nil))))
      (compNatTDR w) guardedTSR S_R
      (compileComp w E EC Rp'.resume rc.res.offs rc.res.dst rc.res.pre.length)
      (hgR.1 _ _ _) Rp'.resume ws.cIn₂ rfl
      (hResSerA t pv s x₂ hpause hRP) ⟨hw0, lt_of_le_of_lt hB_r hFitsSR⟩ hLay.2.2.2.1 (by decide)
      ((Nat.add_le_add_left (Nat.add_le_add_left (hXR_0 s pv x₂) _) _).trans
        (hDeltaR.trans hDeltaLe)) le_rfl (InvPQT_mono_Δ hDeltaLe hIP)
      (compNat_inOK hw0 hFitsIO (hy_len_fn x₂)) hB_r
    exact hDS.phaseProg_touched_where P_wire hgR le_rfl fuel hfR_a hsnap
      (hPackLe (hy_len_fn x₂)) hmem
  have hTch_post : ∀ m snap s t, m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      (ws.game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.post Rp'.handlePost) fuel snap (ws.game.encQ t)) →
        ∀ a ∈ c_end.touched, a < S_R := by
    intro m snap s t hm hI2 hR2 hlen hsnap fuel out c_end hmem
    let pcO_tch := compHandlePC S ℓ w Pt hw4 FB (compReq E EC Rp'.handlePost) xPO
      (compLen E EC Rp'.handlePost) (bhQueryTD w nIO) (guardedTSO nIO) 3
    have hprog_o : compilePhase w E EC rc.post Rp'.handlePost =
        compilePhase w E EC pcO_tch Rp'.handlePost :=
      compilePhase_compHandlePC_congr hw4 E EC FB (compReq E EC Rp'.handlePost) xPO
        (compLen E EC Rp'.handlePost) (guardedTDS w nIO) (bhQueryTD w nIO) (guardedTSO nIO) 3
        Rp'.handlePost
    rw [hprog_o] at hmem
    have hfO_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.2.2.2.2 m t s hlen hm hR2
    have hDS := compHandle_dsPost_touched hw4 RAMMacros.none qcs.A FB HB 3
      (compReq E EC Rp'.handlePost) Δ_tch qTot qTot xPO (compLen E EC Rp'.handlePost)
      (35 * Rp'.handlePost.cost + XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
      (bhQueryTD w nIO) (guardedTSO nIO) S_R
      (compileComp w E EC Rp'.handlePost pcO_tch.offs pcO_tch.dst pcO_tch.pre.length)
      (hgO.1 _ _ _) Rp'.handlePost hm (hPostSer m t s hlen hm hR2)
      ⟨hw0, lt_of_le_of_lt hB_o hFitsSR⟩ hLay.2.2.2.2.1
      (by
        have hx := hXS2_le m t s hlen hm hR2
        have hm2 := le_max_right Rp'.handlePre.cost Rp'.handlePost.cost
        change (215 * nIO + w + 2200) + (35 * Rp'.handlePost.cost + XS₂ _) ≤
          (215 * nIO + w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
        clear * - hx hm2; omega)
      (InvN_mono_Δ hDeltaLe hI2) (compNat_inOK hw0 hFitsIO hlen)
      (by
        change 215 * (BitCodec.encode t).length + w + 2200 ≤ 215 * nIO + w + 2200
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 215 hlen) w) 2200) hB_o
    exact hDS.phaseProg_touched_where P_wire hgO le_rfl fuel hfO_a hsnap (hPackLe hlen) hmem
  have hTch_fin : ∀ m snap s bOut x₂, m ≤ qTot → Inv2 m snap s → Reach2 m s →
      (∀ a ∈ snap.touched, a < S_R) →
      ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere P_wire
          (ramRunPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
            (compilePhase w E EC rc.fin Rp'.finish) fuel snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂)) →
        ∀ a ∈ c_end.touched, a < S_R := by
    intro m snap s bOut x₂ hm hI2 hR2 hsnap fuel out c_end hmem
    have hfF_a : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.finish
        (.cons s (.cons bOut (.cons x₂ .nil))) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsFin m s bOut x₂ hm hR2.1
    have hB_f : HB + (qTot + qTot + 2) * Δ +
        (compNatTDF w + (35 * Rp'.finish.cost + XF (.cons s (.cons bOut (.cons x₂ .nil))))) +
        compNatTSF ≤ S_R := by
      have hHm := hHm_q2_le
      have hx := hXF_le m s bOut x₂ hm hR2
      have h2 := hHmax_tch_le.2
      dsimp only [HB, Δ, qTot, qDR, nIO, xPO, xF, S_R] at hHm hx h2 ⊢
      clear * - hHm hx h2; omega
    have hDS := compFin2_dsFin_touched_add hw0 RAMMacros.none qcs.A FB HB 3
      (compReq E EC Rp'.finish) Δ qTot qTot xF (compLen E EC Rp'.finish)
      (35 * Rp'.finish.cost + XF (.cons s (.cons bOut (.cons x₂ .nil))))
      (compNatTDF w) compNatTSF S_R
      (compileComp w E EC Rp'.finish rc.fin.offs rc.fin.dst rc.fin.pre.length)
      (hgF.1 _ _ _) Rp'.finish ws.cAOut ws.cIn₂ ws.cOut rfl rfl rfl hm
      (lt_of_le_of_lt hB_f hFitsSR) hLay.2.2.2.2.2 (by decide) le_rfl (by decide) hI2
      (compNat_inOK hw0 hFitsIO (hby_len_fn bOut x₂)) hB_f
    exact hDS.phaseProg_touched_where P_wire hgF le_rfl fuel hfF_a hsnap
      (hPackLe (hby_len_fn bOut x₂)) hmem
  -- 6. Invoke `phases_halt_of_desSerOK_and_touched_gen` for all 6 `RAMPhaseHaltsStepAt`!
  let qInit := Rp'.init.cost
  let qCD := Rp'.chDone.cost
  let qRes := Rp'.resume.cost
  let qFin := Rp'.finish.cost
  let qPreK : Fin 2 → ℕ := fun i =>
    if i.val = 0 then Rp'.handlePre.cost else min Rp'.handlePre.cost (122 * 1690)
  let qPostK : Fin 2 → ℕ := fun i =>
    if i.val = 0 then Rp'.handlePost.cost else min Rp'.handlePost.cost (122 * 1690)
  have hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt) P_wire w RAMMacros.none (aEnc ℓ Pt)
      qcs.A 35 e2eActiveTag qcs.qc := by
    rw [hQcsEq]
    exact prefixLiftQueryCode_cleanOn P_wire hLaw hPtEq hw4
      (fun g x y _ hSh => prefixLiftShortAns_of_wireShortAns MP hw0 hnAns_le g x y hSh)
  have hqc_canon : ∀ (Q : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop),
      QueryCodeCanonOn (O := atomicPureOps ℓ Pt) P_wire Q (prefixLiftExactBuf MP hw0 Q)
        w (aEnc ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc := fun Q => by
    rw [hQcsEq]
    exact prefixLiftQueryCode_canonOn_of_qfree (O := atomicPureOps ℓ Pt) (capM := 9 * ℓ + 2 ^ 23)
      (capS := nIO) (B := 35) P_wire Q (prefixLiftExactBuf MP hw0 Q)
      hLaw hPtEq hw4 (fun g x hg hQx => ⟨g, x, hg, hQx, rfl, rfl⟩)
      (fun o => Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.qfree_rrGuardBlk w nIO o)
  have hqc_canon_true := hqc_canon (fun _ _ => True)
  have hfPO_bounds :
      (∀ t, (ws.game.encQ t).length ≤ nIO →
        fP t ≤ stepFuel w (phaseFuel 35 rc.pre Rp'.handlePre) [a₁, b₁] ws.game t) ∧
      (∀ t, (ws.game.encQ t).length ≤ nIO →
        fO t ≤ stepFuel w (phaseFuel 35 rc.post Rp'.handlePost) [a₂, b₂] ws.game t) :=
    ⟨fun t _ => (prefixRC2_stepFuel_bounds S ℓ w rc.pre rc.post Rp'.handlePre Rp'.handlePost b₁ b₂ t).1,
     fun t _ => (prefixRC2_stepFuel_bounds S ℓ w rc.pre rc.post Rp'.handlePre Rp'.handlePost b₁ b₂ t).2⟩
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
    · have hkv : ki.val = 0 := by rw [← hki]; change (bhQueryKind t).val = 0; rw [hk0]; rfl
      dsimp only [qPreK, qPostK]; rw [hkv]; simp only [↓reduceIte]; exact ⟨hcP, hcO⟩
    · have hne : ki.val ≠ 0 := by
        rw [← hki]
        change (bhQueryKind (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).val ≠ 0
        simp [bhQueryKind]
      have hRo := hRoCost s sec
      dsimp only [qPreK, qPostK]; simp only [hne, ↓reduceIte]
      exact ⟨le_min hcP hRo.1, le_min hcO hRo.2⟩
  -- Build stronger `RAMPhaseHaltsStepAt` using `ramPhaseHaltsAt_of_clean_wireIso_q` / `phases_halt_of_desSerOK_and_touched_gen`
  have hA_qcs : qcs.A = prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO :=
    congrArg PrefixLiftQueryCodecSpec.A hQcsEq
  have hqc_qcs : qcs.qc = prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO :=
    congrArg PrefixLiftQueryCodecSpec.qc hQcsEq
  have hHalt := phases_halt_of_desSerOK_and_touched_gen S ℓ MP w nAns nIO qTot S_R hWin
    hnAns_le hnAns_pos hPtW hP hSpqr twoOps qcs hA_qcs
    hqc_clean hqc_canon Rp' hOps hAct hPow8
    rc a₁ b₁ a₂ b₂ qInit qCD qRes qFin qPreK qPostK PausedT Inv1 InvP Inv2 Reach1 ReachP Reach2
    XI XS₁ XC XR XS₂ XF fP fO hRoom
    ⟨hXBI, hXI_0, hXBP, hXBC, hXBR, hXBO, hXBF⟩
    ⟨fun _ _ s bOut _ _ _ => hXC_le s bOut,
     fun _ _ pv s y _ _ _ _ => hXR_0 s pv y,
     fun m _ s bOut y hm _ hR2 => hXF_le m s bOut y hm hR2⟩
    ⟨hFits15.1,
     fun m t _ s ht hm _ hR1 => hFits15.2.1 m t s ht hm hR1,
     fun m _ s bOut hm _ hR1 => hFits15.2.2.1 m s bOut hm hR1,
     fun t _ pv s y hp ht _ hRP => hFits15.2.2.2.1 t pv s y hp ht hRP,
     fun m t _ s ht hm _ hR2 => hFits15.2.2.2.2 m t s ht hm hR2,
     fun m _ s bOut y hm _ hR2 => hFitsFin m s bOut y hm hR2.1⟩
    hqCaps_gen hfPO_bounds
    (fun _ t _ s _ _ _ _ => hQFit1 t s)
    (fun _ t _ s ht _ _ _ => hQFit2 t s ht)
    hReach6
    (Computational.Proofs.WordRAM.Compile.CompileSim.desSerOK_mono_rel hDS_init
      (fun p _ ⟨_, hI1⟩ => ⟨⟨(), p.1, rfl⟩, hI1⟩))
    (fun m t snap s ht hm hI1 hR1 => by
      obtain ⟨hfle, hds⟩ := hDS_pre_strong m t snap s ht hm hI1 hR1
      refine ⟨hfle, desSerOKG_mono_gsupp hds fun v _ _ hRel => ?_⟩
      rcases v with ⟨r, s'⟩ | ⟨c0, pv, s'⟩
      · obtain ⟨resp, hp1, hEnc, hDec, hAns, hI1'⟩ := hRel
        have hLenB : resp.length ≤ bhAnsBudgetTight S ℓ t := by
          have h0 := encode_bh_range_le_of_shortAnsAt_loc t (Cd.rdec t r) hAns.1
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
          have h0 := encode_bh_range_le_of_shortAnsAt_loc t _ h.2.2.1.1
          rwa [← h.2.1, ← h.1] at h0,
         h.2.2.2⟩)
    (fun m t snap s ht hm hI2 hR2 => by
      obtain ⟨hfle, hds⟩ := hDS_post m t snap s ht hm hI2 hR2
      have hEnvFit : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons (Cd.qenc t) .nil)) := by
        rw [sEnc_eq_aEnc ℓ Pt] at hds
        exact envFitsW_of_desSerOKG_loc hds
      have hCFit : compFitsW w (aEnc ℓ Pt) qcs.A Rp'.handlePost
          (.cons s (.cons (Cd.qenc t) .nil)) := by
        rw [← sEnc_eq_aEnc ℓ Pt]
        exact hFits15.2.2.2.2 m t s ht hm hR2
      refine ⟨hfle, desSerOKG_mono_gsupp hds fun z hz _ h => ⟨h.1, fun hDI => ?_, h.2.2⟩⟩
      have hVFit := Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w (aEnc ℓ Pt)
        qcs.A Rp'.handlePost _ hEnvFit hCFit z hz
      have hDecZ := h.2.1
      dsimp only at hDecZ
      have h0 := encode_rdec_dlIj_le_of_valFitsW_loc hw192 t hDI z.1 hVFit.1
      rwa [← hDecZ, ← h.1] at h0)
    (fun m snap s bOut y hm hI2 _ => by
      rw [sEnc_eq_aEnc ℓ Pt]
      exact desSerOKG_mono_gsupp (hDS_fin_tch m snap s bOut y hm hI2).toDesSerOKG
        fun o _ _ h => ⟨o, [], h.2.2.1⟩)
    ⟨hTch_init, hTch_pre, hTch_cd, hTch_res, hTch_post, hTch_fin⟩
  -- 7. Strengthen `RAMPhaseHaltsStepAt` postconditions on `handlePre`/`resume`/`handlePost` (to keep `chBits.length = 768` + `ShortAnsAt ∧ BhAnsWordWFSat`),
  -- plus per-phase `RAMPhaseMPrimCountAt`, `RAMPhaseMPrimWordsAt`, and `RAMPhaseCanonQueriesWhere` (with `flatPrefixQBufOK2NoCorr` on `handlePost`)!
  let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  have hNonempty :
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt (MPrimG ℓ Pt + SessG ℓ) ansChal :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose.shortAnsNonemptyAt_prefixLift
      (let ⟨kw, hkw, hPtEq⟩ := hPtW; fun p => (hPtEq p).le.trans hkw) MP hP hSpqr hnAns_pos
  have hqc_ok_a := qcs.qc_ok
  rw [sEnc_eq_aEnc ℓ Pt] at hqc_ok_a
  have hGen2_a := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.gen2_of_concreteOn_ops
    E sc qcs.qc e2eActiveTag Rp' hE_okOn hsc_ok hqc_ok_a hOps hAct (by decide) hw35
  have hFinQB := hndlPrefix_finish_mprimQB_loc S ℓ MP qep w hw0 b qStart qDR qInst k Rp' hRpEq
  let qPreM : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then R0_c.handlePre.cost else min R0_c.handlePre.cost 1689
  let qPostM : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then R0_c.handlePost.cost else min R0_c.handlePost.cost 1689
  let wPreM : Fin 2 → ℕ := fun ki =>
    if ki.val = 0 then xPO / 64 else (98 * nIO + 10 * w + 1600000) / 64
  have hPow8_to_noSess : ∀ g x, @isPow8Tag ℓ Pt _ MP w hw0 g → prefixNoSessQDom ℓ Pt MP w hw0 g x := by
    rintro ((g | _) | _) x hg sq hq
    · have h1 : (prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl g)) x =
          .inl ((Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2ePrimBij ℓ Pt (SessG ℓ) MP
            (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)).toP
            (.inl g) x) := rfl
      rw [h1] at hq
      exact nomatch hq
    · exact False.elim hg
    · exact False.elim hg
  let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
  have hInit_abs :
      (∃ Q ≤ R.tInit, RAMPhaseHaltsStepAt (MPrimG ℓ Pt + SessG ℓ) w R.initP R.tInit Q S_R ansChal memOK
        (fun _ snap₀ => ∃ s₀, Inv1 qTot snap₀ s₀ ∧ Reach1 qTot s₀)
        (RAMSnapshot.empty R.r) []) ∧
      RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.initP R.tInit R0_c.init.cost ansChal
        (RAMSnapshot.empty R.r) [] ∧
      RAMPhaseMPrimWordsAt (MPrimG ℓ Pt + SessG ℓ) w R.initP R.tInit 0 ansChal
        (RAMSnapshot.empty R.r) [] ∧
      RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK1 Pt ℓ) R.initP R.tInit
        ansChal (RAMSnapshot.empty R.r) [] := by
    refine ⟨⟨qInit, hQLe6.1, ?_⟩, ?_, ?_, ?_⟩
    · exact Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose.ramPhaseHaltsStepAt_mono_post
        (MPrimG ℓ Pt + SessG ℓ) (fun _ _ h => h.2) (hHalt.1 () (Nat.zero_le _)).1
    · exact prefixPhase_mprimCountAt_loc MP hw0 hw4 hw192 hA_qcs hqc_qcs E hE_okOn hsc_ok hqc_clean
        rc.init Rp'.init (.cons () .nil) hXBI (hQB15.1 _) hOps.1 hAct.init hRoom.1
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.init _)) hXI_0) le_rfl
        (RAMSnapshot.empty numRegs) [] (by rw [← sEnc_eq_aEnc ℓ Pt]; exact desSerOKG_of_desSerOK hDS_init)
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.1)
    · exact prefixPhase_mprimWordsAt_loc hLaw MP hw0 hw4 hw64 hw192 hnAns_le hA_qcs hqc_qcs
        E hE_okOn hsc_ok hqc_clean
        hqc_canon_true rc.init Rp'.init (.cons () .nil) (xCap := 0) hXBI hXI_0 hOps.1 hAct.init hRoom.1
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.init _)) hXI_0) le_rfl
        (RAMSnapshot.empty numRegs) [] (by rw [← sEnc_eq_aEnc ℓ Pt]; exact desSerOKG_of_desSerOK hDS_init)
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.1)
    · have hGenCan := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon.concreteCompileComp_canonAtL_on
        E sc qcs.qc hE_okOn hsc_ok (hqc_canon (prefixNoSessQDom ℓ Pt MP w hw0)) (by decide) hw35
        hXBI hOps.1 hAct.init
      exact ramPhaseCanonQueriesWhere_mono (MPrimG ℓ Pt + SessG ℓ)
        (fun _ _ h => prefixLiftExactBuf_imp_flat1_hndl h)
        (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso ansChal w (aEnc ℓ Pt) qcs.A
          (prefixNoSessQDom ℓ Pt MP w hw0) (prefixLiftExactBuf MP hw0 (prefixNoSessQDom ℓ Pt MP w hw0))
          rc.init Rp'.init hGenCan hRoom.1 _ R.tInit (RAMSnapshot.empty numRegs) [] (.cons () .nil)
          (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.init _)) hXI_0) id _
          (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.1)
          (wireQDom_mono _ hPow8_to_noSess
            (wireQDom_of_compQFit _ _ _ (compQFit_of_queriesIn _ _ _ hPow8.1)))
          (by rw [← sEnc_eq_aEnc ℓ Pt]; exact desSerOKG_of_desSerOK hDS_init))
  have hPre_abs := hndlPrefix_pre_abs_loc S ℓ MP w nIO nAns qTot S_R xPO R0_c.handlePre.cost
    hWin hLaw hnAns_le E qcs hA_qcs hqc_qcs Rp' rc a₁ b₁ a₂ b₂ qPreK XS₁ Inv1 InvP Reach1 ReachP
    hNonempty hE_okOn hsc_ok hqc_clean hqc_canon hXBP hOps.2.1 hAct.handlePre hRoom.2.1
    hQLe6.2.1 (fun s gq => (hqCaps_gen.2.2.2.2 s gq (bhQueryKind gq) rfl).1) hQB15.2.2.2.1
    hXS1_le (fun s sec hLen => (hRoX s sec hLen).1) hFits15.2.1 hQFit1 hReach6.2.1
    (fun m gq snap s hLen hm hI1 hR1 =>
      let ⟨hfle, hdsP⟩ := hDS_pre_strong m gq snap s hLen hm hI1 hR1
      ⟨hfle.trans (hfPO_bounds.1 gq hLen), hdsP⟩)
    hTch_pre
  have hCD_abs :
      ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : Rp'.σ.denote) (bOut : Bool),
        m ≤ qTot → Inv1 m snap s → Reach1 m s → memOK snap.touched →
        (∃ Q ≤ R.tCD, RAMPhaseHaltsStepAt (MPrimG ℓ Pt + SessG ℓ) w R.chDoneP R.tCD Q S_R ansChal memOK
          (fun chBits snap' =>
            (∃ ctx remC, ws.cCh.decode chBits = some (ctx, remC)) ∧
            ∃ s₂, Inv2 qTot snap' s₂ ∧ Reach2 qTot s₂)
          snap [bOut]) ∧
        RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.chDoneP R.tCD R0_c.chDone.cost ansChal
          snap [bOut] ∧
        RAMPhaseMPrimWordsAt (MPrimG ℓ Pt + SessG ℓ) w R.chDoneP R.tCD 3906 ansChal snap [bOut] ∧
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK1 Pt ℓ) R.chDoneP R.tCD
          ansChal snap [bOut] := by
    intro m snap s bOut hm hI1 hR1 hMem
    have hdsC := hDS_cd_strong m snap s bOut hm hI1
    refine ⟨⟨qCD, hQLe6.2.2.1, ?_⟩, ?_, ?_, ?_⟩
    · exact (hHalt.2.2.1 m snap s bOut hm hI1 hR1 (hb_len_fn bOut) hMem).1
    · exact prefixPhase_mprimCountAt_loc MP hw0 hw4 hw192 hA_qcs hqc_qcs E hE_okOn hsc_ok hqc_clean
        rc.cd Rp'.chDone (.cons s (.cons bOut .nil)) hXBC (hQB15.2.1 _) hOps.2.2.1 hAct.chDone
        hRoom.2.2.1
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.chDone _)) (hXC_le s bOut))
        le_rfl snap [bOut] (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hdsC)
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.2.2.1 m s bOut hm hR1)
    · exact prefixPhase_mprimWordsAt_loc hLaw MP hw0 hw4 hw64 hw192 hnAns_le hA_qcs hqc_qcs
        E hE_okOn hsc_ok hqc_clean hqc_canon_true rc.cd Rp'.chDone (.cons s (.cons bOut .nil))
        (xCap := 250000) hXBC (hXC_le s bOut) hOps.2.2.1 hAct.chDone hRoom.2.2.1
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.chDone _)) (hXC_le s bOut))
        le_rfl snap [bOut] (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hdsC)
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.2.2.1 m s bOut hm hR1)
    · have hGenCan := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon.concreteCompileComp_canonAtL_on
        E sc qcs.qc hE_okOn hsc_ok (hqc_canon (prefixNoSessQDom ℓ Pt MP w hw0)) (by decide) hw35
        hXBC hOps.2.2.1 hAct.chDone
      exact ramPhaseCanonQueriesWhere_mono (MPrimG ℓ Pt + SessG ℓ)
        (fun _ _ h => prefixLiftExactBuf_imp_flat1_hndl h)
        (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso ansChal w (aEnc ℓ Pt) qcs.A
          (prefixNoSessQDom ℓ Pt MP w hw0) (prefixLiftExactBuf MP hw0 (prefixNoSessQDom ℓ Pt MP w hw0))
          rc.cd Rp'.chDone hGenCan hRoom.2.2.1 _ R.tCD snap [bOut] (.cons s (.cons bOut .nil))
          (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.chDone _)) (hXC_le s bOut))
          id _ (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.2.2.1 m s bOut hm hR1)
          (wireQDom_mono _ hPow8_to_noSess
            (wireQDom_of_compQFit _ _ _ (compQFit_of_queriesIn _ _ _ hPow8.2.1)))
          (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hdsC))
  have hRes_abs :
      ∀ (gq : (BhG S ℓ).Domain) (snap : RAMSnapshot R.r) (pv : Rp'.π.denote)
        (s : Rp'.σ.denote) (x₂ : Bool),
        PausedT gq → (BitCodec.encode gq).length ≤ nIO → InvP gq snap pv s → ReachP gq pv s →
        memOK snap.touched →
        (∃ Q ≤ R.tRes, RAMPhaseHaltsStepAt (MPrimG ℓ Pt + SessG ℓ) w R.resumeP R.tRes Q S_R ansChal memOK
          (fun respBits snap₁ =>
            respBits = BitCodec.encode (ws.game.decR gq respBits) ∧
            (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) gq (ws.game.decR gq respBits) ∧
              BhAnsWordWFSat w S ℓ gq (ws.game.decR gq respBits)) ∧
            ∃ s₂, Inv2 qTot snap₁ s₂ ∧ Reach2 qTot s₂)
          snap [x₂]) ∧
        RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.resumeP R.tRes R0_c.resume.cost ansChal
          snap [x₂] ∧
        RAMPhaseMPrimWordsAt (MPrimG ℓ Pt + SessG ℓ) w R.resumeP R.tRes 0 ansChal snap [x₂] ∧
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK1 Pt ℓ) R.resumeP R.tRes
          ansChal snap [x₂] := by
    intro gq snap pv s x₂ hpau hLen hIP hRP hMem
    have hdsR := hDS_res snap pv s gq x₂ hpau hLen hIP hRP
    have hPhaseR := Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_of_genOKC
      (hGen2_a.resume hXBR) rc.res hRoom.2.2.2.1 snap [x₂] (.cons s (.cons pv (.cons x₂ .nil)))
      (hXR_0 s pv x₂) (fun p => (Cd.rdec gq p.1, p.2)) _
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hdsR)
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.2.2.2.1 gq pv s x₂ hpau hLen hRP)
    let postRes : List Bool → RAMSnapshot numRegs → Prop := fun respBits snap₁ =>
      respBits = BitCodec.encode (ws.game.decR gq respBits) ∧
      (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) gq (ws.game.decR gq respBits) ∧
        BhAnsWordWFSat w S ℓ gq (ws.game.decR gq respBits)) ∧
      ∃ s₂, Inv2 qTot snap₁ s₂ ∧ Reach2 qTot s₂
    have hHaltR := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.ramPhaseHaltsAt_of_phaseOKG_q_compCostAtL_wireIso
      e_iso w RAMMacros.none (aEnc ℓ Pt) qcs.A (fun g _ => @isPow8Tag ℓ Pt _ MP w hw0 g)
      R.resumeP R.tRes qRes S_R ansChal snap [x₂] Rp'.resume (.cons s (.cons pv (.cons x₂ .nil)))
      (fun p => (Cd.rdec gq p.1, p.2)) _ postRes hPhaseR
      (compQFit_of_queriesIn _ _ _ hPow8.2.2.1)
      (fun g x y hg hSh => hA_qcs ▸
        Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt.prefixLiftAnsPred_of_wireShortAns_isPow8
          MP hw0 hnAns_le g x y hg hSh)
      (compCostAtL_le_cost Rp'.resume _)
      (fun o ho out cfg hs => by subst hs; exact hTch_res snap pv s gq x₂ hpau hLen hIP hRP hMem R.tRes ho)
      (fun _ _ v _ _ hv ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, h2.symm ▸ h3, v.2, h4, hReach6.2.2.2.1 gq pv s x₂ hpau hLen hRP v hv⟩)
    refine ⟨⟨qRes, hQLe6.2.2.2.1, ?_⟩, ?_, ?_, ?_⟩
    · exact Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose.ramPhaseHaltsStepAt_mono_post
        (MPrimG ℓ Pt + SessG ℓ) (fun _ _ h => h.1)
        (Computational.Proofs.WordRAM.Compile.Touched.NativePhase.ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
          (MPrimG ℓ Pt + SessG ℓ) hw0 hNonempty le_rfl hHaltR
          (fun hm' => Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose.touched_wireIso
            e_iso ansChal (fun ho => hTch_res snap pv s gq x₂ hpau hLen hIP hRP hMem R.tRes ho) hm'))
    · exact prefixPhase_mprimCountAt_loc MP hw0 hw4 hw192 hA_qcs hqc_qcs E hE_okOn hsc_ok hqc_clean
        rc.res Rp'.resume (.cons s (.cons pv (.cons x₂ .nil))) hXBR (hQB15.2.2.1 _) hOps.2.2.2.1
        hAct.resume hRoom.2.2.2.1
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.resume _)) (hXR_0 s pv x₂))
        le_rfl snap [x₂] (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hdsR)
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.2.2.2.1 gq pv s x₂ hpau hLen hRP)
    · exact prefixPhase_mprimWordsAt_loc hLaw MP hw0 hw4 hw64 hw192 hnAns_le hA_qcs hqc_qcs
        E hE_okOn hsc_ok hqc_clean hqc_canon_true rc.res Rp'.resume
        (.cons s (.cons pv (.cons x₂ .nil))) (xCap := 0) hXBR (hXR_0 s pv x₂)
        hOps.2.2.2.1 hAct.resume hRoom.2.2.2.1
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.resume _)) (hXR_0 s pv x₂))
        le_rfl snap [x₂] (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hdsR)
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.2.2.2.1 gq pv s x₂ hpau hLen hRP)
    · have hGenCan := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon.concreteCompileComp_canonAtL_on
        E sc qcs.qc hE_okOn hsc_ok (hqc_canon (prefixNoSessQDom ℓ Pt MP w hw0)) (by decide) hw35
        hXBR hOps.2.2.2.1 hAct.resume
      exact ramPhaseCanonQueriesWhere_mono (MPrimG ℓ Pt + SessG ℓ)
        (fun _ _ h => prefixLiftExactBuf_imp_flat1_hndl h)
        (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso ansChal w (aEnc ℓ Pt) qcs.A
          (prefixNoSessQDom ℓ Pt MP w hw0) (prefixLiftExactBuf MP hw0 (prefixNoSessQDom ℓ Pt MP w hw0))
          rc.res Rp'.resume hGenCan hRoom.2.2.2.1 _ R.tRes snap [x₂] (.cons s (.cons pv (.cons x₂ .nil)))
          (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.resume _)) (hXR_0 s pv x₂))
          (fun p => (Cd.rdec gq p.1, p.2)) _
          (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFits15.2.2.2.1 gq pv s x₂ hpau hLen hRP)
          (wireQDom_mono _ hPow8_to_noSess
            (wireQDom_of_compQFit _ _ _ (compQFit_of_queriesIn _ _ _ hPow8.2.2.1)))
          (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hdsR))
  have hPost_abs := hndlPrefix_post_abs_loc S ℓ MP w nIO nAns qTot S_R xPO R0_c.handlePost.cost
    hWin hLaw hnAns_le E qcs hA_qcs hqc_qcs Rp' rc a₁ b₁ a₂ b₂ qPostK XS₂ Inv2 Reach2
    hNonempty hE_okOn hsc_ok hqc_clean hqc_canon hXBO hOps.2.2.2.2.1 hAct.handlePost hRoom.2.2.2.2.1
    hQLe6.2.2.2.2.1 (fun s gq => (hqCaps_gen.2.2.2.2 s gq (bhQueryKind gq) rfl).2) hQB15.2.2.2.2
    hXS2_le (fun s sec hLen => (hRoX s sec hLen).2) hFits15.2.2.2.2 (fun gq s hLen => hQFit2 gq s hLen) hReach6.2.2.2.2
    (fun m gq snap s hLen hm hI2 hR2 =>
      let ⟨hfle, hdsO⟩ := hDS_post m gq snap s hLen hm hI2 hR2
      ⟨hfle.trans (hfPO_bounds.2 gq hLen), hdsO⟩)
    hTch_post
  have hFin_abs :
      ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : Rp'.σ.denote) (bOut x₂ : Bool),
        m ≤ qTot → Inv2 m snap s → Reach2 m s → memOK snap.touched →
        (∃ Q ≤ R.tFin, RAMPhaseHaltsStepAt (MPrimG ℓ Pt + SessG ℓ) w R.finishP R.tFin Q S_R ansChal memOK
          (fun _ _ => True) snap [bOut, x₂]) ∧
        RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w R.finishP R.tFin R0_c.finish.cost ansChal
          snap [bOut, x₂] ∧
        RAMPhaseMPrimWordsAt (MPrimG ℓ Pt + SessG ℓ) w R.finishP R.tFin (xF / 64) ansChal
          snap [bOut, x₂] ∧
        RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w (flatPrefixQBufOK1 Pt ℓ) R.finishP R.tFin
          ansChal snap [bOut, x₂] := by
    intro m snap s bOut x₂ hm hI2 hR2 hMem
    have hdsF := (hDS_fin_tch m snap s bOut x₂ hm hI2).toDesSerOKG
    refine ⟨⟨qFin, hQLe6.2.2.2.2.2, ?_⟩, ?_, ?_, ?_⟩
    · exact Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose.ramPhaseHaltsStepAt_mono_post
        (MPrimG ℓ Pt + SessG ℓ) (fun _ _ _ => trivial)
        (hHalt.2.2.2.2.2 m snap s bOut x₂ hm hI2 hR2
          (le_trans (Nat.le_add_right _ _) (by simpa [List.length_append] using hby_len_fn bOut x₂))
          (le_trans (Nat.le_add_left _ _) (by simpa [List.length_append] using hby_len_fn bOut x₂))
          hMem).1
    · exact prefixPhase_mprimCountAt_loc MP hw0 hw4 hw192 hA_qcs hqc_qcs E hE_okOn hsc_ok hqc_clean
        rc.fin Rp'.finish (.cons s (.cons bOut (.cons x₂ .nil))) hXBF (hFinQB _) hOps.2.2.2.2.2
        hAct.finish hRoom.2.2.2.2.2
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.finish _))
          (hXF_le m s bOut x₂ hm hR2)) le_rfl snap [bOut, x₂] hdsF
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsFin m s bOut x₂ hm hR2.1)
    · exact prefixPhase_mprimWordsAt_loc hLaw MP hw0 hw4 hw64 hw192 hnAns_le hA_qcs hqc_qcs
        E hE_okOn hsc_ok hqc_clean hqc_canon_true rc.fin Rp'.finish
        (.cons s (.cons bOut (.cons x₂ .nil))) (xCap := xF) hXBF
        (hXF_le m s bOut x₂ hm hR2) hOps.2.2.2.2.2 hAct.finish hRoom.2.2.2.2.2
        (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.finish _))
          (hXF_le m s bOut x₂ hm hR2)) le_rfl snap [bOut, x₂] hdsF
        (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsFin m s bOut x₂ hm hR2.1)
    · have hGenCan := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon.concreteCompileComp_canonAtL_on
        E sc qcs.qc hE_okOn hsc_ok (hqc_canon (prefixNoSessQDom ℓ Pt MP w hw0)) (by decide) hw35
        hXBF hOps.2.2.2.2.2 hAct.finish
      exact ramPhaseCanonQueriesWhere_mono (MPrimG ℓ Pt + SessG ℓ)
        (fun _ _ h => prefixLiftExactBuf_imp_flat1_hndl h)
        (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso ansChal w (aEnc ℓ Pt) qcs.A
          (prefixNoSessQDom ℓ Pt MP w hw0) (prefixLiftExactBuf MP hw0 (prefixNoSessQDom ℓ Pt MP w hw0))
          rc.fin Rp'.finish hGenCan hRoom.2.2.2.2.2 _ R.tFin snap [bOut, x₂]
          (.cons s (.cons bOut (.cons x₂ .nil)))
          (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rp'.finish _))
            (hXF_le m s bOut x₂ hm hR2)) id _
          (by rw [← sEnc_eq_aEnc ℓ Pt]; exact hFitsFin m s bOut x₂ hm hR2.1)
          (wireQDom_mono _ hPow8_to_noSess
            (wireQDom_of_compQFit _ _ _ (compQFit_of_queriesIn _ _ _ hPow8.2.2.2)))
          hdsF)
  have hE_s : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 E := by
    rw [sEnc_eq_aEnc ℓ Pt]; exact hE_okOn
  have hsc_s : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
      qcs.A 35 sc := by rw [sEnc_eq_aEnc ℓ Pt]; exact hsc_ok
  have hGen2_s := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.gen2_of_concreteOn_ops
    (B := 35) (w := w) (M := RAMMacros.none) (enc := @sEnc (atomicSig ℓ Pt) _) (A := qcs.A)
    E sc qcs.qc e2eActiveTag Rp' hE_s hsc_s qcs.qc_ok hOps hAct (by decide) hw35
  have hCoupInit_abs :
      Computational.Proofs.WordRAM.Compile.Transducer.PhaseOK w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A R.initP R.tInit (RAMSnapshot.empty numRegs)
        (ws.cIn₁.encode ()) Rp'.init (.cons () .nil) id
        (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) :=
    Computational.Proofs.WordRAM.Compile.CompileRed.phaseOK_of_genOKC (hGen2_s.init hXBI)
      rc.init hRoom.1 (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (.cons () .nil) hXI_0 id _
      hDS_init hFits15.1
  have hCoupPre_abs :
      ∀ (m : ℕ) (t : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs) (s : Rp'.σ.denote),
        (BitCodec.encode t).length ≤ nIO → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
          (@sEnc (atomicSig ℓ Pt) _) qcs.A R.handlePreP
          (stepFuel w R.tPre R.tPreK ws.game t) snap (ws.game.encQ t)
          Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (PreRelCanon Rp' t ws.game ws.cCh PausedT
            (fun t' a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t' a ∧ BhAnsWordWFSat w S ℓ t' a)
            (Inv1 m) (InvP t)) := by
    intro m t snap s ht hm hI1 hR1
    obtain ⟨hfle, hdsP⟩ := hDS_pre_strong m t snap s ht hm hI1 hR1
    have hGenF := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.concreteCompileComp_okAtL_on
      (B := 35) (w := w) (M := RAMMacros.none) (enc := @sEnc (atomicSig ℓ Pt) _) (A := qcs.A)
      E sc qcs.qc e2eActiveTag hE_s hsc_s qcs.qc_ok (by decide) hw35 hXBP hOps.2.1 hAct.handlePre
    let relPre := PreRelCanon Rp' t ws.game ws.cCh PausedT
      (fun t' a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t' a ∧ BhAnsWordWFSat w S ℓ t' a)
      (Inv1 m) (InvP t)
    have hdsP' := desSerOKG_mono_gsupp (Rel₂ := relPre) hdsP fun v _ _ hRel => by
      rcases v with ⟨r, s'⟩ | ⟨c0, pv, s'⟩
      · exact hRel
      · obtain ⟨hpau, chBits, hp1, _, _, hdecOut, hIP⟩ := hRel
        exact ⟨hpau, chBits, hp1, hdecOut, hIP⟩
    exact Computational.Proofs.WordRAM.Form1.KindFuel.phaseOKG_mono
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A R.handlePreP
      (hfle.trans (hfPO_bounds.1 t ht)) snap (ws.game.encQ t)
      Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id relPre
      (Computational.Proofs.WordRAM.Form1.KindHandle.phaseOKG_of_genOKCF hGenF rc.pre hRoom.2.1
        snap (ws.game.encQ t) (.cons s (.cons (Cd.qenc t) .nil)) _ le_rfl id relPre hdsP'
        (hFits15.2.1 m t s ht hm hR1))
  have hCoupCD_abs :
      ∀ (m : ℕ) (snap : RAMSnapshot numRegs) (s : Rp'.σ.denote) (bOut : Bool),
        m ≤ qTot → Inv1 m snap s → Reach1 m s →
        Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
          (@sEnc (atomicSig ℓ Pt) _) qcs.A R.chDoneP R.tCD snap (ws.cAOut.encode bOut)
          Rp'.chDone (.cons s (.cons bOut .nil)) id
          (fun p ch => ws.cCh.decodeOut p.1 = ch ∧ Inv2 qTot p.2 s) := by
    intro m snap s bOut hm hI1 hR1
    exact Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_of_genOKC (hGen2_s.chDone hXBC)
      rc.cd hRoom.2.2.1 snap (ws.cAOut.encode bOut) (.cons s (.cons bOut .nil)) (hXC_le s bOut) id _
      (desSerOKG_mono_gsupp (hDS_cd_strong m snap s bOut hm hI1) fun _ _ _ h => ⟨h.1.2.2.2, h.2⟩)
      (hFits15.2.2.1 m s bOut hm hR1)
  have hCoupRes_abs :
      ∀ (snap : RAMSnapshot numRegs) (pv : Rp'.π.denote) (s : Rp'.σ.denote)
        (t : (BhG S ℓ).Domain) (y : Bool),
        PausedT t → (BitCodec.encode t).length ≤ nIO → InvP t snap pv s → ReachP t pv s →
        Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
          (@sEnc (atomicSig ℓ Pt) _) qcs.A R.resumeP R.tRes snap (ws.cIn₂.encode y)
          Rp'.resume (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
          (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧ ws.game.decR t p.1 = q.1 ∧
            (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t q.1 ∧ BhAnsWordWFSat w S ℓ t q.1) ∧
            Inv2 qTot p.2 q.2) := by
    intro snap pv s t y hpau ht hIP hRP
    exact Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_of_genOKC (hGen2_s.resume hXBR)
      rc.res hRoom.2.2.2.1 snap (ws.cIn₂.encode y) (.cons s (.cons pv (.cons y .nil)))
      (hXR_0 s pv y) (fun p => (Cd.rdec t p.1, p.2)) _ (hDS_res snap pv s t y hpau ht hIP hRP)
      (hFits15.2.2.2.1 t pv s y hpau ht hRP)
  have hCoupPost_abs :
      ∀ (m : ℕ) (t : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs) (s : Rp'.σ.denote),
        (BitCodec.encode t).length ≤ nIO → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
          (@sEnc (atomicSig ℓ Pt) _) qcs.A R.handlePostP
          (stepFuel w R.tPost R.tPostK ws.game t) snap (ws.game.encQ t)
          Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2))
          (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧ ws.game.decR t p.1 = q.1 ∧
            Inv2 m p.2 q.2) := by
    intro m t snap s ht hm hI2 hR2
    obtain ⟨hfle, hdsO⟩ := hDS_post m t snap s ht hm hI2 hR2
    have hGenF := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.concreteCompileComp_okAtL_on
      (B := 35) (w := w) (M := RAMMacros.none) (enc := @sEnc (atomicSig ℓ Pt) _) (A := qcs.A)
      E sc qcs.qc e2eActiveTag hE_s hsc_s qcs.qc_ok (by decide) hw35 hXBO hOps.2.2.2.2.1 hAct.handlePost
    exact Computational.Proofs.WordRAM.Form1.KindFuel.phaseOKG_mono
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A R.handlePostP
      (hfle.trans (hfPO_bounds.2 t ht)) snap (ws.game.encQ t)
      Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2)) _
      (Computational.Proofs.WordRAM.Form1.KindHandle.phaseOKG_of_genOKCF hGenF rc.post hRoom.2.2.2.2.1
        snap (ws.game.encQ t) (.cons s (.cons (Cd.qenc t) .nil)) _ le_rfl
        (fun p => (Cd.rdec t p.1, p.2)) _ hdsO (hFits15.2.2.2.2 m t s ht hm hR2))
  have hCoupFin_abs :
      ∀ (m : ℕ) (snap : RAMSnapshot numRegs) (s : Rp'.σ.denote) (bOut y : Bool),
        m ≤ qTot → Inv2 m snap s → Reach2 m s →
        Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
          (@sEnc (atomicSig ℓ Pt) _) qcs.A R.finishP R.tFin snap
          (ws.cAOut.encode bOut ++ ws.cIn₂.encode y)
          Rp'.finish (.cons s (.cons bOut (.cons y .nil))) id
          (fun p o => ws.cOut.decodeOut p.1 = o) := by
    intro m snap s bOut y hm hI2 hR2
    have hdsF : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
        qcs.A rc.fin (compilePhase w E EC rc.fin Rp'.finish) (compLen E EC Rp'.finish)
        (35 * Rp'.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode y)
        Rp'.finish (.cons s (.cons bOut (.cons y .nil))) id (fun p o => ws.cOut.decodeOut p.1 = o) := by
      rw [sEnc_eq_aEnc ℓ Pt]
      exact desSerOKG_mono_gsupp (hDS_fin_tch m snap s bOut y hm hI2).toDesSerOKG fun _ _ _ h => h.2.2.2
    exact Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_of_genOKC (hGen2_s.finish hXBF)
      rc.fin hRoom.2.2.2.2.2 snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode y)
      (.cons s (.cons bOut (.cons y .nil))) (hXF_le m s bOut y hm hR2) id _ hdsF
      (hFitsFin m s bOut y hm hR2.1)
  -- Final syntactic instantiation: `Rp'`, `twoOps`, `qcs` match `hndlPrefixTransducer` syntactically!
  subst hRpEq; subst hTwoEq; subst hQcsEq
  exact ⟨
    { S_R := S_R
      T_unif := T_unif
      T_split := T_split
      W_R_exec := W_R_exec
      qI := R0_c.init.cost
      qC := R0_c.chDone.cost
      qR := R0_c.resume.cost
      qF := R0_c.finish.cost
      qPreM := qPreM
      qPostM := qPostM
      wI := 0
      wC := 3906
      wR := 0
      wF := xF / 64
      wPreM := wPreM
      wPostM := wPreM
      hSR_le := le_rfl
      hFitsSR := hFitsSR
      hHB_le := hHB_le
      hDelta_ge := hDelta_ge
      hHmax_le := hHmax_le
      hFuelA1_ge := hFuelA1_ge
      hFuelA2_ge := hFuelA2_ge
      hStatic := hStatic
      hTotTime := hTotTime
      hKB2 := hKB2
      hSplitSlack := hSplitSlack
      hQSum := hQSum
      hWSum := hWSum
      hInit := hInit_abs
      hPre := hPre_abs
      hCD := hCD_abs
      hRes := hRes_abs
      hPost := hPost_abs
      hPostHonAns := hPostHonAns
      hFin := hFin_abs
      hReach := hReach6
      hCoupInit := hCoupInit_abs
      hCoupPre := hCoupPre_abs
      hCoupCD := hCoupCD_abs
      hCoupRes := hCoupRes_abs
      hCoupPost := hCoupPost_abs
      hCoupFin := hCoupFin_abs }⟩

/-- Closed compilation & execution theorem producing `HndlPrefixCompiledPack` for `hndlPrefixTransducer`
across all `RAMWordWindow w` (`64 ≤ w ≤ 192`), all `ℓ < 10 ^ 6`, and every session `k < qStart`. -/
theorem hndlPrefixCompiledPack_closed {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (hLam : MP.sp.lam = 0)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (hnMin : modelWireMin ≤ n)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {k : ℕ} (hk : k < qStart) :
    Nonempty (HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k) :=
  hndlPrefix_pack_abs_loc S ℓ MP hLam qep w n hWin hLaw hPtW hP hSpqr hS hℓ hnMin b qStart qs hW hk
    _ rfl _ rfl _ rfl

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile
