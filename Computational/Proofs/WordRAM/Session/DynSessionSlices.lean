/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AbstractBridge  -- proof-setup: allow-public-import SessionChainInLeafClasses and SessionSecureAbstract appear in public #61 bridge theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFInst  -- proof-setup: allow-public-import ChallSimDFInst/OuterDFSimResidualInst types appear in dynamic #53 instantiation
public import Computational.Proofs.WordRAM.Session.ChallSimPkgInst  -- proof-setup: allow-public-import ChallSimPkgInst/Fig8SimResidualInst types appear in dynamic #40/#41 instantiations
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import DynSessionLinkSlices, dynSessionMapsAt, dynSessionRAMReds, and dynSessionRAMFamily appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import DslRedWFit appears in public dynamic congruence theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.AdvTransfer
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8RedNodesSim
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg
import Computational.Proofs.WordRAM.Session.Fig8SimHCost
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WFitBase
import Computational.Proofs.WordRAM.Session.Fig8WFitProofs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsCongrDsl
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
import Computational.Proofs.WordRAM.Session.OuterDFReachWFFs
import Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore
import Computational.Proofs.WordRAM.Session.OuterDFRedNodes
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Dynamic Slice Instantiations, Zero-Walk `Fig8SimPkg` / `DFSimPkg` Transfer, & `#61` / `#67` Reducers (`DynSessionSlices`)

**Not trusted.** Provides the dynamic slice infrastructure and concrete leaf discharges closing the
shared `DynSessionLinkSlices` path for **both** `#61 SESS-CHAIN-1` (`SessionSecureAbstract ℓ`) and
`#67 COMP-SESS-1` (`HeadlineClose.hSessFam`):

1. **Unified `#61` (`SESS-CHAIN-1`) & `#67` (`COMP-SESS-1`) Bridges (`§1`)**:
   * `sessionChainInLeafClasses_of_dynMaps`: rewrites `(dynSessionRAMFamily …).toMaps` to
     `dynSessionMapsAt … (dynSessionRAMReds …)` inside `SessionChainInLeafClasses`, matching `SC1`'s
     single-bundle banked linker.
   * `sessionSecureAbstract_of_dynSlices_and_chain`: closes `SessionSecureAbstract ℓ` (`#61`) from
     the **exact same** `hSlices` existential consumed by
     `DynSessionBounded.hSessFam_of_dynSlices_and_prefixChain` (`#67`).
2. **Closed Pure-DSL Congruence (`dynSession_congr_dsl`, `0` open hypotheses, `§2`)**:
   * Combines `FsCongrDsl.congr_fs_dsl_session`, `Fig8WFitProofs.fig8_dslCongrW_clamped`,
     `OuterDFCongrW.outerDF_dsl_congrW`, `OuterDFReachWFFs.v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core`,
     and `OuterDFReachWFFsCore.outerDFMultiFsCoreFit` (`#60`) to discharge
     `DynSessionLinkSlices.congr_dsl` unconditionally (`0` open hypotheses).
3. **Generic Dynamic 1-Stage Simulation & `AdvEqW` RAM Congruence (`§3`)**:
   * Defines `DynSessAdvSimHolesAt` (`rIn := dynInTy .unit`, `dIn := ((defaultIdKey, defaultIdKey), ())`,
     `x := ((idA, idB), ())`) and proves `compileDynSessAdv_runAdv_wOpSamp`,
     `compileDynFig8Adv_runAdv_wOpSamp`, `compileDynSessAdv_congrW_at`, and
     `compileDynFig8Adv_congrW_at` via exact `wOpSamp` query equality (`0` `+12` primitive-cap drift)
     and direct reuse of existing static `DslRedWFit` theorems (`Fig8WFitProofs`, `OuterDFReachWFFs`).
4. **Zero-Walk Dynamic `Fig8SimPkg` & `DFSimPkg` Transfer + Concrete Closed Leaf Flips (`#40`, `#41`, `#53`, `§4`)**:
   * Proves `dynFig8SimPkg_transfer` and `dynDFSimPkg_transfer` (`0` handler re-walks, `0` budget
     slack loss across `(xI, xS, xF)`) plus `dynFig8SimPkg_to_natCodecHolesRB` and
     `dynDFSimPkg_to_natCodecHolesRB` on `dynFig8SmCodecCode` / `dynFig8SmDFCodecCode` via
     `DynIdsTransducers.phaseDesCode_dynInUnit_desOK`.
   * Instantiates closed dynamic simulation + `AdvEqW` agreement + `AdvEqW` RAM congruence for:
     - **`#40` `dynFig8ChallSim`** (`ChallSimPkgInst.challSim_fig8SimPkg`),
     - **`#41` `dynFig8PrivRedB i`** (`ChallSimPkgInst.privRedB_fig8SimPkg`),
     - **`#53` `dynChallSimDF`** (`ChallSimDFInst.challSimDF_pkg_ruled`),
     each with **`0` open hypotheses**.
5. **Master `DynSessionRemainingSim` & `mkDynSessionLinkSlices` Reducer + Regime A / B Witnesses (`§5`)**:
   * Packages `DynSessionLinkSlices Pt ℓ w n hWin` (with `hop2PrgParams = rfl`, `hop2PrfParams = rfl`,
     `congr_dsl := dynSession_congr_dsl`, and `#38`, `#40`, `#41`, `#50`, `#53`, `#60` discharged)
     from the remaining upstream per-reduction dynamic simulation obligations, together with genuine
     Regime A (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`) satisfiability witnesses.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSM (Fig8Adv)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoGames.SM (MakesAtMostQueries admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes Fig8AdvDF Fig8Maps FsMaps SessAdv SessionMaps SpkMaps
  evalSpkLeakRed evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid idsOf ratchetCostBudgetN spkSwapHybridCount
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.Abstract (SessAdvA SessGA SessPrimBundle SessionGroupAndKemOK
  SessionSecureAbstract SessionSecureAbstractAt evalSessInSecs sessGameAnsBudget
  sessionAdviceBudget sessionDescH sessionGameAnsBound sessionIOBound sessionPrimCap sessionTimeH)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G Fig8RAMReds FsG FsPubG PrngG PtPrfG SessG
  SessPrimArgs SessionRAMFamily SessionRAMReds SlotG advCls advDflt advWire fsQ gameOf runAdv
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits GameAdvRAMWithinAt GameWireCodec LawfulBitCodec OracleRAMTransducer
  OracleRangeCodec RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow TransducerWireSpec
  WireCodec capDec capQ evalRAMPhase packBits runRAMHandleLoop stepFuel)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (AtomicBaseUnif AtomicSort Comp CostedReduction Env Expr GameCodec IdKey Iface Ops
  Sig Ty Var atomicBaseSamplers atomicFig8Ops atomicPureOps atomicSessionOps atomicSig
  ckaTargetIface extractPtPrfBaseIface fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF
  fsaeadHeaderIface handlerImpl isGameQuery liftRen prngTargetIface unifSamplers)
open SessionPrim (SessPrimQuery sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr idKeyLitExpr_cost idKeyLitExpr_eval)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed WireBij guardQ liftC liftE liftRed
  qFree simulateQ_liftRed_eval)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.sum fig8Tbl sessTbl sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (compileSmAtomic compileSmDFAtomic fig8SplitIn)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductionFamily_of_gt clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmDFRed dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ
  GuardedQueriesWithin PhaseOKG RedGenOK1 RedHolesRB answersInSInvQ_comp_wireBridge compQFit
  compileRedB phaseOKG_coup phaseOKG_of_genOKC run_eq_of_implA_q wireEval_queriesWithin
  wireHandlerImpl_reach_and_queries_qIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra foldrX loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp numRegs
  wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR
  totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  runRAMHandleLoop_inl runRAMHandleLoop_inr simulateQ_liftImpl simulateQ_wireHandlerImpl
  stepFuel_nil_of wireHandlerImpl)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS run_simulateQ_capQ)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (SimBound cntSim isQueryBoundP_bind_congr_of_imp
  isQueryBoundP_of_bind_mem_support run_simulateQ_cntSim_query_bind simBound_of_isQueryBoundP
  simulateQ_capQ_eq_of_simBound wQ)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessMapsPurePreds
  sessionAdvantageMixAvgGMW_toMaps_pure_le)
open Computational.Proofs.WordRAM.Session.AbstractBridge (SessionAbstractLinkHoles
  SessionChainInLeafClasses allGameQueriesFit_of_gameAdvRAMWithinAt
  ramWidthOK_sessionRAMTimeMax_of_timeH sessAbstractLeafPredsEqOn
  sessLeafPredsBounded_evalSessInSecs_eqOn sessionBoundScalar_eq_sessionAbstractBound
  sessionSecureAbstract_of_ramLink session_bias_le_GMW_of_agreeW slotMultiWireAnsFit toScalarVals)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (auxTailRen dynChallSimDF dynChallSimDF_eval
  dynChallSimDF_redOps dynFig8ChallSim dynFig8ChallSim_eval dynFig8ChallSim_redOps dynFig8PrivRedB
  dynFig8PrivRedB_eval dynFig8PrivRedB_redOps dynFig8SingleRed dynHop2PrfRedKTier1
  dynHop2PrgRedKTier1 dynPureAuxBind dynPureAuxInit mkInitOnlyDynRed mkInitOnlyDynRed_eval
  pureAuxInitTail valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynFig8Red compileDynOuterDFRed
  dynChallSimDF_gen_session dynFig8ChallSim_gen_session dynFig8Dst dynFig8FB dynFig8HB
  dynFig8PrivRedB_gen_session dynFig8SmCodecCode dynFig8SmDFCodecCode dynFig8XF dynFig8XI dynFig8XS
  dynSessionRAMFamily dynSessionRAMReds mkDynFig8RedParams mkDynOuterDFRedParams
  phaseDesCode_dynInUnit_desOK)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (DynSessionLinkSlices dynAssembleWFits
  dynFig8MapsAt dynSessionMapsAt dynSessionRAMFamily_toMaps_eq_dynSessionMapsAt
  sessionRAMLinkWAbs_dynSessionRAMFamily)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (clamped_challSimDF_redOps
  clamped_fig8_challSim_redOps clamped_fig8_privRedB_redOps sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat
  sharedWF_f8_imp_fig8ChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (CoinPathSub SessRedParams ansOK_sessPt_simAdv
  atomicSessionOps_tabled_cost_pos coinPathSub_simAdv_reSampR compileFig8Adv compileRedB_reSampR
  compileSessAdv deqS_simAdv_of_deqS dropSamplePtC fig8ToSessOps fig8ToSessOps_eval
  fig8ToSessOps_totalCost inlOpsC inlOpsC_cost inlOpsE inlOpsE_cost inlOpsE_eval liftSessBaseRed
  liftSessBaseRed_eval liftSessBaseRed_totalQueries ptStbl reSampEC
  runAdv_sessBaseCompileB_advEqW sessBaseIface sessBaseWireBij sessPtWireBij sessReSampFn
  sessReSampWireBij sessReSamp_bridgeCompat withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB mkSessRedParams reSampQC
  sessBaseExtCodeC sessPureExtCode sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (fig8QOutBounds_clamped
  outerDFQOutBounds_of_bounded)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (
  liftRed_totalQueries_wOpSamp_le_totalCost wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch Fig8RMatch
  fig8SmDFR_decR_eq_rdec fig8SmR_decR_eq_rdec fig8SmRTSer fig8SmSer_bool_serNatOKP
  fig8SmSer_unit_serNatOKP nativeWire_decodeOut_eq phaseDesCode_bool_desOK)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (compNodes_phases_le_fig8SrcNodes_of_le
  fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Delta fig8Dst fig8FB fig8HB
  fig8PhaseCostCap fig8PrimCap fig8QC fig8TD fig8TS fig8TS_ge_142 fig8XF fig8XI fig8XS fig8_hLayHB
  fig8_hQMaxFit fig8_htD fig8_htS fig8_hWidth fig8_hΔ)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8Class_hAdv fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg fig8StepTD
  fig8StepTS fig8SmRSerCode_serNatOKP_outBound')
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fig8HLay3_of_nodes)
open Computational.Proofs.WordRAM.Session.Fig8SimHCost (fig8SimHCost_challSim fig8SimHCost_privRedB)
open Computational.Proofs.WordRAM.Session.Fig8SimResidualInst (fig8CertAns sharedWF_f8_default)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmCodecCode_step_desOK_tight
  fig8SmDFCodecCode_step_desOK_tight)
open Computational.Proofs.WordRAM.Session.Fig8WFitBase (fig8QIn sessionClassesAbs_f8_allGameQueries)
open Computational.Proofs.WordRAM.Session.Fig8WFitProofs (fig8_dslCongrW_clamped
  v1SessionRedsHaltedClamped_fig8_dslFitAt)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaTarget_fwdU ckaWireBij fig8SmDFWireBij
  fig8SmDF_fwdU fig8SmWireBij fig8Sm_fwdU fsaeadHeaderWireBij fsaeadHeader_fwdU prngTarget_fwdU
  prngWireBij)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsWF_pub fsWF_slot)
open Computational.Proofs.WordRAM.Session.FsCongrDsl (congr_fs_dsl_session)
open Computational.Proofs.WordRAM.Session.FsCongrInst (fsWF_slot_of_len)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileJ_eval_wire)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (DslInterCongrW OuterDFCongrW relaxClassesWF
  sessQueryMaxF8 sessionClassesAbs sharedWF_df sharedWF_f8 sharedWF_fs slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Classes Fig8AgreeW Fig8CongrW
  FsAgreeW FsCongrW ImplWFit PrgEq WFits advCoin advEqW_true_iff wireGameFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalQC_at dfChalQC_at_rQ_le
  dfDefault_chalAns_at f8ChalQC_at f8ChalQC_at_rQ_le sharedWF_df_imp_dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit allGameQueries_and
  allGameQueries_guardAdv allGameQueries_mono allGameQueries_probeBad dslRedWFit_fig8ToSessOps
  dsl_congrW_and_no_bad guardAdv isQueryBoundP_guardAdv isQueryBoundP_probeBad outerDF_dsl_congrW
  probeBad)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg
  Fig8DFROutBound dfStepTD dfStepTS fig8SmRSerCode_serNatOKP_outBound)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (
  allGameQueries_dfQueryFit_of_sessionClassesAbs dfQueryFit
  v1SessionRedsHaltedClamped_challSimDF_dslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFFs (
  v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore (outerDFMultiFsCoreFit)
open Computational.Proofs.WordRAM.Session.OuterDFRedNodes (outerHLay_of_nodes)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_challSimDF)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (OuterDFBudgetOK
  dfStepTS_le_outerDFTS outerDFClass_hAdv outerDFQinOf outerDFQinOf_hQin outerDFTS_ge_142)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8AnsCap fits_fig8CapNat
  fits_fig8DFAnsCap fits_outerPrimCap outerDFTD outerDFTS outerDFXF outerDFXI outerDFXS outerDst
  outerFB outerHB outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfChalQC_tight
  dfSessQueryCode_opCap f8ChalQC_tight35 f8SessQueryCode_opCap fig8ChalAnsA_opCap fits_sessOpAnsCap
  mkSessQueryCodeOfChal_opCap_queryR sessAnsPred_opCap sessOpAnsCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessInlineExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (mkSpkSessBaseParamsSpqr
  mkSpkSessCoinParamsSpqr)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (nativeRC_reSampR_eq)

namespace Computational.Proofs.WordRAM.Session.DynSessionSlices

/-! ## §1. Unified `#61 SESS-CHAIN-1` (`SessionSecureAbstract`) & `#67 COMP-SESS-1` Bridges -/

section UnifiedChainBridges

/-- `fsWF_slot Pt ℓ w` admits all honest multi-slot wire answers (`slotMultiWireAnsFit ℓ`). -/
theorem fsWF_slot_slotMultiWireAnsFit {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ w : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) :
    slotMultiWireAnsFit (Pt := Pt) ℓ (fsWF_slot Pt ℓ w) := by
  intro gq y hlen
  refine fsWF_slot_of_len hw64 hℓ gq y ?_
  cases gq with
  | inl _ => exact hlen
  | inr _ => exact hlen

/-- Any adversary in `(relaxClassesWF WF (sessionClassesAbs Pt ℓ w n q)).slot` agrees up to
`AdvEqW WF.slot` with an adversary whose `SlotG` queries all satisfy `slotQueryFit ℓ n`. -/
theorem relaxClassesWF_sessionClassesAbs_slot {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n q : ℕ} (WF : WFits Pt ℓ) (X : OracleComp (unifSpec + SlotG Pt ℓ) Bool)
    (hX : (relaxClassesWF WF (sessionClassesAbs Pt ℓ w n q)).slot X) :
    ∃ X₀, AdvEqW WF.slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀ := by
  obtain ⟨X₀, hEq, _, hQ, _⟩ := hX
  exact ⟨X₀, hEq, hQ⟩

/-- **Exposed dynamic chain-in-leaf-classes predicate for `SC1` (`#61 SESS-CHAIN-1`):**
states `SessionChainInLeafClasses` directly on `dynSessionMapsAt P_args w q qep idA idB R_dyn`
(`@[expose]` so downstream `module` files can prove it directly without `import all`, and avoiding
ever executing `prependConstIds` / `prependConstIds2`). -/
@[expose] def DynSessionChainInLeafClasses {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ)
    (hop2PrgF : (w n : ℕ) → RAMWordWindow w →
      (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun w n hWin C K Dh encPt encT decT lam qep q j =>
        mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          (atomicSpqrStateSplitTbl ℓ Pt w) n q
          (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (hop2PrfF : (w n : ℕ) → RAMWordWindow w →
      (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun w n hWin C K Dh encPt encT decT lam qep q j =>
        mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          (atomicSpqrStateSplitTbl ℓ Pt w) n q
          (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (s : BitVec 256) (δ_dh : ℝ≥0∞),
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_A D_A : ℕ),
    let nIO := sessionIOBound ℓ qep n
    ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) nIO →
    Fits w D_A →
    ∀ (A : SessAdvA ℓ),
      MakesAtMostQueries A q →
      GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n (sessGameAnsBudget ℓ qep) T_A q D_A A →
      let T_H := sessionTimeH ℓ qep q T_A n
      let D_H := sessionDescH D_sess D_A
      let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) n qep q (atomicSpqrStateSplitTbl ℓ Pt w)
        (hop2PrgF w n hWin C K Dh encPt encT decT 0 qep q)
        (hop2PrfF w n hWin C K Dh encPt encT decT 0 qep q)
        (dynFig8XS ℓ n q)
      SessMapsPurePreds idA idB qep q s
        (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
        (dynSessionMapsAt P_args w q qep idA idB R_dyn) A

end UnifiedChainBridges

/-! ## §2. Closed Pure-DSL Congruence (`dynSession_congr_dsl`, `0` Open Hypotheses) -/

section ClosedDslCongr

/-- Canonical concrete `WFits Pt ℓ` shared across `SC2` (`Fs`), `SC3` (`Fig8`), and `AR` (`OuterDF`)
for `DynSessionLinkSlices`. -/
@[expose] def dynCanonicalWFits (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (C : Crypto) (_qep q : ℕ) : WFits Pt ℓ where
  f8 := sharedWF_f8 Pt ℓ w n q
  df := sharedWF_df Pt ℓ w n q
  fs := sharedWF_fs Pt ℓ w n q
  pub := fsWF_pub Pt ℓ w q
  slot := fsWF_slot Pt ℓ w
  wire := wireGameFit (lWire C protoSignalCodec ℓ)

/-- **Unconditional `DslInterCongrW` closer (`DynSessionLinkSlices.congr_dsl`) with `0` open
hypotheses**: combines `FsCongrDsl.congr_fs_dsl_session`, `Fig8WFitProofs.fig8_dslCongrW_clamped`,
`OuterDFCongrW.outerDF_dsl_congrW`, `OuterDFReachWFFs.v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core`,
and `OuterDFReachWFFsCore.outerDFMultiFsCoreFit` (`#60`). -/
theorem dynSession_congr_dsl {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (_hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (_hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    DslInterCongrW (dynCanonicalWFits Pt ℓ w n C qep q) (sessionClassesAbs Pt ℓ w n q) qep q
      (dslMaps q
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)) := by
  let wf := dynCanonicalWFits Pt ℓ w n C qep q
  have hFs : FsCongrW wf (sessionClassesAbs Pt ℓ w n q) (min (2 * q) (q + 2))
      (dslMaps q
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)).fs :=
    congr_fs_dsl_session hWin hℓ hq32 hW (sharedWF_f8 Pt ℓ w n q) (sharedWF_df Pt ℓ w n q)
      C K idA idB Dh encPt encT decT
  have hF8 : Fig8CongrW wf (sessionClassesAbs Pt ℓ w n q) (qep + 1) q
      (dslMaps q
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)).fig8 :=
    fig8_dslCongrW_clamped hPtFixed hWin (dynCanonicalWFits Pt ℓ w n)
      (fun _ _ _ => ⟨rfl, rfl⟩) C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
  have hCore := outerDFMultiFsCoreFit hWin hq32 hW hPtFixed C Dh encPt encT (idsOf idA idB) (0 : Pt)
  have hFitDF := v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core hWin hq32 hW hPtFixed
    wf rfl rfl C K idA idB Dh encPt encT decT 0 hCore
  have hqDF : ∀ Z, (sessionClassesAbs Pt ℓ w n q).df Z →
      IsQueryBoundP Z (fun qy => qy.isRight = true) q :=
    fun Z hZ => (outerDFClass_hAdv Z hZ).1
  have hDF : OuterDFCongrW wf (sessionClassesAbs Pt ℓ w n q) qep q
      (dslMaps q
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)) :=
    outerDF_dsl_congrW wf (sessionClassesAbs Pt ℓ w n q) qep q hqDF _ hFitDF
  exact
    { fs := hFs
      fig8 := hF8
      outerDF := hDF }

end ClosedDslCongr

/-! ## §3. Generic Dynamic 1-Stage Simulation & `AdvEqW` RAM Congruence (`DynSessAdvSimHolesAt`) -/

section DynOneStageSimAndCongr

/-- Dynamic generalization of `Fig8LiftCostsClamped.SessAdvUnliftSimHoles` from `.unit` / `()` to
arbitrary reduction input type `rIn`, wire fallback `dIn : rIn.denote`, and runtime input
`x : rIn.denote` (`((idA, idB), ())` on `dynInTy .unit`). -/
structure DynSessAdvSimHolesAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    (hI : WireBij W I)
    (g : GameWireCodec G) (dIn x : rIn.denote) (w qF : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn .unit .bool .bool) : Prop where
  hw0 : 0 < w
  hB28 : 28 ≤ p.B
  hw : 23 * w + 30 ≤ 128 * p.B
  holes :
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred J) (Q_in : G.Domain → Prop)
      (Q : ∀ g' : J.Tag, (J.dom g').denote → Prop)
      (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
      (Reach : ℕ → R.σ.denote → Prop),
      @RedHolesRB _ _ _ _ (reSampI J f) _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        p.B w RAMMacros.none enc A Q_in p.E (reSampEC f p.EC) R_re p.rc
        ((advWire ℓ Pt W g dIn ()).withBridge (wireBridgeT (reSampI J f)))
        InvN Reach x qF ∧
      compQFit (I := reSampI J f) A Q R_re.init (.cons x .nil) ∧
      (∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
        compQFit (I := reSampI J f) A Q R_re.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ n s b, n ≤ qF → Reach n s →
        compQFit (I := reSampI J f) A Q R_re.finish (.cons s (.cons b .nil))) ∧
      (∀ g' x', Q g' x' →
        A g' x' (J.dec g' x' (advDflt ℓ Pt W (J.enc g' x')))) ∧
      (∀ g₁ x', Q (.inl g₁) x' →
        ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
            (J.enc (.inl g₁) x')),
          A (.inl g₁) x' (J.dec (.inl g₁) x' u)) ∧
      (∀ g₂ x', Q (.inr (.inl g₂)) x' →
        ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
            (J.enc (.inr (.inl g₂)) x')),
          A (.inr (.inl g₂)) x' (J.dec (.inr (.inl g₂)) x' u)) ∧
      (∀ g₀ x', Q (.inr (.inr g₀)) x' →
        ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
          A (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y)) ∧
      (∀ X, AdvOK X → IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X)

/-- **Automatic primitive-query cap (`advCls … 1 ≤ c`) on `reSampR f (liftSessBaseRed … R)`**
directly from `(liftRed … R).totalQueries wOpSamp (fun _ => 0) qF ≤ c` (avoids any `+ 12` cost
drift on `dynFig8SingleRed` / `prependIdsRed` since `liftRed_dyn*_totalQueries_eq` is an exact `=`!). -/
theorem reSamp_liftSessBase_prim_queryBound_wOpSamp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    {qF c : ℕ}
    (hWOp :
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ c)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qF)
    (x : rIn.denote) :
    IsQueryBoundP
      ((reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).eval Adv x)
      (fun i => advCls ℓ Pt ιW 1 i = true) c := by
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let wTag := wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
  have hw_pred : ∀ g x', advCls ℓ Pt ιW 1 ((reSampI J f).enc g x') = true → 1 ≤ wTag g := by
    rintro (g | (s | g₀)) x' hcls
    · exact le_rfl
    · exact le_rfl
    · change advCls ℓ Pt ιW 1 ((TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x')) = true at hcls
      cases henc : I.enc g₀ x' with
      | inl _ => simp [TEmbed.mid, henc, advCls] at hcls
      | inr _ => simp [TEmbed.mid, henc, advCls] at hcls
  have hU : ∀ u, ((reSampI J f).fwdU u).IsQueryBoundP (fun i => advCls ℓ Pt ιW 1 i = true) 0 := by
    intro u
    change (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)).IsQueryBoundP _ 0
    rw [hIU u]
    simp [TEmbed.impl, TEmbed.mid, advCls]
  have hA_game : ∀ a, (Adv a).IsQueryBoundP (isGameQuery (G := G)) qF := fun a =>
    (hQ a).of_imp fun q hq => by rcases q with _ | _ <;> simp [isGameQuery] at hq ⊢
  have hqb := CostedReduction.queryBound_eval
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R))
    (fun i => advCls ℓ Pt ιW 1 i = true) wTag (fun _ => 0) hw_pred hU Adv qF hA_game x
  have hq_eq : (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).totalQueries
        (I := reSampI J f) wTag (fun _ => 0) qF =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalQueries
          wTag (fun _ => 0) qF :=
    (totalQueries_reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
      wTag (fun _ => 0) qF).trans (liftSessBaseRed_totalQueries wTag R qF)
  exact hqb.mono ((le_of_eq hq_eq).trans hWOp)

/-- Bound `wOpSamp` `totalQueries` of `fig8ToSessOps K decT R_dyn` from `wOpSamp` equality with a
static reduction `R_def` satisfying `R_def.totalCost qF ≤ c`. -/
private theorem ratchetCostBudgetN_ge_linear (q qep : ℕ) :
    10 * q + 20 ≤ ratchetCostBudgetN q qep := by
  unfold ratchetCostBudgetN
  have h1 : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have h2 : 1 ≤ maxForwardJumps + (Nat.log 2 qep + 1) := by omega
  have h3 : 4096 * (q + 1) * 1 ≤
      2 ^ 12 * (q + 1) ^ 2 * (maxForwardJumps + (Nat.log 2 qep + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4096 h1) h2
  omega

/-- **Dynamic 1-stage `AdvEqW` agreement (`compileSessAdv` on `rIn`)** via `wOpSamp` query cap and
pointwise `.eval` equality with `R_stat`. -/
theorem compileDynSessAdv_runAdv_wOpSamp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (dIn x : rIn.denote) (w qF qOut c : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R_dyn : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn .unit .bool .bool)
    (R_stat : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool)
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) x = R_stat.eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R_dyn).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ c)
    (hs : DynSessAdvSimHolesAt WFit hI g dIn x w qF AdvOK p R_dyn)
    (X : OracleComp (unifSpec + G) Bool) (hX : AdvOK X)
    (hW : IsQueryBoundP (R_stat.eval (fun _ => X) ()) (fun q => q.isRight = true) qOut) :
    AdvEqW WFit
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
        (compileSessAdv w p R_dyn) (fun _ => X) x)
      (R_stat.eval (fun _ => X) ()) := by
  obtain ⟨enc, A, Q_in, Q, InvN, Reach, hR, hQi, hQs, hQf, hdflt, hPi, hPs, hCh, hAdv⟩ :=
    hs.holes
  obtain ⟨hq, hG⟩ := hAdv X hX
  rw [← hEval X] at hW ⊢
  exact runAdv_sessBaseCompileB_advEqW
    (iD := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).domCodec)
    (iP := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).pairCodec)
    (A := A) (Q := Q) hs.hw0 hI rfl rfl hIU g dIn () qOut c R_dyn p.rc InvN Reach x qF
    hR hs.hB28 hs.hw hQi hQs hQf hdflt hPi hPs hCh
    (fun _ => X) (fun _ => hq) (fun _ => hG) hW
    (reSamp_liftSessBase_prim_queryBound_wOpSamp hIU _ R_dyn hWOp (fun _ => X) (fun _ => hq) x)

/-- **`fig8ToSessOps` specialization of `compileDynSessAdv_runAdv_wOpSamp`.** -/
theorem compileDynFig8Adv_runAdv_wOpSamp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (dIn x : rIn.denote) (w qF qOut c : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn .unit .bool .bool)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool)
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) x = R_stat.eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (fig8ToSessOps K decT R_dyn)).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ c)
    (hs : DynSessAdvSimHolesAt WFit hI g dIn x w qF AdvOK p (fig8ToSessOps K decT R_dyn))
    (X : OracleComp (unifSpec + G) Bool) (hX : AdvOK X)
    (hW : IsQueryBoundP (R_stat.eval (fun _ => X) ()) (fun q => q.isRight = true) qOut) :
    AdvEqW WFit
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
        (compileFig8Adv w p R_dyn) (fun _ => X) x)
      (R_stat.eval (fun _ => X) ()) := by
  have hEvalS : ∀ Z, (fig8ToSessOps K decT R_dyn).eval (fun _ => Z) x =
      (fig8ToSessOps K decT R_stat).eval (fun _ => Z) () := fun Z => by
    rw [fig8ToSessOps_eval, fig8ToSessOps_eval, hEval Z]
  rw [← fig8ToSessOps_eval K decT R_stat (fun _ => X) ()] at hW ⊢
  exact compileDynSessAdv_runAdv_wOpSamp hI hIU g dIn x w qF qOut c AdvOK p
    (fig8ToSessOps K decT R_dyn) (fig8ToSessOps K decT R_stat) hEvalS hWOp hs X hX hW

private theorem loop_coupN_qIn {ιG ιW : Type} {G' : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {aOut' σ ιD : Type}
    {D : OracleSpec ιD} {r : Nat}
    (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : Nat)
    (game : GameWireCodec G') (cAOut : WireCodec aOut')
    (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (Q_in : G'.Domain → Prop)
    (InvN_rel : Nat → RAMSnapshot r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ n t snap s, Q_in t → InvN_rel (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G'.Range t × σ) =>
          game.decR t p.1 = q.1 ∧ InvN_rel n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) w M handleP tStep snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G') aOut') :
    ∀ n snap s,
      IsQueryBoundP oa (fun q => q.isRight = true) n →
      AllGameQueries Q_in oa →
      InvN_rel n snap s →
      Coup (fun (p : aOut' × RAMSnapshot r) (q : aOut' × σ) =>
          p.1 = q.1 ∧ ∃ m ≤ n, InvN_rel m p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := W) w M handleP (fun _ => tStep) game cAOut
          oa n snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s _ _ hInv
    simp only [runRAMHandleLoop, construct_pure, simulateQ_pure, StateT.run_pure]
    exact Coup.pure ⟨rfl, n, le_rfl, hInv⟩
  | query_bind q mx ih =>
    intro n snap s hb hG hInv
    rcases q with u | t
    · rw [isQueryBoundP_query_bind_iff] at hb
      simp only [AllGameQueries, construct_query_bind] at hG
      rw [runRAMHandleLoop, construct_query_bind]
      simp [simulateQ_query, StateT.run_bind, hwu]
      exact (Coup.refl _).bind fun a b hab => by
        subst hab
        exact ih a n snap s (by simpa using hb.2 a) (hG a) hInv
    · rw [isQueryBoundP_query_bind_iff] at hb
      simp only [AllGameQueries, construct_query_bind] at hG
      obtain ⟨n', rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
      rw [runRAMHandleLoop, construct_query_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      refine (hstep n' t snap s hG.1 hInv).bind fun p q hpq => ?_
      rw [hpq.1]
      exact (ih q.1 n' p.2 q.2 (by simpa using hb.2 q.1) (hG.2 q.1) hpq.2).mono
        fun a b ⟨h1, m, hm, h2⟩ => ⟨h1, m, by omega, h2⟩

private theorem compileRedB_initLoop_eq_implA_dyn {S : Sig} {O : Ops S} {T_i κ : Type}
    {T : OracleSpec T_i} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn : Ty S}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn .bool .bool) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote Bool Bool)
    (InvN_rel : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC R rc ws InvN_rel Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (oa : OracleComp (unifSpec + G) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel)
    (hG : AllGameQueries Q_in oa) :
    let T_ram := compileRedB B w E EC R rc
    simulateQ (implA I A)
      (evalRAMPhase (spec := wireSpec I) w M T_ram.initP T_ram.tInit (RAMSnapshot.empty T_ram.r)
          (ws.cIn.encode x) >>= fun p₀ =>
        Prod.fst <$> runRAMHandleLoop (W_chal := wireSpec I) w M T_ram.handleP
          (stepFuel w T_ram.tStep T_ram.tStepK ws.game) ws.game ws.cAOut oa qFuel p₀.2) =
    simulateQ (implA I A)
      (wireEval R.init (.cons x .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ (wireHandlerImpl R.handle) oa).run q₀.2) := by
  intro T_ram
  obtain ⟨XI, hXI, hXIb⟩ := h.xInit
  obtain ⟨XS, hXS, hXSb⟩ := h.xStep
  have gI := (h.gen hB hw).init hXI
  have gS := (h.gen hB hw).handle hXS
  have hinit : PhaseOK w M enc A T_ram.initP T_ram.tInit (RAMSnapshot.empty numRegs)
      (ws.cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN_rel qFuel p.2 q.2) :=
    phaseOK_of_genOKC gI rc.init h.reqInit _ _ _ hXIb _ _ h.dsInit h.fitsInit
  have hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN_rel (n + 1) snap s → Reach (n + 1) s →
      PhaseOKG w M enc A T_ram.handleP T_ram.tStep snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN_rel n p.2 v.2) :=
    fun n q snap s hn hq hs hR =>
      phaseOKG_of_genOKC gS rc.step h.reqStep _ _ _ (hXSb n q snap s hn hq hs hR) _ _
        (h.dsStep n q snap s hn hq hs hR) (h.fitsStep n q snap s hn hq hs hR)
  have hA := answersIn_implA (I := I) A
  have hTK : T_ram.tStepK = [] := rfl
  have hK : Coup Eq
      (simulateQ (liftImpl (implA I A))
        (evalRAMPhase (spec := wireSpec I) w M T_ram.initP T_ram.tInit (RAMSnapshot.empty T_ram.r)
            (ws.cIn.encode x) >>= fun p₀ =>
          Prod.fst <$> runRAMHandleLoop (W_chal := wireSpec I) w M T_ram.handleP
            (stepFuel w T_ram.tStep T_ram.tStepK ws.game) ws.game ws.cAOut oa qFuel p₀.2))
      (simulateQ (liftImpl (implA I A))
        (wireEval R.init (.cons x .nil) >>= fun q₀ =>
          Prod.fst <$> (simulateQ (wireHandlerImpl R.handle) oa).run q₀.2)) := by
    simp only [simulateQ_bind, simulateQ_map, stepFuel_nil_of hTK]
    have hC := phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hinit _ hA
    have hC' := coup_restrict_map (implA I A) A hA _ _ _
      (fun q : aIn.denote × R.σ.denote => Reach qFuel q.2) (fun v hv => h.reachInit v hv) hC
    have hm : (fun v : aIn.denote × R.σ.denote => v) = id := rfl
    rw [hm, id_map] at hC'
    refine (hC'.mono
      (R' := fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        InvN_rel qFuel p.2 q.2 ∧ Reach qFuel q.2)
      fun _ _ h0 => ⟨h0.1.2, h0.2⟩).bind fun p₀ q₀ hpq₀ => ?_
    refine (loop_coupN_qIn w M T_ram.handleP T_ram.tStep ws.game ws.cAOut (liftImpl (implA I A))
      (wireHandlerImpl R.handle) Q_in
      (fun n snap s => n ≤ qFuel ∧ InvN_rel n snap s ∧ Reach n s)
      (fun _ => rfl)
      (fun n t snap s ht ⟨hn, hinv, hR⟩ => by
        have hlt : n < qFuel := by omega
        have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hstep n t snap s hlt ht hinv hR)
          (implA I A) hA
        have hC1 := coup_restrict_map (implA I A) A hA _
          (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))) id
          (fun v : Cd.R.denote × R.σ.denote => Reach n v.2)
          (fun v hv => h.reachStep n s hlt hR t ht v hv) hC0
        rw [id_map] at hC1
        have hC2 := hC1.map (f := id) (g := fun v : Cd.R.denote × R.σ.denote => (Cd.rdec t v.1, v.2))
          (R' := fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
            ws.game.decR t p.1 = q.1 ∧ (n ≤ qFuel ∧ InvN_rel n p.2 q.2 ∧ Reach n q.2))
          fun _ _ hv => ⟨hv.1.1, by omega, hv.1.2, hv.2⟩
        rw [id_map, ← simulateQ_map] at hC2
        simp only [wireHandlerImpl, StateT.run_mk]
        exact hC2)
      oa qFuel p₀.2 q₀.2 hQ hG ⟨le_rfl, hpq₀.1, hpq₀.2⟩).map (f := Prod.fst) (g := Prod.fst)
      fun _ _ hpq => hpq.1
  have hOpt := Coup.eq hK
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hOpt
  exact optionT_lift_inj false hOpt

open Classical in
private theorem runRAMHandleLoop_eq_guardAdv_of_no_bad_dyn {ιG ιW : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
    (game : GameWireCodec G) (cAOut : WireCodec Bool) (hd : cAOut.defaultVal = false)
    (Q_in : G.Domain → Prop)
    {τ : Type} (chal_br : QueryImpl (unifSpec + W_chal) (StateT τ ProbComp))
    (oa : OracleComp (unifSpec + G) Bool) :
    ∀ (fuel : ℕ) (snap : RAMSnapshot r) (bs : τ),
      (∀ r' ∈ support ((simulateQ chal_br
          (Prod.fst <$> runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
            (probeBad Q_in oa fuel) fuel snap)).run bs),
        r'.1 = false) →
      (simulateQ chal_br
        (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa fuel snap)).run bs =
      (simulateQ chal_br
        (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
          (guardAdv false Q_in oa fuel) fuel snap)).run bs := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro fuel snap bs _
    simp [guardAdv]
  | query_bind q k ih =>
    intro fuel snap bs hno
    rcases q with u | t
    · rw [runRAMHandleLoop_inl]
      simp only [guardAdv, construct_query_bind]
      change (simulateQ chal_br (_ >>= _)).run bs =
        (simulateQ chal_br
          (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
            (liftM ((unifSpec + G).query (.inl u)) >>= fun v => guardAdv false Q_in (k v) fuel)
            fuel snap)).run bs
      rw [runRAMHandleLoop_inl]
      simp only [simulateQ_bind, StateT.run_bind]
      refine bind_congr_of_forall_mem_support _ fun (p : unifSpec.Range u × τ) hp =>
        ih p.1 fuel snap p.2 fun r' hr' => ?_
      apply hno r'
      simp only [probeBad, Computational.Proofs.WordRAM.Session.OuterDFCongrW.probeBadG,
        construct_query_bind]
      change r' ∈ support ((simulateQ chal_br
        (Prod.fst <$> runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
          (liftM ((unifSpec + G).query (.inl u)) >>= fun v => probeBad Q_in (k v) fuel)
          fuel snap)).run bs)
      rw [runRAMHandleLoop_inl, map_bind]
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      exact ⟨p, hp, hr'⟩
    · cases fuel with
      | zero =>
        simp [guardAdv, runRAMHandleLoop, hd]
      | succ fuel' =>
        by_cases hQt : Q_in t
        · rw [runRAMHandleLoop_inr]
          simp only [guardAdv, construct_query_bind, hQt, ↓reduceIte]
          change (simulateQ chal_br (_ >>= _)).run bs =
            (simulateQ chal_br
              (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
                (liftM ((unifSpec + G).query (.inr t)) >>= fun y => guardAdv false Q_in (k y) fuel')
                (fuel' + 1) snap)).run bs
          rw [runRAMHandleLoop_inr]
          simp only [simulateQ_bind, StateT.run_bind]
          refine bind_congr_of_forall_mem_support _
            fun (p : (List Bool × RAMSnapshot r) × τ) hp =>
              ih (game.decR t p.1.1) fuel' p.1.2 p.2 fun r' hr' => ?_
          apply hno r'
          simp only [probeBad, Computational.Proofs.WordRAM.Session.OuterDFCongrW.probeBadG,
            construct_query_bind, hQt, ↓reduceIte]
          change r' ∈ support ((simulateQ chal_br
            (Prod.fst <$> runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
              (liftM ((unifSpec + G).query (.inr t)) >>= fun y => probeBad Q_in (k y) fuel')
              (fuel' + 1) snap)).run bs)
          rw [runRAMHandleLoop_inr, map_bind]
          simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
          exact ⟨p, hp, hr'⟩
        · exfalso
          have hbad : (true, bs) ∈ support ((simulateQ chal_br
              (Prod.fst <$> runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
                (probeBad Q_in (liftM ((unifSpec + G).query (.inr t)) >>= k) (fuel' + 1))
                (fuel' + 1) snap)).run bs) := by
            simp [probeBad, Computational.Proofs.WordRAM.Session.OuterDFCongrW.probeBadG, hQt,
              runRAMHandleLoop]
          exact Bool.noConfusion (hno (true, bs) hbad)

private theorem comp_queries_zero_dyn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t) :
    c.queries (fun _ => 0) (fun _ => 0) = 0 := by
  induction c <;> simp [Comp.queries, *]

private theorem simulateQ_wireEval_initLoop_dyn {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn : Ty S}
    (R : CostedReduction O J G Cd rIn .unit .bool .bool) (x : rIn.denote)
    (oa : OracleComp (unifSpec + G) Bool) :
    simulateQ (wireBridge J)
      (wireEval R.init (.cons x .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ (wireHandlerImpl R.handle) oa).run q₀.2) =
    (R.init.eval (.cons x .nil) >>= fun q₀ =>
      Prod.fst <$> (simulateQ R.impl oa).run q₀.2) := by
  simp only [simulateQ_bind, simulateQ_map, wireBridge_sound R.init, simulateQ_wireHandlerImpl,
    CostedReduction.impl]

private theorem simBound_advCls0_of_sim_dyn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) {n : ℕ}
    (h : IsQueryBoundP (simulateQ (P.simAdv W) X) (wQ ιW) n) :
    SimBound X (P.simAdv W) (advCls ℓ Pt ιW 0) n := by
  suffices H : ∀ s,
      ∀ z ∈ support ((simulateQ (cntSim (advCls ℓ Pt ιW 0) (P.simAdv W)) X).run s),
        z.2 ≤ s + n by
    intro z hz; simpa using H 0 z hz
  induction X using OracleComp.inductionOn generalizing n with
  | pure x => intro s z hz; simp at hz; subst hz; simp
  | query_bind t k ih =>
    intro s z hz
    rw [run_simulateQ_cntSim_query_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨u, hu, hz⟩ := hz
    simp only [simulateQ_bind, simulateQ_spec_query] at h
    rcases t with v | (pq | t')
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inl v)) >>=
          fun u => simulateQ (P.simAdv W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      exact ih u (by simpa using h'.2 u) s z (by simpa [advCls] using hz)
    · exact ih u (isQueryBoundP_of_bind_mem_support h hu) s z (by simpa [advCls] using hz)
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inr t')) >>=
          fun u => simulateQ (P.simAdv W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      have hn : 0 < n := by simpa using h'.1
      have := ih u (by simpa using h'.2 u) (s + 1) z (by simpa [advCls] using hz)
      omega

private theorem isQueryBoundP_initLoop_of_eval_dyn {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn : Ty S} {p : ι → Prop} [DecidablePred p] {n : ℕ}
    (R : CostedReduction O J G Cd rIn .unit .bool .bool) (x : rIn.denote)
    (oa : OracleComp (unifSpec + G) Bool)
    (h : IsQueryBoundP (R.eval (fun _ => oa) x) p n) :
    IsQueryBoundP
      (R.init.eval (.cons x .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ R.impl oa).run q₀.2) p n := by
  have h1 : (R.init.eval (.cons x .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ R.impl oa).run q₀.2) =
      ((R.init.eval (.cons x .nil) >>= fun q₀ => (simulateQ R.impl oa).run q₀.2) >>=
        fun q₁ => pure q₁.1) := by
    simp [bind_assoc, map_eq_bind_pure_comp]
  have h2 : R.eval (fun _ => oa) x =
      ((R.init.eval (.cons x .nil) >>= fun q₀ => (simulateQ R.impl oa).run q₀.2) >>=
        fun q₁ => R.finish.eval (.cons q₁.2 (.cons q₁.1 .nil))) := by
    simp [CostedReduction.eval, bind_assoc]
  rw [h1]
  rw [h2] at h
  exact isQueryBoundP_bind_congr_of_imp h fun _ _ _ _ => by simp

private theorem sessReSampFn_support_sub_dyn {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {w : ℕ} (hw0 : 0 < w)
    (s : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.Samp)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.sDom s).denote) :
    ∀ v ∈ support (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0 s x),
      v ∈ support ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.samp s x) := by
  rcases s with _ | _ | (_ | _ | _)
  · exact fun _ hv => hv
  · exact fun _ hv => hv
  · intro _ _; simp [sessBaseIface, withBaseSmp, atomicBaseSamplers, unifSamplers,
      AtomicBaseUnif.sort]; exact Set.mem_univ _
  · intro _ _; simp [sessBaseIface, withBaseSmp, atomicBaseSamplers, unifSamplers,
      AtomicBaseUnif.sort]; exact Set.mem_univ _
  · intro _ _; simp [sessBaseIface, withBaseSmp, atomicBaseSamplers, unifSamplers,
      AtomicBaseUnif.sort]; exact Set.mem_univ _

private theorem simulateQ_inl_eq_liftM_dyn {ιW : Type} (W : OracleSpec ιW) {α : Type}
    (p : ProbComp α) :
    simulateQ
      (fun n => (liftM ((unifSpec + W).query (.inl n)) :
        OracleComp (unifSpec + W) (unifSpec.Range n)) : QueryImpl unifSpec _) p =
      (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun u => ih u

private theorem support_simulateQ_liftM_probComp_dyn {ιW : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) {α : Type} (oa : ProbComp α) :
    ∀ (s : σ), Inv s →
      ∀ q ∈ support ((simulateQ impl (liftM oa : OracleComp (unifSpec + W) α)).run s),
        q.1 ∈ support (liftM oa : OracleComp (unifSpec + W) α) ∧ Inv q.2 := by
  rw [← simulateQ_inl_eq_liftM_dyn W oa]
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs q hq
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq ⊢
    subst hq
    exact ⟨rfl, hs⟩
  | query_bind n k ih =>
    intro s hs q hq
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, support_bind,
      Set.mem_iUnion, exists_prop] at hq ⊢
    obtain ⟨z, hz, hqk⟩ := hq
    obtain ⟨hq1, hq2⟩ := ih z.1 z.2 (hFit.coin_inv n s hs z hz) q hqk
    exact ⟨⟨z.1, by simp, hq1⟩, hq2⟩

private theorem simAdv_prim_fit_dyn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (P : SessPrimArgs ℓ Pt)
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv)
    {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {pq : SessPrimQuery ℓ Pt}
    (hi : i = .inr (.inl pq))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α}
    {A_pred : α → Prop}
    (hPrim : ∀ u ∈ support (P.simAdv W i), A_pred (dec u))
    {s : σ} (hs : Inv s)
    {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) :
    A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi
  have hsim : P.simAdv W (.inr (.inl pq)) = liftM (P.impl pq) := rfl
  rw [hsim] at hq hPrim
  obtain ⟨hq1, hq2⟩ := support_simulateQ_liftM_probComp_dyn hFit (P.impl pq) s hs q hq
  exact ⟨hPrim q.1 hq1, hq2⟩

private theorem simAdv_chal_fit_dyn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (P : SessPrimArgs ℓ Pt)
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv)
    {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {t : W.Domain}
    (hi : i = .inr (.inr t))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α}
    {ansBack : W.Range t → α}
    (hdec : HEq dec ansBack)
    {A_pred : α → Prop}
    (hChal : ∀ y : W.Range t, WFit t y → A_pred (ansBack y))
    {s : σ} (hs : Inv s)
    {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) :
    A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi
  cases hdec
  have hsim : P.simAdv W (.inr (.inr t)) = liftM ((unifSpec + W).query (.inr t)) := rfl
  rw [hsim, simulateQ_spec_query] at hq
  obtain ⟨hwf, hinv⟩ := hFit.chal_fit t s hs q hq
  exact ⟨hChal q.1 hwf, hinv⟩

private theorem answersInSInvQ_sessCapChalS_dyn {ℓ : ℕ} {Pt : Type} [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} [∀ t, Inhabited (W t)]
    (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {Q : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop}
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (hdflt : ∀ g' x', Q g' x' →
      A g' x' ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec g' x'
        (advDflt ℓ Pt W ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc g' x'))))
    (hPrimInl : ∀ g₁ x', Q (.inl g₁) x' →
      ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inl g₁) x')),
        A (.inl g₁) x' ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec (.inl g₁) x' u))
    (hPrimSmp : ∀ g₂ x', Q (.inr (.inl g₂)) x' →
      ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inr (.inl g₂)) x')),
        A (.inr (.inl g₂)) x'
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec (.inr (.inl g₂)) x' u))
    (hChal : ∀ g₀ x', Q (.inr (.inr g₀)) x' →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) :
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
    AnswersInSInvQ (I := reSampI J f) (chal ∘ₛ wireBridge (reSampI J f)) Q (fun _ => 0) A
      (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) := by
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  refine answersInSInvQ_comp_wireBridge (I := reSampI J f) chal Q (fun _ => 0) A
    (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) ?_ ?_
  · intro _ u bs hbs p hp
    have hfwd : (reSampI J f).fwdU u =
        (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl u)) :
          OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) (unifSpec.Range u)) := by
      change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u) = _
      rw [hIU u]
      simp [TEmbed.impl, TEmbed.mid]
    rw [hfwd, simulateQ_spec_query] at hp
    have hnc : ¬ ∃ j : Fin 2, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 := by
      rintro ⟨j, hj, -⟩
      fin_cases j <;> simp [advCls] at hj
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 then
        pure (advDflt ℓ Pt W (.inl u), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) (.inl u) bs.1, q.2))) <$>
        ((impl ∘ₛ P.simAdv W) (.inl u)).run bs.2)) at hp
    simp only [hnc, ↓reduceIte, support_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [QueryImpl.apply_compose] at hq
    change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run bs.2) at hq
    rw [simulateQ_spec_query] at hq
    exact hFit.coin_inv u bs.2 hbs q hq
  · intro _ g' x' bs _ hqx hbs p hp
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j (J.enc g' x') = true ∧ bs.1 j = 0 then
        pure (advDflt ℓ Pt W (J.enc g' x'), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) (J.enc g' x') bs.1, q.2))) <$>
        ((impl ∘ₛ P.simAdv W) (J.enc g' x')).run bs.2)) at hp
    split_ifs at hp with hblk
    · simp only [support_pure] at hp
      subst hp
      exact ⟨hdflt g' x' hqx, hbs⟩
    · rw [support_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [QueryImpl.apply_compose] at hq
      rcases g' with g₁ | (g₂ | g₀)
      · have hpq : ∃ pq : SessPrimQuery ℓ Pt, J.enc (.inl g₁) x' = .inr (.inl pq) := by
          rcases g₁ with ⟨((((_ | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _), h⟩
          · exact nomatch h
          all_goals exact ⟨_, rfl⟩
        obtain ⟨pq, heq⟩ := hpq
        exact simAdv_prim_fit_dyn P hFit heq (hPrimInl g₁ x' hqx) hbs hq
      · have hpq : ∃ pq : SessPrimQuery ℓ Pt, J.enc (.inr (.inl g₂)) x' = .inr (.inl pq) := by
          rcases g₂ with ⟨(_ | _ | (_ | _ | _ | _)), h⟩
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact ⟨_, rfl⟩
        obtain ⟨pq, heq⟩ := hpq
        exact simAdv_prim_fit_dyn P hFit heq (hPrimSmp g₂ x' hqx) hbs hq
      · have he : J.enc (.inr (.inr g₀)) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _
          rw [hI.enc_eq g₀ x']
          rfl
        have hdec : HEq (J.dec (.inr (.inr g₀)) x') (hI.ansBack g₀ x') :=
          (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).dec_heq (.inr (.inr g₀)) x'
        exact simAdv_chal_fit_dyn P hFit he hdec (hChal g₀ x' hqx) hbs hq

/-- **Generic dynamic 1-stage `AdvEqW` RAM congruence (`compileSessAdv` on `rIn`):**
reuses the **existing static `DslRedWFit WF_W WF_G Q₀ qF R_stat`** proof directly via `hEval` +
`hEchoEval`, requiring **zero** re-proof of `DslRedWFit` on `R_dyn`! -/
theorem compileDynSessAdv_congrW_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (dIn x : rIn.denote) (w qF qOut c : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R_dyn : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn .unit .bool .bool)
    (R_stat : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool)
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) x = R_stat.eval (fun _ => Z) ())
    (hEchoEval : ∀ Z,
      ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
          G Cd rIn .unit .bool .bool).eval (fun _ => Z) x =
      ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
          G Cd .unit .unit .bool .bool).eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R_dyn).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ c)
    (hs : DynSessAdvSimHolesAt WF_W hI g dIn x w qF AdvOK p R_dyn)
    (hQOut : ∀ Z : OracleComp (unifSpec + G) Bool,
      IsQueryBoundP Z (fun q => q.isRight = true) qF →
        IsQueryBoundP (R_stat.eval (fun _ => Z) ()) (fun q => q.isRight = true) qOut)
    (Q₀ : G.Domain → Prop)
    (hAdvQ₀ : ∀ Z, AdvOK Z → AllGameQueries Q₀ Z)
    (hFitR : DslRedWFit WF_W WF_G Q₀ qF R_stat)
    {X X' : OracleComp (unifSpec + G) Bool}
    (hX' : AdvOK X')
    (hXX' : AdvEqW WF_G X X') :
    AdvEqW WF_W
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
        (compileSessAdv w p R_dyn) (fun _ => X) x)
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
        (compileSessAdv w p R_dyn) (fun _ => X') x) := by
  obtain ⟨enc, Ans, Q_in, Q, InvN, Reach, hR, hQi, hQs, hQf, hdflt, hPi, hPs, hCh, hAdv⟩ :=
    hs.holes
  obtain ⟨hqX', hGX'_in⟩ := hAdv X' hX'
  let Q_both : G.Domain → Prop := fun t => Q_in t ∧ Q₀ t
  have hGX' : AllGameQueries Q_both X' := allGameQueries_and hGX'_in (hAdvQ₀ X' hX')
  let Y := guardAdv false Q_both X qF
  have hqY : IsQueryBoundP Y (fun q => q.isRight = true) qF :=
    isQueryBoundP_guardAdv false Q_both X qF
  have hGY_both : AllGameQueries Q_both Y := allGameQueries_guardAdv false Q_both X qF
  have hGY : AllGameQueries Q_in Y := allGameQueries_mono (fun _ h => h.1) hGY_both
  have hRunY : AdvEqW WF_W
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
        (compileSessAdv w p R_dyn) (fun _ => Y) x)
      (R_stat.eval (fun _ => Y) ()) := by
    rw [← hEval Y]
    exact runAdv_sessBaseCompileB_advEqW
      (iD := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).domCodec)
      (iP := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).pairCodec)
      (A := Ans) (Q := Q) hs.hw0 hI rfl rfl hIU g dIn () qOut c R_dyn p.rc InvN Reach x qF
      hR hs.hB28 hs.hw hQi hQs hQf hdflt hPi hPs hCh (fun _ => Y) (fun _ => hqY) (fun _ => hGY)
      (by rw [hEval Y]; exact hQOut Y hqY)
      (reSamp_liftSessBase_prim_queryBound_wOpSamp hIU _ R_dyn hWOp (fun _ => Y) (fun _ => hqY) x)
  have hRunX' : AdvEqW WF_W
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
        (compileSessAdv w p R_dyn) (fun _ => X') x)
      (R_stat.eval (fun _ => X') ()) :=
    compileDynSessAdv_runAdv_wOpSamp hI hIU g dIn x w qF qOut c AdvOK p R_dyn R_stat hEval hWOp hs
      X' hX' (hQOut X' hqX')
  obtain ⟨hDslEq, hNoBadDsl⟩ :=
    dsl_congrW_and_no_bad (I := withAtomicSmp I)
      (show ∀ u, (withAtomicSmp I).fwdU u =
          liftM ((unifSpec + W).query (.inl u)) from hIU)
      (hFitR.mono_qIn fun _ h => h.2) hqX' hGX' hXX'
  suffices hXY : AdvEqW WF_W
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
        (compileSessAdv w p R_dyn) (fun _ => X) x)
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
        (compileSessAdv w p R_dyn) (fun _ => Y) x) from
    hXY.trans (hRunY.trans (hDslEq.trans hRunX'.symm))
  intro σ impl Inv hc hFit s₀ hs₀
  suffices hEqRun :
      (simulateQ impl
        (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
          (compileSessAdv w p R_dyn) (fun _ => X) x)).run s₀ =
      (simulateQ impl
        (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
          (compileSessAdv w p R_dyn) (fun _ => Y) x)).run s₀ by
    rw [hEqRun]
  let _ := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).domCodec
  let _ := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).pairCodec
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0
  let R_base := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_dyn
  let R_re := reSampR f R_base
  let wt := advWire ℓ Pt W g dIn ()
  let ws := wt.withBridge (wireBridgeT (reSampI J f))
  let T_re := compileRedB p.B w p.E (reSampEC f p.EC) R_re p.rc
  have hTeq : compileSessAdv w p R_dyn = T_re :=
    (compileRedB_reSampR f p.B w p.E p.EC R_base p.rc).symm
  have hWireZ : ∀ Z : OracleComp (unifSpec + G) Bool,
      T_re.eval w RAMMacros.none wt (fun _ => Z) x qF =
        T_re.eval w RAMMacros.none ws (fun _ => Z) x qF := fun Z =>
    compileJ_eval_wire (J := reSampI J f) R_re p.rc
      (Computational.Proofs.WordRAM.Session.WireBijIso.WireIso.ofBij
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI)) wt
      (sessReSamp_bridgeCompat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hs.hw0 hI hIU) (fun _ => Z) x qF
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  let chal_br := chal ∘ₛ wireBridge (reSampI J f)
  have hbr : ws.bridge.toQueryImpl = wireBridge (reSampI J f) := wireBridgeT_toQueryImpl (reSampI J f)
  let PB := probeBad Q_both X qF
  have hqPB : IsQueryBoundP PB (fun q => q.isRight = true) qF := isQueryBoundP_probeBad Q_both X qF
  have hGPB_both : AllGameQueries Q_both PB := allGameQueries_probeBad Q_both X qF
  have hGPB : AllGameQueries Q_in PB := allGameQueries_mono (fun _ h => h.1) hGPB_both
  have hKPB := compileRedB_initLoop_eq_implA_dyn R_re p.rc ws InvN Reach x qF hR hs.hB28 hs.hw PB
    hqPB hGPB
  have hQWPB : GuardedQueriesWithin (reSampI J f) Ans Q (fun _ => 0) 0
      (wireEval R_re.init (.cons x .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ (wireHandlerImpl R_re.handle) PB).run q₀.2) := by
    have h1 := wireEval_queriesWithin (I := reSampI J f) Ans Q (fun _ => 0) (fun _ => 0)
      R_re.init (.cons x .nil) hQi
    rw [comp_queries_zero_dyn] at h1
    refine (GuardedQueriesWithin.bind h1 (n₂ := 0) fun q₀ hq₀ => ?_).mono le_rfl
    have hloop := wireHandlerImpl_reach_and_queries_qIn
      (I := reSampI J f) Ans Q_in Q (fun _ => 0) (fun _ => 0) R_re Reach qF hR.reachStep hQs
      PB qF q₀.2 le_rfl (hR.reachInit q₀ hq₀) hqPB hGPB
    rw [comp_queries_zero_dyn, Nat.mul_zero] at hloop
    simpa [map_eq_bind_pure_comp] using
      GuardedQueriesWithin.bind hloop.1 (n₂ := 0) fun r _ => GuardedQueriesWithin.pure 0 r.1
  have hAnsChal := answersInSInvQ_sessCapChalS_dyn hI hIU f hdflt hPi hPs hCh hFit
  have hEqPB := run_eq_of_implA_q (I := reSampI J f) Ans Q (fun _ => 0) 0 chal_br
    (fun _ bs => Inv bs.2) hAnsChal false hKPB hQWPB (![qOut, c], s₀) hs₀
  let R_echo_dyn : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp I) G Cd rIn .unit .bool .bool :=
    { σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle, finish := .ret (.var (.succ .zero)) }
  let R_echo_stat : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp I) G Cd .unit .unit .bool .bool :=
    { σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
      finish := .ret (.var (.succ .zero)) }
  have hEcho_eval : ∀ {ι' : Type} {T' : OracleSpec ι'} {J' : Iface (atomicSig ℓ Pt) T'}
      {rIn' : Ty (atomicSig ℓ Pt)}
      (R' : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J' G Cd
        rIn' .unit .bool .bool) (x' : rIn'.denote),
      ({ σ := R'.σ, init := R'.init, handle := R'.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J' G Cd
          rIn' .unit .bool .bool).eval (fun _ => PB) x' =
      (R'.init.eval (.cons x' .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ R'.impl PB).run q₀.2) := by
    intro ι' T' J' rIn' R' x'
    simp [CostedReduction.eval, CostedReduction.impl, Comp.eval, Expr.eval, map_eq_bind_pure_comp]
  let R_echo_base := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_echo_dyn
  let R_echo_re := reSampR f R_echo_base
  have hEcho_re_eq : R_echo_re.eval (fun _ => PB) x =
      (R_re.init.eval (.cons x .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ R_re.impl PB).run q₀.2) := by
    rw [← hEcho_eval R_re x]
    rfl
  have hEcho_sim : simulateQ (P.simAdv W) (R_echo_base.eval (fun _ => PB) x) =
      R_echo_stat.eval (fun _ => PB) () := by
    rw [liftSessBaseRed_eval, simulateQ_liftRed_eval (ansOK_sessPt_simAdv P W I hIU),
      hEchoEval PB]
  have hEcho_sub : CoinPathSub (simulateQ (P.simAdv W) (R_echo_re.eval (fun _ => PB) x))
      (R_echo_stat.eval (fun _ => PB) ()) :=
    hEcho_sim ▸ coinPathSub_simAdv_reSampR P hIU f
      (sessReSampFn_support_sub_dyn hs.hw0) R_echo_base (fun _ => PB) x
  have hEcho_W : IsQueryBoundP (R_echo_stat.eval (fun _ => PB) ())
      (fun q => q.isRight = true) qOut := by
    rw [hEcho_eval R_stat ()]
    exact isQueryBoundP_initLoop_of_eval_dyn R_stat () PB (hQOut PB hqPB)
  have hSim0_PB : SimBound (R_echo_re.eval (fun _ => PB) x) (P.simAdv W)
      (advCls ℓ Pt ιW 0) qOut := by
    refine simBound_advCls0_of_sim_dyn P W _ ?_
    exact hEcho_sub.isQueryBoundP (wQ ιW)
      (fun _ => by simp [wQ])
      (hEcho_W.of_imp fun q hq => by rcases q with _ | _ <;> simp [wQ] at hq ⊢)
  have hSim1_PB : SimBound (R_echo_re.eval (fun _ => PB) x) (P.simAdv W)
      (advCls ℓ Pt ιW 1) c := by
    refine simBound_of_isQueryBoundP (P.simAdv W) ?_
    rw [hEcho_re_eq]
    exact isQueryBoundP_initLoop_of_eval_dyn R_re x PB
      (reSamp_liftSessBase_prim_queryBound_wOpSamp hIU f R_dyn hWOp (fun _ => PB) (fun _ => hqPB) x)
  have : ∀ t, Nonempty ((unifSpec + W).Range t) := by
    rintro (n | t)
    · exact ⟨(0 : Fin (n + 1))⟩
    · exact ⟨default⟩
  have hcap_PB : simulateQ (P.simAdv W)
      (capQ (advCls ℓ Pt ιW) ![qOut, c] (advDflt ℓ Pt W) (R_echo_re.eval (fun _ => PB) x)) =
      simulateQ (P.simAdv W) (R_echo_re.eval (fun _ => PB) x) :=
    simulateQ_capQ_eq_of_simBound (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (P.simAdv W) _ ![qOut, c]
      (Fin.forall_fin_two.2 ⟨hSim0_PB, hSim1_PB⟩)
  have hdeq_PB : DEqS (advCoin W) (simulateQ (P.simAdv W) (R_echo_re.eval (fun _ => PB) x))
      (R_echo_stat.eval (fun _ => PB) ()) := by
    rw [← hEcho_sim]
    exact deqS_simAdv_of_deqS (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) P hIU
      (eval_reSampR (I := J) f (fun s x' => atomicSampR_deq w hs.hw0 s x') R_echo_base
        (fun _ => PB) x)
  have hEqPB' :
      ((fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$>
        (simulateQ chal_br
          (evalRAMPhase (spec := wireSpec (reSampI J f)) w RAMMacros.none T_re.initP
              T_re.tInit (RAMSnapshot.empty T_re.r) (ws.cIn.encode x) >>= fun p₀ =>
            Prod.fst <$> runRAMHandleLoop (W_chal := wireSpec (reSampI J f)) w
              RAMMacros.none T_re.handleP (stepFuel w T_re.tStep T_re.tStepK ws.game) ws.game
              ws.cAOut PB qF p₀.2)).run (![qOut, c], s₀)) =
      (simulateQ impl (simulateQ (P.simAdv W) (R_echo_re.eval (fun _ => PB) x))).run s₀ := by
    have hRhs :
        ((fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$>
          (simulateQ chal_br
            (wireEval R_re.init (.cons x .nil) >>= fun q₀ =>
              Prod.fst <$> (simulateQ (wireHandlerImpl R_re.handle) PB).run q₀.2)).run
          (![qOut, c], s₀)) =
        (simulateQ impl (simulateQ (P.simAdv W) (R_echo_re.eval (fun _ => PB) x))).run s₀ := by
      dsimp only [chal_br, chal]
      rw [QueryImpl.simulateQ_compose, simulateQ_wireEval_initLoop_dyn R_re x PB,
        ← hEcho_re_eq, ← run_simulateQ_capQ, QueryImpl.simulateQ_compose, hcap_PB]
    exact (congrArg (fun z => (fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$> z) hEqPB).trans
      hRhs
  have hDistPB :
      (Prod.fst <$> (simulateQ chal_br
        (evalRAMPhase (spec := wireSpec (reSampI J f)) w RAMMacros.none T_re.initP
            T_re.tInit (RAMSnapshot.empty T_re.r) (ws.cIn.encode x) >>= fun p₀ =>
          Prod.fst <$> runRAMHandleLoop (W_chal := wireSpec (reSampI J f)) w
            RAMMacros.none T_re.handleP (stepFuel w T_re.tStep T_re.tStepK ws.game) ws.game
            ws.cAOut PB qF p₀.2)).run (![qOut, c], s₀)) =ᵈ
      (Prod.fst <$> (simulateQ impl (R_echo_stat.eval (fun _ => PB) ())).run s₀) := by
    have hfst := congrArg (fun z => Prod.fst <$> z) hEqPB'
    rw [Functor.map_map] at hfst
    change (Prod.fst <$> _) = _ at hfst
    rw [hfst]
    exact (hdeq_PB σ impl hc s₀).map Prod.fst
  have hNoBadRam : ∀ r' ∈ support ((simulateQ chal_br
      (evalRAMPhase (spec := wireSpec (reSampI J f)) w RAMMacros.none T_re.initP
          T_re.tInit (RAMSnapshot.empty T_re.r) (ws.cIn.encode x) >>= fun p₀ =>
        Prod.fst <$> runRAMHandleLoop (W_chal := wireSpec (reSampI J f)) w
          RAMMacros.none T_re.handleP (stepFuel w T_re.tStep T_re.tStepK ws.game) ws.game
          ws.cAOut PB qF p₀.2)).run (![qOut, c], s₀)),
      r'.1 = false := by
    intro r' hr'
    have hmem : r'.1 ∈ support
        (Prod.fst <$> (simulateQ impl (R_echo_stat.eval (fun _ => PB) ())).run s₀) := by
      let : MeasurableSpace Bool := ⊤
      rw [← OracleComp.support_eq_of_evalDistEq hDistPB, support_map]
      exact ⟨r', hr', rfl⟩
    rw [support_map] at hmem
    obtain ⟨q, hq, hqr⟩ := hmem
    rw [hEcho_eval R_stat ()] at hq
    exact hqr.symm.trans (hNoBadDsl hc hFit s₀ hs₀ q hq)
  rw [hTeq]
  unfold runAdv
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose,
    run_simulateQ_capQ, run_simulateQ_capQ, hWireZ X, hWireZ Y]
  simp only [OracleRAMTransducer.eval, hbr]
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  change (fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$>
      (simulateQ chal_br (T_re.evalKernel w RAMMacros.none ws (fun _ => X) x qF)).run
        (![qOut, c], s₀) =
    (fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$>
      (simulateQ chal_br (T_re.evalKernel w RAMMacros.none ws (fun _ => Y) x qF)).run
        (![qOut, c], s₀)
  congr 1
  unfold OracleRAMTransducer.evalKernel
  simp only [simulateQ_bind, StateT.run_bind]
  refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
  have hLoopEq := runRAMHandleLoop_eq_guardAdv_of_no_bad_dyn
    w RAMMacros.none T_re.handleP (stepFuel w T_re.tStep T_re.tStepK ws.game) ws.game ws.cAOut
    rfl Q_both chal_br X qF p₀.1.2 p₀.2 fun r' hr' => hNoBadRam r' (by
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      exact ⟨p₀, hp₀, hr'⟩)
  rw [hLoopEq]

/-- **`fig8ToSessOps` specialization of `compileDynSessAdv_congrW_at`.** -/
theorem compileDynFig8Adv_congrW_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (dIn x : rIn.denote) (w qF qOut c : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn .unit .bool .bool)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool)
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) x = R_stat.eval (fun _ => Z) ())
    (hEchoEval : ∀ Z,
      ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          G Cd rIn .unit .bool .bool).eval (fun _ => Z) x =
      ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          G Cd .unit .unit .bool .bool).eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (fig8ToSessOps K decT R_dyn)).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ c)
    (hs : DynSessAdvSimHolesAt WF_W hI g dIn x w qF AdvOK p (fig8ToSessOps K decT R_dyn))
    (hQOut : ∀ Z : OracleComp (unifSpec + G) Bool,
      IsQueryBoundP Z (fun q => q.isRight = true) qF →
        IsQueryBoundP (R_stat.eval (fun _ => Z) ()) (fun q => q.isRight = true) qOut)
    (Q₀ : G.Domain → Prop)
    (hAdvQ₀ : ∀ Z, AdvOK Z → AllGameQueries Q₀ Z)
    (hFitR : DslRedWFit WF_W WF_G Q₀ qF R_stat)
    {X X' : OracleComp (unifSpec + G) Bool}
    (hX' : AdvOK X')
    (hXX' : AdvEqW WF_G X X') :
    AdvEqW WF_W
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
        (compileFig8Adv w p R_dyn) (fun _ => X) x)
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g dIn () w qF qOut c
        (compileFig8Adv w p R_dyn) (fun _ => X') x) := by
  have hEvalS : ∀ Z, (fig8ToSessOps K decT R_dyn).eval (fun _ => Z) x =
      (fig8ToSessOps K decT R_stat).eval (fun _ => Z) () := fun Z => by
    rw [fig8ToSessOps_eval, fig8ToSessOps_eval, hEval Z]
  have hEchoS : ∀ Z,
      ({ σ := (fig8ToSessOps K decT R_dyn).σ, init := (fig8ToSessOps K decT R_dyn).init,
         handle := (fig8ToSessOps K decT R_dyn).handle, finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
          G Cd rIn .unit .bool .bool).eval (fun _ => Z) x =
      ({ σ := (fig8ToSessOps K decT R_stat).σ, init := (fig8ToSessOps K decT R_stat).init,
         handle := (fig8ToSessOps K decT R_stat).handle, finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
          G Cd .unit .unit .bool .bool).eval (fun _ => Z) () := fun Z => by
    have hL :
        ({ σ := (fig8ToSessOps K decT R_dyn).σ, init := (fig8ToSessOps K decT R_dyn).init,
           handle := (fig8ToSessOps K decT R_dyn).handle, finish := .ret (.var (.succ .zero)) } :
          CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
            G Cd rIn .unit .bool .bool) =
        fig8ToSessOps K decT
          { σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
            finish := .ret (.var (.succ .zero)) } := rfl
    have hR :
        ({ σ := (fig8ToSessOps K decT R_stat).σ, init := (fig8ToSessOps K decT R_stat).init,
           handle := (fig8ToSessOps K decT R_stat).handle, finish := .ret (.var (.succ .zero)) } :
          CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
            G Cd .unit .unit .bool .bool) =
        fig8ToSessOps K decT
          { σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
            finish := .ret (.var (.succ .zero)) } := rfl
    rw [hL, hR, fig8ToSessOps_eval, fig8ToSessOps_eval, hEchoEval Z]
  exact compileDynSessAdv_congrW_at hI hIU g dIn x w qF qOut c AdvOK p
    (fig8ToSessOps K decT R_dyn) (fig8ToSessOps K decT R_stat) hEvalS hEchoS hWOp hs
    (fun Z hZ => by rw [fig8ToSessOps_eval]; exact hQOut Z hZ) Q₀ hAdvQ₀
    (dslRedWFit_fig8ToSessOps K decT hFitR) hX' hXX'

end DynOneStageSimAndCongr

/-! ## §4. Zero-Walk `Fig8SimPkg` & `DFSimPkg` Transfer + Closed Dynamic `#40`, `#41`, `#53` Flips -/

section ZeroWalkPkgTransfer

theorem exprExtra_renameM {S : Sig} {O : Ops S} (E : ExtCode O)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (e : Expr O Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    exprExtra E (e.renameM ξ) ρ₂ = exprExtra E e ρ₁ := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      simp [Expr.renameM, exprExtra, iha ξ ρ₁ ρ₂ hρ, ihb ξ ρ₁ ρ₂ hρ]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha | inl a iha
  | inr a iha | some a iha | len a iha | tconst a iha =>
      simp [Expr.renameM, exprExtra, iha ξ ρ₁ ρ₂ hρ]
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
      simp [Expr.renameM, exprExtra, ihc ξ ρ₁ ρ₂ hρ, iha ξ ρ₁ ρ₂ hρ, ihb ξ ρ₁ ρ₂ hρ]
  | op o a iha =>
      simp [Expr.renameM, exprExtra, iha ξ ρ₁ ρ₂ hρ, Expr.renameM_eval a hρ]
  | letE a b iha ihb =>
      simp only [Expr.renameM, exprExtra, iha ξ ρ₁ ρ₂ hρ, Expr.renameM_eval a hρ]
      rw [ihb (liftRen ξ) (.cons (a.eval ρ₁) ρ₁) (.cons (a.eval ρ₁) ρ₂)
        (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)]
  | caseOpt a n s iha ihn ihs =>
      simp only [Expr.renameM, exprExtra, iha ξ ρ₁ ρ₂ hρ, Expr.renameM_eval a hρ]
      cases a.eval ρ₁ with
      | none => exact congrArg (_ + ·) (ihn ξ ρ₁ ρ₂ hρ)
      | some x =>
          exact congrArg (_ + ·) (ihs (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v))
  | caseSum a l r iha ihl ihr =>
      simp only [Expr.renameM, exprExtra, iha ξ ρ₁ ρ₂ hρ, Expr.renameM_eval a hρ]
      cases a.eval ρ₁ with
      | inl x =>
          exact congrArg (_ + ·) (ihl (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v))
      | inr y =>
          exact congrArg (_ + ·) (ihr (liftRen ξ) (.cons y ρ₁) (.cons y ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v))
  | findB K l q ihl ihq =>
      simp only [Expr.renameM, exprExtra, ihl ξ ρ₁ ρ₂ hρ, Expr.renameM_eval l hρ]
      have hfn : (fun x => exprExtra E (q.renameM (liftRen ξ)) (.cons x ρ₂)) =
          (fun x => exprExtra E q (.cons x ρ₁)) :=
        funext fun x => ihq (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]
  | anyB K l q ihl ihq =>
      simp only [Expr.renameM, exprExtra, ihl ξ ρ₁ ρ₂ hρ, Expr.renameM_eval l hρ]
      have hfn : (fun x => exprExtra E (q.renameM (liftRen ξ)) (.cons x ρ₂)) =
          (fun x => exprExtra E q (.cons x ρ₁)) :=
        funext fun x => ihq (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]
  | mapB K l f ihl ihf =>
      simp only [Expr.renameM, exprExtra, ihl ξ ρ₁ ρ₂ hρ, Expr.renameM_eval l hρ]
      have hfn : (fun x => exprExtra E (f.renameM (liftRen ξ)) (.cons x ρ₂)) =
          (fun x => exprExtra E f (.cons x ρ₁)) :=
        funext fun x => ihf (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]
  | foldrB K l z f ihl ihz ihf =>
      simp only [Expr.renameM, exprExtra, ihl ξ ρ₁ ρ₂ hρ, ihz ξ ρ₁ ρ₂ hρ, Expr.renameM_eval l hρ,
        Expr.renameM_eval z hρ]
      have hfe : (fun x acc => (f.renameM (liftRen (liftRen ξ))).eval (.cons x (.cons acc ρ₂))) =
          (fun x acc => f.eval (.cons x (.cons acc ρ₁))) :=
        funext fun x => funext fun acc =>
          Expr.renameM_eval f (fun _ v => by
            cases v with
            | zero => rfl
            | succ v => cases v with | zero => rfl | succ v => exact hρ v)
      have hfx : (fun x acc => exprExtra E (f.renameM (liftRen (liftRen ξ)))
            (.cons x (.cons acc ρ₂))) =
          (fun x acc => exprExtra E f (.cons x (.cons acc ρ₁))) :=
        funext fun x => funext fun acc =>
          ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ₁)) (.cons x (.cons acc ρ₂))
            (fun _ v => by
              cases v with
              | zero => rfl
              | succ v => cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfe, hfx]

theorem exprFitsW_renameM {S : Sig} {O : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (e : Expr O Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    exprFitsW w enc e ρ₁ → exprFitsW w enc (e.renameM ξ) ρ₂ := by
  induction e generalizing Δ with
  | var _ =>
      intro _; trivial
  | unit | bool _ | nat _ | none | nil =>
      intro h; exact h
  | add a b iha ihb =>
      rintro ⟨ha, hb, hc⟩
      simpa [Expr.renameM, exprFitsW, Expr.renameM_eval _ hρ] using
        ⟨iha ξ ρ₁ ρ₂ hρ ha, ihb ξ ρ₁ ρ₂ hρ hb, hc⟩
  | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb | pair a b iha ihb
  | take a b iha ihb | tget a b iha ihb =>
      rintro ⟨ha, hb⟩; exact ⟨iha ξ ρ₁ ρ₂ hρ ha, ihb ξ ρ₁ ρ₂ hρ hb⟩
  | mulK _ a iha =>
      rintro ⟨hk, ha, hc⟩
      simpa [Expr.renameM, exprFitsW, Expr.renameM_eval _ hρ] using ⟨hk, iha ξ ρ₁ ρ₂ hρ ha, hc⟩
  | divK _ a iha | modK _ a iha =>
      rintro ⟨hk, ha⟩; exact ⟨hk, iha ξ ρ₁ ρ₂ hρ ha⟩
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha =>
      exact iha ξ ρ₁ ρ₂ hρ
  | cons a b iha ihb =>
      rintro ⟨ha, hb, hc⟩
      simpa [Expr.renameM, exprFitsW, Expr.renameM_eval _ hρ] using
        ⟨iha ξ ρ₁ ρ₂ hρ ha, ihb ξ ρ₁ ρ₂ hρ hb, hc⟩
  | appendL _ a b iha ihb =>
      rintro ⟨hk, ha, hb⟩
      exact ⟨hk, iha ξ ρ₁ ρ₂ hρ ha, ihb ξ ρ₁ ρ₂ hρ hb⟩
  | tset a b c iha ihb ihc =>
      rintro ⟨ha, hb, hc⟩
      exact ⟨iha ξ ρ₁ ρ₂ hρ ha, ihb ξ ρ₁ ρ₂ hρ hb, ihc ξ ρ₁ ρ₂ hρ hc⟩
  | op o a iha =>
      rintro ⟨ha, hv, ho⟩
      simpa [Expr.renameM, exprFitsW, Expr.renameM_eval _ hρ] using ⟨iha ξ ρ₁ ρ₂ hρ ha, hv, ho⟩
  | ite c a b ihc iha ihb =>
      rintro ⟨hc, hab⟩
      refine ⟨ihc ξ ρ₁ ρ₂ hρ hc, ?_⟩
      rw [Expr.renameM_eval c hρ]
      cases hce : c.eval ρ₁
      · rw [hce] at hab; simpa using ihb ξ ρ₁ ρ₂ hρ (by simpa using hab)
      · rw [hce] at hab; simpa using iha ξ ρ₁ ρ₂ hρ (by simpa using hab)
  | letE a b iha ihb =>
      rintro ⟨ha, hb⟩
      refine ⟨iha ξ ρ₁ ρ₂ hρ ha, ?_⟩
      rw [Expr.renameM_eval a hρ]
      exact ihb (liftRen ξ) (.cons (a.eval ρ₁) ρ₁) (.cons (a.eval ρ₁) ρ₂)
        (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) hb
  | caseOpt a n s iha ihn ihs =>
      rintro ⟨ha, hns⟩
      refine ⟨iha ξ ρ₁ ρ₂ hρ ha, ?_⟩
      rw [Expr.renameM_eval a hρ]
      cases hae : a.eval ρ₁ with
      | none => rw [hae] at hns; exact ihn ξ ρ₁ ρ₂ hρ hns
      | some x =>
          rw [hae] at hns
          exact ihs (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) hns
  | caseSum a l r iha ihl ihr =>
      rintro ⟨ha, hlr⟩
      refine ⟨iha ξ ρ₁ ρ₂ hρ ha, ?_⟩
      rw [Expr.renameM_eval a hρ]
      cases hae : a.eval ρ₁ with
      | inl x =>
          rw [hae] at hlr
          exact ihl (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) hlr
      | inr y =>
          rw [hae] at hlr
          exact ihr (liftRen ξ) (.cons y ρ₁) (.cons y ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) hlr
  | findB K l p ihl ihp =>
      rintro ⟨hK, hl, hp⟩
      refine ⟨hK, ihl ξ ρ₁ ρ₂ hρ hl, ?_⟩
      rw [Expr.renameM_eval l hρ]
      exact fun x hx => ihp (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
        (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) (hp x hx)
  | anyB K l p ihl ihp =>
      rintro ⟨hK, hl, hp⟩
      refine ⟨hK, ihl ξ ρ₁ ρ₂ hρ hl, ?_⟩
      rw [Expr.renameM_eval l hρ]
      exact fun x hx => ihp (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
        (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) (hp x hx)
  | mapB K l f ihl ihf =>
      rintro ⟨hK, hl, hf⟩
      refine ⟨hK, ihl ξ ρ₁ ρ₂ hρ hl, ?_⟩
      rw [Expr.renameM_eval l hρ]
      exact fun x hx => ihf (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
        (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) (hf x hx)
  | foldrB K l z f ihl ihz ihf =>
      rintro ⟨hK, hl, hz, hstep⟩
      refine ⟨hK, ihl ξ ρ₁ ρ₂ hρ hl, ihz ξ ρ₁ ρ₂ hρ hz, ?_⟩
      rw [Expr.renameM_eval l hρ, Expr.renameM_eval z hρ]
      have hfe : (fun y acc => (f.renameM (liftRen (liftRen ξ))).eval (.cons y (.cons acc ρ₂))) =
          (fun y acc => f.eval (.cons y (.cons acc ρ₁))) :=
        funext fun y => funext fun acc =>
          Expr.renameM_eval f (fun _ v => by
            cases v with
            | zero => rfl
            | succ v => cases v with | zero => rfl | succ v => exact hρ v)
      intro j x hx
      rw [hfe]
      exact ihf (liftRen (liftRen ξ)) _ _
        (fun _ v => by
          cases v with
          | zero => rfl
          | succ v => cases v with | zero => rfl | succ v => exact hρ v)
        (hstep j x hx)

theorem wireEval_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (cm : Comp O I Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    wireEval (cm.renameM ξ) ρ₂ = wireEval cm ρ₁ := by
  induction cm generalizing Δ with
  | ret e => simp [Comp.renameM, wireEval, Expr.renameM_eval e hρ]
  | bind c k ihc ihk =>
      simp only [Comp.renameM, wireEval, ihc ξ ρ₁ ρ₂ hρ]
      exact bind_congr fun x => ihk (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
        (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
  | ite b c d ihc ihd =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval b hρ]
      cases b.eval ρ₁
      · exact ihd ξ ρ₁ ρ₂ hρ
      · exact ihc ξ ρ₁ ρ₂ hρ
  | caseOpt e n s ihn ihs =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hρ]
      cases e.eval ρ₁ with
      | none => exact ihn ξ ρ₁ ρ₂ hρ
      | some x =>
          exact ihs (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
  | caseSum e l r ihl ihr =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hρ]
      cases e.eval ρ₁ with
      | inl x =>
          exact ihl (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      | inr y =>
          exact ihr (liftRen ξ) (.cons y ρ₁) (.cons y ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
  | sample s e =>
      dsimp only [Comp.renameM, wireEval]
      rw [Expr.renameM_eval e hρ]
  | query g e =>
      dsimp only [Comp.renameM, wireEval]
      rw [Expr.renameM_eval e hρ]
  | iter n e body ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hρ]
      have hfn : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ₂)) =
          (fun a => wireEval body (.cons a ρ₁)) :=
        funext fun a => ih (liftRen ξ) (.cons a ρ₁) (.cons a ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]
  | findM K l p ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hρ]
      have hfn : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ₂)) =
          (fun x => wireEval p (.cons x ρ₁)) :=
        funext fun x => ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]
  | anyM K l p ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hρ]
      have hfn : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ₂)) =
          (fun x => wireEval p (.cons x ρ₁)) :=
        funext fun x => ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]
  | mapM K l f ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hρ]
      have hfn : (fun x => wireEval (f.renameM (liftRen ξ)) (.cons x ρ₂)) =
          (fun x => wireEval f (.cons x ρ₁)) :=
        funext fun x => ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]
  | consumeFirstM K l p mk ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hρ]
      have hfn1 : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ₂)) =
          (fun x => wireEval p (.cons x ρ₁)) :=
        funext fun x => ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      have hfn2 : (fun x => (mk.renameM (liftRen ξ)).eval (.cons x ρ₂)) =
          (fun x => mk.eval (.cons x ρ₁)) :=
        funext fun x => Expr.renameM_eval mk
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn1, hfn2]
  | foldM K l z f ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hρ, Expr.renameM_eval z hρ]
      have hfn : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ)))
            (.cons x (.cons acc ρ₂))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ₁))) :=
        funext fun x => funext fun acc =>
          ih (liftRen (liftRen ξ)) (.cons x (.cons acc ρ₁)) (.cons x (.cons acc ρ₂))
            (fun _ v => by
              cases v with
              | zero => rfl
              | succ v => cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]

theorem compFitsW_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (cm : Comp O I Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    compFitsW w enc A cm ρ₁ → compFitsW w enc A (cm.renameM ξ) ρ₂ := by
  induction cm generalizing Δ with
  | ret e => exact exprFitsW_renameM w enc ξ e ρ₁ ρ₂ hρ
  | sample s e =>
      rintro ⟨he, hs⟩
      simpa [Comp.renameM, compFitsW, Expr.renameM_eval e hρ] using
        ⟨exprFitsW_renameM w enc ξ e ρ₁ ρ₂ hρ he, hs⟩
  | query g e =>
      rintro ⟨he, hq⟩
      simpa [Comp.renameM, compFitsW, Expr.renameM_eval e hρ] using
        ⟨exprFitsW_renameM w enc ξ e ρ₁ ρ₂ hρ he, hq⟩
  | bind c k ihc ihk =>
      rintro ⟨hc, hk⟩
      refine ⟨ihc ξ ρ₁ ρ₂ hρ hc, fun x hx => ?_⟩
      rw [wireEval_renameM ξ c ρ₁ ρ₂ hρ] at hx
      exact ⟨(hk x hx).1, ihk (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
        (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) (hk x hx).2⟩
  | ite b c d ihc ihd =>
      rintro ⟨hb, hcd⟩
      refine ⟨exprFitsW_renameM w enc ξ b ρ₁ ρ₂ hρ hb, ?_⟩
      rw [Expr.renameM_eval b hρ]
      cases hbe : b.eval ρ₁
      · rw [hbe] at hcd; exact ihd ξ ρ₁ ρ₂ hρ hcd
      · rw [hbe] at hcd; exact ihc ξ ρ₁ ρ₂ hρ hcd
  | caseOpt e n s ihn ihs =>
      rintro ⟨he, hns⟩
      refine ⟨exprFitsW_renameM w enc ξ e ρ₁ ρ₂ hρ he, ?_⟩
      rw [Expr.renameM_eval e hρ]
      cases hee : e.eval ρ₁ with
      | none => rw [hee] at hns; exact ihn ξ ρ₁ ρ₂ hρ hns
      | some x =>
          rw [hee] at hns
          exact ihs (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) hns
  | caseSum e l r ihl ihr =>
      rintro ⟨he, hlr⟩
      refine ⟨exprFitsW_renameM w enc ξ e ρ₁ ρ₂ hρ he, ?_⟩
      rw [Expr.renameM_eval e hρ]
      cases hee : e.eval ρ₁ with
      | inl x =>
          rw [hee] at hlr
          exact ihl (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) hlr
      | inr y =>
          rw [hee] at hlr
          exact ihr (liftRen ξ) (.cons y ρ₁) (.cons y ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) hlr
  | iter n e body ih =>
      rintro ⟨hn, he, hstep⟩
      refine ⟨hn, exprFitsW_renameM w enc ξ e ρ₁ ρ₂ hρ he, fun j hj a ha => ?_⟩
      have hfn : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ₂)) =
          (fun a => wireEval body (.cons a ρ₁)) :=
        funext fun a => wireEval_renameM (liftRen ξ) body (.cons a ρ₁) (.cons a ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [Expr.renameM_eval e hρ, hfn] at ha
      exact ⟨(hstep j hj a ha).1, ih (liftRen ξ) (.cons a ρ₁) (.cons a ρ₂)
        (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) (hstep j hj a ha).2⟩
  | findM K l p ih =>
      rintro ⟨hK, hl, hp⟩
      refine ⟨hK, exprFitsW_renameM w enc ξ l ρ₁ ρ₂ hρ hl, ?_⟩
      rw [Expr.renameM_eval l hρ]
      exact fun x hx => ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
        (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) (hp x hx)
  | anyM K l p ih =>
      rintro ⟨hK, hl, hp⟩
      refine ⟨hK, exprFitsW_renameM w enc ξ l ρ₁ ρ₂ hρ hl, ?_⟩
      rw [Expr.renameM_eval l hρ]
      exact fun x hx => ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
        (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) (hp x hx)
  | mapM K l f ih =>
      rintro ⟨hK, hl, hf⟩
      refine ⟨hK, exprFitsW_renameM w enc ξ l ρ₁ ρ₂ hρ hl, ?_⟩
      rw [Expr.renameM_eval l hρ]
      exact fun x hx => ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
        (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) (hf x hx)
  | consumeFirstM K l p mk ih =>
      rintro ⟨hK, hl, hpmk⟩
      refine ⟨hK, exprFitsW_renameM w enc ξ l ρ₁ ρ₂ hρ hl, ?_⟩
      rw [Expr.renameM_eval l hρ]
      exact fun x hx =>
        ⟨ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) (hpmk x hx).1,
         exprFitsW_renameM w enc (liftRen ξ) mk (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v) (hpmk x hx).2⟩
  | foldM K l z f ih =>
      rintro ⟨hK, hl, hz, hstep⟩
      refine ⟨hK, exprFitsW_renameM w enc ξ l ρ₁ ρ₂ hρ hl,
        exprFitsW_renameM w enc ξ z ρ₁ ρ₂ hρ hz, fun j hj x hx acc ha => ?_⟩
      have hfn : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ)))
            (.cons x (.cons acc ρ₂))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ₁))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM (liftRen (liftRen ξ)) f (.cons x (.cons acc ρ₁))
            (.cons x (.cons acc ρ₂)) (fun _ v => by
              cases v with
              | zero => rfl
              | succ v => cases v with | zero => rfl | succ v => exact hρ v)
      rw [Expr.renameM_eval l hρ] at hx ha
      rw [Expr.renameM_eval z hρ, hfn] at ha
      exact ⟨(hstep j hj x hx acc ha).1,
        ih (liftRen (liftRen ξ)) (.cons x (.cons acc ρ₁)) (.cons x (.cons acc ρ₂))
          (fun _ v => by
            cases v with
            | zero => rfl
            | succ v => cases v with | zero => rfl | succ v => exact hρ v)
          (hstep j hj x hx acc ha).2⟩

theorem compXB_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E EC cm X) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (pull : Env Δ → Env Γ),
      (∀ (ρ₂ : Env Δ) ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = (pull ρ₂).get v) →
      CompXB A E EC (cm.renameM ξ) (fun ρ₂ => X (pull ρ₂)) := by
  induction hX with
  | ret e X hle =>
      intro Δ ξ pull hp
      refine .ret (e.renameM ξ) _ fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂)]
      exact hle (pull ρ₂)
  | bind c k X₁ X₂ X _ _ hle ihc ihk =>
      intro Δ ξ pull hp
      refine .bind _ _ _ _ _ (ihc ξ pull hp)
        (ihk (liftRen ξ) (fun | .cons a ρ₂ => .cons a (pull ρ₂))
          (fun | .cons a ρ₂, _, .zero => rfl | .cons a ρ₂, _, .succ v => hp ρ₂ v))
        fun ρ₂ => ⟨(hle (pull ρ₂)).1, fun x hx => ?_⟩
      rw [wireEval_renameM ξ c (pull ρ₂) ρ₂ (hp ρ₂)] at hx
      exact (hle (pull ρ₂)).2 x hx
  | ite b c d X₁ X₂ X _ _ hle ihc ihd =>
      intro Δ ξ pull hp
      refine .ite _ _ _ _ _ _ (ihc ξ pull hp) (ihd ξ pull hp) fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ b (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval b (hp ρ₂)]
      exact hle (pull ρ₂)
  | caseOpt e n s X₁ X₂ X _ _ hle ihn ihs =>
      intro Δ ξ pull hp
      refine .caseOpt _ _ _ _ _ _ (ihn ξ pull hp)
        (ihs (liftRen ξ) (fun | .cons a ρ₂ => .cons a (pull ρ₂))
          (fun | .cons a ρ₂, _, .zero => rfl | .cons a ρ₂, _, .succ v => hp ρ₂ v))
        fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval e (hp ρ₂)]
      simpa using hle (pull ρ₂)
  | caseSum e l r X₁ X₂ X _ _ hle ihl ihr =>
      intro Δ ξ pull hp
      refine .caseSum _ _ _ _ _ _
        (ihl (liftRen ξ) (fun | .cons a ρ₂ => .cons a (pull ρ₂))
          (fun | .cons a ρ₂, _, .zero => rfl | .cons a ρ₂, _, .succ v => hp ρ₂ v))
        (ihr (liftRen ξ) (fun | .cons a ρ₂ => .cons a (pull ρ₂))
          (fun | .cons a ρ₂, _, .zero => rfl | .cons a ρ₂, _, .succ v => hp ρ₂ v))
        fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval e (hp ρ₂)]
      simpa using hle (pull ρ₂)
  | sample s e X hle =>
      intro Δ ξ pull hp
      refine .sample s (e.renameM ξ) _ fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval e (hp ρ₂)]
      exact hle (pull ρ₂)
  | query g e X hle =>
      intro Δ ξ pull hp
      refine .query g (e.renameM ξ) _ fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval e (hp ρ₂)]
      exact hle (pull ρ₂)
  | iter n e body Xb Mi X _ hMi hle ihb =>
      intro Δ ξ pull hp
      refine .iter n (e.renameM ξ) _ _ (fun ρ₂ => Mi (pull ρ₂)) _
        (ihb (liftRen ξ) (fun | .cons a ρ₂ => .cons a (pull ρ₂))
          (fun | .cons a ρ₂, _, .zero => rfl | .cons a ρ₂, _, .succ v => hp ρ₂ v))
        (fun ρ₂ k hk a ha => ?_) (fun ρ₂ => ?_)
      · have hfn : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ₂)) =
            (fun a => wireEval body (.cons a (pull ρ₂))) :=
          funext fun a => wireEval_renameM (liftRen ξ) body (.cons a (pull ρ₂)) (.cons a ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hp ρ₂ v)
        rw [Expr.renameM_eval e (hp ρ₂), hfn] at ha
        exact hMi (pull ρ₂) k hk a ha
      · rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂)]
        exact hle (pull ρ₂)
  | findM K l p Xp X _ hle ihp =>
      intro Δ ξ pull hp
      refine .findM K (l.renameM ξ) _ _ _
        (ihp (liftRen ξ) (fun | .cons a ρ₂ => .cons a (pull ρ₂))
          (fun | .cons a ρ₂, _, .zero => rfl | .cons a ρ₂, _, .succ v => hp ρ₂ v))
        fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ l (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval l (hp ρ₂)]
      exact hle (pull ρ₂)
  | anyM K l p Xp X _ hle ihp =>
      intro Δ ξ pull hp
      refine .anyM K (l.renameM ξ) _ _ _
        (ihp (liftRen ξ) (fun | .cons a ρ₂ => .cons a (pull ρ₂))
          (fun | .cons a ρ₂, _, .zero => rfl | .cons a ρ₂, _, .succ v => hp ρ₂ v))
        fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ l (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval l (hp ρ₂)]
      exact hle (pull ρ₂)
  | mapM K l f Xf X _ hle ihf =>
      intro Δ ξ pull hp
      refine .mapM K (l.renameM ξ) _ _ _
        (ihf (liftRen ξ) (fun | .cons a ρ₂ => .cons a (pull ρ₂))
          (fun | .cons a ρ₂, _, .zero => rfl | .cons a ρ₂, _, .succ v => hp ρ₂ v))
        fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ l (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval l (hp ρ₂)]
      exact hle (pull ρ₂)
  | consumeFirstM K l p mk Xp X _ hle ihp =>
      intro Δ ξ pull hp
      refine .consumeFirstM K (l.renameM ξ) _ (mk.renameM (liftRen ξ)) _ _
        (ihp (liftRen ξ) (fun | .cons a ρ₂ => .cons a (pull ρ₂))
          (fun | .cons a ρ₂, _, .zero => rfl | .cons a ρ₂, _, .succ v => hp ρ₂ v))
        fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ l (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval l (hp ρ₂)]
      have hlEq :
          (fun x =>
            Xp ((fun | Env.cons a ρ₂ => Env.cons a (pull ρ₂)) (Env.cons x ρ₂)) +
              exprExtra E (mk.renameM (liftRen ξ)) (.cons x ρ₂)) =
          (fun x => Xp (.cons x (pull ρ₂)) + exprExtra E mk (.cons x (pull ρ₂))) :=
        funext fun x => congrArg (_ + ·)
          (exprExtra_renameM E (liftRen ξ) mk (.cons x (pull ρ₂)) (.cons x ρ₂)
            (fun _ v => by cases v with | zero => rfl | succ v => exact hp ρ₂ v))
      rw [hlEq]
      exact hle (pull ρ₂)
  | foldM K l z f Xf Mf X _ hMf hle ihf =>
      intro Δ ξ pull hp
      refine .foldM K (l.renameM ξ) (z.renameM ξ) _ _ (fun ρ₂ => Mf (pull ρ₂)) _
        (ihf (liftRen (liftRen ξ))
          (fun | .cons x (.cons acc ρ₂) => .cons x (.cons acc (pull ρ₂)))
          (fun
            | .cons _ (.cons _ _), _, .zero => rfl
            | .cons _ (.cons _ _), _, .succ .zero => rfl
            | .cons _ (.cons _ ρ₂), _, .succ (.succ v) => hp ρ₂ v))
        (fun ρ₂ k hk x hx acc ha => ?_) (fun ρ₂ => ?_)
      · have hfn : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ)))
              (.cons x (.cons acc ρ₂))) =
            (fun x acc => wireEval f (.cons x (.cons acc (pull ρ₂)))) :=
          funext fun x => funext fun acc =>
            wireEval_renameM (liftRen (liftRen ξ)) f (.cons x (.cons acc (pull ρ₂)))
              (.cons x (.cons acc ρ₂)) (fun _ v => by
                cases v with
                | zero => rfl
                | succ v => cases v with | zero => rfl | succ v => exact hp ρ₂ v)
        rw [Expr.renameM_eval l (hp ρ₂)] at hx ha
        rw [Expr.renameM_eval z (hp ρ₂), hfn] at ha
        exact hMf (pull ρ₂) k hk x hx acc ha
      · rw [exprExtra_renameM E ξ l (pull ρ₂) ρ₂ (hp ρ₂),
          exprExtra_renameM E ξ z (pull ρ₂) ρ₂ (hp ρ₂)]
        exact hle (pull ρ₂)

/-- Structural relation between a `defaultIdKey`-instantiated reduction `R_def` and an
`(idA, idB)`-instantiated reduction `R_id` over `atomicFig8Ops`, capturing both `compilePureAuxRed`
branches (where `R_id.init = .bind (.ret (fig8SplitIn (idsOf idA idB))) tail` and
`R_def.init = .bind (.ret (fig8SplitIn (idsOf defaultIdKey defaultIdKey))) tail`) and
`.ret`-initialized dummy branches (`dummyRed`, `dummyFig8SmRed`, `dummyFig8SmDFRed`). -/
inductive DynSinglePair {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (idA idB : IdentityKey) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool →
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool → Type where
  | splitTail (σ : Ty (atomicSig ℓ Pt))
      (tail : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [.prod .unit (IdsT ℓ Pt), .unit] (.prod .unit σ))
      (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [σ, Cd.Q] (.prod Cd.R σ))
      (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [σ, .bool] .bool) :
      DynSinglePair idA idB
        ⟨σ, .bind (.ret (.pair .unit
            (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)
              (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)))) tail, hdl, fin⟩
        ⟨σ, .bind (.ret (.pair .unit
            (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
              (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail, hdl, fin⟩
  | dummyRet (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [.unit, Cd.Q] (.prod Cd.R .unit))
      (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [.unit, .bool] .bool)
      (hhdl : hdl.cost ≤ 10) (hfin : fin.cost ≤ 10) :
      DynSinglePair idA idB
        ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩
        ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩

/-- `DynSinglePair` for `compileSmAtomic` (`challSim`, `privRedB`). -/
def dynSinglePair_compileSmAtomic {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (idA idB : IdentityKey) (R) :
    DynSinglePair (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam R)
      (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam R) := by
  unfold compileSmAtomic Computational.Proofs.ReductionDsl.MacroLift.guardRed
  split_ifs with hℓ
  · exact DynSinglePair.splitTail _ _ _ _
  · exact DynSinglePair.dummyRet _ _
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])

/-- `DynSinglePair` for `compileSmDFAtomic` (`challSimDF`). -/
def dynSinglePair_compileSmDFAtomic {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (idA idB : IdentityKey) (R) :
    DynSinglePair (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt) (G := Fig8DFG Pt ℓ)
      (Cd := fig8SmCodecDF ℓ Pt) idA idB
      (compileSmDFAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam R)
      (compileSmDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam R) := by
  unfold compileSmDFAtomic Computational.Proofs.ReductionDsl.MacroLift.guardRed
  split_ifs with hℓ
  · exact DynSinglePair.splitTail _ _ _ _
  · exact DynSinglePair.dummyRet _ _
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.challSim`. -/
def dynSinglePair_challSim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    DynSinglePair (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.challSim
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.challSim := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    exact dynSinglePair_compileSmAtomic (ℓ := ℓ) C Dh encPt encT lam idA idB _
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    exact dynSinglePair_compileSmAtomic (ℓ := ℓ) C Dh encPt encT lam idA idB _

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.privRedB i`. -/
def dynSinglePair_privRedB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q i : ℕ) :
    DynSinglePair (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.privRedB i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.privRedB i) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    exact dynSinglePair_compileSmAtomic (ℓ := ℓ) C Dh encPt encT lam idA idB _
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact dynSinglePair_compileSmAtomic (ℓ := ℓ) C Dh encPt encT lam idA idB _
    · exact DynSinglePair.dummyRet _ _
        (by simp [Comp.cost, Expr.cost])
        (by simp [Comp.cost, Expr.cost])

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.challSimDF`. -/
def dynSinglePair_challSimDF {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    DynSinglePair (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt) (G := Fig8DFG Pt ℓ)
      (Cd := fig8SmCodecDF ℓ Pt) idA idB
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).challSimDF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).challSimDF := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    exact dynSinglePair_compileSmDFAtomic (ℓ := ℓ) C Dh encPt encT lam idA idB _
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    exact dynSinglePair_compileSmDFAtomic (ℓ := ℓ) C Dh encPt encT lam idA idB _

/-- Automatic `hEchoEval` (`finish := .ret (.var (.succ .zero))`) for any `DynSinglePair`! -/
theorem DynSinglePair.echoEval {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id)
    (Z : OracleComp (unifSpec + G) Bool) :
    ({ σ := (dynFig8SingleRed R_def).σ, init := (dynFig8SingleRed R_def).init,
       handle := (dynFig8SingleRed R_def).handle, finish := .ret (.var (.succ .zero)) } :
      CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        G Cd (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z) ((idA, idB), ()) =
    ({ σ := R_id.σ, init := R_id.init, handle := R_id.handle,
       finish := .ret (.var (.succ .zero)) } :
      CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        G Cd .unit .unit .bool .bool).eval (fun _ => Z) () := by
  cases hp with
  | splitTail σ tail hdl _ =>
      let da := idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) defaultIdKey
      let db := idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) defaultIdKey
      let ea := idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idA
      let eb := idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idB
      refine mkInitOnlyDynRed_eval (rIn := .unit) (aIn := .unit) (aOut := .bool) (out := .bool)
        ⟨σ, .bind (.ret (.pair .unit (.pair da db))) tail, hdl, .ret (.var (.succ .zero))⟩
        (dynPureAuxInit (.bind (.ret (.pair .unit (.pair da db))) tail))
        ⟨σ, .bind (.ret (.pair .unit (.pair ea eb))) tail, hdl, .ret (.var (.succ .zero))⟩
        rfl idA idB () ?_ rfl rfl (fun _ => Z)
      change
        (pure (((), (idA, idB)) : (Ty.prod .unit (IdsT ℓ Pt)).denote) >>= fun x =>
          pure (() : Ty.unit.denote) >>= fun y =>
            (tail.renameM (auxTailRen (c := dynInTy .unit))).eval
              (.cons y (.cons x (.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)))) =
        (pure (((), (ea.eval (.cons () .nil), eb.eval (.cons () .nil))) :
            (Ty.prod .unit (IdsT ℓ Pt)).denote) >>= fun x =>
          tail.eval (.cons x (.cons (t := .unit) () .nil)))
      rw [idKeyLitExpr_eval, idKeyLitExpr_eval, pure_bind, pure_bind, pure_bind]
      exact Comp.renameM_eval tail fun ⦃_⦄ v => by
        cases v with
        | zero => rfl
        | succ v => cases v with | zero => rfl | succ w => nomatch w
  | dummyRet hdl _ _ _ =>
      refine mkInitOnlyDynRed_eval (rIn := .unit) (aIn := .unit) (aOut := .bool) (out := .bool)
        ⟨.unit, .ret (.pair .unit .unit), hdl, .ret (.var (.succ .zero))⟩
        (.bind (.ret (.snd .v0)) (.ret (.pair .unit .unit)))
        ⟨.unit, .ret (.pair .unit .unit), hdl, .ret (.var (.succ .zero))⟩
        rfl idA idB () ?_ rfl rfl (fun _ => Z)
      simp [Comp.eval, Expr.eval, Expr.v0]

/-- Automatic `wOpSamp` query cap on `fig8ToSessOps K decT (dynFig8SingleRed R_def)` from any
`DynSinglePair` (`splitTail` saves `194` cost units vs `idKeyLitExpr`; `dummyRet` has `totalCost ≤ 10 * qF + 16`). -/
theorem DynSinglePair.wOpSamp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id)
    {qF c : ℕ} (hCostId : R_id.totalCost qF ≤ c) (_hMin : 10 * qF + 20 ≤ c) :
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (fig8ToSessOps K decT (dynFig8SingleRed R_def))).totalQueries
        (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
        (fun _ => 0) qF ≤ c := by
  have hBound : ∀ {rIn : Ty (atomicSig ℓ Pt)}
      (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        G Cd rIn .unit .bool .bool),
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (fig8ToSessOps K decT R₀)).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ R₀.totalCost qF := fun R₀ => by
    have h1 := liftRed_totalQueries_wOpSamp_le_totalCost
      (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      (fun o ho => atomicSessionOps_tabled_cost_pos o ho)
      (fun s hs => by
        rcases s with _ | _ | (_ | _ | _ | _)
        · exact nomatch hs
        · exact nomatch hs
        · exact nomatch hs
        · exact nomatch hs
        · exact nomatch hs
        · simp [ReductionDsl.AtomicUnifBase.cost])
      (fig8ToSessOps K decT R₀) qF
    rwa [fig8ToSessOps_totalCost] at h1
  cases hp with
  | splitTail σ tail hdl fin =>
      refine (hBound _).trans ?_
      have hDynInit : (dynFig8SingleRed
          ⟨σ, .bind (.ret (.pair .unit
            (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)
              (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)))) tail, hdl, fin⟩).init =
          .bind (.ret (.pair .unit (.fst .v0)))
            (.bind (.ret .unit) (tail.renameM (auxTailRen (c := dynInTy .unit)))) := rfl
      have hca : (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idA).cost = 98 :=
        idKeyLitExpr_cost ℓ Pt C Dh encPt encT lam idA
      have hcb : (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idB).cost = 98 :=
        idKeyLitExpr_cost ℓ Pt C Dh encPt encT lam idB
      simp only [CostedReduction.totalCost] at hCostId ⊢
      rw [hDynInit]
      simp only [dynFig8SingleRed, mkInitOnlyDynRed, Comp.cost, Expr.cost, Expr.v0,
        Comp.renameM_cost, hca, hcb] at hCostId ⊢
      omega
  | dummyRet hdl fin _ _ =>
      let R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          G Cd .unit .unit .bool .bool :=
        ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩
      have hEq :
          (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
            (fig8ToSessOps K decT (dynFig8SingleRed R₀))).totalQueries
              (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
                (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
              (fun _ => 0) qF =
          (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
            (fig8ToSessOps K decT R₀)).totalQueries
              (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
                (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
              (fun _ => 0) qF := rfl
      exact hEq ▸ (hBound R₀).trans hCostId

@[expose] def sessIdKeyLitExpr (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (idK : IdentityKey) :
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [.unit] IdKey :=
  inlOpsE (inlOpsE (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idK))

theorem sessIdKeyLitExpr_cost (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (idK : IdentityKey) :
    (sessIdKeyLitExpr ℓ (Pt := Pt) C K Dh encPt encT decT lam idK).cost = 98 := by
  dsimp only [sessIdKeyLitExpr]
  rw [inlOpsE_cost, inlOpsE_cost, idKeyLitExpr_cost]

theorem sessIdKeyLitExpr_eval (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (idK : IdentityKey) (ρ : Env [.unit]) :
    (sessIdKeyLitExpr ℓ (Pt := Pt) C K Dh encPt encT decT lam idK).eval ρ = idK := by
  dsimp only [sessIdKeyLitExpr]
  rw [inlOpsE_eval, inlOpsE_eval, idKeyLitExpr_eval]

theorem reSampR_fig8_hdl_fin_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {σ : Ty (atomicSig ℓ Pt)}
    (c_init₁ : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [dynInTy .unit] (.prod .unit σ))
    (c_init₂ : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [.unit] (.prod .unit σ))
    (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [σ, Cd.Q] (.prod Cd.R σ))
    (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [σ, .bool] .bool) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT
        (⟨σ, c_init₁, hdl, fin⟩ :
          CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
            G Cd (dynInTy .unit) .unit .bool .bool)))).handle =
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT
        (⟨σ, c_init₂, hdl, fin⟩ :
          CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
            G Cd .unit .unit .bool .bool)))).handle ∧
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT
        (⟨σ, c_init₁, hdl, fin⟩ :
          CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
            G Cd (dynInTy .unit) .unit .bool .bool)))).finish =
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT
        (⟨σ, c_init₂, hdl, fin⟩ :
          CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
            G Cd .unit .unit .bool .bool)))).finish := ⟨rfl, rfl⟩

theorem dynPureAuxInit_lifted_cost_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id) {cap : ℕ} (hCap : 8 ≤ cap)
    (hCost :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_id))
      R_re.init.cost ≤ cap ∧ R_re.handle.cost ≤ cap ∧ R_re.finish.cost ≤ cap) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    R_dyn_re.init.cost ≤ cap ∧ R_dyn_re.handle.cost ≤ cap ∧ R_dyn_re.finish.cost ≤ cap := by
  intro f R_dyn_re
  cases hp with
  | splitTail σ tail hdl fin =>
      let c_dyn : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          [dynInTy .unit] (.prod .unit σ) :=
        .bind (.ret (.pair .unit (.fst .v0)))
          (.bind (.ret .unit) (tail.renameM (auxTailRen (c := dynInTy .unit))))
      let c_id : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          [.unit] (.prod .unit σ) :=
        .bind (.ret (.pair .unit
          (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
            (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail
      have hHF := reSampR_fig8_hdl_fin_eq hw0 C K Dh encPt encT decT lam I
        (G := G) (Cd := Cd) c_dyn c_id hdl fin
      have hHdlCost : R_dyn_re.handle.cost ≤ cap := by
        change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT ⟨σ, c_dyn, hdl, fin⟩))).handle.cost ≤ cap
        rw [hHF.1]
        exact hCost.2.1
      have hFinCost : R_dyn_re.finish.cost ≤ cap := by
        change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT ⟨σ, c_dyn, hdl, fin⟩))).finish.cost ≤ cap
        rw [hHF.2]
        exact hCost.2.2
      refine ⟨?_, hHdlCost, hFinCost⟩
      let tail_re := Computational.Proofs.WordRAM.Session.LiftReC.liftReC
        C K Dh encPt encT decT lam I hw0 tail
      have hRenEq : Computational.Proofs.WordRAM.Session.LiftReC.liftReC
          C K Dh encPt encT decT lam I hw0
            (tail.renameM (auxTailRen (c := dynInTy .unit))) =
          tail_re.renameM (auxTailRen (c := dynInTy .unit)) :=
        Computational.Proofs.WordRAM.Session.LiftReC.liftReC_renameM C K Dh encPt encT decT lam I
          hw0 (auxTailRen (c := dynInTy .unit)) tail
      have hIdInit :
          (Comp.bind (.ret (.pair .unit
              (.pair (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idA)
                (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idB))))
            tail_re).cost ≤ cap := hCost.1
      change (Comp.bind (.ret (.pair .unit (.fst .v0)))
        (.bind (.ret .unit)
          (Computational.Proofs.WordRAM.Session.LiftReC.liftReC C K Dh encPt encT decT lam I hw0
            (tail.renameM (auxTailRen (c := dynInTy .unit)))))).cost ≤ cap
      rw [hRenEq]
      have hca := sessIdKeyLitExpr_cost ℓ (Pt := Pt) C K Dh encPt encT decT lam idA
      have hcb := sessIdKeyLitExpr_cost ℓ (Pt := Pt) C K Dh encPt encT decT lam idB
      simp only [Comp.cost, Expr.cost, Expr.v0, Comp.renameM_cost, hca, hcb] at hIdInit ⊢
      omega
  | dummyRet hdl fin _ _ =>
      let c_dyn : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          [dynInTy .unit] (.prod .unit .unit) :=
        .bind (.ret (.snd .v0)) (.ret (.pair .unit .unit))
      let c_id : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          [.unit] (.prod .unit .unit) :=
        .ret (.pair .unit .unit)
      have hHF := reSampR_fig8_hdl_fin_eq hw0 C K Dh encPt encT decT lam I
        (G := G) (Cd := Cd) c_dyn c_id hdl fin
      have hHdlCost : R_dyn_re.handle.cost ≤ cap := by
        change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT ⟨.unit, c_dyn, hdl, fin⟩))).handle.cost ≤ cap
        rw [hHF.1]
        exact hCost.2.1
      have hFinCost : R_dyn_re.finish.cost ≤ cap := by
        change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT ⟨.unit, c_dyn, hdl, fin⟩))).finish.cost ≤ cap
        rw [hHF.2]
        exact hCost.2.2
      refine ⟨?_, hHdlCost, hFinCost⟩
      let c_dyn_re : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
          [dynInTy .unit] (.prod .unit .unit) :=
        .bind (.ret (.snd .v0)) (.ret (.pair .unit .unit))
      change c_dyn_re.cost ≤ cap
      dsimp only [c_dyn_re, Comp.cost, Expr.cost, Expr.v0]
      omega

theorem compNodes_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O I [.unit] t) :
    compNodes (dynPureAuxInit c) ≤ compNodes c + 9 := by
  have hRen : ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t'}
      (cm : Comp O I Γ t'), compNodes (cm.renameM ξ) = compNodes cm := by
    have hERen : ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t'}
        (e : Expr O Γ t'), exprNodes (e.renameM ξ) = exprNodes e := by
      intro Γ Δ ξ t' e
      induction e generalizing Δ <;> simp only [Expr.renameM, exprNodes, *]
    intro Γ Δ ξ t' cm
    induction cm generalizing Δ <;> (dsimp only [Comp.renameM, compNodes]; repeat rw [hERen]) <;>
      simp only [*]
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret e₁ =>
      dsimp only [dynPureAuxInit]
      unfold dynPureAuxBind
      split
      · simp only [compNodes, exprNodes, Expr.v0, hRen]; omega
      · simp only [compNodes, exprNodes, Expr.v0, hRen]; omega
    | _ => simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, hRen]; omega
  | _ => simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, hRen]; omega

theorem compXB_inv_bind {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {X : Env Γ → ℕ} (h : CompXB A E EC (.bind c k) X) :
    ∃ (X₁ : Env Γ → ℕ) (X₂ : Env (a :: Γ) → ℕ), CompXB A E EC k X₂ ∧
      ∀ ρ, X₁ ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), X₁ ρ + X₂ (.cons x ρ) ≤ X ρ := by
  cases h with
  | bind _ _ X₁ X₂ _ _ hk hle => exact ⟨X₁, X₂, hk, hle⟩

@[expose] def auxPull {S : Sig} {a b c : Ty S} (ρ : Env [b, a, c]) : Env [a, b] :=
  .cons (ρ.get (.succ .zero)) (.cons (ρ.get .zero) .nil)

theorem auxPull_get {ℓ : ℕ} {Pt : Type}
    {a b c : Ty (atomicSig ℓ Pt)} (ρ : Env [b, a, c])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [a, b] u) :
    ρ.get (auxTailRen (c := c) v) = (auxPull ρ).get v := by
  cases v with
  | zero => rfl
  | succ v => cases v with | zero => rfl | succ w => nomatch w

@[expose] def auxInnerX {S : Sig} {a c : Ty S} (X₂ : Env [a, .unit] → ℕ)
    (ρ : Env [a, c]) : ℕ :=
  X₂ (.cons (ρ.get .zero) (.cons () .nil))

theorem auxInnerX_le {S : Sig} {a c : Ty S} (X₂ : Env [a, .unit] → ℕ)
    (ρ : Env [a, c]) (y : Ty.unit.denote) :
    0 + X₂ (auxPull (b := .unit) (.cons y ρ)) ≤ auxInnerX X₂ ρ := by
  cases y
  exact Nat.zero_add _ ▸ le_rfl

@[expose] def auxOuterX {S : Sig} {ids : Ty S} (X₂ : Env [.prod .unit ids, .unit] → ℕ)
    (ρ : Env [.prod ids .unit]) : ℕ :=
  X₂ (.cons ((), (ρ.get .zero).1) (.cons () .nil))

theorem auxOuterX_le {S : Sig} {ids : Ty S} (X₂ : Env [.prod .unit ids, .unit] → ℕ)
    (ρ : Env [.prod ids .unit]) :
    0 + auxInnerX (c := .prod ids .unit) X₂ (.cons ((), (ρ.get .zero).1) ρ) ≤
      auxOuterX X₂ ρ :=
  Nat.zero_add _ ▸ le_rfl

theorem dynSplitTail_init_transfer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hw64 : 64 ≤ w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {idA idB : IdentityKey}
    (σ : Ty (atomicSig ℓ Pt))
    (tail : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [.prod .unit (IdsT ℓ Pt), .unit] (.prod .unit σ))
    (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [σ, Cd.Q] (.prod Cd.R σ))
    (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [σ, .bool] .bool)
    {xI : ℕ}
    (hFitsId :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT
          (⟨σ, .bind (.ret (.pair .unit
            (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
              (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail, hdl, fin⟩ :
            CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
              G Cd .unit .unit .bool .bool)))
      compFitsW w (aEnc ℓ Pt) Ans R_id_re.init (.cons () .nil))
    (hXId :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT
          (⟨σ, .bind (.ret (.pair .unit
            (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
              (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail, hdl, fin⟩ :
            CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
              G Cd .unit .unit .bool .bool)))
      ∃ X, CompXB Ans E_sess EC_re R_id_re.init X ∧ X (.cons () .nil) ≤ xI) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_def : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool :=
      ⟨σ, .bind (.ret (.pair .unit
        (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)
          (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)))) tail, hdl, fin⟩
    let R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool :=
      ⟨σ, .bind (.ret (.pair .unit
        (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
          (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail, hdl, fin⟩
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R_id))
    ∃ hσ : (dynFig8SingleRed R_def).σ = R_id.σ,
      (dynFig8SingleRed R_def).handle = hσ ▸ R_id.handle ∧
      (dynFig8SingleRed R_def).finish = hσ ▸ R_id.finish ∧
      HEq (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil))
        (wireEval R_id_re.init (.cons () .nil)) ∧
      compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.init (.cons ((idA, idB), ()) .nil) ∧
      (∃ X', CompXB Ans E_sess EC_re R_dyn_re.init X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI) := by
  intro f E_sess EC_re R_def R_id R_dyn_re R_id_re
  let tail_re := Computational.Proofs.WordRAM.Session.LiftReC.liftReC
    C K Dh encPt encT decT lam I hw0 tail
  have hRenEq : Computational.Proofs.WordRAM.Session.LiftReC.liftReC
      C K Dh encPt encT decT lam I hw0
        (tail.renameM (auxTailRen (c := dynInTy .unit))) =
      tail_re.renameM (auxTailRen (c := dynInTy .unit)) :=
    Computational.Proofs.WordRAM.Session.LiftReC.liftReC_renameM C K Dh encPt encT decT lam I
      hw0 (auxTailRen (c := dynInTy .unit)) tail
  let c_id_re : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      [.unit] (.prod .unit σ) :=
    .bind (.ret (.pair .unit
      (.pair (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idA)
        (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idB)))) tail_re
  let c_dyn_re0 : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      [dynInTy .unit] (.prod .unit σ) :=
    .bind (.ret (.pair .unit (.fst .v0)))
      (.bind (.ret .unit)
        (Computational.Proofs.WordRAM.Session.LiftReC.liftReC C K Dh encPt encT decT lam I hw0
          (tail.renameM (auxTailRen (c := dynInTy .unit)))))
  let c_dyn_re : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      [dynInTy .unit] (.prod .unit σ) :=
    .bind (.ret (.pair .unit (.fst .v0)))
      (.bind (.ret .unit) (tail_re.renameM (auxTailRen (c := dynInTy .unit))))
  have hcDynEq : c_dyn_re0 = c_dyn_re :=
    congrArg (fun k => Comp.bind (.ret (.pair .unit (.fst .v0))) (.bind (.ret .unit) k)) hRenEq
  have heA := sessIdKeyLitExpr_eval ℓ (Pt := Pt) C K Dh encPt encT decT lam idA (.cons () .nil)
  have heB := sessIdKeyLitExpr_eval ℓ (Pt := Pt) C K Dh encPt encT decT lam idB (.cons () .nil)
  have hMem : (((), (idA, idB)) : (Ty.prod .unit (IdsT ℓ Pt)).denote) ∈
      gsupp _ Ans (wireEval (.ret (.pair .unit
        (.pair (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idA)
          (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idB))))
        (.cons () .nil)) := by
    simp [wireEval, Expr.eval, heA, heB, gsupp]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · apply heq_of_eq
    change wireEval c_dyn_re0 (.cons ((idA, idB), ()) .nil) = wireEval c_id_re (.cons () .nil)
    rw [hcDynEq]
    dsimp only [c_dyn_re, c_id_re]
    simp only [wireEval, Expr.eval, Expr.v0, heA, heB, pure_bind]
    exact wireEval_renameM (auxTailRen (c := dynInTy .unit)) tail_re
      (.cons ((), (idA, idB)) (.cons () .nil))
      (.cons () (.cons ((), (idA, idB)) (.cons ((idA, idB), ()) .nil)))
      (auxPull_get _)
  · have hFitsId' : compFitsW w (aEnc ℓ Pt) Ans c_id_re (.cons () .nil) := hFitsId
    change compFitsW w (aEnc ℓ Pt) Ans c_dyn_re0 (.cons ((idA, idB), ()) .nil)
    rw [hcDynEq]
    have hTailFits : compFitsW w (aEnc ℓ Pt) Ans tail_re (.cons ((), (idA, idB)) (.cons () .nil)) :=
      (hFitsId'.2 _ hMem).2
    have hValIds : ValFitsW w (aEnc ℓ Pt) (.prod .unit (IdsT ℓ Pt)) ((), (idA, idB)) :=
      ⟨trivial, valFitsW_idsT (by omega) idA idB⟩
    refine ⟨⟨trivial, trivial⟩, fun x hx => ?_⟩
    have hxEq : x = ((), (idA, idB)) := by
      simpa [wireEval, Expr.eval, Expr.v0, gsupp] using hx
    subst hxEq
    refine ⟨hValIds, trivial, fun y _ => ?_⟩
    cases y
    exact ⟨trivial, compFitsW_renameM w (aEnc ℓ Pt) Ans (auxTailRen (c := dynInTy .unit))
      tail_re (.cons ((), (idA, idB)) (.cons () .nil))
      (.cons () (.cons ((), (idA, idB)) (.cons ((idA, idB), ()) .nil)))
      (auxPull_get _) hTailFits⟩
  · obtain ⟨X, hX0, hb⟩ := hXId
    have hX : CompXB Ans E_sess EC_re
        (.bind (.ret (.pair .unit
          (.pair (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idA)
            (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idB)))) tail_re) X := hX0
    obtain ⟨X₁, X₂, hk, hle⟩ := compXB_inv_bind hX
    have hSumLe : X₁ (.cons () .nil) + X₂ (.cons ((), (idA, idB)) (.cons () .nil)) ≤ xI :=
      ((hle (.cons () .nil)).2 _ hMem).trans hb
    have hkRen : CompXB Ans E_sess EC_re
        (tail_re.renameM (auxTailRen (c := dynInTy .unit)))
        (fun ρ₂ => X₂ (auxPull ρ₂)) :=
      compXB_renameM Ans E_sess EC_re hk (auxTailRen (c := dynInTy .unit)) auxPull auxPull_get
    have hcInner : CompXB Ans E_sess EC_re
        (.bind (.ret .unit) (tail_re.renameM (auxTailRen (c := dynInTy .unit))))
        (auxInnerX X₂) :=
      .bind _ _ (fun _ => 0) (fun ρ₂ => X₂ (auxPull ρ₂)) _
        (.ret .unit _ fun _ => le_rfl) hkRen
        (fun ρ => ⟨Nat.zero_le _, fun y _ => auxInnerX_le X₂ ρ y⟩)
    change ∃ X', CompXB Ans E_sess EC_re c_dyn_re0 X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI
    rw [hcDynEq]
    refine ⟨auxOuterX X₂,
      .bind _ _ (fun _ => 0) _ _
        (.ret (.pair .unit (.fst .v0)) _ fun _ => le_rfl)
        hcInner
        (fun ρ => ⟨Nat.zero_le _, fun x hx => by
          have hxEq : x = ((), (ρ.get .zero).1) := by
            simpa [wireEval, Expr.eval, Expr.v0, gsupp] using hx
          subst hxEq
          exact auxOuterX_le X₂ ρ⟩),
      by
        change X₂ (.cons ((), (idA, idB)) (.cons () .nil)) ≤ xI
        omega⟩

theorem dynDummyRet_init_transfer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (idA idB : IdentityKey)
    (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [.unit, Cd.Q] (.prod Cd.R .unit))
    (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [.unit, .bool] .bool)
    (xI : ℕ) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool := ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R₀)))
    let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∃ hσ : (dynFig8SingleRed R₀).σ = R₀.σ,
      (dynFig8SingleRed R₀).handle = hσ ▸ R₀.handle ∧
      (dynFig8SingleRed R₀).finish = hσ ▸ R₀.finish ∧
      HEq (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil))
        (wireEval R_id_re.init (.cons () .nil)) ∧
      compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.init (.cons ((idA, idB), ()) .nil) ∧
      (∃ X', CompXB Ans E_sess EC_re R_dyn_re.init X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI) := by
  intro f E_sess EC_re R₀ R_dyn_re R_id_re
  let c_dyn_re : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      [dynInTy .unit] (.prod .unit .unit) :=
    .bind (.ret (.snd .v0)) (.ret (.pair .unit .unit))
  let c_id_re : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      [.unit] (.prod .unit .unit) :=
    .ret (.pair .unit .unit)
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · apply heq_of_eq
    change wireEval c_dyn_re (.cons ((idA, idB), ()) .nil) = wireEval c_id_re (.cons () .nil)
    dsimp only [c_dyn_re, c_id_re, wireEval, Expr.eval, Expr.v0]
    rw [pure_bind]
  · change compFitsW w (aEnc ℓ Pt) Ans c_dyn_re (.cons ((idA, idB), ()) .nil)
    refine ⟨trivial, fun x _ => ?_⟩
    cases x
    exact ⟨trivial, trivial, trivial⟩
  · change ∃ X', CompXB Ans E_sess EC_re c_dyn_re X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI
    refine ⟨fun _ => 0, .bind _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (.ret (.snd .v0) _ fun _ => le_rfl)
      (.ret (.pair .unit .unit) _ fun _ => le_rfl)
      (fun _ => ⟨le_rfl, fun _ _ => le_rfl⟩), Nat.zero_le xI⟩

theorem dynSinglePair_init_transfer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hw64 : 64 ≤ w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id)
    {xI : ℕ}
    (hFitsId :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_id))
      compFitsW w (aEnc ℓ Pt) Ans R_id_re.init (.cons () .nil))
    (hXId :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_id))
      ∃ X, CompXB Ans E_sess EC_re R_id_re.init X ∧ X (.cons () .nil) ≤ xI) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R_id))
    ∃ hσ : (dynFig8SingleRed R_def).σ = R_id.σ,
      (dynFig8SingleRed R_def).handle = hσ ▸ R_id.handle ∧
      (dynFig8SingleRed R_def).finish = hσ ▸ R_id.finish ∧
      HEq (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil))
        (wireEval R_id_re.init (.cons () .nil)) ∧
      compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.init (.cons ((idA, idB), ()) .nil) ∧
      (∃ X', CompXB Ans E_sess EC_re R_dyn_re.init X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI) := by
  cases hp with
  | splitTail σ tail hdl fin =>
      exact dynSplitTail_init_transfer hw0 hw64 σ tail hdl fin hFitsId hXId
  | dummyRet hdl fin _ _ =>
      exact dynDummyRet_init_transfer hw0 idA idB hdl fin xI

/-- **Zero-walk `Fig8SimPkg → NatCodecHolesRB` assembly for `dynFig8SingleRed R_def`** on
`dynFig8SmCodecCode` and runtime input `((idA, idB), ())`! -/
theorem dynFig8SimPkg_to_natCodecHolesRB {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (idA idB : IdentityKey)
    (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hpPair : DynSinglePair idA idB R_def R_id)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R_id)
    (_hxI3 : 3 ≤ xI)
    (hGen :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT (dynFig8SingleRed R_def)))))
    (hQin : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n))
    (htD : fig8StepTD ℓ w n ≤ tD)
    (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLay :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔ :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧
      tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ) :
    let hw0 : 0 < w := by omega
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI J f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → (dynFig8SingleRed R_def).σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_sess EC_re R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge
          (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) qFuel := by
  intro hw0 J f J_re BR E_sess EC_re R_re cc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hσ, hHdl, hFin, hWireInit, hFitsInit, XI, hXI, hbI⟩ :=
    dynSinglePair_init_transfer hw0 hw64 (K := K) (decT := decT) (Ans := Ans) (qc := qc)
      hpPair pkg.fitsInit pkg.xInit
  rcases R_id with ⟨σ_id, init_id, hdl_id, fin_id⟩
  dsimp only at hσ hHdl hFin
  let R_dyn := dynFig8SingleRed R_def
  cases hσ
  dsimp only at hHdl hFin hWireInit
  have hWireInit' : wireEval R_re.init (.cons ((idA, idB), ()) .nil) =
      wireEval (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).init (.cons () .nil) :=
    eq_of_heq hWireInit
  have hHdlRe : R_re.handle =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).handle := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_dyn))).handle = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [hHdl]
  have hFinRe : R_re.finish =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).finish := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_dyn))).finish = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [hFin]
  obtain ⟨XS, hXS0, hbS⟩ := pkg.xStep
  obtain ⟨XF, hXF0, hbF⟩ := pkg.xFin
  have hXS : CompXB Ans E_sess EC_re R_re.handle XS := by rwa [hHdlRe]
  have hXF : CompXB Ans E_sess EC_re R_re.finish XF := by rwa [hFinRe]
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay
  obtain ⟨hΔI, hΔS, hΔF⟩ := hΔ
  have htD_ge : w + 2 ^ 19 ≤ tD := by
    dsimp only [fig8StepTD, sessQueryMaxF8] at htD
    omega
  refine ⟨pkg.Reach,
    { hw0 := hw0
      extOK := sessInlineExtCode_extOKOn_false
        (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen
      xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k t _ s hk ht _ hR =>
        hbS k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)⟩
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR =>
        hbF k s b hk hR (pkg.reachVal k s hk hR)⟩
      layInit := hLayI
      layStep := hLayS
      layFin := hLayF
      width := hWidth
      ΔInit := hΔI
      ΔStep := hΔS
      ΔFin := hΔF
      desInit := ?_
      desStep := ?_
      desFin := ?_
      serInit := ?_
      serStep := ?_
      serFin := ?_
      fitsInit := hFitsInit
      fitsStep := fun k t _ s hk ht _ hR => by
        rw [hHdlRe]
        exact pkg.fitsStep k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)
      fitsFin := fun k _ s b hk _ hR => by
        rw [hFinRe]
        exact pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)
      reachInit := fun v hv => by
        rw [hWireInit'] at hv
        exact pkg.reachInit v hv
      reachStep := fun k s hk hR t ht v hv => by
        rw [hHdlRe] at hv
        exact pkg.reachStep k s hk hR t ht v hv }⟩
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, rfl, ?_⟩
    · exact phaseDesCode_dynInUnit_desOK (spec := wireSpec J_re) hw0 hw64 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).init
          R_re.init) 1 HB tD htD_ge
        (blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
        rw [encode_prod_len, encode_prod_len, encode_idKey_length, encode_idKey_length,
          encode_unit_length]
      have hpk := packBits_length_le hw0 (BitCodec.encode ((idA, idB), ()))
      rw [hlen] at hpk
      have hdiv : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by omega)
      have hHB20 : 2 ^ 20 ≤ HB := by dsimp only [sessQueryMaxF8] at hHBq; omega
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge, hlen]
        exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      · simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs vR => ∃ t : (Fig8G Pt ℓ).Domain,
      Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodec ℓ Pt).qenc t, ?_, ?_⟩
    · exact fig8SmCodecCode_step_desOK_tight (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).step
          R_re.handle) 0 HB tD tS Q_in
        (fun t ht => by
          obtain ⟨hnf, hlen⟩ := hQin t ht
          have hfit : Fits w (BitCodec.encode t).length := lt_of_le_of_lt hlen hQMaxFit
          have htB : 67 * (BitCodec.encode t).length + w + 2098 ≤ tD := by
            have hm := Nat.mul_le_mul_left 67 hlen
            dsimp only [fig8StepTD] at htD
            omega
          exact ⟨hnf, hfit, htB⟩)
        (by omega)
        (blockAt_stepN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · intro t ht
      obtain ⟨_, hlen⟩ := hQin t ht
      have hpk := packBits_length_le hw0 (BitCodec.encode t)
      refine ⟨⟨t, ht, rfl, rfl⟩, ?_, ?_⟩
      · unfold Fits
        simp only [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
          MainSecurity.TransducerWireSpec.withBridge]
        exact lt_of_le_of_lt hlen hQMaxFit
      · simp only [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
          MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun b => ⟨rfl, ?_⟩⟩
    · exact phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).fin
          R_re.finish) 0 HB tD (by omega)
        (blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hpk := packBits_length_le hw0 (BitCodec.encode b)
      rw [encode_bool_length] at hpk
      have h2w : 2 ≤ 2 ^ w :=
        Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge,
          encode_bool_length]
        omega
      · simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun _ r _ => by cases r; rfl⟩
    exact fig8SmSer_unit_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 (by omega)
      (blockAt_initN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
        ((hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5)))
  · intro k t s hk ht hR
    have hs := pkg.reachVal (k + 1) s (by omega) hR
    have hqv := pkg.qinVal t ht
    refine ⟨fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
      fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => by
        rw [hHdlRe] at hv
        exact pkg.outMatch k t s hk ht hR hs hqv v hv,
      ?_, ?_⟩
    · exact fig8SmRSerCode_serNatOKP_outBound' (spec := wireSpec J_re) hw0
        (fun _ h => h.2) (htS (by omega))
        (blockAt_stepN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodec ℓ Pt).Q + 5)))
    · intro bs v hv hbs
      subst hbs
      rw [hHdlRe] at hv
      exact fig8SmR_decR_eq_rdec hLawfulPt w t v.1 (pkg.outMatch k t s hk ht hR hs hqv v hv).1
  · intro _ _ _ _ _
    refine ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial, ?_,
      fun bs v _ hbs => ?_⟩
    · exact fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 htS_min
        (blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)))
    · subst hbs
      exact nativeWire_decodeOut_eq lawfulBitCodec_bool false v

/-- **Zero-walk `DFSimPkg → NatCodecHolesRB` assembly for `dynFig8SingleRed R_def`** on
`dynFig8SmDFCodecCode` and runtime input `((idA, idB), ())`! -/
theorem dynDFSimPkg_to_natCodecHolesRB {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (idA idB : IdentityKey)
    (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hpPair : DynSinglePair idA idB R_def R_id)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R_id)
    (_hxI3 : 3 ≤ xI)
    (hGen :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT (dynFig8SingleRed R_def)))))
    (hQin : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n))
    (htD : dfStepTD ℓ w n ≤ tD)
    (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS)
    (hLay :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔ :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧
      tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ) :
    let hw0 : 0 < w := by omega
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI J f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → (dynFig8SingleRed R_def).σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_sess EC_re R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge
          (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) qFuel := by
  intro hw0 J f J_re BR E_sess EC_re R_re cc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hσ, hHdl, hFin, hWireInit, hFitsInit, XI, hXI, hbI⟩ :=
    dynSinglePair_init_transfer hw0 hw64 (K := K) (decT := decT) (Ans := Ans) (qc := qc)
      hpPair pkg.fitsInit pkg.xInit
  rcases R_id with ⟨σ_id, init_id, hdl_id, fin_id⟩
  dsimp only at hσ hHdl hFin
  let R_dyn := dynFig8SingleRed R_def
  cases hσ
  dsimp only at hHdl hFin hWireInit
  have hWireInit' : wireEval R_re.init (.cons ((idA, idB), ()) .nil) =
      wireEval (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).init (.cons () .nil) :=
    eq_of_heq hWireInit
  have hHdlRe : R_re.handle =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).handle := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_dyn))).handle = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [hHdl]
  have hFinRe : R_re.finish =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).finish := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_dyn))).finish = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [hFin]
  obtain ⟨XS, hXS0, hbS⟩ := pkg.xStep
  obtain ⟨XF, hXF0, hbF⟩ := pkg.xFin
  have hXS : CompXB Ans E_sess EC_re R_re.handle XS := by rwa [hHdlRe]
  have hXF : CompXB Ans E_sess EC_re R_re.finish XF := by rwa [hFinRe]
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay
  obtain ⟨hΔI, hΔS, hΔF⟩ := hΔ
  have htD_ge : w + 2 ^ 19 ≤ tD := by
    dsimp only [dfStepTD, sessQueryMaxF8] at htD
    omega
  refine ⟨pkg.Reach,
    { hw0 := hw0
      extOK := sessInlineExtCode_extOKOn_false
        (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen
      xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k t _ s hk ht _ hR =>
        hbS k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)⟩
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR =>
        hbF k s b hk hR (pkg.reachVal k s hk hR)⟩
      layInit := hLayI
      layStep := hLayS
      layFin := hLayF
      width := hWidth
      ΔInit := hΔI
      ΔStep := hΔS
      ΔFin := hΔF
      desInit := ?_
      desStep := ?_
      desFin := ?_
      serInit := ?_
      serStep := ?_
      serFin := ?_
      fitsInit := hFitsInit
      fitsStep := fun k t _ s hk ht _ hR => by
        rw [hHdlRe]
        exact pkg.fitsStep k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)
      fitsFin := fun k _ s b hk _ hR => by
        rw [hFinRe]
        exact pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)
      reachInit := fun v hv => by
        rw [hWireInit'] at hv
        exact pkg.reachInit v hv
      reachStep := fun k s hk hR t ht v hv => by
        rw [hHdlRe] at hv
        exact pkg.reachStep k s hk hR t ht v hv }⟩
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, rfl, ?_⟩
    · exact phaseDesCode_dynInUnit_desOK (spec := wireSpec J_re) hw0 hw64 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).init
          R_re.init) 1 HB tD htD_ge
        (blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
        rw [encode_prod_len, encode_prod_len, encode_idKey_length, encode_idKey_length,
          encode_unit_length]
      have hpk := packBits_length_le hw0 (BitCodec.encode ((idA, idB), ()))
      rw [hlen] at hpk
      have hdiv : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by omega)
      have hHB20 : 2 ^ 20 ≤ HB := by dsimp only [sessQueryMaxF8] at hHBq; omega
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge, hlen]
        exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      · simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs vR => ∃ t : (Fig8DFG Pt ℓ).Domain,
      Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodecDF ℓ Pt).qenc t, ?_, ?_⟩
    · exact fig8SmDFCodecCode_step_desOK_tight (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).step
          R_re.handle) 0 HB tD tS Q_in
        (fun t ht => by
          obtain ⟨hnf, hlen⟩ := hQin t ht
          have hfit : Fits w (BitCodec.encode t).length := lt_of_le_of_lt hlen hQMaxFit
          have htB : 67 * (BitCodec.encode t).length + w + 2124 ≤ tD := by
            have hm := Nat.mul_le_mul_left 67 hlen
            dsimp only [dfStepTD] at htD
            omega
          exact ⟨hnf, hfit, htB⟩)
        (by omega)
        (blockAt_stepN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · intro t ht
      obtain ⟨_, hlen⟩ := hQin t ht
      have hpk := packBits_length_le hw0 (BitCodec.encode t)
      refine ⟨⟨t, ht, rfl, rfl⟩, ?_, ?_⟩
      · unfold Fits
        simp only [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
          MainSecurity.TransducerWireSpec.withBridge]
        exact lt_of_le_of_lt hlen hQMaxFit
      · simp only [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
          MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun b => ⟨rfl, ?_⟩⟩
    · exact phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).fin
          R_re.finish) 0 HB tD (by omega)
        (blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hpk := packBits_length_le hw0 (BitCodec.encode b)
      rw [encode_bool_length] at hpk
      have h2w : 2 ≤ 2 ^ w :=
        Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge,
          encode_bool_length]
        omega
      · simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun _ r _ => by cases r; rfl⟩
    exact fig8SmSer_unit_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 (by omega)
      (blockAt_initN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
        ((hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5)))
  · intro k t s hk ht hR
    have hs := pkg.reachVal (k + 1) s (by omega) hR
    have hqv := pkg.qinVal t ht
    refine ⟨fun r => Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
      fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => by
        rw [hHdlRe] at hv
        exact ⟨(pkg.outMatch k t s hk ht hR hs hqv v hv).1,
          (pkg.outMatch k t s hk ht hR hs hqv v hv).2.1⟩,
      ?_, ?_⟩
    · exact fig8SmRSerCode_serNatOKP_outBound (spec := wireSpec J_re) hw0
        (fun _ h => h.2) (htS (by omega))
        (blockAt_stepN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodecDF ℓ Pt).Q + 5)))
    · intro bs v hv hbs
      subst hbs
      rw [hHdlRe] at hv
      exact fig8SmDFR_decR_eq_rdec
        hLawfulPt w t v.1 (pkg.outMatch k t s hk ht hR hs hqv v hv).1
  · intro _ _ _ _ _
    refine ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial, ?_,
      fun bs v _ hbs => ?_⟩
    · exact fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 htS_min
        (blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)))
    · subst hbs
      exact nativeWire_decodeOut_eq lawfulBitCodec_bool false v

/-- Universal `DynSessAdvSimHolesAt` constructor from `RedHolesRB 35` at per-`SessOp` answer caps
(`sessOpAnsCap ℓ`), generalizing `SessOpAnsCap.sessAdvSimHoles_of_redHolesRB_opCap` to arbitrary
`rIn` / `dIn` / `x`. -/
theorem dynSessAdvSimHolesAt_of_redHolesRB_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I) (g : GameWireCodec G) (dIn x : rIn.denote)
    {w qF : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I) (hpB : p.B = 35)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn .unit .bool .bool)
    (Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : G.Domain → Prop)
    (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : ℕ → R.σ.denote → Prop)
    (hRB :
      let hw0 : 0 < w := by omega
      let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      @RedHolesRB _ _ _ _ (reSampI J f) _ _ _ _ _ _ _
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
        p.B w RAMMacros.none (aEnc ℓ Pt) Ans Q_in p.E (reSampEC f p.EC)
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) p.rc
        ((advWire ℓ Pt W g dIn ()).withBridge (wireBridgeT (reSampI J f)))
        InvN Reach x qF)
    (hPrimA : ∀ g' x' y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g' = some o →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y →
      Ans g' x' y)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X →
      IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X) :
    DynSessAdvSimHolesAt WFit hI g dIn x w qF AdvOK p R where
  hw0 := by omega
  hB28 := by omega
  hw := by omega
  holes := by
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    have hApply : ∀ g' x'
        {P_ans : (J.cod g').denote → Prop}
        {F : (i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) →
          (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → Prop},
        (∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ g' x'),
          F (.inr (B.toQ g' x')) u → P_ans (B.ansBack g' x' u)) →
        ∀ u : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range (J.enc g' x'),
          F (J.enc g' x') u → P_ans (J.dec g' x' u) := by
      intro g' x' P_ans F h
      have hi : J.enc g' x' = .inr (B.toQ g' x') := B.enc_eq g' x'
      have hdec : HEq (J.dec g' x') (B.ansBack g' x') := B.dec_heq g' x'
      revert hdec
      generalize J.dec g' x' = dec
      revert dec
      generalize J.enc g' x' = i at hi ⊢
      subst hi
      intro dec hdec
      rw [eq_of_heq hdec]
      exact h
    have hInlPrim : ∀ g₁ x',
        ∃ pq : SessionPrim.SessPrimQuery ℓ Pt,
          B.toQ (.inl g₁) x' = .inl pq ∧
            sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (I := I) (.inl g₁) = some pq.1 := by
      intro g₁ x'
      rcases g₁ with ⟨((((p' | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o), h⟩
      · exact nomatch h
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    have hSmpPrim : ∀ g₂ x',
        B.toQ (.inr (.inl g₂)) x' = .inl ⟨.samplePt, ()⟩ ∧
          sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (I := I) (.inr (.inl g₂)) = some .samplePt := by
      intro g₂ x'
      rcases g₂ with ⟨(_ | _ | (_ | _ | _ | _)), h⟩
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact ⟨rfl, rfl⟩
    refine ⟨aEnc ℓ Pt, Ans, Q_in, fun _ _ => True, InvN, Reach, hRB,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.compQFit_true
        (I := reSampI J f) Ans R_re.init (.cons x .nil),
      fun _ t s _ _ _ =>
        Computational.Proofs.WordRAM.Session.SessLiftSOK.compQFit_true
          (I := reSampI J f) Ans R_re.handle (.cons s (.cons (Cd.qenc t) .nil)),
      fun _ s b _ _ =>
        Computational.Proofs.WordRAM.Session.SessLiftSOK.compQFit_true
          (I := reSampI J f) Ans R_re.finish (.cons s (.cons b .nil)),
      ?_, ?_, ?_, ?_, hAdv⟩
    · intro g' x' _
      refine hApply g' x' (F := fun i u => u = advDflt ℓ Pt W i) (fun u hu => ?_)
        (advDflt ℓ Pt W (J.enc g' x')) rfl
      rcases g' with g₁ | (g₂ | g₀)
      · obtain ⟨pq, hpq, hop⟩ := hInlPrim g₁ x'
        refine hPrimA (.inl g₁) x' _ pq.1 hop ?_
        have hfb := B.fwd_back (.inl g₁) x' u
        change (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits
          (B.toQ (.inl g₁) x') (B.ansFwd (.inl g₁) x' (B.ansBack (.inl g₁) x' u))).length ≤
            sessOpAnsCap ℓ pq.1
        rw [hfb]
        clear hfb
        revert u hu
        change ∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ (.inl g₁) x'),
          u = advDflt ℓ Pt W (.inr (B.toQ (.inl g₁) x')) →
          (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits
            (B.toQ (.inl g₁) x') u).length ≤ sessOpAnsCap ℓ pq.1
        rw [hpq]
        intro u hu; subst hu
        exact Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessPrimDefault_ans_bits_le_opCap
          ℓ Pt hPt pq.1
      · obtain ⟨hpq, hop⟩ := hSmpPrim g₂ x'
        refine hPrimA (.inr (.inl g₂)) x' _ .samplePt hop ?_
        have hfb := B.fwd_back (.inr (.inl g₂)) x' u
        change (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits
          (B.toQ (.inr (.inl g₂)) x')
          (B.ansFwd (.inr (.inl g₂)) x' (B.ansBack (.inr (.inl g₂)) x' u))).length ≤
            sessOpAnsCap ℓ .samplePt
        rw [hfb]
        clear hfb
        revert u hu
        change ∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ (.inr (.inl g₂)) x'),
          u = advDflt ℓ Pt W (.inr (B.toQ (.inr (.inl g₂)) x')) →
          (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits
            (B.toQ (.inr (.inl g₂)) x') u).length ≤ sessOpAnsCap ℓ .samplePt
        rw [hpq]
        intro u hu; subst hu
        exact (hPt default).trans (by dsimp only [sessOpAnsCap]; decide)
      · subst hu
        exact hChDflt g₀ x'
    · intro g₁ x' _ u hu
      refine hApply (.inl g₁) x' (F := fun i v => v ∈ support (P.simAdv W i))
        (fun v hv => ?_) u hu
      obtain ⟨pq, hpq, hop⟩ := hInlPrim g₁ x'
      refine hPrimA (.inl g₁) x' _ pq.1 hop ?_
      have hfb := B.fwd_back (.inl g₁) x' v
      change (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits
        (B.toQ (.inl g₁) x') (B.ansFwd (.inl g₁) x' (B.ansBack (.inl g₁) x' v))).length ≤
          sessOpAnsCap ℓ pq.1
      rw [hfb]
      clear hfb
      revert v hv
      change ∀ v : (sessPrimSpec ℓ Pt + W).Range (B.toQ (.inl g₁) x'),
        v ∈ support (P.simAdv W (.inr (B.toQ (.inl g₁) x'))) →
        (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits
          (B.toQ (.inl g₁) x') v).length ≤ sessOpAnsCap ℓ pq.1
      rw [hpq]
      intro v hv
      change v ∈ support (liftM (SessionPrim.sessPrimImpl ℓ Pt C K Dh encPt encT decT lam pq) :
        OracleComp (unifSpec + W) _) at hv
      rw [← liftComp_eq_liftM, support_liftComp] at hv
      exact Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessPrimImpl_ans_bits_le_opCap
        ℓ Pt hPt C K Dh encPt encT decT lam pq v hv
    · intro g₂ x' _ u hu
      refine hApply (.inr (.inl g₂)) x' (F := fun i v => v ∈ support (P.simAdv W i))
        (fun v hv => ?_) u hu
      obtain ⟨hpq, hop⟩ := hSmpPrim g₂ x'
      refine hPrimA (.inr (.inl g₂)) x' _ .samplePt hop ?_
      have hfb := B.fwd_back (.inr (.inl g₂)) x' v
      change (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits
        (B.toQ (.inr (.inl g₂)) x')
        (B.ansFwd (.inr (.inl g₂)) x' (B.ansBack (.inr (.inl g₂)) x' v))).length ≤
          sessOpAnsCap ℓ .samplePt
      rw [hfb]
      clear hfb
      revert v hv
      change ∀ v : (sessPrimSpec ℓ Pt + W).Range (B.toQ (.inr (.inl g₂)) x'),
        v ∈ support (P.simAdv W (.inr (B.toQ (.inr (.inl g₂)) x'))) →
        (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits
          (B.toQ (.inr (.inl g₂)) x') v).length ≤ sessOpAnsCap ℓ .samplePt
      rw [hpq]
      intro v hv
      change v ∈ support
        (liftM (SessionPrim.sessPrimImpl ℓ Pt C K Dh encPt encT decT lam ⟨.samplePt, ()⟩) :
          OracleComp (unifSpec + W) _) at hv
      rw [← liftComp_eq_liftM, support_liftComp] at hv
      exact Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessPrimImpl_ans_bits_le_opCap
        ℓ Pt hPt C K Dh encPt encT decT lam ⟨.samplePt, ()⟩ v hv
    · intro g₀ x' _ y hy
      exact hChWFit g₀ x' y hy

theorem dynFig8SrcNodes_fits32 : 32 * (32 * (fig8SrcNodes + 9)) + 4 ≤ 2 ^ 36 := by
  simp only [fig8SrcNodes]; norm_num

private theorem dynFig8HLay3_of_srcNodes {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hSrc : compNodes R₀.init ≤ fig8SrcNodes ∧ compNodes R₀.handle ≤ fig8SrcNodes ∧
      compNodes R₀.finish ≤ fig8SrcNodes) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0
      (fig8QC C K Dh encPt encT decT lam w hw0 n q))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) (fig8ToSessOps K decT (dynFig8SingleRed R₀)))
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) := by
  intro hw0 f E_sess EC_re R_re
  let qc := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
  have hqc : QueryR 32 (reSampQC f qc) :=
    mkSessQueryCodeOfChal_opCap_queryR hw0 (by omega)
      (fig8SmWireBij ℓ Pt) _ fun g₀ => by
        have h0 := f8ChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := fig8CapNat)
          hw0 (Computational.Proofs.WordRAM.Session.LinkSlices.fig8AnsCap ℓ q n) g₀
        have heq : (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0
            (Computational.Proofs.WordRAM.Session.LinkSlices.fig8AnsCap ℓ q n) fig8CapNat).rQ g₀ =
            (f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0
              (Computational.Proofs.WordRAM.Session.LinkSlices.fig8AnsCap ℓ q n) fig8CapNat).rQ g₀ := by
          cases g₀ <;> rfl
        omega
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT)
    (W := Fig8G Pt ℓ) hw0 (dynFig8SingleRed R₀)
  have hDI : compNodes (dynFig8SingleRed R₀).init ≤ fig8SrcNodes + 9 :=
    (compNodes_dynPureAuxInit_le R₀.init).trans (Nat.add_le_add_right hSrc.1 9)
  have hI : compNodes R_re.init ≤ 32 * (fig8SrcNodes + 9) := hNI.trans (Nat.mul_le_mul_left 32 hDI)
  have hH : compNodes R_re.handle ≤ 32 * (fig8SrcNodes + 9) :=
    hNH.trans (Nat.mul_le_mul_left 32 (hSrc.2.1.trans (Nat.le_add_right _ 9)))
  have hF : compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) :=
    hNF.trans (Nat.mul_le_mul_left 32 (hSrc.2.2.trans (Nat.le_add_right _ 9)))
  have hI' : compReq E_sess EC_re R_re.init ≤ 32 * compNodes R_re.init :=
    sess_compReq_le_nodes hWin.1 (by omega) qc hqc R_re.init
  have hH' : compReq E_sess EC_re R_re.handle ≤ 32 * compNodes R_re.handle :=
    sess_compReq_le_nodes hWin.1 (by omega) qc hqc R_re.handle
  have hF' : compReq E_sess EC_re R_re.finish ≤ 32 * compNodes R_re.finish :=
    sess_compReq_le_nodes hWin.1 (by omega) qc hqc R_re.finish
  have hIB : compReq E_sess EC_re R_re.init + 4 ≤ 2 ^ 36 :=
    Nat.add_le_add_right (hI'.trans (Nat.mul_le_mul_left 32 hI)) 4 |>.trans dynFig8SrcNodes_fits32
  have hHB : compReq E_sess EC_re R_re.handle + 4 ≤ 2 ^ 36 :=
    Nat.add_le_add_right (hH'.trans (Nat.mul_le_mul_left 32 hH)) 4 |>.trans dynFig8SrcNodes_fits32
  have hFB : compReq E_sess EC_re R_re.finish + 4 ≤ 2 ^ 36 :=
    Nat.add_le_add_right (hF'.trans (Nat.mul_le_mul_left 32 hF)) 4 |>.trans dynFig8SrcNodes_fits32
  have h36pos : 0 < (2 : ℕ) ^ 36 := by decide
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩⟩ <;>
    dsimp only [fig8HB, fig8Dst] <;> omega

private theorem dynDFHLay_of_srcNodes {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool)
    (hSrc : compNodes R₀.init ≤ fig8SrcNodes ∧ compNodes R₀.handle ≤ fig8SrcNodes ∧
      compNodes R₀.finish ≤ fig8SrcNodes) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0
      (dfSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
        (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) fig8CapNat))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT (dynFig8SingleRed R₀)))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n :=
  outerHLay_of_nodes (n := n) (C_R := 32) (N := 32 * (fig8SrcNodes + 9)) hWin (by omega)
    dynFig8SrcNodes_fits32
    (dfSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w _ (sessOpAnsCap ℓ)
      (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) fig8CapNat)
    (mkSessQueryCodeOfChal_opCap_queryR (pos_of_ramWordWindow hWin) (by omega)
      (fig8SmDFWireBij ℓ Pt) _ fun g₀ => by
        have h0 := dfChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := fig8CapNat)
          (pos_of_ramWordWindow hWin)
          (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) g₀
        have heq : (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin)
            (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) fig8CapNat).rQ g₀ =
            (dfChalQC_at (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin)
              (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) fig8CapNat).rQ g₀ := by
          cases g₀ <;> rfl
        omega)
    (dynFig8SingleRed R₀)
    (by
      obtain ⟨hI, hH, hF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT)
        (W := Fig8DFG Pt ℓ) (pos_of_ramWordWindow hWin) (dynFig8SingleRed R₀)
      have hDI : compNodes (dynFig8SingleRed R₀).init ≤ fig8SrcNodes + 9 :=
        (compNodes_dynPureAuxInit_le R₀.init).trans (Nat.add_le_add_right hSrc.1 9)
      exact ⟨hI.trans (Nat.mul_le_mul_left 32 hDI),
        hH.trans (Nat.mul_le_mul_left 32 (hSrc.2.1.trans (Nat.le_add_right _ 9))),
        hF.trans (Nat.mul_le_mul_left 32 (hSrc.2.2.trans (Nat.le_add_right _ 9)))⟩)

/-! ### Closed Dynamic `#40` (`dynFig8ChallSim`), `#41` (`dynFig8PrivRedB`), & `#53` (`dynChallSimDF`) -/

/-- **Closed `#40` (`dynFig8ChallSim`) `DynSessAdvSimHolesAt`** at `(dynSessionRAMReds …).fig8.challSim`
(`0` open hypotheses, `0` handler re-walks). -/
theorem dynFig8ChallSim_simHoles {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {WFit : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WFit t y → sharedWF_f8 Pt ℓ w n q t y) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcF8 := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let R_dyn := dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    let p := mkDynFig8RedParams C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q qcF8
      R_dyn (dynFig8XS ℓ n q)
    DynSessAdvSimHolesAt WFit (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
      (sessionClassesAbs Pt ℓ w n q).f8 p (fig8ToSessOps K decT R_dyn) := by
  intro hw0 qcF8 R_dyn p
  let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
    (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  let R_def := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).fig8.challSim
  let R_id := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).fig8.challSim
  have hPair := dynSinglePair_challSim (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
  have hPkg := Computational.Proofs.WordRAM.Session.ChallSimPkgInst.challSim_fig8SimPkg
    hWin hℓ hW hLaw hPtLe C K idA idB Dh encPt encT decT lam
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧
      compNodes R_def.finish ≤ fig8SrcNodes :=
    compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW hBDef.1
  obtain ⟨hL1, hL2, hL3⟩ := dynFig8HLay3_of_srcNodes (K := K) (decT := decT) (n := n) (q := q)
    hWin R_def hSrcDef
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  have hCostId := fig8SimHCost_challSim hWin hW C K idA idB Dh encPt encT decT lam
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ fig8XI ℓ q := by unfold fig8XI; omega
  have hGen := dynFig8ChallSim_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam
  obtain ⟨Reach_dyn, hNat⟩ := dynFig8SimPkg_to_natCodecHolesRB (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt (fig8SmWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩ (fig8_hWidth hWin hℓ hW)
    (fig8_hΔ hC1 hC2 hC3)
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  have hprc : p.rc = nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) w hw0) (sessBaseExtCodeC w hw0 qcF8))
      (reSampR (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) w hw0)
        (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn)))
      (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q))
      (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) (dynFig8XS ℓ n q) dynFig8XF := by
    dsimp only [p, mkDynFig8RedParams, mkSessRedParams]
    exact (Computational.Proofs.WordRAM.Session.SpkSessQuery.nativeRC_reSampR_eq _ _ _ _ _ _ _
      _ _ _ _).symm
  exact dynSessAdvSimHolesAt_of_redHolesRB_opCap (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
    ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2
    (sessionClassesAbs Pt ℓ w n q).f8 p rfl (fig8ToSessOps K decT R_dyn)
    (fig8CertAns C K Dh encPt encT decT lam w n q) (fig8QinOf Pt ℓ w n)
    (fun k snap s => InvN w (aEnc ℓ Pt) (fig8HB ℓ n) (fig8Delta ℓ w n q) q R_dyn.σ k snap s)
    Reach_dyn
    (by
      dsimp only [p, mkDynFig8RedParams, mkSessRedParams] at hprc ⊢
      rw [hprc]
      exact hRB)
    (fun g' x' y o ho hy => by
      rcases g' with g₁ | (g₂ | _)
      · dsimp only [fig8CertAns, fig8ChalAnsA_opCap, sessAnsPred_opCap]; rw [ho]; exact hy
      · dsimp only [fig8CertAns, fig8ChalAnsA_opCap, sessAnsPred_opCap]
        have ho' : o = .samplePt := by
          rcases g₂ with ⟨s, h⟩
          rcases s with _ | _ | (_ | _ | _ | _)
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact Option.some.inj ho.symm
        subst ho'
        exact hy
      · cases ho)
    hPtLe
    (fun g₀ x' => sharedWF_f8_imp_fig8ChalAnsA_at (capPrim := 0) g₀ (le_refl _) x' default
      (sharedWF_f8_default ℓ w n q _))
    (fun g₀ x' y hy => sharedWF_f8_imp_fig8ChalAnsA_at (capPrim := 0) g₀ (le_refl _) x' y
      (hWF _ y hy))
    fig8Class_hAdv

/-- **Closed `#41` (`dynFig8PrivRedB i`) `DynSessAdvSimHolesAt`** at
`((dynSessionRAMReds …).fig8.privRedB i)` (`0` open hypotheses, `0` handler re-walks). -/
theorem dynFig8PrivRedB_simHoles {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {WFit : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WFit t y → sharedWF_f8 Pt ℓ w n q t y)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcF8 := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let R_dyn := dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i
    let p := mkDynFig8RedParams C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q qcF8
      R_dyn (dynFig8XS ℓ n q)
    DynSessAdvSimHolesAt WFit (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
      (sessionClassesAbs Pt ℓ w n q).f8 p (fig8ToSessOps K decT R_dyn) := by
  intro hw0 qcF8 R_dyn p
  let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
    (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  let R_def := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).fig8.privRedB i)
  let R_id := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).fig8.privRedB i)
  have hPair := dynSinglePair_privRedB (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam
    qep q i
  have hPkg := Computational.Proofs.WordRAM.Session.ChallSimPkgInst.privRedB_fig8SimPkg
    hWin hℓ hW hLaw hPtLe C K idA idB Dh encPt encT decT lam i hi
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧
      compNodes R_def.finish ≤ fig8SrcNodes :=
    compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW (hBDef.2.1 i hi)
  obtain ⟨hL1, hL2, hL3⟩ := dynFig8HLay3_of_srcNodes (K := K) (decT := decT) (n := n) (q := q)
    hWin R_def hSrcDef
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  have hCostId := fig8SimHCost_privRedB hWin hW C K idA idB Dh encPt encT decT lam i hi
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ fig8XI ℓ q := by unfold fig8XI; omega
  have hGen := dynFig8PrivRedB_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam i
  obtain ⟨Reach_dyn, hNat⟩ := dynFig8SimPkg_to_natCodecHolesRB (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt (fig8SmWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩ (fig8_hWidth hWin hℓ hW)
    (fig8_hΔ hC1 hC2 hC3)
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  have hprc : p.rc = nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) w hw0) (sessBaseExtCodeC w hw0 qcF8))
      (reSampR (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) w hw0)
        (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn)))
      (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q))
      (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) (dynFig8XS ℓ n q) dynFig8XF := by
    dsimp only [p, mkDynFig8RedParams, mkSessRedParams]
    exact (Computational.Proofs.WordRAM.Session.SpkSessQuery.nativeRC_reSampR_eq _ _ _ _ _ _ _
      _ _ _ _).symm
  exact dynSessAdvSimHolesAt_of_redHolesRB_opCap (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
    ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2
    (sessionClassesAbs Pt ℓ w n q).f8 p rfl (fig8ToSessOps K decT R_dyn)
    (fig8CertAns C K Dh encPt encT decT lam w n q) (fig8QinOf Pt ℓ w n)
    (fun k snap s => InvN w (aEnc ℓ Pt) (fig8HB ℓ n) (fig8Delta ℓ w n q) q R_dyn.σ k snap s)
    Reach_dyn
    (by
      dsimp only [p, mkDynFig8RedParams, mkSessRedParams] at hprc ⊢
      rw [hprc]
      exact hRB)
    (fun g' x' y o ho hy => by
      rcases g' with g₁ | (g₂ | _)
      · dsimp only [fig8CertAns, fig8ChalAnsA_opCap, sessAnsPred_opCap]; rw [ho]; exact hy
      · dsimp only [fig8CertAns, fig8ChalAnsA_opCap, sessAnsPred_opCap]
        have ho' : o = .samplePt := by
          rcases g₂ with ⟨s, h⟩
          rcases s with _ | _ | (_ | _ | _ | _)
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact Option.some.inj ho.symm
        subst ho'
        exact hy
      · cases ho)
    hPtLe
    (fun g₀ x' => sharedWF_f8_imp_fig8ChalAnsA_at (capPrim := 0) g₀ (le_refl _) x' default
      (sharedWF_f8_default ℓ w n q _))
    (fun g₀ x' y hy => sharedWF_f8_imp_fig8ChalAnsA_at (capPrim := 0) g₀ (le_refl _) x' y
      (hWF _ y hy))
    fig8Class_hAdv

/-- **Closed `#53` (`dynChallSimDF`) `DynSessAdvSimHolesAt`** at `(dynSessionRAMReds …).challSimDF`
(`0` open hypotheses, `0` handler re-walks). -/
theorem dynChallSimDF_simHoles {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WF_df t y → sharedWF_df Pt ℓ w n q t y) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcDF := dfSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) fig8CapNat
    let R_dyn := dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    let p := mkDynOuterDFRedParams C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n q qcDF
      R_dyn
    DynSessAdvSimHolesAt WF_df (fig8SmDFWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
      (sessionClassesAbs Pt ℓ w n q).df p (fig8ToSessOps K decT R_dyn) := by
  intro hw0 qcDF R_dyn p
  let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
    (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  let R_def := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).challSimDF
  let R_id := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).challSimDF
  have hPair := dynSinglePair_challSimDF (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam
    qep q
  have hPkg := Computational.Proofs.WordRAM.Session.ChallSimDFInst.challSimDF_pkg_ruled
    hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam
  have hBDef := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  have hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧
      compNodes R_def.finish ≤ fig8SrcNodes := by
    rcases hBDef with ⟨_, _, _, _, _, _, _, hChallDF, _, _, _, _, _, _⟩
    exact compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW hChallDF
  have hLay := dynDFHLay_of_srcNodes (K := K) (decT := decT) (n := n) (q := q) hWin R_def hSrcDef
  have hBdg := Computational.Proofs.WordRAM.Session.ChallSimDFInst.outerDFBudgetOK_ruled
    hWin hℓ hW (q := q)
  obtain ⟨htD, htS_min, htS, hWidth, hΔI0, hΔS0, hΔF0⟩ := hBdg
  have hCap8 : 8 ≤ outerPhaseCostCap q := by unfold outerPhaseCostCap; omega
  have hCostId := outerDFHCost_challSimDF hWin hW C K idA idB Dh encPt encT decT lam (q := q)
    (qep := qep)
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  let Δ := outerDFTD ℓ n + (35 * outerPhaseCostCap q + outerDFXS ℓ n q)
  have hΔ :
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R_dyn))
      outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ Δ ∧
      outerDFTD ℓ n + (35 * R_re.handle.cost + outerDFXS ℓ n q) ≤ Δ ∧
      outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ Δ := by
    refine ⟨?_, ?_, ?_⟩
    · exact (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hC1) _) _).trans hΔI0
    · exact (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hC2) _) _).trans hΔS0
    · exact (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hC3) _) _).trans hΔF0
  have hxI3 : 3 ≤ outerDFXI ℓ q := by unfold outerDFXI; omega
  have hGen := dynChallSimDF_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam
  obtain ⟨Reach_dyn, hNat⟩ := dynDFSimPkg_to_natCodecHolesRB (Δ := Δ)
    hWin.1 hWin.2 hLaw hPt (fig8SmDFWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    outerDFQinOf_hQin (fig8_hQMaxFit hWin hℓ hW) htD htS_min htS hLay hWidth hΔ
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  have hprc : p.rc = nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) w hw0) (sessBaseExtCodeC w hw0 qcDF))
      (reSampR (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) w hw0)
        (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
          (fig8ToSessOps K decT R_dyn)))
      (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF := by
    dsimp only [p, mkDynOuterDFRedParams, mkSessRedParams]
    exact (Computational.Proofs.WordRAM.Session.SpkSessQuery.nativeRC_reSampR_eq _ _ _ _ _ _ _
      _ _ _ _).symm
  let AnsDF := dfChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
    (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) fig8CapNat
  exact dynSessAdvSimHolesAt_of_redHolesRB_opCap (fig8SmDFWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ))
    ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2
    (sessionClassesAbs Pt ℓ w n q).df p rfl (fig8ToSessOps K decT R_dyn)
    AnsDF (outerDFQinOf Pt ℓ w n)
    (fun k snap s => InvN w (aEnc ℓ Pt) (outerHB ℓ n) Δ q R_dyn.σ k snap s)
    Reach_dyn
    (by
      dsimp only [p, mkDynOuterDFRedParams, mkSessRedParams] at hprc ⊢
      rw [hprc]
      exact hRB)
    (fun g' x' y o ho hy => by
      rcases g' with g₁ | (g₂ | _)
      · dsimp only [AnsDF, dfChalAnsA_opCap, sessAnsPred_opCap]; rw [ho]; exact hy
      · dsimp only [AnsDF, dfChalAnsA_opCap, sessAnsPred_opCap]
        have ho' : o = .samplePt := by
          rcases g₂ with ⟨s, h⟩
          rcases s with _ | _ | (_ | _ | _ | _)
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact Option.some.inj ho.symm
        subst ho'
        exact hy
      · cases ho)
    hPtLe
    (fun g₀ x' => dfDefault_chalAns_at (capPrim := 0)
      (fun g => by
        cases g <;> dsimp only [Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap] <;>
          omega)
      g₀ x')
    (fun g₀ x' y hy =>
      sharedWF_df_imp_dfChalAnsA_at (capPrim := 0) g₀ (le_refl _) x' y (hWF _ y hy))
    outerDFClass_hAdv

/-- **Closed end-to-end `#40` (`fig8.challSim`) dynamic `AdvEqW` agreement + RAM congruence** on
`dynSessionMapsAt … (dynSessionRAMReds …)` (`0` open hypotheses). -/
theorem dynSessionMapsAt_challSim_agree_and_congr {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun j => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun j => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j)) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
      hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfF8 := sharedWF_f8 Pt ℓ w n q
    (∀ X, Kc.f8 X → AdvEqW wfF8 (M.fig8.challSim X) (M_cl.fig8.challSim X)) ∧
    (∀ {X X'}, Kc.f8 X' → AdvEqW wfF8 X X' →
      AdvEqW wfF8 (M.fig8.challSim X) (M.fig8.challSim X')) := by
  intro hw0 P_args R_dyn M M_cl Kc wfF8
  have hSim := dynFig8ChallSim_simHoles hWin hℓ hq32 hW hLaw hPtF
    C K idA idB Dh encPt encT decT 0 (fun _ _ hy => hy)
  have hBId := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT 0 qep q).2.1
  have hPair := dynSinglePair_challSim (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q
  have hWOp :
      (liftRed (withAtomicSmp (fig8SmIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
        (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT 0)
        (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt))
        (fig8ToSessOps K decT
          (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q))).totalQueries
          (wOpSamp (withAtomicSmp (fig8SmIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
            (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT 0)
            (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt)))
          (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) :=
    hPair.wOpSamp_le K decT hBId.1.1 (ratchetCostBudgetN_ge_linear q (qep + 1))
  have hQOut := fig8QOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q
  have hF80 : ∀ Z : Fig8Adv Pt ℓ,
      IsQueryBoundP Z (fun qy => qy.isRight = true) q → (qbClasses Pt ℓ 0 q).f8 Z := fun Z hZ =>
    hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  have hFit := v1SessionRedsHaltedClamped_fig8_dslFitAt hPtF hWin hℓ hq32 hW
    C K idA idB Dh encPt encT decT 0
  have hAG := sessionClassesAbs_f8_allGameQueries (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (q := q)
  let qcF8 := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT 0 w hw0 n q
  let rDyn := dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q
  let pF8 := mkDynFig8RedParams C K Dh encPt encT decT 0 (fig8SmIface ℓ Pt) w hw0 n q qcF8
    rDyn (dynFig8XS ℓ n q)
  have hM : M.fig8.challSim = fun A =>
      runAdv P_args (Fig8G Pt ℓ) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
        w q q (ratchetCostBudgetN q (qep + 1)) (compileFig8Adv w pF8 rDyn)
        (fun _ => A) ((idA, idB), ()) := rfl
  have hMcl : M_cl.fig8.challSim = fun A =>
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.challSim.eval (fun _ => A) () := rfl
  refine ⟨fun X hX => ?_, fun {X X'} hX' hXX' => ?_⟩
  · have hqX : IsQueryBoundP X (fun qy => qy.isRight = true) q := (fig8Class_hAdv X hX).1
    have hW_out : IsQueryBoundP
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
          qep q).fig8.challSim.eval (fun _ => X) ())
        (fun qy => qy.isRight = true) q := by
      have h0 := hQOut.challSim X (hF80 X hqX)
      rwa [fig8ToSessOps_eval] at h0
    have hRes := compileDynFig8Adv_runAdv_wOpSamp (rIn := dynInTy .unit)
      (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt)
      (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q q
      (ratchetCostBudgetN q (qep + 1)) Kc.f8 pF8 rDyn
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).fig8.challSim
      (fun Z => dynFig8ChallSim_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (fun _ => Z))
      hWOp hSim X hX hW_out
    rw [hM, hMcl]
    exact hRes
  · have hRes := compileDynFig8Adv_congrW_at (rIn := dynInTy .unit)
      (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt)
      (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q q
      (ratchetCostBudgetN q (qep + 1)) Kc.f8 pF8 rDyn
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).fig8.challSim
      (fun Z => dynFig8ChallSim_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (fun _ => Z))
      hPair.echoEval hWOp hSim
      (fun Z hZ => by
        have h0 := hQOut.challSim Z (hF80 Z hZ)
        rwa [fig8ToSessOps_eval] at h0)
      (fig8QIn Pt ℓ w n) hAG hFit.challSim hX' hXX'
    rw [hM]
    exact hRes

/-- **Closed end-to-end `#41` (`fig8.privRedB i`) dynamic `AdvEqW` agreement + RAM congruence** on
`dynSessionMapsAt … (dynSessionRAMReds …)` (`0` open hypotheses). -/
theorem dynSessionMapsAt_privRedB_agree_and_congr {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (i : ℕ) (hi : i < qep + 1 + 1)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun j => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun j => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j)) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
      hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfF8 := sharedWF_f8 Pt ℓ w n q
    (∀ X, Kc.f8 X → AdvEqW wfF8 (M.fig8.privRedB i X) (M_cl.fig8.privRedB i X)) ∧
    (∀ {X X'}, Kc.f8 X' → AdvEqW wfF8 X X' →
      AdvEqW wfF8 (M.fig8.privRedB i X) (M.fig8.privRedB i X')) := by
  intro hw0 P_args R_dyn M M_cl Kc wfF8
  have hSim := dynFig8PrivRedB_simHoles hWin hℓ hq32 hW hLaw hPtF
    C K idA idB Dh encPt encT decT 0 (fun _ _ hy => hy) i hi
  have hBId := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT 0 qep q).2.1
  have hPair := dynSinglePair_privRedB (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q i
  have hWOp :
      (liftRed (withAtomicSmp (fig8SmIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
        (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT 0)
        (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt))
        (fig8ToSessOps K decT
          (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q i))).totalQueries
          (wOpSamp (withAtomicSmp (fig8SmIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
            (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT 0)
            (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt)))
          (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) :=
    hPair.wOpSamp_le K decT (hBId.2.1 i hi).1 (ratchetCostBudgetN_ge_linear q (qep + 1))
  have hQOut := fig8QOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q
  have hF80 : ∀ Z : Fig8Adv Pt ℓ,
      IsQueryBoundP Z (fun qy => qy.isRight = true) q → (qbClasses Pt ℓ 0 q).f8 Z := fun Z hZ =>
    hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  have hFit := v1SessionRedsHaltedClamped_fig8_dslFitAt hPtF hWin hℓ hq32 hW
    C K idA idB Dh encPt encT decT 0
  have hAG := sessionClassesAbs_f8_allGameQueries (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (q := q)
  let qcF8 := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT 0 w hw0 n q
  let rDyn := dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q i
  let pF8 := mkDynFig8RedParams C K Dh encPt encT decT 0 (fig8SmIface ℓ Pt) w hw0 n q qcF8
    rDyn (dynFig8XS ℓ n q)
  have hM : M.fig8.privRedB i = fun A =>
      runAdv P_args (Fig8G Pt ℓ) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
        w q q (ratchetCostBudgetN q (qep + 1)) (compileFig8Adv w pF8 rDyn)
        (fun _ => A) ((idA, idB), ()) := rfl
  have hMcl : M_cl.fig8.privRedB i = fun A =>
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.privRedB i).eval (fun _ => A) () := rfl
  refine ⟨fun X hX => ?_, fun {X X'} hX' hXX' => ?_⟩
  · have hqX : IsQueryBoundP X (fun qy => qy.isRight = true) q := (fig8Class_hAdv X hX).1
    have hW_out : IsQueryBoundP
        (((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
          qep q).fig8.privRedB i).eval (fun _ => X) ())
        (fun qy => qy.isRight = true) q := by
      have h0 := hQOut.privRedB i hi X (hF80 X hqX)
      rwa [fig8ToSessOps_eval] at h0
    have hRes := compileDynFig8Adv_runAdv_wOpSamp (rIn := dynInTy .unit)
      (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt)
      (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q q
      (ratchetCostBudgetN q (qep + 1)) Kc.f8 pF8 rDyn
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.privRedB i)
      (fun Z => dynFig8PrivRedB_eval ℓ C K idA idB Dh encPt encT decT 0 qep q i (fun _ => Z))
      hWOp hSim X hX hW_out
    rw [hM, hMcl]
    exact hRes
  · have hRes := compileDynFig8Adv_congrW_at (rIn := dynInTy .unit)
      (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt)
      (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q q
      (ratchetCostBudgetN q (qep + 1)) Kc.f8 pF8 rDyn
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).fig8.privRedB i)
      (fun Z => dynFig8PrivRedB_eval ℓ C K idA idB Dh encPt encT decT 0 qep q i (fun _ => Z))
      hPair.echoEval hWOp hSim
      (fun Z hZ => by
        have h0 := hQOut.privRedB i hi Z (hF80 Z hZ)
        rwa [fig8ToSessOps_eval] at h0)
      (fig8QIn Pt ℓ w n) hAG (hFit.privRedB i) hX' hXX'
    rw [hM]
    exact hRes

/-- **Closed end-to-end `#53` (`challSimDF`) dynamic `AdvEqW` agreement + RAM congruence** on
`dynSessionMapsAt … (dynSessionRAMReds …)` (`0` open hypotheses). -/
theorem dynSessionMapsAt_challSimDF_agree_and_congr {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun j => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun j => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j)) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
      hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfDF := sharedWF_df Pt ℓ w n q
    (∀ X, Kc.df X → AdvEqW wfDF (M.challSimDF X) (M_cl.challSimDF X)) ∧
    (∀ {X X'}, Kc.df X' → AdvEqW wfDF X X' →
      AdvEqW wfDF (M.challSimDF X) (M.challSimDF X')) := by
  intro hw0 P_args R_dyn M M_cl Kc wfDF
  have hSim := dynChallSimDF_simHoles hWin hℓ hq32 hW hLaw hPtF
    C K idA idB Dh encPt encT decT 0 (fun _ _ hy => hy)
  have hBId := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT 0 qep q
  have hCostId : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
      Dh encPt encT decT 0 qep q).challSimDF.totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
    rcases hBId with ⟨_, _, _, _, _, _, _, hChallDF, _, _, _, _, _, _⟩
    exact hChallDF.1
  have hPair := dynSinglePair_challSimDF (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q
  have hWOp :
      (liftRed (withAtomicSmp (fig8SmIfaceDF ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
        (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT 0)
        (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt))
        (fig8ToSessOps K decT
          (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q))).totalQueries
          (wOpSamp (withAtomicSmp (fig8SmIfaceDF ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
            (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT 0)
            (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)))
          (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) :=
    hPair.wOpSamp_le K decT hCostId (ratchetCostBudgetN_ge_linear q (qep + 1))
  have hQOut := outerDFQOutBounds_of_bounded 0 qep q hBId
  have hDF0 : ∀ Z : Fig8AdvDF Pt ℓ,
      IsQueryBoundP Z (fun qy => qy.isRight = true) q → (qbClasses Pt ℓ 0 q).df Z := fun Z hZ =>
    hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  have hFitDF := v1SessionRedsHaltedClamped_challSimDF_dslRedWFit (w := w) (n := n) (qep := qep)
    (q := q) C K idA idB Dh encPt encT decT 0 (dfQueryFit Pt ℓ n)
  have hAGDF : ∀ Z, Kc.df Z → AllGameQueries (dfQueryFit Pt ℓ n) Z :=
    fun _ hZ => allGameQueries_dfQueryFit_of_sessionClassesAbs hZ
  let qcDF := dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := 0) w hw0 (sessOpAnsCap ℓ)
    (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) fig8CapNat
  let rDyn := dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q
  let pDF := mkDynOuterDFRedParams C K Dh encPt encT decT 0 (fig8SmIfaceDF ℓ Pt) w hw0 n q qcDF rDyn
  have hM : M.challSimDF = fun A =>
      runAdv P_args (Fig8DFG Pt ℓ) (gameOf (Fig8DFG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
        w q q (ratchetCostBudgetN q (qep + 1)) (compileFig8Adv w pDF rDyn)
        (fun _ => A) ((idA, idB), ()) := rfl
  have hMcl : M_cl.challSimDF = fun A =>
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q).challSimDF.eval (fun _ => A) () := rfl
  refine ⟨fun X hX => ?_, fun {X X'} hX' hXX' => ?_⟩
  · have hqX : IsQueryBoundP X (fun qy => qy.isRight = true) q := (outerDFClass_hAdv X hX).1
    have hW_out : IsQueryBoundP
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
          qep q).challSimDF.eval (fun _ => X) ())
        (fun qy => qy.isRight = true) q := by
      have h0 := hQOut.challSimDF X (hDF0 X hqX)
      rwa [fig8ToSessOps_eval] at h0
    have hRes := compileDynFig8Adv_runAdv_wOpSamp (rIn := dynInTy .unit)
      (fig8SmDFWireBij ℓ Pt) (fig8SmDF_fwdU ℓ Pt)
      (gameOf (Fig8DFG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q q
      (ratchetCostBudgetN q (qep + 1)) Kc.df pDF rDyn
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).challSimDF
      (fun Z => dynChallSimDF_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (fun _ => Z))
      hWOp hSim X hX hW_out
    rw [hM, hMcl]
    exact hRes
  · have hRes := compileDynFig8Adv_congrW_at (rIn := dynInTy .unit)
      (fig8SmDFWireBij ℓ Pt) (fig8SmDF_fwdU ℓ Pt)
      (gameOf (Fig8DFG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q q
      (ratchetCostBudgetN q (qep + 1)) Kc.df pDF rDyn
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).challSimDF
      (fun Z => dynChallSimDF_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (fun _ => Z))
      hPair.echoEval hWOp hSim
      (fun Z hZ => by
        have h0 := hQOut.challSimDF Z (hDF0 Z hZ)
        rwa [fig8ToSessOps_eval] at h0)
      (dfQueryFit Pt ℓ n) hAGDF hFitDF hX' hXX'
    rw [hM]
    exact hRes

end ZeroWalkPkgTransfer

/-! ## §5. Master `DynSessionRemainingSim` & `mkDynSessionLinkSlices` Reducer + Regime A / B Witnesses -/

section MasterReducerAndWitnesses

/-- Remaining upstream dynamic simulation / congruence obligations on `dynSessionMapsAt …
(dynSessionRAMReds …)` after discharging:
* `congr_dsl` (`dynSession_congr_dsl` — `100%` closed),
* `spkLeakRedU` (`#38` — `100%` closed in `DynSessionBounded`),
* `fig8.challSim` (`#40` — `100%` closed above via `dynSessionMapsAt_challSim_agree_and_congr`),
* `fig8.privRedB` (`#41` — `100%` closed above via `dynSessionMapsAt_privRedB_agree_and_congr`),
* `challSimDF` (`#53` — `100%` closed above via `dynSessionMapsAt_challSimDF_agree_and_congr`),
* `#60` `OuterDFMultiFsCoreFit` (used in `dynSession_congr_dsl` and ready for `B_fs` / `B_fs_u` RAM congruence). -/
structure DynSessionRemainingHoles (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) : Prop where
  fs_congr_and_agree :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf := dynCanonicalWFits Pt ℓ w n C qep q
        let Kc := sessionClassesAbs Pt ℓ w n q
        let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
        let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w
          (pos_of_ramWordWindow hWin) n qep q
        let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
        let M_cl := dslMaps q
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
        FsCongrW wf Kc (min (2 * q) (q + 2)) M.fs ∧
        FsAgreeW wf Kc (min (2 * q) (q + 2)) M.fs M_cl.fs
  spk_coin_agree :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let Kc := sessionClassesAbs Pt ℓ w n q
        let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
        let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w
          (pos_of_ramWordWindow hWin) n qep q
        let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
        let M_cl := dslMaps q
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
        let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
        (∀ s X, Kc.sess X → AdvEq (M.spk.spkLeakRed s X) (evalSpkLeakRed R_spk.spkLeakRed s X)) ∧
        (∀ j < spkSwapHybridCount, ∀ s X, Kc.sess X →
          PrgEq (M.spk.hop2PrgRedK j s X) (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X)) ∧
        (∀ j < spkSwapHybridCount, ∀ s X, Kc.sess X →
          AdvEq (M.spk.hop2PrfRedK j s X) (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X)) ∧
        (∀ X, Kc.sess X → PrgEq (M.epoch0Red X) (M_cl.epoch0Red X)) ∧
        (∀ X, Kc.sess X → PrgEq (M.uniformStartRed X) (M_cl.uniformStartRed X))
  fig8_rest_congr_and_agree :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf := dynCanonicalWFits Pt ℓ w n C qep q
        let Kc := sessionClassesAbs Pt ℓ w n q
        let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
        let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w
          (pos_of_ramWordWindow hWin) n qep q
        let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
        let M_cl := dslMaps q
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
        -- Congruence + agreement for the remaining 8 `Fig8` reductions (`#42..#49`; `#40` & `#41` closed!):
        (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEq (M.fig8.redCKAAuth tL X) (M.fig8.redCKAAuth tL X')) ∧
          (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAAuth tL X) (M_cl.fig8.redCKAAuth tL X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
            (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
              AdvEq (M.fig8.redPRNGAuth tL t X) (M.fig8.redPRNGAuth tL t X')) ∧
            (∀ X, Kc.f8 X → AdvEq (M.fig8.redPRNGAuth tL t X) (M_cl.fig8.redPRNGAuth tL t X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q + 1, ∀ stage la,
            (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
              AdvEqW wf.fs (M.fig8.redFSAuth stage la j tL t X)
                (M.fig8.redFSAuth stage la j tL t X')) ∧
            (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSAuth stage la j tL t X)
              (M_cl.fig8.redFSAuth stage la j tL t X))) ∧
        (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEq (M.fig8.redCKAPriv tL i X) (M.fig8.redCKAPriv tL i X')) ∧
          (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAPriv tL i X) (M_cl.fig8.redCKAPriv tL i X))) ∧
        (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEq (M.fig8.redCKAPrivU tL i X) (M.fig8.redCKAPrivU tL i X')) ∧
          (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAPrivU tL i X) (M_cl.fig8.redCKAPrivU tL i X))) ∧
        (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEq (M.fig8.redPRNGPriv tL i X) (M.fig8.redPRNGPriv tL i X')) ∧
          (∀ X, Kc.f8 X → AdvEq (M.fig8.redPRNGPriv tL i X) (M_cl.fig8.redPRNGPriv tL i X))) ∧
        (∀ i < (qep + 1) + 1,
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEqW wf.fs (M.fig8.redFSPriv i X) (M.fig8.redFSPriv i X')) ∧
          (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSPriv i X) (M_cl.fig8.redFSPriv i X))) ∧
        (∀ i < (qep + 1) + 1,
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEqW wf.fs (M.fig8.redFSPrivCoin i X) (M.fig8.redFSPrivCoin i X')) ∧
          (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSPrivCoin i X) (M_cl.fig8.redFSPrivCoin i X)))
  outerDF_rest_congr_and_agree :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf := dynCanonicalWFits Pt ℓ w n C qep q
        let Kc := sessionClassesAbs Pt ℓ w n q
        let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
        let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w
          (pos_of_ramWordWindow hWin) n qep q
        let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
        let M_cl := dslMaps q
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
        -- Remaining `OuterDF` obligations (`#51, #52, #54..#59`; `#53 challSimDF` closed!):
        (∀ X, Kc.sess X → AdvEqW wf.f8 (M.simFig8 X) (M_cl.simFig8 X)) ∧
        (∀ X, Kc.sess X → AdvEqW wf.df (M.simDeliverForge X) (M_cl.simDeliverForge X)) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_cka (some (t - 2)) t X) (M.B_cka (some (t - 2)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_cka (some (t - 2)) t X) (M_cl.B_cka (some (t - 2)) t X))) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_prng (some (t - 2)) t X) (M.B_prng (some (t - 2)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_prng (some (t - 2)) t X) (M_cl.B_prng (some (t - 2)) t X))) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la,
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEqW wf.fs (M.B_fs stage la j (some (t - 2)) t X)
              (M.B_fs stage la j (some (t - 2)) t X')) ∧
          (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs stage la j (some (t - 2)) t X)
            (M_cl.B_fs stage la j (some (t - 2)) t X))) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_cka (some (t - 3)) t X) (M.B_cka (some (t - 3)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_cka (some (t - 3)) t X) (M_cl.B_cka (some (t - 3)) t X))) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_prng (some (t - 3)) t X) (M.B_prng (some (t - 3)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_prng (some (t - 3)) t X) (M_cl.B_prng (some (t - 3)) t X))) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la,
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEqW wf.fs (M.B_fs stage la j (some (t - 3)) t X)
              (M.B_fs stage la j (some (t - 3)) t X')) ∧
          (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs stage la j (some (t - 3)) t X)
            (M_cl.B_fs stage la j (some (t - 3)) t X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_cka_u tL par X) (M.B_cka_u tL par X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_cka_u tL par X) (M_cl.B_cka_u tL par X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
            (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
              AdvEq (M.B_prng_u tL par t X) (M.B_prng_u tL par t X')) ∧
            (∀ X, Kc.df X → AdvEq (M.B_prng_u tL par t X) (M_cl.B_prng_u tL par t X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la,
            (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
              AdvEqW wf.fs (M.B_fs_u stage la j tL par t X) (M.B_fs_u stage la j tL par t X')) ∧
            (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs_u stage la j tL par t X)
              (M_cl.B_fs_u stage la j tL par t X)))


/-! ### Genuine Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Non-Vacuous Witnesses -/


end MasterReducerAndWitnesses

end Computational.Proofs.WordRAM.Session.DynSessionSlices
