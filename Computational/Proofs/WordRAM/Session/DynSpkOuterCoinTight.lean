/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynOuterDFCompiled, dynFig8CompiledReds, dynFsCompiledReds, wrapSessionRAMReds, and dynFig8XS appear in dynSessionRAMRedsTight and dynSessionRAMFamilyTight
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import dynSessionMapsAt appears in dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt and agreement theorems
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile  -- proof-setup: allow-public-import SessHonestAns appears in dynEpoch0Red_sessHonestAns and dynUniformStartRed_sessHonestAns
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import Hop2CoinRuntimeBounds, Hop2BaseRuntimeBounds, mkHop2CoinParamsTight, mkHop2PtPrfParamsTight, and wOpSampNonPtEq appear in public dynamic Hop-2 definitions and theorems
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import SessBaseTightRuntimeBounds, SessCoinTightRuntimeBounds, mkSpkSessBaseParamsTight, and mkSpkSessCoinParamsTight appear in public dynamic SPK and OuterCoin definitions and theorems
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.OpQueryWire
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkEpoch0Final
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
import Computational.Proofs.WordRAM.Session.SpkHop2PrfInst
import Computational.Proofs.WordRAM.Session.SpkHop2PrgInst
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkHop2WOpBound
import Computational.Proofs.WordRAM.Session.SpkLeakAssemble
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.SpkUniformEpoch0Final

/-!
# Dynamic Tight + Inline-`.ptEq` `Spk` & `OuterCoin` Bundle (`Session/DynSpkOuterCoinTight`, `#22` Slice `s1`)

**Not trusted.** Self-contained dynamic `(idA, idB)`-independent `Spk` (`#27–#29`) and `OuterCoin`
(`#25–#26`) transducer bundle, zero-drift `size` / `cost` / `totalQueries` bounds, closed dynamic
runtime-bound / `SimHoles` / `NatCodecHolesRB` / `AdvEq` / `PrgEq` certificates, and closed
`SessHonestAns (128 * ℓ + 2 ^ 27) w` invariants for `#25` (`dynEpoch0Red`) and `#26`
(`dynUniformStartRed`):

1. **`§1` Tight + Inline-`.ptEq` Dynamic Bundles**:
   * `dynOuterCoinParamsTight`, `dynOuterCoinCompiledTight`, `dynHop2CoinParamsTight`,
     `dynHop2PtPrfParamsTight`, `dynSpkCompiledRedsTight`, `dynSessionRAMRedsTight`, and
     `dynSessionRAMFamilyTight` — defaulting `hop2PrgParams` / `hop2PrfParams` to inline-`.ptEq`
     `mkHop2CoinParamsTight` / `mkHop2PtPrfParamsTight` so primitive oracle queries stay linear
     (`≤ spkHopBudgetN q qep ℓ`).
   * `dynSessionRAMRedsTight_regs_bounds` (`6 ≤ .r ∧ .r ≤ 256` across all 34 transducers) and
     `dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt`.
2. **`§2` Zero-Drift `size` & `cost` Shrinkage + Dynamic Query Bounds**:
   * `dynPatchInitOnlyRed_size_and_cost_le` (`R_dyn.size ≤ R₀.size`, `R_dyn.init.cost ≤ R₀.init.cost`,
     `R_dyn.totalCost q ≤ R₀.totalCost q`) specialized to all 5 dynamic `s1` reductions, plus
     `dynHop2PrgRedKTier1_wOpSampNonPtEq_le`, `dynHop2PrfRedKTier1_wOpSampNonPtEq_le`, and
     `dynHop2PrfRedKTier1_totalQueries_le`.
3. **`§3` Closed Dynamic Runtime Bounds, `SimHoles` / `NatCodecHolesRB`, & Agreements**:
   * Transfers `#25` (`SpkEpoch0Final`), `#26` (`SpkUniformEpoch0Final`), `#27` (`SpkLeakAssemble`),
     `#28` (`SpkHop2PrgInst`), and `#29` (`SpkHop2PrfInst`) to `dynEpoch0Red`, `dynUniformStartRed`,
     `dynSpkLeakRedTier1`, `dynHop2PrgRedKTier1`, and `dynHop2PrfRedKTier1` with **zero residual
     hypotheses**.
4. **`§4` Closed `SessHonestAns (128 * ℓ + 2 ^ 27) w` on `#25` & `#26`**:
   * `dynEpoch0Red_sessHonestAns` and `dynUniformStartRed_sessHonestAns`.
5. **`§5` Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20`) & Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130`) Witnesses**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoGames.SM (RecvResult orE isSomeE otherE pGet)
open CryptoVerification.E2E (Bytes SessAdv evalSpkLeakRed evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid
  idsOf ratchetCostBudgetN spkHopBudgetN spkSwapHybridCount v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessPrimArgs SessionRAMFamily SessionRAMReds
  SpkRAMReds advWire coinWire fsQ gameOf runAdv runCoin sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp AtomicUnifBase B BV256 Comp CostedReduction Env Expr GameCodec
  GhostStT Iface Ops PlainT Sig Ty UniformSamplerTag Var atomicPureOps atomicSessionOps atomicSig
  coinOnlyIface e2eSessionCodec extractPtPrfBaseIface liftRen recvResultDec smQT smRT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drIjArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eGsSetWin e2eGsSt e2eGsTy
  e2eGsWin e2eInTransitE e2eSafeInjE e2eTrivialE ratchetKeyAdmissibleE recvResultAccE
  recvResultRejE smRRecvE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eLet)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE initFixedSpkGsE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 coinE2EIface
  coinE2ESamplers liftCompCoins liftCtx liftExpr liftTy liftVar renComp renExpr sessGroupOp
  sessPureOp sessSpqrKemOp wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg (epoch0CrArmC epoch0IjArmC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted
  epoch0DistinguisherProgHaltedReal initEpoch0GsTrackC initEpoch0GsWithPqrE2EC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (call1C dlArmTrackC
  epoch0HaltedStTy epoch0OracleStepTrackC liftGsArmTrackC sendOrChallTrackC smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2InitBodyTrackC
  hop2InitPrfTrackC hstMk queries_hop2StepTrackC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (spkInitHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init (callSub1C
  sessionHaltedStTy sub1Ren)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (uniformStartRedHalted
  uniformStartRedHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step (classifyQryE
  r1OracleStepTrackC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initV1BraidStAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed_totalQueries
  idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (auxMk compCoinToPrf draw256Coin
  drawBoolCoin hop2ChallTy hop2InitAliceE2EE hop2InitGsE2EE prfOracleMode prgCoinMode sGroupOp
  sPureOp stMk)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (spkInitAliceE2EE spkInitGsE2EE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE liftRed
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrfRedK_of_lt
  mkSpkCostedRedsHalted_hop2PrgRedK_of_lt mkSpkCostedRedsHalted_spkLeakRed qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdKey
  dynExtOps dynIdKeyE dynInTy elimDynComp elimDynExpr instDynComp instDynComp_cost instDynExpr
  instDynExpr_cost instDynExpr_liftStaticE liftStaticC liftStaticE noLIdsC noLIdsE
  pureOpLiftSession qFree_elimDynExpr_eq ren2)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (env_get_succ env_get_zero
  reSampC_elimDynComp reSampC_instDynComp wireEval_consume_mk_append wireEval_consume_p_append
  wireEval_lift1_wk1 wireEval_lift1_wk1_append wireEval_lift2_wk2_append wireEval_wk1)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb emb_qFree_pure
  pureOpEmbSession wireEval_liftC_elimDynComp_eq wireEval_liftE_elimDynExpr_eq)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynEpoch0Red dynEpoch0Red_eval
  dynHop2PrfRedKTier1 dynHop2PrfRedKTier1_eval dynHop2PrgRedKTier1 dynHop2PrgRedKTier1_eval
  dynPatchInitOnlyRed dynSpkLeakRedTier1 dynSpkLeakRedTier1_eval dynUniformStartRed
  dynUniformStartRed_eval elimDynInitOnlyRed liftRed_dynEpoch0Red_totalQueries_eq
  liftRed_dynHop2PrfRedKTier1_totalQueries_eq liftRed_dynHop2PrgRedKTier1_totalQueries_eq
  liftRed_dynUniformStartRed_totalQueries_eq mkInitOnlyDynRed noLIdsC_patchIdsInComp patchIdPairBound
  patchIdPairExpr patchIdPairFst patchIdsInComp patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynEpoch0Red_redOps_spqrSplit
  dynFig8CompiledReds dynFig8XS dynFsCompiledReds dynHop2PrfRedKTier1_redOps_spqrSplit
  dynHop2PrgRedKTier1_redOps_spqrSplit dynOuterDFCompiled dynSpkLeakRedTier1_redOps_spqrSplit
  dynUniformStartRed_redOps_spqrSplit wrapFig8RAMReds_toMaps_eq wrapFsRAMReds_toMaps_eq
  wrapSessionRAMReds wrapSessionRAMReds_toMaps_eq wrapSpkRAMReds_toMaps_eq)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynPatchInitOnlyRed_totalQueries_eq
  dynSessionMapsAt dynSpkLeakRedTier1_gameQueries_le dynSpkLeakRedTier1_wOpSamp_le
  wrapFig8RAMReds_toMaps_eq_record wrapFsRAMReds_toMaps_eq_record wrapSpkRAMReds_toMaps_eq_record)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  liftRed_totalQueries_wOpSamp_le_totalCost wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK wireEval_renameM)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC isSamplePt
  liftSessBaseRed liftSessBaseRed_totalQueries liftSessCoinBaseRed liftSessCoinBaseRed_totalQueries
  noSamp noSamplePt_sessCoinPt_liftC noSamplePt_sessPt_liftC primEmbR ptStbl ptStblC reSampEC
  sessBaseIface sessBaseReSampFn sessBaseReSampWireBij sessCoinBaseIface sessCoinBaseReSampFn
  sessCoinBaseReSampWireBij sessCoinPtIface sessPtIface sessTblC withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq PrgEq)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (SessHonestAns)
open Computational.Proofs.WordRAM.Session.SpkCompile (OuterCoinCompiled OuterCoinRedParams
  SessBaseAdvSimHoles SessBaseRedParams SessCoinBaseRedParams SessCoinBaseSimHoles
  compilePureRestAdv compileSessBaseAdv compileSessCoinBase compileSessCoinBase_runCoin
  extractPtPrfBaseWireBij extractPtPrfBase_fwdU)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Final (epoch0Red_tightRuntime)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_hnW_of_widthOK e0_leafPremises_regimeA
  e0_leafPremises_regimeB)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (e0_capFit)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB preReSampAtomicSampCode
  v1SessionRedsHaltedClamped_epoch0Red v1SessionRedsHaltedClamped_uniformStartRed)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (hop2_fits_bundle valFitsW_smQT)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (noPtEqC_renameM noPtEqE_liftExpr
  noPtEqE_renameM wk1Expr_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkHop2PrfInst (hop2PrfRedK_runtimeBounds)
open Computational.Proofs.WordRAM.Session.SpkHop2PrgInst (hop2PrgRedK_runtimeBounds)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2BaseRuntimeBounds
  Hop2CoinRuntimeBounds PtEqTagWit compileHop2Prf_runAdv compileHop2Prg_runCoin_at
  hop2BaseRuntimeBounds_dynPatchInitOnlyRed hop2Base_natCodecHolesRB hop2CoinDynKit_W_eq
  hop2CoinRuntimeBounds_dynPatchInitOnlyRed hop2Coin_natCodecHolesRB hop2ExtCode
  hop2PtPrfDynKit_W_eq mkHop2CoinParamsTight mkHop2PtPrfParamsTight noPtEqC ptEqTagBase?
  ptEqTagCoin? unqueryPtEqC unqueryPtEqR wOpSampNonPtEq)
open Computational.Proofs.WordRAM.Session.SpkHop2WOpBound (
  v1SpkHaltedTier1_hop2PrfRedK_wOpSampNonPtEq_le v1SpkHaltedTier1_hop2PrgRedK_wOpSampNonPtEq_le)
open Computational.Proofs.WordRAM.Session.SpkLeakAssemble (v1SpkHaltedTier1_spkLeakRed_tightRuntime_lam)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (spkLeakRedUParams)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (compileSessBaseAdv_runAdv_of_wOpSamp
  reSamp_liftSessCoinBaseRed_redOps_spqrSplit
  v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit
  v1SessionRedsHaltedClamped_epoch0Red_size_and_costs
  v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit
  v1SessionRedsHaltedClamped_uniformStartRed_size_and_costs
  v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit v1SpkHaltedTier1_hop2PrfRedK_size_and_costs
  v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit v1SpkHaltedTier1_hop2PrgRedK_size_and_costs
  v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit v1SpkHaltedTier1_spkLeakRed_size_and_costs)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (reSamp_liftSessBaseRedPt_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessGameCodecCode smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds
  SessCoinTightRuntimeBounds dropSamplePtC_renameM_eq isPtEqOp liftC_renameM_eq liftE_of_qFree_local
  mkSpkSessBaseParamsTight mkSpkSessCoinParamsTight noPtEqE noSamp_liftC_local noSamp_liftE_local
  noSamp_renameM_eq reSampC_renameM_eq renComp_eq_renameM sessBaseAdvSimHoles_tight_of_runtime
  sessBasePtPrfAnsPredTight sessBasePtPrfQueryCodeTight sessBasePtPrfTightDynKit
  sessBaseTightRuntimeBounds_dynPatchInitOnlyRed sessCoinBaseAnsPredTight
  sessCoinBaseQueryCodeTight sessCoinBaseSimHoles_tight_of_runtime sessCoinBaseTightDynKit
  sessCoinTightRuntimeBounds_dynPatchInitOnlyRed spkFlatInputTy2048_dynInTy_bv256
  spkFlatInputTy2048_dynInTy_hop2Chall spkFlatInputTy2048_dynInTy_prod_bv256 spkPureOnlyE
  wk1Comp_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessDelta spkSessDst spkSessFB spkSessHB
  spkSessRespCap spkSessTD spkSessTS spkSessXF spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Session.SpkUniformEpoch0Final (uniformStartRed_tightRuntime)

namespace Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight

/-! ## §1. Tight + Inline-`.ptEq` Dynamic `Spk`, `OuterCoin`, & `SessionRAMReds` Bundles -/

section Bundles

/-- `(idA, idB)`-independent tight `OuterCoinRedParams` at `B = 35` (`mkSpkSessCoinParamsTight`,
capping `.spqr .spqrChainNextKey` at `2048` with zero `SpqrStateSplitInline` residual). -/
@[expose] def dynOuterCoinParamsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ) :
    OuterCoinRedParams ℓ Pt C K Dh encPt encT decT lam where
  epoch0Red :=
    mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
  uniformStartRed :=
    mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)

/-- `(idA, idB)`-independent tight `OuterCoinCompiled` pair (`r = numRegs = 16`). -/
@[expose] def dynOuterCoinCompiledTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ) :
    OuterCoinCompiled :=
  let P := dynOuterCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
  { epoch0Red := compileSessCoinBase w P.epoch0Red
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    uniformStartRed := compileSessCoinBase w P.uniformStartRed
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) }

/-- `(idA, idB)`-independent inline-`.ptEq` `SessCoinBaseRedParams` for `dynHop2PrgRedKTier1` (`#28`),
compiling `.ptEq` via `BlobEq` (`hop2ExtCode` + `withInlinePtEqEC`) so primitive queries stay linear
(`≤ spkHopBudgetN q qep ℓ`). -/
@[expose] def dynHop2CoinParamsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q j : ℕ) :
    SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
  mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)

/-- `(idA, idB)`-independent inline-`.ptEq` `SessBaseRedParams` for `dynHop2PrfRedKTier1` (`#29`),
compiling `.ptEq` via `BlobEq` (`hop2ExtCode` + `withInlinePtEqEC`) so primitive queries stay linear
(`≤ spkHopBudgetN q qep ℓ`). -/
@[expose] def dynHop2PtPrfParamsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q j : ℕ) :
    SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) :=
  mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)

/-- `(idA, idB)`-independent tight compiled `SpkRAMReds` bundle (`r = numRegs = 16`), using
`mkSpkSessBaseParamsTight` on `spkLeakRed` and defaulting `hop2PrgParams` / `hop2PrfParams` to
inline-`.ptEq` `dynHop2CoinParamsTight` / `dynHop2PtPrfParamsTight`. -/
@[expose] def dynSpkCompiledRedsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q) :
    SpkRAMReds where
  spkLeakRed :=
    compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
        (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q))
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
  spkLeakRedU :=
    compilePureRestAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT lam w hw0)
      (spkLeakRedUAtomicProg (Pt := Pt) ℓ)
  hop2PrgRedK j :=
    compileSessCoinBase w (hop2PrgParams j)
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)
  hop2PrfRedK j :=
    compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w (hop2PrfParams j)
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)

/-- **Full `34 / 34` `(idA, idB)`-independent tight + inline-`.ptEq` dynamic `SessionRAMReds`
bundle** (`r = numRegs = 16`). -/
@[expose] noncomputable def dynSessionRAMRedsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) : SessionRAMReds :=
  let dDF := dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    (atomicSpqrStateSplitTbl ℓ Pt w)
  let dCoin := dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
  { spk := dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams
    fig8 := dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q xSFig8
    fs := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    simFig8 := dDF.simFig8
    simDeliverForge := dDF.simDeliverForge
    epoch0Red := dCoin.epoch0Red
    uniformStartRed := dCoin.uniformStartRed
    challSimDF := dDF.challSimDF
    B_cka := dDF.B_cka
    B_prng := dDF.B_prng
    B_fs := dDF.B_fs
    B_cka_u := dDF.B_cka_u
    B_prng_u := dDF.B_prng_u
    B_fs_u := dDF.B_fs_u }

/-- **Complete `34 / 34` tight + inline-`.ptEq` `SessionRAMFamily Pt`** wrapping
`dynSessionRAMRedsTight` with `wrapSessionRAMReds w idA idB`. -/
@[expose] noncomputable def dynSessionRAMFamilyTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (n : ℕ)
    (hop2PrgParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun C K Dh encPt encT decT lam qep q =>
        dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (hop2PrfParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun C K Dh encPt encT decT lam qep q =>
        dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (xSFig8 : ℕ → ℕ := dynFig8XS ℓ n) : SessionRAMFamily Pt :=
  fun C K idA idB Dh encPt encT decT lam qep q =>
    wrapSessionRAMReds w idA idB
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        (hop2PrgParams C K Dh encPt encT decT lam qep q)
        (hop2PrfParams C K Dh encPt encT decT lam qep q)
        (xSFig8 q))

/-- **All 34 transducers in `dynSessionRAMRedsTight` satisfy `6 ≤ .r ∧ .r ≤ 256`
(`r = numRegs = 16`).** -/
theorem dynSessionRAMRedsTight_regs_bounds {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let R := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    (6 ≤ R.spk.spkLeakRed.r ∧ R.spk.spkLeakRed.r ≤ 256) ∧
    (6 ≤ R.spk.spkLeakRedU.r ∧ R.spk.spkLeakRedU.r ≤ 256) ∧
    (∀ j, 6 ≤ (R.spk.hop2PrgRedK j).r ∧ (R.spk.hop2PrgRedK j).r ≤ 256) ∧
    (∀ j, 6 ≤ (R.spk.hop2PrfRedK j).r ∧ (R.spk.hop2PrfRedK j).r ≤ 256) ∧
    (6 ≤ R.fs.pubRed.r ∧ R.fs.pubRed.r ≤ 256) ∧
    (∀ m, 6 ≤ (R.fs.prgRedZero m).r ∧ (R.fs.prgRedZero m).r ≤ 256) ∧
    (∀ la, 6 ≤ (R.fs.multiRed la).r ∧ (R.fs.multiRed la).r ≤ 256) ∧
    (∀ m, 6 ≤ (R.fs.slotSaltRed m).r ∧ (R.fs.slotSaltRed m).r ≤ 256) ∧
    (6 ≤ R.fs.lSaltRed.r ∧ R.fs.lSaltRed.r ≤ 256) ∧
    (∀ m, 6 ≤ (R.fs.slotWireRed m).r ∧ (R.fs.slotWireRed m).r ≤ 256) ∧
    (6 ≤ R.fs.lWireRed.r ∧ R.fs.lWireRed.r ≤ 256) ∧
    (∀ m, 6 ≤ (R.fs.prgRedAuth m).r ∧ (R.fs.prgRedAuth m).r ≤ 256) ∧
    (∀ la, 6 ≤ (R.fs.multiRedAuth la).r ∧ (R.fs.multiRedAuth la).r ≤ 256) ∧
    (6 ≤ R.fig8.challSim.r ∧ R.fig8.challSim.r ≤ 256) ∧
    (∀ i, 6 ≤ (R.fig8.privRedB i).r ∧ (R.fig8.privRedB i).r ≤ 256) ∧
    (∀ tL, 6 ≤ (R.fig8.redCKAAuth tL).r ∧ (R.fig8.redCKAAuth tL).r ≤ 256) ∧
    (∀ tL t, 6 ≤ (R.fig8.redPRNGAuth tL t).r ∧ (R.fig8.redPRNGAuth tL t).r ≤ 256) ∧
    (∀ stage la j tL t, 6 ≤ (R.fig8.redFSAuth stage la j tL t).r ∧
      (R.fig8.redFSAuth stage la j tL t).r ≤ 256) ∧
    (∀ tL i, 6 ≤ (R.fig8.redCKAPriv tL i).r ∧ (R.fig8.redCKAPriv tL i).r ≤ 256) ∧
    (∀ tL i, 6 ≤ (R.fig8.redCKAPrivU tL i).r ∧ (R.fig8.redCKAPrivU tL i).r ≤ 256) ∧
    (∀ tL i, 6 ≤ (R.fig8.redPRNGPriv tL i).r ∧ (R.fig8.redPRNGPriv tL i).r ≤ 256) ∧
    (∀ i, 6 ≤ (R.fig8.redFSPriv i).r ∧ (R.fig8.redFSPriv i).r ≤ 256) ∧
    (∀ i, 6 ≤ (R.fig8.redFSPrivCoin i).r ∧ (R.fig8.redFSPrivCoin i).r ≤ 256) ∧
    (6 ≤ R.simFig8.r ∧ R.simFig8.r ≤ 256) ∧
    (6 ≤ R.simDeliverForge.r ∧ R.simDeliverForge.r ≤ 256) ∧
    (6 ≤ R.epoch0Red.r ∧ R.epoch0Red.r ≤ 256) ∧
    (6 ≤ R.uniformStartRed.r ∧ R.uniformStartRed.r ≤ 256) ∧
    (6 ≤ R.challSimDF.r ∧ R.challSimDF.r ≤ 256) ∧
    (∀ tL t, 6 ≤ (R.B_cka tL t).r ∧ (R.B_cka tL t).r ≤ 256) ∧
    (∀ tL t, 6 ≤ (R.B_prng tL t).r ∧ (R.B_prng tL t).r ≤ 256) ∧
    (∀ stage la j tL t, 6 ≤ (R.B_fs stage la j tL t).r ∧ (R.B_fs stage la j tL t).r ≤ 256) ∧
    (∀ tL par, 6 ≤ (R.B_cka_u tL par).r ∧ (R.B_cka_u tL par).r ≤ 256) ∧
    (∀ tL par t, 6 ≤ (R.B_prng_u tL par t).r ∧ (R.B_prng_u tL par t).r ≤ 256) ∧
    (∀ stage la j tL par t, 6 ≤ (R.B_fs_u stage la j tL par t).r ∧
      (R.B_fs_u stage la j tL par t).r ≤ 256) := by
  have hr : 6 ≤ numRegs ∧ numRegs ≤ 256 := ⟨by decide, by decide⟩
  exact ⟨hr, hr, fun _ => hr, fun _ => hr,
    hr, fun _ => hr, fun _ => hr, fun _ => hr, hr, fun _ => hr, hr, fun _ => hr, fun _ => hr,
    hr, fun _ => hr, fun _ => hr, fun _ _ => hr, fun _ _ _ _ _ => hr,
    fun _ _ => hr, fun _ _ => hr, fun _ _ => hr, fun _ => hr, fun _ => hr,
    hr, hr, hr, hr, hr,
    fun _ _ => hr, fun _ _ => hr, fun _ _ _ _ _ => hr,
    fun _ _ => hr, fun _ _ _ => hr, fun _ _ _ _ _ _ => hr⟩

/-- **Exact `=` of `SessionMaps Pt ℓ` records** on `dynSessionRAMFamilyTight` across `64 ≤ w`. -/
theorem dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (hop2PrgParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun C K Dh encPt encT decT lam qep q =>
        dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (by omega) n qep q)
    (hop2PrfParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun C K Dh encPt encT decT lam qep q =>
        dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (by omega) n qep q)
    (xSFig8 : ℕ → ℕ := dynFig8XS ℓ n) :
    let hw0 : 0 < w := by omega
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    ((dynSessionRAMFamilyTight ℓ Pt w hw0 n hop2PrgParams hop2PrfParams xSFig8)
      C K idA idB Dh encPt encT decT lam qep q).toMaps P w q qep =
    dynSessionMapsAt P w q qep idA idB
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        (hop2PrgParams C K Dh encPt encT decT lam qep q)
        (hop2PrfParams C K Dh encPt encT decT lam qep q)
        (xSFig8 q)) := by
  intro hw0 P
  let R := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    (hop2PrgParams C K Dh encPt encT decT lam qep q)
    (hop2PrfParams C K Dh encPt encT decT lam qep q)
    (xSFig8 q)
  have hr : 6 ≤ numRegs := by decide
  obtain ⟨⟨hSpk, hFs, hF8⟩, eSimF8, eSimDF, eEp0, eUnif, eChall,
      eCka, ePrng, eFs, eCkaU, ePrngU, eFsU⟩ :=
    wrapSessionRAMReds_toMaps_eq P hw q qep idA idB R
      hr hr hr hr hr
      (fun _ _ => hr) (fun _ _ => hr) (fun _ _ _ _ _ => hr)
      (fun _ _ => hr) (fun _ _ _ => hr) (fun _ _ _ _ _ _ => hr)
  have rSpk := wrapSpkRAMReds_toMaps_eq_record P hw q qep idA idB R.spk
    hr (fun _ => hr) (fun _ => hr)
  have rFs := wrapFsRAMReds_toMaps_eq_record P hw (fsQ q) (qep + 1) idA idB R.fs
    hr (fun _ => hr) (fun _ => hr) (fun _ => hr) hr (fun _ => hr) hr (fun _ => hr) (fun _ => hr)
  have rF8 := wrapFig8RAMReds_toMaps_eq_record P hw q (qep + 1) idA idB R.fig8
    hr (fun _ => hr) (fun _ => hr) (fun _ _ => hr) (fun _ _ _ _ _ => hr)
    (fun _ _ => hr) (fun _ _ => hr) (fun _ _ => hr) (fun _ => hr) (fun _ => hr)
  change (wrapSessionRAMReds w idA idB R).toMaps P w q qep = dynSessionMapsAt P w q qep idA idB R
  cases hM : (wrapSessionRAMReds w idA idB R).toMaps P w q qep
  dsimp only [dynSessionMapsAt]
  rw [hM] at hSpk hFs hF8 eSimF8 eSimDF eEp0 eUnif eChall eCka ePrng eFs eCkaU ePrngU eFsU
  congr 1
  · exact hSpk.trans rSpk
  · exact hF8.trans rF8
  · exact hFs.trans rFs
  · funext A; exact eSimF8 A
  · funext A; exact eSimDF A
  · funext A rc; exact eEp0 A rc
  · funext A rc; exact eUnif A rc
  · funext A; exact eChall A
  · funext tL t A; exact eCka tL t A
  · funext tL t A; exact ePrng tL t A
  · funext stage la j tL t A; exact eFs stage la j tL t A
  · funext tL par A; exact eCkaU tL par A
  · funext tL par t A; exact ePrngU tL par t A
  · funext stage la j tL par t A; exact eFsU stage la j tL par t A

end Bundles

/-! ## §2. Exact `size` & `cost` Shrinkage (`0` `+ 9` Drift) + Dynamic Query Bounds -/

section SizeCostAndQueries

/-- `true` iff `e` exposes a top-level `.inr (.idKey _)` operator node along `.pair` / `.letE` /
`.fst` / `.snd` spines (gaining `+ 31` size and `+ 34` cost slack when dynamicized). -/
@[expose] def hasTopIdKeyE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Expr (dynExtOps O) Γ t → Bool
  | _, _, .op o _ =>
      match o with
      | .inr (.idKey _) => true
      | _ => false
  | _, _, .pair a b => hasTopIdKeyE a || hasTopIdKeyE b
  | _, _, .letE a b => hasTopIdKeyE a || hasTopIdKeyE b
  | _, _, .fst a => hasTopIdKeyE a
  | _, _, .snd a => hasTopIdKeyE a
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil
  | _, _, .mulK _ _ | _, _, .divK _ _ | _, _, .modK _ _ | _, _, .not _ | _, _, .inl _ | _, _, .inr _
  | _, _, .some _ | _, _, .len _ | _, _, .tconst _
  | _, _, .add _ _ | _, _, .sub _ _ | _, _, .lt _ _ | _, _, .eqN _ _ | _, _, .and _ _
  | _, _, .cons _ _ | _, _, .take _ _ | _, _, .appendL _ _ _
  | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .tget _ _
  | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _
  | _, _, .foldrB _ _ _ _ | _, _, .tset _ _ _ => false

/-- `true` iff `c` exposes `hasTopIdKeyE` along `.ret` / `.bind` spines. -/
@[expose] def hasTopIdKeyC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp (dynExtOps O) I Γ t → Bool
  | _, _, .ret e => hasTopIdKeyE e
  | _, _, .bind c k => hasTopIdKeyC c || hasTopIdKeyC k
  | _, _, .sample _ _ | _, _, .query _ _
  | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _
  | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => false

private theorem vecU8_len32_local (ik : IdentityKey) :
    (CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length = 32 := by
  simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, ik.publicKey.bytes.toList_length]

private theorem elimDynExpr_size_cost_le_of_noLIds {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (hno : noLIdsE e = true) :
    (elimDynExpr L e).size ≤ e.size ∧ (elimDynExpr L e).cost ≤ e.cost := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      exact ⟨by simp [elimDynExpr, Expr.size], by simp [elimDynExpr, Expr.cost]⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih | fst _ ih | snd _ ih =>
      obtain ⟨hs, hc⟩ := ih hno
      dsimp only [elimDynExpr, Expr.size, Expr.cost]
      exact ⟨by omega, by omega⟩
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | letE _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := ih1 hno.1
      obtain ⟨hs2, hc2⟩ := ih2 hno.2
      dsimp only [elimDynExpr, Expr.size, Expr.cost]
      exact ⟨by omega, by omega⟩
  | findB K _ _ ih1 ih2 | anyB K _ _ ih1 ih2 | mapB K _ _ ih1 ih2 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := ih1 hno.1
      obtain ⟨hs2, hc2⟩ := ih2 hno.2
      have hms := Nat.mul_le_mul_left K (Nat.add_le_add_right hs2 1)
      have hmc := Nat.mul_le_mul_left K (Nat.add_le_add_right hc2 1)
      dsimp only [elimDynExpr, Expr.size, Expr.cost]
      exact ⟨by omega, by omega⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := ih1 hno.1.1
      obtain ⟨hs2, hc2⟩ := ih2 hno.1.2
      obtain ⟨hs3, hc3⟩ := ih3 hno.2
      dsimp only [elimDynExpr, Expr.size, Expr.cost]
      have hm := max_le_max hc2 hc3
      exact ⟨by omega, by omega⟩
  | foldrB K _ _ _ ih1 ih2 ih3 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := ih1 hno.1.1
      obtain ⟨hs2, hc2⟩ := ih2 hno.1.2
      obtain ⟨hs3, hc3⟩ := ih3 hno.2
      have hms := Nat.mul_le_mul_left K (Nat.add_le_add_right hs3 1)
      have hmc := Nat.mul_le_mul_left K (Nat.add_le_add_right hc3 1)
      dsimp only [elimDynExpr, Expr.size, Expr.cost]
      exact ⟨by omega, by omega⟩
  | tset _ _ _ ih1 ih2 ih3 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := ih1 hno.1.1
      obtain ⟨hs2, hc2⟩ := ih2 hno.1.2
      obtain ⟨hs3, hc3⟩ := ih3 hno.2
      dsimp only [elimDynExpr, Expr.size, Expr.cost]
      exact ⟨by omega, by omega⟩
  | op o a ih =>
      rcases o with o | (isB | odd)
      · obtain ⟨hs, hc⟩ := ih hno
        dsimp only [elimDynExpr, dynExtOps, Expr.size, Expr.cost]
        exact ⟨by omega, by omega⟩
      · obtain ⟨hs, hc⟩ := ih hno
        cases isB <;>
          (simp only [elimDynExpr, dynExtOps, ↓reduceIte, Bool.false_eq_true, Expr.size, Expr.cost];
           exact ⟨by omega, by omega⟩)
      · exact Bool.noConfusion hno

private theorem elimDynComp_size_cost_le_of_noLIds {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (hno : noLIdsC c = true) :
    (elimDynComp L c).size ≤ c.size ∧ (elimDynComp L c).cost ≤ c.cost := by
  induction c with
  | ret e =>
      obtain ⟨hs, hc⟩ := elimDynExpr_size_cost_le_of_noLIds L e hno
      dsimp only [elimDynComp, Comp.size, Comp.cost]
      exact ⟨by omega, by omega⟩
  | sample _ e | query _ e =>
      obtain ⟨hs, hc⟩ := elimDynExpr_size_cost_le_of_noLIds L e hno
      dsimp only [elimDynComp, Comp.size, Comp.cost]
      exact ⟨by omega, by omega⟩
  | bind _ _ ih1 ih2 =>
      simp only [noLIdsC, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := ih1 hno.1
      obtain ⟨hs2, hc2⟩ := ih2 hno.2
      dsimp only [elimDynComp, Comp.size, Comp.cost]
      exact ⟨by omega, by omega⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      simp only [noLIdsC, Bool.and_eq_true] at hno
      obtain ⟨hsb, hcb⟩ := elimDynExpr_size_cost_le_of_noLIds L b hno.1.1
      obtain ⟨hs1, hc1⟩ := ih1 hno.1.2
      obtain ⟨hs2, hc2⟩ := ih2 hno.2
      dsimp only [elimDynComp, Comp.size, Comp.cost]
      have hm := max_le_max hc1 hc2
      exact ⟨by omega, by omega⟩
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at hno
      obtain ⟨hse, hce⟩ := elimDynExpr_size_cost_le_of_noLIds L e hno.1
      obtain ⟨hs, hc⟩ := ih hno.2
      have hms := Nat.mul_le_mul_left K (Nat.add_le_add_right hs 1)
      have hmc := Nat.mul_le_mul_left K (Nat.add_le_add_right hc 1)
      dsimp only [elimDynComp, Comp.size, Comp.cost]
      exact ⟨by omega, by omega⟩
  | consumeFirstM K l _ mk ih =>
      simp only [noLIdsC, Bool.and_eq_true] at hno
      obtain ⟨hsl, hcl⟩ := elimDynExpr_size_cost_le_of_noLIds L l hno.1.1
      obtain ⟨hs, hc⟩ := ih hno.1.2
      obtain ⟨hsm, hcm⟩ := elimDynExpr_size_cost_le_of_noLIds L mk hno.2
      have hms := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add hs hsm) 1)
      have hms' := Nat.mul_le_mul_left K (Nat.add_le_add_right hs 1)
      have hmc := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add hc hcm) 1)
      dsimp only [elimDynComp, Comp.size, Comp.cost]
      exact ⟨by omega, by omega⟩
  | foldM K l z _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at hno
      obtain ⟨hsl, hcl⟩ := elimDynExpr_size_cost_le_of_noLIds L l hno.1.1
      obtain ⟨hsz, hcz⟩ := elimDynExpr_size_cost_le_of_noLIds L z hno.1.2
      obtain ⟨hs, hc⟩ := ih hno.2
      have hms := Nat.mul_le_mul_left K (Nat.add_le_add_right hs 1)
      have hmc := Nat.mul_le_mul_left K (Nat.add_le_add_right hc 1)
      dsimp only [elimDynComp, Comp.size, Comp.cost]
      exact ⟨by omega, by omega⟩

private theorem le_instDynExpr_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O)
    (hSzPure : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (e : Expr O Γ (p.dom ℓ Pt)), (L.mkPure p e).size = e.size + p.opSize + 1)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) :
    e.size ≤ (instDynExpr L idA idB e).size := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      simp [instDynExpr, Expr.size]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih | fst _ ih | snd _ ih =>
      dsimp only [instDynExpr, Expr.size]; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | letE _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
      dsimp only [instDynExpr, Expr.size]; omega
  | findB K _ _ ih1 ih2 | anyB K _ _ ih1 ih2 | mapB K _ _ ih1 ih2 =>
      have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right ih2 1)
      dsimp only [instDynExpr, Expr.size]; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [instDynExpr, Expr.size]; omega
  | foldrB K _ _ _ ih1 ih2 ih3 =>
      have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right ih3 1)
      dsimp only [instDynExpr, Expr.size]; omega
  | op o a ih =>
      rcases o with o | (isB | odd)
      · dsimp only [instDynExpr, dynExtOps, Expr.size]; omega
      · dsimp only [instDynExpr, dynExtOps, Expr.size]
        rw [hSzPure, hSzPure]
        have hlen := vecU8_len32_local (if isB then idB else idA)
        dsimp only [AtomicPureOp.opSize]
        omega
      · dsimp only [instDynExpr, dynExtOps, Expr.size]
        rw [hSzPure]
        have hlen : (CryptoGames.Ratchet.LibsignalInst.lIds (idsOf idA idB)
            (if odd then 1 else 0)).toList.length = 66 :=
          (CryptoGames.Ratchet.LibsignalInst.lIds (idsOf idA idB)
            (if odd then 1 else 0)).toList_length
        dsimp only [AtomicPureOp.opSize]
        omega

private theorem le_instDynComp_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O)
    (hSzPure : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (e : Expr O Γ (p.dom ℓ Pt)), (L.mkPure p e).size = e.size + p.opSize + 1)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) :
    c.size ≤ (instDynComp L idA idB c).size := by
  induction c with
  | ret e =>
      have he := le_instDynExpr_size L hSzPure idA idB e
      dsimp only [instDynComp, Comp.size]; omega
  | sample _ e | query _ e =>
      have he := le_instDynExpr_size L hSzPure idA idB e
      dsimp only [instDynComp, Comp.size]; omega
  | bind _ _ ih1 ih2 =>
      dsimp only [instDynComp, Comp.size]; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      have hb := le_instDynExpr_size L hSzPure idA idB b
      dsimp only [instDynComp, Comp.size]; omega
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
      have he := le_instDynExpr_size L hSzPure idA idB e
      have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right ih 1)
      dsimp only [instDynComp, Comp.size]; omega
  | consumeFirstM K l _ mk ih =>
      have hl := le_instDynExpr_size L hSzPure idA idB l
      have hm0 := le_instDynExpr_size L hSzPure idA idB mk
      have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right ih 1)
      have hm2 := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add ih hm0) 1)
      dsimp only [instDynComp, Comp.size]; omega
  | foldM K l z _ ih =>
      have hl := le_instDynExpr_size L hSzPure idA idB l
      have hz := le_instDynExpr_size L hSzPure idA idB z
      have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right ih 1)
      dsimp only [instDynComp, Comp.size]; omega

private theorem elimDynExpr_size_cost_topBonus {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    (hSzPure : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (e : Expr O Γ (p.dom ℓ Pt)), (L.mkPure p e).size = e.size + p.opSize + 1)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (hno : noLIdsE e = true) (htop : hasTopIdKeyE e = true) :
    (elimDynExpr L e).size + 31 ≤ (instDynExpr L idA idB e).size ∧
    (elimDynExpr L e).cost + 34 ≤ (instDynExpr L idA idB e).cost := by
  induction e with
  | fst a ih | snd a ih =>
      obtain ⟨hs, hc⟩ := ih hno htop
      dsimp only [elimDynExpr, instDynExpr, Expr.size, Expr.cost]
      exact ⟨by omega, by omega⟩
  | pair a b ih1 ih2 | letE a b ih1 ih2 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      simp only [hasTopIdKeyE, Bool.or_eq_true] at htop
      rcases htop with ha | hb
      · obtain ⟨hs1, hc1⟩ := ih1 hno.1 ha
        obtain ⟨hs20, hc20⟩ := elimDynExpr_size_cost_le_of_noLIds L b hno.2
        have hs2 := hs20.trans (le_instDynExpr_size L hSzPure idA idB b)
        rw [← instDynExpr_cost L idA idB b] at hc20
        dsimp only [elimDynExpr, instDynExpr, Expr.size, Expr.cost]
        exact ⟨by omega, by omega⟩
      · obtain ⟨hs2, hc2⟩ := ih2 hno.2 hb
        obtain ⟨hs10, hc10⟩ := elimDynExpr_size_cost_le_of_noLIds L a hno.1
        have hs1 := hs10.trans (le_instDynExpr_size L hSzPure idA idB a)
        rw [← instDynExpr_cost L idA idB a] at hc10
        dsimp only [elimDynExpr, instDynExpr, Expr.size, Expr.cost]
        exact ⟨by omega, by omega⟩
  | op o a _ =>
      rcases o with o | (isB | odd)
      · exact Bool.noConfusion htop
      · obtain ⟨hs0, hc0⟩ := elimDynExpr_size_cost_le_of_noLIds L a hno
        have hs := hs0.trans (le_instDynExpr_size L hSzPure idA idB a)
        have hcost : (instDynExpr L idA idB
            (Expr.op (O := dynExtOps O) (Sum.inr (.idKey isB)) a)).cost = a.cost + 97 := by
          rw [instDynExpr_cost]; rfl
        have hsz : (instDynExpr L idA idB
            (Expr.op (O := dynExtOps O) (Sum.inr (.idKey isB)) a)).size =
            (instDynExpr L idA idB a).size + 34 := by
          dsimp only [instDynExpr]
          rw [hSzPure, hSzPure]
          have hlen := vecU8_len32_local (if isB then idB else idA)
          dsimp only [AtomicPureOp.opSize]
          omega
        rw [hsz, hcost]
        cases isB <;>
          (simp only [elimDynExpr, ↓reduceIte, Bool.false_eq_true, Expr.size, Expr.cost];
           exact ⟨by omega, by omega⟩)
      · exact Bool.noConfusion hno
  | _ => exact Bool.noConfusion htop

private theorem elimDynComp_size_cost_le_inst {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I Γ t)
    (hno : noLIdsC c = true) (htop : hasTopIdKeyC c = true) :
    (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) c).size + 31 ≤
      (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB c).size ∧
    (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) c).cost + 34 ≤
      (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB c).cost := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hSzPure : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (e : Expr _ Γ (p.dom ℓ Pt)), (L.mkPure p e).size = e.size + p.opSize + 1 :=
    fun _ _ => rfl
  induction c with
  | ret e =>
      obtain ⟨hs, hc⟩ := elimDynExpr_size_cost_topBonus L hSzPure idA idB e hno htop
      dsimp only [L] at hs hc
      dsimp only [elimDynComp, instDynComp, Comp.size, Comp.cost]
      exact ⟨by omega, by omega⟩
  | bind c k ihc ihk =>
      simp only [noLIdsC, Bool.and_eq_true] at hno
      simp only [hasTopIdKeyC, Bool.or_eq_true] at htop
      rcases htop with hc | hk
      · obtain ⟨hs1, hc1⟩ := ihc hno.1 hc
        obtain ⟨hs20, hc20⟩ := elimDynComp_size_cost_le_of_noLIds L k hno.2
        have hs2 := hs20.trans (le_instDynComp_size L hSzPure idA idB k)
        rw [← instDynComp_cost L idA idB k] at hc20
        dsimp only [L] at hs2 hc20
        dsimp only [elimDynComp, instDynComp, Comp.size, Comp.cost]
        exact ⟨by omega, by omega⟩
      · obtain ⟨hs2, hc2⟩ := ihk hno.2 hk
        obtain ⟨hs10, hc10⟩ := elimDynComp_size_cost_le_of_noLIds L c hno.1
        have hs1 := hs10.trans (le_instDynComp_size L hSzPure idA idB c)
        rw [← instDynComp_cost L idA idB c] at hc10
        dsimp only [L] at hs1 hc10
        dsimp only [elimDynComp, instDynComp, Comp.size, Comp.cost]
        exact ⟨by omega, by omega⟩
  | _ => exact Bool.noConfusion htop

private theorem expr_renameM_size {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    (e.renameM ξ).size = e.size := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.size, *]

private theorem comp_renameM_size {S : Sig} {O : Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    (c.renameM ξ).size = c.size := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.size, expr_renameM_size, *]

private theorem expr_renameM_cost {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    (e.renameM ξ).cost = e.cost := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]

private theorem comp_renameM_cost {S : Sig} {O : Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    (c.renameM ξ).cost = c.cost := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.cost, expr_renameM_cost, *]

/-- **Exact `size` & `cost` shrinkage on `dynPatchInitOnlyRed`** (`0` `+ 9` drift): replacing even
one top-level `.idKey` bytes-32 literal (`size + 34`, `cost + 97`) with a variable projection saves
more than the `.bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1)) …)` wrapper (`+ 8` size, `+ 9` cost). -/
theorem dynPatchInitOnlyRed_size_and_cost_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I G Cd
      rIn aIn aOut out)
    (hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init)
    (hHas : hasTopIdKeyC (patchIdsInComp R₀.init) = true) :
    let R_dyn := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    R_dyn.size ≤ R₀.size ∧
    R_dyn.init.cost ≤ R₀.init.cost ∧
    R_dyn.handle.cost = R₀.handle.cost ∧
    R_dyn.finish.cost = R₀.finish.cost ∧
    ∀ q, R_dyn.totalCost q ≤ R₀.totalCost q := by
  intro R_dyn
  obtain ⟨hs, hc⟩ := elimDynComp_size_cost_le_inst (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    defaultIdKey defaultIdKey (patchIdsInComp R₀.init) (noLIdsC_patchIdsInComp R₀.init) hHas
  rw [hInst] at hs hc
  have hInitSz : R_dyn.init.size ≤ R₀.init.size := by
    dsimp only [R_dyn, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed,
      Comp.size, Expr.size, Expr.v0, Expr.v1]
    rw [comp_renameM_size]
    omega
  have hInitCost : R_dyn.init.cost ≤ R₀.init.cost := by
    dsimp only [R_dyn, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed,
      Comp.cost, Expr.cost, Expr.v0, Expr.v1]
    rw [comp_renameM_cost]
    omega
  refine ⟨?_, hInitCost, rfl, rfl, fun q => ?_⟩
  · dsimp only [CostedReduction.size]
    change R_dyn.init.size + R₀.handle.size + R₀.finish.size ≤
      R₀.init.size + R₀.handle.size + R₀.finish.size
    omega
  · dsimp only [CostedReduction.totalCost]
    change R_dyn.init.cost + q * max I.uCost (R₀.handle.cost + Cd.codecCost) + R₀.finish.cost ≤
      R₀.init.cost + q * max I.uCost (R₀.handle.cost + Cd.codecCost) + R₀.finish.cost
    omega

private def noIdPairLetE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr O Γ t → Bool
  | _, _, .pair a b => noIdPairLetE a && noIdPairLetE b
  | _, _, .fst a => noIdPairLetE a
  | _, _, .letE a b => (patchIdPairExpr a).isNone && noIdPairLetE a && noIdPairLetE b
  | _, _, _ => true

private theorem instDynExpr_patchIdsInExpr_of_noIdPairLet_local {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ t) (h : noIdPairLetE e = true) :
    instDynExpr L idA idB (patchIdsInExpr e) = e := by
  induction e with
  | pair a b iha ihb =>
      simp only [noIdPairLetE, Bool.and_eq_true] at h
      simp only [patchIdsInExpr, instDynExpr, iha h.1, ihb h.2]
  | fst a iha =>
      simp only [noIdPairLetE] at h
      simp only [patchIdsInExpr, instDynExpr, iha h]
  | letE a b iha ihb =>
      simp only [noIdPairLetE, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      simp only [patchIdsInExpr, h.1.1, instDynExpr, iha h.1.2, ihb h.2]
  | _ => exact instDynExpr_liftStaticE L idA idB _

private theorem instDynComp_patch_spkInitHaltedC_local {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam)) =
      spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam := by
  dsimp only [spkInitHaltedC, atomicDraw256, liftTy, wk1Expr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
    liftStaticC, liftStaticE, instDynComp, instDynExpr]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ idA idB _ rfl]
  dsimp only [spkInitGsE2EE, spkInitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE,
    liftExpr, renExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
    instDynExpr, dynIdKeyE]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ idA idB _ rfl]
  repeat rw [instDynExpr_liftStaticE]
  rfl

private theorem instDynComp_patch_hop2InitBodyTrackC_local {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitBodyTrackC, drawBoolCoin, draw256Coin, atomicDraw256, liftTy, stMk, hstMk,
      hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE,
      liftExpr, renExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      wk1Expr, patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }

private theorem instDynComp_patch_hop2InitPrfTrackC_local {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitPrfTrackC, compCoinToPrf, wk1Comp, renComp, drawBoolCoin, draw256Coin,
      atomicDraw256, liftTy, hop2InitBodyTrackC, stMk, hstMk, hop2InitGsE2EE, hop2InitAliceE2EE,
      initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE, liftExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      wk1Expr, Comp.renameM, renExpr, patchIdsInComp, patchIdsInExpr,
      patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }

private theorem instDynComp_patch_initEpoch0GsTrackC_local {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          defaultIdKey defaultIdKey)) =
      initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB := by
  dsimp only [initEpoch0GsTrackC, initEpoch0GsWithPqrE2EC, liftCompCoins,
    initFixedSpkGsE, eLet, idKeyPairLitE, idKeyLitE, liftExpr,
    patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
    instDynComp, instDynExpr, dynIdKeyE]
  repeat rw [instDynExpr_liftStaticE]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ idA idB _ rfl]
  rfl

/-- Size and phase-cost ceilings for `dynSpkLeakRedTier1` (`#27`). -/
theorem dynSpkLeakRedTier1_size_and_costs {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R := dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    R.size ≤ 2 ^ 25 ∧
    R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.finish.cost ≤ 2 ^ 22 * (q + 1) := by
  let R₀ := spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam
    ℓ q (qepClamp qep q)
  have hR_id : (v1SpkHaltedTier1 (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q).spkLeakRed = R₀ := by
    dsimp only [v1SpkHaltedTier1, R₀]; exact mkSpkCostedRedsHalted_spkLeakRed _ _ _ _
  have h0 : R₀ = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  have hHas : hasTopIdKeyC (patchIdsInComp R₀.init) = true := by rw [h0]; rfl
  have hInst0 : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
    rw [h0]
    exact instDynComp_patch_spkInitHaltedC_local ℓ C K Dh encPt encT decT lam
      defaultIdKey defaultIdKey
  obtain ⟨hSzD, hcID, hcSD, hcFD, _⟩ := dynPatchInitOnlyRed_size_and_cost_le R₀ hInst0 hHas
  obtain ⟨hSz0, hcI0, hcS0, hcF0⟩ := v1SpkHaltedTier1_spkLeakRed_size_and_costs hWin hW hℓ
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam
  dsimp only at hSz0 hcI0 hcS0 hcF0
  rw [hR_id] at hSz0 hcI0 hcS0 hcF0
  exact ⟨hSzD.trans hSz0, hcID.trans hcI0, hcSD.symm ▸ hcS0,
    (hcFD.symm ▸ hcF0).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))⟩

/-- Size, phase-cost, and `ratchetCostBudgetN` `totalCost` ceilings for `dynEpoch0Red` (`#25`). -/
theorem dynEpoch0Red_size_and_costs {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R := dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    R.size ≤ 2 ^ 25 ∧
    R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.finish.cost ≤ 2 ^ 22 * (q + 1) ∧
    R.totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).epoch0Red
  have h0 : R₀ = epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; rw [v1SessionRedsHaltedClamped_epoch0Red]
    unfold epoch0DistinguisherProgHalted; simp only [hℓ, ↓reduceIte]
  have hHas : hasTopIdKeyC (patchIdsInComp R₀.init) = true := by rw [h0]; rfl
  have hInst0 : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
    rw [h0]
    exact instDynComp_patch_initEpoch0GsTrackC_local ℓ C K Dh encPt encT decT lam
      defaultIdKey defaultIdKey
  obtain ⟨hSzD, hcID, hcSD, hcFD, hTotD⟩ := dynPatchInitOnlyRed_size_and_cost_le R₀ hInst0 hHas
  obtain ⟨hSz0, hcI0, hcS0, hcF0⟩ := v1SessionRedsHaltedClamped_epoch0Red_size_and_costs
    hWin hW hℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
  have hB0 := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  rcases hB0 with ⟨_, _, _, _, _, hE, _, _⟩
  exact ⟨hSzD.trans hSz0, hcID.trans hcI0, hcSD.symm ▸ hcS0, hcFD.symm ▸ hcF0,
    (hTotD q).trans hE.1⟩

/-- Size, phase-cost, and `ratchetCostBudgetN` `totalCost` ceilings for `dynUniformStartRed` (`#26`). -/
theorem dynUniformStartRed_size_and_costs {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R := dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    R.size ≤ 2 ^ 25 ∧
    R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.finish.cost ≤ 2 ^ 22 * (q + 1) ∧
    R.totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).uniformStartRed
  have h0 : R₀ = uniformStartRedHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; rw [v1SessionRedsHaltedClamped_uniformStartRed]
    unfold uniformStartRedHalted; simp only [hℓ, ↓reduceIte]
  have hHas : hasTopIdKeyC (patchIdsInComp R₀.init) = true := by rw [h0]; rfl
  have hInst0 : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
    rw [h0]
    exact instDynComp_patch_initEpoch0GsTrackC_local ℓ C K Dh encPt encT decT lam
      defaultIdKey defaultIdKey
  obtain ⟨hSzD, hcID, hcSD, hcFD, hTotD⟩ := dynPatchInitOnlyRed_size_and_cost_le R₀ hInst0 hHas
  obtain ⟨hSz0, hcI0, hcS0, hcF0⟩ := v1SessionRedsHaltedClamped_uniformStartRed_size_and_costs
    hWin hW hℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
  have hB0 := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  rcases hB0 with ⟨_, _, _, _, _, _, hU, _⟩
  exact ⟨hSzD.trans hSz0, hcID.trans hcI0, hcSD.symm ▸ hcS0,
    (hcFD.symm ▸ hcF0).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q)),
    (hTotD q).trans hU.1⟩

/-- Size and phase-cost ceilings for `dynHop2PrgRedKTier1` (`#28`). -/
theorem dynHop2PrgRedKTier1_size_and_costs {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {j : ℕ} (hj : j < spkSwapHybridCount) :
    let R := dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j
    R.size ≤ 2 ^ 25 ∧
    R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.finish.cost ≤ 2 ^ 22 * (q + 1) :=
  let h := Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst.dynHop2PrgRedKTier1_size_and_costs
    hWin hW hℓ C K Dh encPt encT decT lam hj
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))⟩

/-- Size and phase-cost ceilings for `dynHop2PrfRedKTier1` (`#29`). -/
theorem dynHop2PrfRedKTier1_size_and_costs {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {j : ℕ} (hj : j < spkSwapHybridCount) :
    let R := dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j
    R.size ≤ 2 ^ 25 ∧
    R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.finish.cost ≤ 2 ^ 22 * (q + 1) :=
  let h := Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst.dynHop2PrfRedKTier1_size_and_costs
    hWin hW hℓ C K Dh encPt encT decT lam hj
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))⟩

private theorem ptStblC_sCost_pos {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    (s : (coinOnlyIface ℓ Pt).smp.Samp) (hs : (ptStblC ℓ Pt s).isSome = true) :
    1 ≤ (coinOnlyIface ℓ Pt).smp.sCost s := by
  rcases s with _ | _ | (_ | _ | _ | _)
  · cases hs
  · cases hs
  · exact Nat.le_refl 1
  · cases hs
  · cases hs
  · show 1 ≤ 12; decide

/-- Primitive `wOpSamp` query bound (`≤ ratchetCostBudgetN q (qep + 1)`) for `dynEpoch0Red`. -/
theorem dynEpoch0Red_wOpSamp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).totalQueries
      (wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rw [liftSessCoinBaseRed_totalQueries]
  have hEq := liftRed_dynEpoch0Red_totalQueries_eq (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    (primEmbR (sessPrimSpec ℓ Pt)) (coinEmb (sessPrimSpec ℓ Pt)) (ptStblC ℓ Pt)
    (wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
    (fun _ => 0) q
  rw [hEq]
  have hle := liftRed_totalQueries_wOpSamp_le_totalCost
    (I := coinOnlyIface ℓ Pt) (Emb := coinEmb (sessPrimSpec ℓ Pt))
    (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (stbl := ptStblC ℓ Pt)
    (fun o _ => atomicSessionOps_cost_pos o) ptStblC_sCost_pos
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q).epoch0Red q
  have hB0 := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  rcases hB0 with ⟨_, _, _, _, _, hE, _, _⟩
  exact hle.trans hE.1

/-- Primitive `wOpSamp` query bound (`≤ ratchetCostBudgetN q (qep + 1)`) for `dynUniformStartRed`. -/
theorem dynUniformStartRed_wOpSamp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).totalQueries
      (wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rw [liftSessCoinBaseRed_totalQueries]
  have hEq := liftRed_dynUniformStartRed_totalQueries_eq (Pt := Pt) ℓ C K Dh encPt encT decT lam
    qep q (primEmbR (sessPrimSpec ℓ Pt)) (coinEmb (sessPrimSpec ℓ Pt)) (ptStblC ℓ Pt)
    (wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
    (fun _ => 0) q
  rw [hEq]
  have hle := liftRed_totalQueries_wOpSamp_le_totalCost
    (I := coinOnlyIface ℓ Pt) (Emb := coinEmb (sessPrimSpec ℓ Pt))
    (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (stbl := ptStblC ℓ Pt)
    (fun o _ => atomicSessionOps_cost_pos o) ptStblC_sCost_pos
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q).uniformStartRed q
  have hB0 := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  rcases hB0 with ⟨_, _, _, _, _, _, hU, _⟩
  exact hle.trans hU.1

/-- Linear `wOpSampNonPtEq` primitive-query bound (`≤ spkHopBudgetN q qep ℓ`) for
`dynHop2PrgRedKTier1` (`#28`). -/
theorem dynHop2PrgRedKTier1_wOpSampNonPtEq_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {j : ℕ} (hj : j < spkSwapHybridCount) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ :=
  Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst.dynHop2PrgRedKTier1_wOpSampNonPtEq_le
    C K Dh encPt encT decT lam qep q hj

/-- Linear `wOpSampNonPtEq` primitive-query bound (`≤ spkHopBudgetN q qep ℓ`) for
`dynHop2PrfRedKTier1` (`#29`). -/
theorem dynHop2PrfRedKTier1_wOpSampNonPtEq_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {j : ℕ} (hj : j < spkSwapHybridCount) :
    (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)).totalQueries
      (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ :=
  Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst.dynHop2PrfRedKTier1_wOpSampNonPtEq_le
    C K Dh encPt encT decT lam qep q hj

/-- Game-challenge (`PtPrfG Pt`) query bound (`≤ q`) for `dynHop2PrfRedKTier1` (`#29`). -/
theorem dynHop2PrfRedKTier1_totalQueries_le {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {j : ℕ} (_hj : j < spkSwapHybridCount) :
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q :=
  Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst.dynHop2PrfRedKTier1_totalQueries_le
    C K Dh encPt encT decT lam qep q _hj

end SizeCostAndQueries

/-! ## §3. Closed Dynamic Runtime Bounds, `SimHoles` / `NatCodecHolesRB`, & Agreements -/

section DynamicRuntimeAndAgree

private theorem valFitsW_bv256 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (x : BitVec 256) : ValFitsW w (aEnc ℓ Pt) BV256 x := by
  change Fits w (BitCodec.encode x).length
  rw [encode_bitVec_length]
  exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)

private theorem patch_init_eq_of_real {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} {idA' idB' : IdentityKey}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R₁ R₂ R₀ R₀' : CostedReduction O I G Cd rIn aIn aOut out}
    (h₁ : R₁ = R₂) (h₀ : R₀ = R₀') (hσ : R₁.σ = R₀.σ) (hσ' : R₂.σ = R₀'.σ)
    (hPatch : instDynComp L idA' idB' (patchIdsInComp R₀'.init) = hσ' ▸ R₂.init) :
    instDynComp L idA' idB' (patchIdsInComp R₀.init) = hσ ▸ R₁.init := by
  subst h₁; subst h₀; cases Subsingleton.elim hσ hσ'; exact hPatch

private theorem eq_rec_handle_of_real {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {R₁ R₂ R₀ R₀' : CostedReduction O I G Cd rIn aIn aOut out}
    (h₁ : R₁ = R₂) (h₀ : R₀ = R₀') (hσ : R₁.σ = R₀.σ) (hσ' : R₂.σ = R₀'.σ)
    (hH : hσ' ▸ R₂.handle = R₀'.handle) :
    (hσ ▸ R₁.handle) = R₀.handle := by
  subst h₁; subst h₀; cases Subsingleton.elim hσ hσ'; exact hH

private theorem eq_rec_finish_of_real {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {R₁ R₂ R₀ R₀' : CostedReduction O I G Cd rIn aIn aOut out}
    (h₁ : R₁ = R₂) (h₀ : R₀ = R₀') (hσ : R₁.σ = R₀.σ) (hσ' : R₂.σ = R₀'.σ)
    (hF : hσ' ▸ R₂.finish = R₀'.finish) :
    (hσ ▸ R₁.finish) = R₀.finish := by
  subst h₁; subst h₀; cases Subsingleton.elim hσ hσ'; exact hF

/-- **Closed dynamic `#27` (`dynSpkLeakRedTier1`) `SessBaseTightRuntimeBounds`** (`0` residual
hypotheses). -/
noncomputable def dynSpkLeakRedTier1_tightRuntime {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessBaseTightRuntimeBounds n q hLaw hWin
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  let R₀ := spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam
    ℓ q (qepClamp qep q)
  have hR_id : ∀ idA' idB',
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA' idB' Dh encPt encT decT lam qep q).spkLeakRed =
        spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA' idB' lam ℓ q
          (qepClamp qep q) :=
    fun _ _ => by dsimp only [v1SpkHaltedTier1]; exact mkSpkCostedRedsHalted_spkLeakRed _ _ _ _
  have hReal : ∀ idA' idB',
      spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA' idB' lam ℓ q
          (qepClamp qep q) =
        spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA' idB' lam ℓ q
          (qepClamp qep q) := fun _ _ => by
    unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  have hOps₀ : RedOps (fun o => sessOkOpB o = true) R₀ := by
    have h := v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
      C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
    rwa [hR_id] at h
  have h0 : R₀ = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := hReal defaultIdKey defaultIdKey
  have hσ : ∀ idA' idB',
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA' idB' Dh encPt encT decT lam qep q).spkLeakRed.σ =
        R₀.σ := fun _ _ => by rw [hR_id, hReal]; dsimp only [R₀]; rw [hReal]; rfl
  exact sessBaseTightRuntimeBounds_dynPatchInitOnlyRed n q hLaw hWin (valFitsW_bv256 hWin.1)
    R₀ hOps₀ _ hσ
    (fun idA' idB' =>
      patch_init_eq_of_real ((hR_id idA' idB').trans (hReal idA' idB')) h0 (hσ idA' idB') rfl
        (instDynComp_patch_spkInitHaltedC_local ℓ C K Dh encPt encT decT lam idA' idB'))
    (fun idA' idB' =>
      eq_rec_handle_of_real ((hR_id idA' idB').trans (hReal idA' idB')) h0 (hσ idA' idB') rfl rfl)
    (fun idA' idB' =>
      eq_rec_finish_of_real ((hR_id idA' idB').trans (hReal idA' idB')) h0 (hσ idA' idB') rfl rfl)
    (fun idA' idB' =>
      v1SpkHaltedTier1_spkLeakRed_tightRuntime_lam hWin hLaw hPtFixed hnMin C K idA' idB'
        Dh encPt encT decT lam qep q hℓ hq32 hW)

/-- **Closed `SessBaseAdvSimHoles` for `dynSpkLeakRedTier1` (`#27`)**. -/
theorem dynSpkLeakRedTier1_simHoles {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let R := dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    SessBaseAdvSimHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (SessG ℓ))
      ((defaultIdKey, defaultIdKey), (0 : BitVec 256))
      hw0 q ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R := by
  obtain ⟨hSz, hcI, hcS, hcF⟩ := dynSpkLeakRedTier1_size_and_costs hWin hW hℓ C K Dh encPt encT
    decT lam
  exact sessBaseAdvSimHoles_tight_of_runtime hLaw hPtFixed hWin hW hℓ
    ((defaultIdKey, defaultIdKey), (0 : BitVec 256))
    (spkFlatInputTy2048_dynInTy_bv256 ℓ w n Pt hWin.2)
    (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (dynSpkLeakRedTier1_redOps_spqrSplit C K Dh encPt encT decT lam qep q)
    hSz hcI hcS hcF
    (dynSpkLeakRedTier1_tightRuntime hWin hLaw hPtFixed hnMin C K Dh encPt encT decT lam qep q
      hℓ hq32 hW)

/-- **Closed `AdvEq` agreement for dynamic `#27` (`dynSpkLeakRedTier1`) on `dynSessionRAMRedsTight`**. -/
theorem dynSpkLeakRed_agree_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
      AdvEq (M.spk.spkLeakRed s X) (evalSpkLeakRed R_spk.spkLeakRed s X) := by
  intro hw0 P_args R_dyn M R_spk s X hX
  have hR_id : R_spk.spkLeakRed =
      spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB 0 ℓ q (qepClamp qep q) := by
    dsimp only [R_spk, v1SpkHaltedTier1]; exact mkSpkCostedRedsHalted_spkLeakRed _ _ _ _
  have hRes := compileSessBaseAdv_runAdv_of_wOpSamp
    (extractPtPrfBaseWireBij ℓ Pt) (extractPtPrfBase_fwdU ℓ Pt)
    (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) hw0 q (q + 1)
    (spkHopBudgetN q qep ℓ) ((sessionClassesAbs Pt ℓ w n q).sess)
    (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n q
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q))
    (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q)
    (dynSpkLeakRedTier1_wOpSamp_le C K Dh encPt encT decT 0 qep q)
    (dynSpkLeakRedTier1_gameQueries_le C K Dh encPt encT decT 0 qep q)
    (dynSpkLeakRedTier1_simHoles hWin hLaw hPtFixed hnMin C K Dh encPt encT decT 0 qep q hℓ hq32 hW)
    ((idA, idB), s) X hX
  dsimp only [evalSpkLeakRed]
  rw [hR_id, ← dynSpkLeakRedTier1_eval ℓ C K idA idB Dh encPt encT decT 0 qep q s]
  exact hRes

/-- **Closed dynamic `#25` (`dynEpoch0Red`) `SessCoinTightRuntimeBounds`** (`0` residual
hypotheses). -/
noncomputable def dynEpoch0Red_tightRuntime {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
    obtain ⟨k, hk, hEq⟩ := hPtFixed
    exact fun p => (hEq p).trans_le (hk.trans (by decide))
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).epoch0Red
  have hR_id : ∀ idA' idB',
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA' idB'
        Dh encPt encT decT lam qep q).epoch0Red =
      epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA' idB' lam
        ℓ q (qepClamp qep q) := fun _ _ => by
    rw [v1SessionRedsHaltedClamped_epoch0Red]; unfold epoch0DistinguisherProgHalted
    simp only [hℓ, ↓reduceIte]
  have h0 : R₀ = epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := hR_id defaultIdKey defaultIdKey
  have hσ : ∀ idA' idB',
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA' idB'
        Dh encPt encT decT lam qep q).epoch0Red.σ = R₀.σ :=
    fun idA' idB' =>
      (congrArg CostedReduction.σ (hR_id idA' idB')).trans (congrArg CostedReduction.σ h0).symm
  exact sessCoinTightRuntimeBounds_dynPatchInitOnlyRed n q hLaw hWin
    (fun x : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256).denote =>
      ⟨valFitsW_bv256 hWin.1 x.1, valFitsW_bv256 hWin.1 x.2⟩)
    R₀
    (v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q)
    _ hσ
    (fun idA' idB' =>
      patch_init_eq_of_real (hR_id idA' idB') h0 (hσ idA' idB') rfl
        (instDynComp_patch_initEpoch0GsTrackC_local ℓ C K Dh encPt encT decT lam idA' idB'))
    (fun idA' idB' =>
      eq_rec_handle_of_real (hR_id idA' idB') h0 (hσ idA' idB') rfl rfl)
    (fun idA' idB' =>
      eq_rec_finish_of_real (hR_id idA' idB') h0 (hσ idA' idB') rfl rfl)
    (fun idA' idB' =>
      epoch0Red_tightRuntime ℓ w Pt hLaw hWin hPt768 C K Dh encPt encT decT lam idA' idB'
        hℓ hq32 hW)

/-- **Closed `SessCoinBaseSimHoles` for `dynEpoch0Red` (`#25`)**. -/
theorem dynEpoch0Red_simHoles {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let R := dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    SessCoinBaseSimHoles (gameOf (SessG ℓ))
      (fun x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote =>
        ((defaultIdKey, defaultIdKey), x.2))
      hw0 q ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R := by
  obtain ⟨hSz, hcI, hcS, hcF, _⟩ := dynEpoch0Red_size_and_costs hWin hW hℓ C K Dh encPt encT
    decT lam
  exact sessCoinBaseSimHoles_tight_of_runtime hLaw hPtFixed hWin hW hℓ
    (fun x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote =>
      ((defaultIdKey, defaultIdKey), x.2))
    (spkFlatInputTy2048_dynInTy_prod_bv256 ℓ w n Pt hWin.2)
    (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (dynEpoch0Red_redOps_spqrSplit C K Dh encPt encT decT lam qep q)
    hSz hcI hcS hcF
    (dynEpoch0Red_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam qep q hℓ hq32 hW)

/-- **Closed dynamic `#26` (`dynUniformStartRed`) `SessCoinTightRuntimeBounds`** (`0` residual
hypotheses). -/
noncomputable def dynUniformStartRed_tightRuntime {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
    obtain ⟨k, hk, hEq⟩ := hPtFixed
    exact fun p => (hEq p).trans_le (hk.trans (by decide))
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).uniformStartRed
  have hR_id : ∀ idA' idB',
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA' idB'
        Dh encPt encT decT lam qep q).uniformStartRed =
      uniformStartRedHaltedReal (Pt := Pt) C K Dh encPt encT decT idA' idB' lam
        ℓ q (qepClamp qep q) := fun _ _ => by
    rw [v1SessionRedsHaltedClamped_uniformStartRed]; unfold uniformStartRedHalted
    simp only [hℓ, ↓reduceIte]
  have h0 : R₀ = uniformStartRedHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := hR_id defaultIdKey defaultIdKey
  have hσ : ∀ idA' idB',
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA' idB'
        Dh encPt encT decT lam qep q).uniformStartRed.σ = R₀.σ :=
    fun idA' idB' =>
      (congrArg CostedReduction.σ (hR_id idA' idB')).trans (congrArg CostedReduction.σ h0).symm
  exact sessCoinTightRuntimeBounds_dynPatchInitOnlyRed n q hLaw hWin
    (fun x : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256).denote =>
      ⟨valFitsW_bv256 hWin.1 x.1, valFitsW_bv256 hWin.1 x.2⟩)
    R₀
    (v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q)
    _ hσ
    (fun idA' idB' =>
      patch_init_eq_of_real (hR_id idA' idB') h0 (hσ idA' idB') rfl
        (instDynComp_patch_initEpoch0GsTrackC_local ℓ C K Dh encPt encT decT lam idA' idB'))
    (fun idA' idB' =>
      eq_rec_handle_of_real (hR_id idA' idB') h0 (hσ idA' idB') rfl rfl)
    (fun idA' idB' =>
      eq_rec_finish_of_real (hR_id idA' idB') h0 (hσ idA' idB') rfl rfl)
    (fun idA' idB' =>
      uniformStartRed_tightRuntime ℓ w Pt hLaw hWin hPt768 C K Dh encPt encT decT lam idA' idB'
        hℓ hq32 hW)

/-- **Closed `SessCoinBaseSimHoles` for `dynUniformStartRed` (`#26`)**. -/
theorem dynUniformStartRed_simHoles {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let R := dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    SessCoinBaseSimHoles (gameOf (SessG ℓ))
      (fun x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote =>
        ((defaultIdKey, defaultIdKey), x.2))
      hw0 q ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R := by
  obtain ⟨hSz, hcI, hcS, hcF, _⟩ := dynUniformStartRed_size_and_costs hWin hW hℓ C K Dh encPt encT
    decT lam
  exact sessCoinBaseSimHoles_tight_of_runtime hLaw hPtFixed hWin hW hℓ
    (fun x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote =>
      ((defaultIdKey, defaultIdKey), x.2))
    (spkFlatInputTy2048_dynInTy_prod_bv256 ℓ w n Pt hWin.2)
    (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (dynUniformStartRed_redOps_spqrSplit C K Dh encPt encT decT lam qep q)
    hSz hcI hcS hcF
    (dynUniformStartRed_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam qep q hℓ hq32 hW)

/-- **Closed `PrgEq` agreements for dynamic `#25` (`epoch0Red`) and `#26` (`uniformStartRed`)
on `dynSessionRAMRedsTight`**. -/
theorem dynOuterCoin_agree_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    (∀ X, (sessionClassesAbs Pt ℓ w n q).sess X → PrgEq (M.epoch0Red X) (M_cl.epoch0Red X)) ∧
    (∀ X, (sessionClassesAbs Pt ℓ w n q).sess X →
      PrgEq (M.uniformStartRed X) (M_cl.uniformStartRed X)) := by
  intro hw0 P_args R_dyn M M_cl
  obtain ⟨_, _, _, _, hTotE⟩ := dynEpoch0Red_size_and_costs hWin hW hℓ C K Dh encPt encT decT 0
  obtain ⟨_, _, _, _, hTotU⟩ := dynUniformStartRed_size_and_costs hWin hW hℓ C K Dh encPt encT
    decT 0
  refine ⟨fun X hX rc => ?_, fun X hX rc => ?_⟩
  · have hRes := compileSessCoinBase_runCoin (gameOf (SessG ℓ))
      (fun x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote =>
        ((defaultIdKey, defaultIdKey), x.2)) hw0 q
      (ratchetCostBudgetN q (qep + 1)) ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n q
        (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q))
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q)
      hTotE
      (dynEpoch0Red_simHoles hWin hLaw hPtFixed C K Dh encPt encT decT 0 qep q hℓ hq32 hW)
      ((idA, idB), rc) X hX
    dsimp only [M_cl, dslMaps]
    rw [← dynEpoch0Red_eval ℓ C K idA idB Dh encPt encT decT 0 qep q rc (fun _ => X)]
    exact hRes
  · have hRes := compileSessCoinBase_runCoin (gameOf (SessG ℓ))
      (fun x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote =>
        ((defaultIdKey, defaultIdKey), x.2)) hw0 q
      (ratchetCostBudgetN q (qep + 1)) ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n q
        (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q))
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q)
      hTotU
      (dynUniformStartRed_simHoles hWin hLaw hPtFixed C K Dh encPt encT decT 0 qep q hℓ hq32 hW)
      ((idA, idB), rc) X hX
    dsimp only [M_cl, dslMaps]
    rw [← dynUniformStartRed_eval ℓ C K idA idB Dh encPt encT decT 0 qep q rc (fun _ => X)]
    exact hRes

private theorem smRBits_none_len_le (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (t : (SessG ℓ).Domain) :
    (smRBits (Pt := Pt) t ((none, (none, none)) : (smRT GhostStT).denote)).length ≤
      spkSessRespCap ℓ := by
  rcases t with (((_ | _) | _) | _) | _ <;>
    (change 1 ≤ 128 * ℓ + 2 ^ 27; omega)

private def noPtEqExtE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op (Sum.inl o) a => !isPtEqOp o && noPtEqExtE a
  | _, _, .op (Sum.inr _) a => noPtEqExtE a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noPtEqExtE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noPtEqExtE a && noPtEqExtE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noPtEqExtE a && noPtEqExtE b && noPtEqExtE c

private def noPtEqExtC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => noPtEqExtE e
  | _, _, .bind c k => noPtEqExtC c && noPtEqExtC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    noPtEqExtE b && noPtEqExtC c && noPtEqExtC d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    noPtEqExtE e && noPtEqExtC b
  | _, _, .consumeFirstM _ l p mk => noPtEqExtE l && noPtEqExtC p && noPtEqExtE mk
  | _, _, .foldM _ l z f => noPtEqExtE l && noPtEqExtE z && noPtEqExtC f

private theorem noPtEqExtE_liftStaticE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      noPtEqExtE (liftStaticE e) = noPtEqE e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by simp only [liftStaticE, noPtEqExtE, noPtEqE, noPtEqExtE_liftStaticE a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => noPtEqExtE_liftStaticE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b | _, _, .tget a b | _, _, .letE a b => by
    simp only [liftStaticE, noPtEqExtE, noPtEqE, noPtEqExtE_liftStaticE a, noPtEqExtE_liftStaticE b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
    simp only [liftStaticE, noPtEqExtE, noPtEqE, noPtEqExtE_liftStaticE a,
      noPtEqExtE_liftStaticE b, noPtEqExtE_liftStaticE c]

private theorem noPtEqExtC_liftStaticC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t),
      noPtEqExtC (liftStaticC c) = noPtEqC c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => noPtEqExtE_liftStaticE e
  | _, _, .bind c k => by
    simp only [liftStaticC, noPtEqExtC, noPtEqC, noPtEqExtC_liftStaticC c, noPtEqExtC_liftStaticC k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
    simp only [liftStaticC, noPtEqExtC, noPtEqC, noPtEqExtE_liftStaticE b,
      noPtEqExtC_liftStaticC c, noPtEqExtC_liftStaticC d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
    simp only [liftStaticC, noPtEqExtC, noPtEqC, noPtEqExtE_liftStaticE e, noPtEqExtC_liftStaticC b]
  | _, _, .consumeFirstM _ l p mk => by
    simp only [liftStaticC, noPtEqExtC, noPtEqC, noPtEqExtE_liftStaticE l,
      noPtEqExtC_liftStaticC p, noPtEqExtE_liftStaticE mk]
  | _, _, .foldM _ l z f => by
    simp only [liftStaticC, noPtEqExtC, noPtEqC, noPtEqExtE_liftStaticE l,
      noPtEqExtE_liftStaticE z, noPtEqExtC_liftStaticC f]

private theorem noPtEqExtE_patchIdPairExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    {a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ u}
    (ha : noPtEqE a = true) :
    ∀ a', patchIdPairExpr a = some a' → noPtEqExtE a' = true := by
  cases a with
  | pair p restE =>
    cases p with
    | pair k₁ k₂ =>
      dsimp only [noPtEqE] at ha
      rw [Bool.and_eq_true] at ha
      dsimp only [patchIdPairExpr, patchIdPairFst]
      unfold patchIdPairBound
      split
      · intro a' ha'
        cases ha'
        simp only [noPtEqExtE, dynIdKeyE, noPtEqExtE_liftStaticE, ha.2, Bool.and_self]
      · intro _ h; cases h
    | _ => intro _ h; cases h
  | _ => intro _ h; cases h

private theorem noPtEqExtE_patchIdsInExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t},
      noPtEqE e = true → noPtEqExtE (patchIdsInExpr e) = true
  | _, _, .pair a b, he => by
    dsimp only [noPtEqE] at he
    rw [Bool.and_eq_true] at he
    simp only [patchIdsInExpr, noPtEqExtE, noPtEqExtE_patchIdsInExpr he.1,
      noPtEqExtE_patchIdsInExpr he.2, Bool.and_self]
  | _, _, .fst a, he => by
    dsimp only [noPtEqE] at he
    simp only [patchIdsInExpr, noPtEqExtE, noPtEqExtE_patchIdsInExpr he]
  | _, _, .letE a b, he => by
    dsimp only [noPtEqE] at he
    rw [Bool.and_eq_true] at he
    dsimp only [patchIdsInExpr]
    cases hp : patchIdPairExpr a with
    | some a' =>
      simp only [noPtEqExtE, noPtEqExtE_patchIdPairExpr he.1 a' hp, noPtEqExtE_liftStaticE,
        he.2, Bool.and_self]
    | none =>
      simp only [noPtEqExtE, noPtEqExtE_patchIdsInExpr he.1, noPtEqExtE_patchIdsInExpr he.2,
        Bool.and_self]
  | _, _, .var _, he | _, _, .unit, he | _, _, .bool _, he | _, _, .nat _, he
  | _, _, .none, he | _, _, .nil, he | _, _, .op _ _, he | _, _, .mulK _ _, he
  | _, _, .divK _ _, he | _, _, .modK _ _, he | _, _, .not _, he | _, _, .snd _, he
  | _, _, .inl _, he | _, _, .inr _, he | _, _, .some _, he | _, _, .len _, he
  | _, _, .tconst _, he | _, _, .add _ _, he | _, _, .sub _ _, he | _, _, .lt _ _, he
  | _, _, .eqN _ _, he | _, _, .and _ _, he | _, _, .cons _ _, he | _, _, .take _ _, he
  | _, _, .appendL _ _ _, he | _, _, .findB _ _ _, he | _, _, .anyB _ _ _, he
  | _, _, .mapB _ _ _, he | _, _, .tget _ _, he | _, _, .ite _ _ _, he
  | _, _, .caseOpt _ _ _, he | _, _, .caseSum _ _ _, he | _, _, .foldrB _ _ _ _, he
  | _, _, .tset _ _ _, he => by
    dsimp only [patchIdsInExpr]; rw [noPtEqExtE_liftStaticE]; exact he

private theorem noPtEqExtC_patchIdsInComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t},
      noPtEqC c = true → noPtEqExtC (patchIdsInComp c) = true
  | _, _, .ret _, hc => noPtEqExtE_patchIdsInExpr hc
  | _, _, .bind _ _, hc => by
    dsimp only [noPtEqC] at hc
    rw [Bool.and_eq_true] at hc
    simp only [patchIdsInComp, noPtEqExtC, noPtEqExtC_patchIdsInComp hc.1,
      noPtEqExtC_patchIdsInComp hc.2, Bool.and_self]
  | _, _, .sample _ _, hc | _, _, .query _ _, hc | _, _, .ite _ _ _, hc
  | _, _, .caseOpt _ _ _, hc | _, _, .caseSum _ _ _, hc | _, _, .iter _ _ _, hc
  | _, _, .findM _ _ _, hc | _, _, .anyM _ _ _, hc | _, _, .mapM _ _ _, hc
  | _, _, .consumeFirstM _ _ _ _, hc | _, _, .foldM _ _ _ _, hc => by
    dsimp only [patchIdsInComp]; rw [noPtEqExtC_liftStaticC]; exact hc

private theorem noPtEqE_elimDynExpr_of_ext {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t),
      noLIdsE e = true → noPtEqExtE e = true →
      noPtEqE (elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) e) = true
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil => fun _ _ => rfl
  | _, _, .op (Sum.inl o) a => fun hL hP => by
    dsimp only [noLIdsE, noPtEqExtE] at hL hP
    rw [Bool.and_eq_true] at hP
    simp only [elimDynExpr, noPtEqE, hP.1, noPtEqE_elimDynExpr_of_ext a hL hP.2, Bool.and_self]
  | _, _, .op (Sum.inr (.idKey isB)) a => fun hL hP => by
    have ih := noPtEqE_elimDynExpr_of_ext a hL hP
    cases isB <;> dsimp only [elimDynExpr, noPtEqE, isPtEqOp] <;> rw [ih] <;> rfl
  | _, _, .op (Sum.inr (.lIds66 _)) _ => fun hL _ => Bool.noConfusion hL
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a
  | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a =>
    fun hL hP => noPtEqE_elimDynExpr_of_ext a hL hP
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b
  | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b
  | _, _, .tget a b | _, _, .letE a b => fun hL hP => by
    dsimp only [noLIdsE, noPtEqExtE] at hL hP
    rw [Bool.and_eq_true] at hL hP
    simp only [elimDynExpr, noPtEqE, noPtEqE_elimDynExpr_of_ext a hL.1 hP.1,
      noPtEqE_elimDynExpr_of_ext b hL.2 hP.2, Bool.and_self]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => fun hL hP => by
    dsimp only [noLIdsE, noPtEqExtE] at hL hP
    rw [Bool.and_eq_true, Bool.and_eq_true] at hL hP
    simp only [elimDynExpr, noPtEqE, noPtEqE_elimDynExpr_of_ext a hL.1.1 hP.1.1,
      noPtEqE_elimDynExpr_of_ext b hL.1.2 hP.1.2,
      noPtEqE_elimDynExpr_of_ext c hL.2 hP.2, Bool.and_self]

private theorem noPtEqC_elimDynComp_of_ext {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I Γ t),
      noLIdsC c = true → noPtEqExtC c = true →
      noPtEqC (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) c) = true
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e =>
    fun hL hP => noPtEqE_elimDynExpr_of_ext e hL hP
  | _, _, .bind c k => fun hL hP => by
    dsimp only [noLIdsC, noPtEqExtC] at hL hP
    rw [Bool.and_eq_true] at hL hP
    simp only [elimDynComp, noPtEqC, noPtEqC_elimDynComp_of_ext c hL.1 hP.1,
      noPtEqC_elimDynComp_of_ext k hL.2 hP.2, Bool.and_self]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => fun hL hP => by
    dsimp only [noLIdsC, noPtEqExtC] at hL hP
    rw [Bool.and_eq_true, Bool.and_eq_true] at hL hP
    simp only [elimDynComp, noPtEqC, noPtEqE_elimDynExpr_of_ext b hL.1.1 hP.1.1,
      noPtEqC_elimDynComp_of_ext c hL.1.2 hP.1.2,
      noPtEqC_elimDynComp_of_ext d hL.2 hP.2, Bool.and_self]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b
  | _, _, .mapM _ e b => fun hL hP => by
    dsimp only [noLIdsC, noPtEqExtC] at hL hP
    rw [Bool.and_eq_true] at hL hP
    simp only [elimDynComp, noPtEqC, noPtEqE_elimDynExpr_of_ext e hL.1 hP.1,
      noPtEqC_elimDynComp_of_ext b hL.2 hP.2, Bool.and_self]
  | _, _, .consumeFirstM _ l p mk => fun hL hP => by
    dsimp only [noLIdsC, noPtEqExtC] at hL hP
    rw [Bool.and_eq_true, Bool.and_eq_true] at hL hP
    simp only [elimDynComp, noPtEqC, noPtEqE_elimDynExpr_of_ext l hL.1.1 hP.1.1,
      noPtEqC_elimDynComp_of_ext p hL.1.2 hP.1.2,
      noPtEqE_elimDynExpr_of_ext mk hL.2 hP.2, Bool.and_self]
  | _, _, .foldM _ l z f => fun hL hP => by
    dsimp only [noLIdsC, noPtEqExtC] at hL hP
    rw [Bool.and_eq_true, Bool.and_eq_true] at hL hP
    simp only [elimDynComp, noPtEqC, noPtEqE_elimDynExpr_of_ext l hL.1.1 hP.1.1,
      noPtEqE_elimDynExpr_of_ext z hL.1.2 hP.1.2,
      noPtEqC_elimDynComp_of_ext f hL.2 hP.2, Bool.and_self]

private theorem noPtEqC_compCoinToPrf {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t),
      noPtEqC (compCoinToPrf c) = noPtEqC c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query q _ => Empty.elim q
  | _, _, .bind c k => by
    simp only [compCoinToPrf, noPtEqC, noPtEqC_compCoinToPrf c, noPtEqC_compCoinToPrf k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
    simp only [compCoinToPrf, noPtEqC, noPtEqC_compCoinToPrf c, noPtEqC_compCoinToPrf d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
    simp only [compCoinToPrf, noPtEqC, noPtEqC_compCoinToPrf b]

private theorem noPtEqC_drawBoolCoin {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    noPtEqC (drawBoolCoin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)) = true := rfl

private theorem noPtEqC_draw256Coin {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    noPtEqC (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)) = true := rfl

private theorem noPtEqC_hop2InitBodyTrackC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA' idB' : IdentityKey) (lam : Pt) (j : ℕ) :
    noPtEqC (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA' idB' lam j) =
      true := by
  let Γ6 : List (Ty (atomicSig ℓ Pt)) :=
    [BV256, BV256, BV256, BV256, BV256, .bool, .prod BV256 (hop2ChallTy ℓ Pt)]
  have hno_gs : noPtEqE
      (wk1Expr (Γ := Γ6)
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA' idB'))) =
        true := by
    rw [wk1Expr_eq_renameM, noPtEqE_renameM]
    exact noPtEqE_liftExpr _
  by_cases hj0 : j = 0
  · subst hj0
    simp only [hop2InitBodyTrackC, ↓reduceIte]
    dsimp only [hstMk, stMk, auxMk, initKemTrackAtomicE, initV1BraidStAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet,
      sPureOp, sessPureOp, sessSpqrKemOp, sGroupOp, sessGroupOp,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      noPtEqC, noPtEqE, isPtEqOp]
    rw [noPtEqC_drawBoolCoin, noPtEqC_draw256Coin, noPtEqC_draw256Coin, noPtEqC_draw256Coin,
      noPtEqC_draw256Coin, noPtEqC_draw256Coin, hno_gs]
    rfl
  · simp only [hop2InitBodyTrackC, hj0, ↓reduceIte]
    dsimp only [hstMk, stMk, auxMk, initKemTrackAtomicE, initV1BraidStAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet,
      sPureOp, sessPureOp, sessSpqrKemOp, sGroupOp, sessGroupOp,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      noPtEqC, noPtEqE, isPtEqOp]
    rw [noPtEqC_drawBoolCoin, noPtEqC_draw256Coin, noPtEqC_draw256Coin, noPtEqC_draw256Coin,
      noPtEqC_draw256Coin, noPtEqC_draw256Coin, hno_gs]
    rfl

private theorem noPtEqC_hop2InitPrfTrackC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA' idB' : IdentityKey) (lam : Pt) (j : ℕ) :
    noPtEqC (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA' idB' lam j) =
      true := by
  dsimp only [hop2InitPrfTrackC]
  rw [noPtEqC_compCoinToPrf]
  dsimp only [noPtEqC, noPtEqE]
  rw [noPtEqC_draw256Coin, noPtEqC_draw256Coin, wk1Comp_eq_renameM, noPtEqC_renameM,
    noPtEqC_hop2InitBodyTrackC]
  rfl

private theorem exprOps_of_noPtEqE_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      noPtEqE e = true → ExprOps (fun o => isPtEqOp o = false) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
      fun _ => trivial
  | _, _, .op _ a => fun h => by
      obtain ⟨hno_o, ha⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨Bool.not_eq_true _ |>.mp (by simpa using hno_o), exprOps_of_noPtEqE_local a ha⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOps_of_noPtEqE_local a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => fun h =>
      ⟨exprOps_of_noPtEqE_local a (Bool.and_eq_true_iff.mp h).1,
        exprOps_of_noPtEqE_local b (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE_local a h1, exprOps_of_noPtEqE_local b h2,
        exprOps_of_noPtEqE_local c h3⟩

private theorem compOps_of_noPtEqC_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t),
      noPtEqC c = true → CompOps (fun o => isPtEqOp o = false) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOps_of_noPtEqE_local e
  | _, _, .bind c k => fun h =>
      ⟨compOps_of_noPtEqC_local c (Bool.and_eq_true_iff.mp h).1,
        compOps_of_noPtEqC_local k (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE_local b h1, compOps_of_noPtEqC_local c h2,
        compOps_of_noPtEqC_local d h3⟩
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => fun h =>
      ⟨exprOps_of_noPtEqE_local e (Bool.and_eq_true_iff.mp h).1,
        compOps_of_noPtEqC_local b (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .consumeFirstM _ l p mk => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE_local l h1, compOps_of_noPtEqC_local p h2,
        exprOps_of_noPtEqE_local mk h3⟩
  | _, _, .foldM _ l z f => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE_local l h1, exprOps_of_noPtEqE_local z h2,
        compOps_of_noPtEqC_local f h3⟩

private theorem queriesIn_true_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn (fun _ => True) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_true_local c, queriesIn_true_local k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true_local b

private theorem queriesIn_noPtEq_liftC_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T')
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (stbl : SampQTbl I T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t)
    (hno : noPtEqC c = true) :
    QueriesIn
      (fun g : (withOpQ I Emb tbl stbl).Tag =>
        match g with
        | .inl ⟨o, _⟩ => isPtEqOp o = false
        | _ => True)
      (liftC I Emb tbl stbl c) :=
  queriesIn_liftC
    (U := fun g : (withOpQ I Emb tbl stbl).Tag =>
      match g with
      | .inl ⟨o, _⟩ => isPtEqOp o = false
      | _ => True)
    (fun _ _ => trivial) c
    (CompOps.mono
      (P := fun o => isPtEqOp o = false)
      (Q := fun o => ∀ (h : (tbl o).isSome = true),
        (match (Sum.inl ⟨o, h⟩ : (withOpQ I Emb tbl stbl).Tag) with
         | .inl ⟨o', _⟩ => isPtEqOp o' = false
         | _ => True))
      (fun _ h _ => h) c (compOps_of_noPtEqC_local c hno))
    (queriesIn_true_local c)

private theorem unqueryPtEqC_eq_self_of_queriesIn_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      QueriesIn (fun g => (ptEqTag? g).isNone = true) cm →
      unqueryPtEqC ptEqTag? cm = cm
  | _, _, .ret _ | _, _, .sample _ _ => fun _ => rfl
  | _, _, .query g _ => fun h => by
      dsimp only [unqueryPtEqC]
      cases hp : ptEqTag? g with
      | none => rfl
      | some _ => simp [QueriesIn, hp] at h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      fun ⟨h1, h2⟩ => by
        dsimp only [unqueryPtEqC]
        rw [unqueryPtEqC_eq_self_of_queriesIn_local ptEqTag? c h1,
          unqueryPtEqC_eq_self_of_queriesIn_local ptEqTag? k h2]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      fun h => by
        dsimp only [unqueryPtEqC]
        rw [unqueryPtEqC_eq_self_of_queriesIn_local ptEqTag? b h]

private theorem queriesIn_dropSamplePtC_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T}
    {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp J) Γ t)
      (hno : noSamp isSamplePt cm = true),
      QueriesIn (I := withAtomicSmp J) U cm →
      QueriesIn (I := withBaseSmp J) U (dropSamplePtC cm hno)
  | _, _, .ret _ => fun _ _ => trivial
  | _, _, .sample s _ => by
      rcases s with _ | _ | (_ | _ | _ | _) <;>
        exact fun hno _ => by first | exact Bool.noConfusion hno | exact trivial
  | _, _, .query _ _ => fun _ h => h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      fun _ h => ⟨queriesIn_dropSamplePtC_local c _ h.1, queriesIn_dropSamplePtC_local k _ h.2⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      fun _ h => queriesIn_dropSamplePtC_local b _ h

private theorem unqueryPtEqC_coin_local {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t)
    (hno : noPtEqC c = true) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    unqueryPtEqC (J := reSampI _ f) ptEqTagCoin?
      (reSampC f (dropSamplePtC
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c))) =
    reSampC f (dropSamplePtC
      (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c)
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c)) := by
  intro f
  apply unqueryPtEqC_eq_self_of_queriesIn_local
  refine (queriesIn_reSampC f (fun g => (ptEqTagCoin? g).isNone = true) _).mpr ?_
  apply queriesIn_dropSamplePtC_local (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
  refine QueriesIn.mono ?_ _
    (queriesIn_noPtEq_liftC_local (coinOnlyIface ℓ Pt) _ _ _ c hno)
  rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) h
  · exact rfl
  · exact rfl
  · cases o <;> first | exact Bool.noConfusion h | exact rfl
  · exact rfl
  · exact rfl
  · exact rfl

private theorem unqueryPtEqC_base_local {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ t)
    (hno : noPtEqC c = true) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    unqueryPtEqC (J := reSampI _ f) ptEqTagBase?
      (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) c)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) c))) =
    reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt))
      (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) c)
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) c)) := by
  intro f
  apply unqueryPtEqC_eq_self_of_queriesIn_local
  refine (queriesIn_reSampC f (fun g => (ptEqTagBase? g).isNone = true) _).mpr ?_
  apply queriesIn_dropSamplePtC_local
    (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
  refine QueriesIn.mono ?_ _
    (queriesIn_noPtEq_liftC_local (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) _ _ _ c hno)
  rintro (⟨(((p | _) | o) | _) | _, _⟩ | (_ | _)) h
  · exact rfl
  · exact rfl
  · cases o <;> first | exact Bool.noConfusion h | exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl

private def hop2CoinRuntimeBounds_of_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {hLaw : LawfulBitCodec Pt} {hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768}
    {hWin : RAMWordWindow w}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    {R₁ R₂ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool}
    (h : R₁ = R₂) (hr : Hop2CoinRuntimeBounds n q hLaw hPt768 hWin R₂) :
    Hop2CoinRuntimeBounds n q hLaw hPt768 hWin R₁ := by
  subst h; exact hr

private def hop2BaseRuntimeBounds_of_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {hLaw : LawfulBitCodec Pt} {hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768}
    {hWin : RAMWordWindow w}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    {R₁ R₂ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool}
    (h : R₁ = R₂) (hr : Hop2BaseRuntimeBounds n q hLaw hPt768 hWin R₂) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin R₁ := by
  subst h; exact hr

private theorem gsupp_mem_of_eq {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : AnsPred I} {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + wireSpec I) α} (h : oa₁ = oa₂) {v : α}
    (hv : v ∈ gsupp I P oa₁) : v ∈ gsupp I P oa₂ := by
  subst h; exact hv

private theorem fitsComp_of_comp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {P : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {c₁ c₂ : Comp O I Γ t} (hc : c₁ = c₂) {ρ : Env Γ}
    (h : Computational.Proofs.WordRAM.Compile.Spec.compFitsW w enc P c₂ ρ) :
    Computational.Proofs.WordRAM.Compile.Spec.compFitsW w enc P c₁ ρ := by
  subst hc; exact h

private theorem dynCost_eq_of_comp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : AnsPred I}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {c₁ c₂ : Comp O I Γ t} (hc : c₁ = c₂) (ρ : Env Γ) :
    Computational.Proofs.WordRAM.Compile.DynSites.dynX P W c₁ ρ =
      Computational.Proofs.WordRAM.Compile.DynSites.dynX P W c₂ ρ := by
  subst hc; rfl

private theorem dynPatch_coin_init_fits_and_dyn {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn σ : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
        [rIn] (.prod .unit σ))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [σ, .bool] .bool)
    (hOps_id : ∀ idA' idB', RedOps (fun o => sessOkOpB o = true)
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool))
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hRun' : ∀ idA' idB', Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool))
    (x : (dynInTy rIn).denote) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R₀' : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
      { σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
    Computational.Proofs.WordRAM.Compile.Spec.compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
        (dynPatchInitOnlyRed L R₀'))).init
      (.cons x .nil) ∧
    Computational.Proofs.WordRAM.Compile.DynSites.dynX (I := reSampI J f)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
        (dynPatchInitOnlyRed L R₀'))).init
      (.cons x .nil) ≤ spkSessXI ℓ q n := by
  intro hw0 J f L R₀'
  let R₀_dummy : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
    { σ := σ
      init := init_id defaultIdKey defaultIdKey
      handle := .ret (.pair (.pair .none (.pair .none .none)) (.var .zero))
      finish := .ret (.bool false) }
  let R_id_dummy : IdentityKey → IdentityKey →
      CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
    fun idA' idB' =>
      { σ := σ
        init := init_id idA' idB'
        handle := .ret (.pair (.pair .none (.pair .none .none)) (.var .zero))
        finish := .ret (.bool false) }
  have hOps₀_dummy : RedOps (fun o => sessOkOpB o = true) R₀_dummy :=
    ⟨(hOps_id defaultIdKey defaultIdKey).1, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩
  have hUqStatic : ∀ idA' idB',
      (unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
          ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
            CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
              (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)))).init =
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam (R_id_dummy idA' idB'))).init :=
    fun idA' idB' => unqueryPtEqC_coin_local hw0 (init_id idA' idB') (hNoPtStatic idA' idB')
  have hW_eq := hop2CoinDynKit_W_eq ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1
  let hRun_dummy : ∀ idA' idB', SessCoinTightRuntimeBounds n q hLaw hWin (R_id_dummy idA' idB') :=
    fun idA' idB' =>
      have hOpsD := reSamp_liftSessCoinBaseRed_redOps_spqrSplit f
        (show RedOps (fun o => sessOkOpB o = true) (R_id_dummy idA' idB') from
          ⟨(hOps_id idA' idB').1, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩)
      { Reach := fun _ _ _ => True
        hio := fun x =>
          { sitesInit := sitesOK_of_compOps _ _ _ hOpsD.1
            dynInit := by
              have hd := ((hRun' idA' idB').hio x).dynInit
              dsimp only [J, f] at hUqStatic hd ⊢
              rw [hUqStatic idA' idB', hW_eq] at hd
              exact hd
            sitesStep := fun _ _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsD.2.1
            dynStep := fun _ _ _ _ _ _ => Nat.zero_le _
            sitesFin := fun _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsD.2.2
            dynFin := fun _ _ _ _ _ => Nat.zero_le _ }
        smR := fun _ _ t _ _ _ _ v hv => by
          cases mem_gsupp_pure hv
          exact smRBits_none_len_le ℓ t
        fitsInit := fun x => by
          have hf := (hRun' idA' idB').fitsInit x
          dsimp only [J, f] at hUqStatic hf ⊢
          rwa [hUqStatic idA' idB'] at hf
        fitsStep := fun _ _ _ _ _ _ _ => ⟨⟨trivial, trivial, trivial⟩, trivial⟩
        fitsFin := fun _ _ _ _ _ _ => trivial
        reachInit := fun _ _ _ => trivial
        reachStep := fun _ _ _ _ _ _ _ _ _ => trivial }
  let hDynDummy : SessCoinTightRuntimeBounds n q hLaw hWin (dynPatchInitOnlyRed L R₀_dummy) :=
    sessCoinTightRuntimeBounds_dynPatchInitOnlyRed n q hLaw hWin hInFit R₀_dummy hOps₀_dummy
      R_id_dummy (fun _ _ => rfl) hInstPatch (fun _ _ => rfl) (fun _ _ => rfl) hRun_dummy
  have hInitDummy :
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
        (dynPatchInitOnlyRed L R₀'))).init =
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
        (dynPatchInitOnlyRed L R₀_dummy))).init := rfl
  exact ⟨fitsComp_of_comp_eq hInitDummy (hDynDummy.fitsInit x),
    (dynCost_eq_of_comp_eq hInitDummy (.cons x .nil)).trans_le ((hDynDummy.hio x).dynInit)⟩

private theorem noLIdsE_liftStaticE_local {ℓ : ℕ} {Pt : Type}
    {O : _root_.ReductionDsl.Ops (_root_.ReductionDsl.atomicSig ℓ Pt)} :
    ∀ {Γ : List (_root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt))}
      {t : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
      (e : _root_.ReductionDsl.Expr O Γ t),
      noLIdsE (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticE e) = true
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a
  | _, _, .op _ a => noLIdsE_liftStaticE_local a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b =>
      Bool.and_eq_true_iff.mpr ⟨noLIdsE_liftStaticE_local a, noLIdsE_liftStaticE_local b⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c =>
      Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨noLIdsE_liftStaticE_local a, noLIdsE_liftStaticE_local b⟩,
         noLIdsE_liftStaticE_local c⟩

private theorem patchIdsInExpr_ind_local {ℓ : ℕ} {Pt : Type}
    {O : _root_.ReductionDsl.Ops (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (PE : ∀ {Γ t}, _root_.ReductionDsl.Expr (dynExtOps O) Γ t → Prop)
    (hStaticE : ∀ {Γ t} (e : _root_.ReductionDsl.Expr O Γ t),
      PE (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticE e))
    (hPair : ∀ {Γ a b} (ea : _root_.ReductionDsl.Expr (dynExtOps O) Γ a)
      (eb : _root_.ReductionDsl.Expr (dynExtOps O) Γ b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.pair ea eb))
    (hFst : ∀ {Γ a b} (ea : _root_.ReductionDsl.Expr (dynExtOps O) Γ (.prod a b)),
      noLIdsE ea = true → PE ea → PE (.fst ea))
    (hLet : ∀ {Γ a b} (ea : _root_.ReductionDsl.Expr (dynExtOps O) Γ a)
      (eb : _root_.ReductionDsl.Expr (dynExtOps O) (a :: Γ) b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.letE ea eb))
    (hIds : ∀ {Γ}, PE (Γ := Γ) (.pair (dynIdKeyE false) (dynIdKeyE true))) :
    ∀ {Γ t} (e₀ : _root_.ReductionDsl.Expr O Γ t), PE (patchIdsInExpr e₀)
  | _, _, .pair a b =>
      hPair _ _ (Computational.Proofs.WordRAM.Session.DynIdsCompile.noLIdsE_patchIdsInExpr a)
        (Computational.Proofs.WordRAM.Session.DynIdsCompile.noLIdsE_patchIdsInExpr b)
        (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds a)
        (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds b)
  | _, _, .fst a =>
      hFst _ (Computational.Proofs.WordRAM.Session.DynIdsCompile.noLIdsE_patchIdsInExpr a)
        (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds a)
  | _, _, .letE a b => by
      dsimp only [patchIdsInExpr]
      cases hp : patchIdPairExpr a with
      | none =>
          exact hLet _ _
            (Computational.Proofs.WordRAM.Session.DynIdsCompile.noLIdsE_patchIdsInExpr a)
            (Computational.Proofs.WordRAM.Session.DynIdsCompile.noLIdsE_patchIdsInExpr b)
            (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds a)
            (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds b)
      | some _ =>
          cases a with
          | pair p restE =>
              cases p with
              | pair _ _ =>
                  dsimp only [patchIdPairExpr, patchIdPairFst] at hp
                  unfold patchIdPairBound at hp
                  split at hp
                  · cases hp
                    exact hLet _ _
                      (Bool.and_eq_true_iff.mpr ⟨rfl, noLIdsE_liftStaticE_local restE⟩)
                      (noLIdsE_liftStaticE_local b)
                      (hPair _ _ rfl (noLIdsE_liftStaticE_local restE) hIds (hStaticE restE))
                      (hStaticE b)
                  · cases hp
              | _ => cases hp
          | _ => cases hp
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil
  | _, _, .mulK _ _ | _, _, .divK _ _ | _, _, .modK _ _ | _, _, .not _ | _, _, .snd _
  | _, _, .inl _ | _, _, .inr _ | _, _, .some _ | _, _, .len _ | _, _, .tconst _ | _, _, .op _ _
  | _, _, .add _ _ | _, _, .sub _ _ | _, _, .lt _ _ | _, _, .eqN _ _ | _, _, .and _ _
  | _, _, .cons _ _ | _, _, .take _ _ | _, _, .appendL _ _ _ | _, _, .findB _ _ _
  | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .tget _ _ | _, _, .ite _ _ _
  | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .foldrB _ _ _ _ | _, _, .tset _ _ _ =>
      hStaticE _

private theorem patchIdsInComp_ind_local {ℓ : ℕ} {Pt : Type}
    {O : _root_.ReductionDsl.Ops (_root_.ReductionDsl.atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface (_root_.ReductionDsl.atomicSig ℓ Pt) T}
    (PE : ∀ {Γ t}, _root_.ReductionDsl.Expr (dynExtOps O) Γ t → Prop)
    (PC : ∀ {Γ t}, _root_.ReductionDsl.Comp (dynExtOps O) I Γ t → Prop)
    (hStaticE : ∀ {Γ t} (e : _root_.ReductionDsl.Expr O Γ t),
      PE (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticE e))
    (hPair : ∀ {Γ a b} (ea : _root_.ReductionDsl.Expr (dynExtOps O) Γ a)
      (eb : _root_.ReductionDsl.Expr (dynExtOps O) Γ b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.pair ea eb))
    (hFst : ∀ {Γ a b} (ea : _root_.ReductionDsl.Expr (dynExtOps O) Γ (.prod a b)),
      noLIdsE ea = true → PE ea → PE (.fst ea))
    (hLet : ∀ {Γ a b} (ea : _root_.ReductionDsl.Expr (dynExtOps O) Γ a)
      (eb : _root_.ReductionDsl.Expr (dynExtOps O) (a :: Γ) b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.letE ea eb))
    (hIds : ∀ {Γ}, PE (Γ := Γ) (.pair (dynIdKeyE false) (dynIdKeyE true)))
    (hStaticC : ∀ {Γ t} (c : _root_.ReductionDsl.Comp O I Γ t),
      PC (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticC c))
    (hRet : ∀ {Γ t} (e : _root_.ReductionDsl.Expr (dynExtOps O) Γ t), PE e → PC (.ret e))
    (hBind : ∀ {Γ a b} (c : _root_.ReductionDsl.Comp (dynExtOps O) I Γ a)
      (k : _root_.ReductionDsl.Comp (dynExtOps O) I (a :: Γ) b),
      PC c → PC k → PC (.bind c k)) :
    ∀ {Γ t} (c₀ : _root_.ReductionDsl.Comp O I Γ t), PC (patchIdsInComp c₀)
  | _, _, .ret e₀ => hRet _ (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds e₀)
  | _, _, .bind c₁ c₂ =>
      hBind _ _
        (patchIdsInComp_ind_local PE PC hStaticE hPair hFst hLet hIds hStaticC hRet hBind c₁)
        (patchIdsInComp_ind_local PE PC hStaticE hPair hFst hLet hIds hStaticC hRet hBind c₂)
  | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .sample _ _
  | _, _, .query _ _ | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ =>
      hStaticC _

private theorem elimDyn_liftC_patchIdsInComp_wireEval_eq {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ι₀ ι₁ : Type}
    {T₀ : OracleSpec ι₀} {T₁ : OracleSpec ι₁}
    (I₀ : _root_.ReductionDsl.Iface (_root_.ReductionDsl.atomicSig ℓ Pt) T₀)
    (Emb : TEmbed T₀ T₁)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T₁)
    (hPure : ∀ p : _root_.ReductionDsl.AtomicPureOp,
      qFree tbl ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (stbl : SampQTbl (withAtomicSmp I₀) T₁)
    (hbad : ∀ s : (withAtomicSmp I₀).smp.Samp, isSamplePt s = true → (stbl s).isSome = true)
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (idA idB : IdentityKey) :
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let hnoC : ∀ {Δ u} (x : _root_.ReductionDsl.Comp _ (withAtomicSmp I₀) Δ u),
        noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl x) = true :=
      fun x => Computational.Proofs.WordRAM.Session.SpkSessOKLib.noSamp_liftC_local
        _ Emb tbl stbl isSamplePt hbad x
    ∀ {Γ : List (_root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt))}
      {t : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
      (c₀ : _root_.ReductionDsl.Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp I₀) Γ t)
      (ρ : _root_.ReductionDsl.Env Γ),
      wireEval
        (reSampC f (dropSamplePtC
          (liftC (withAtomicSmp I₀) Emb tbl stbl (elimDynComp L (patchIdsInComp c₀)))
          (hnoC _)))
        (appendEnv ρ (.cons (idA, idB) .nil)) =
      wireEval
        (reSampC f (dropSamplePtC
          (liftC (withAtomicSmp I₀) Emb tbl stbl (instDynComp L idA idB (patchIdsInComp c₀)))
          (hnoC _)))
        ρ := by
  intro L hnoC
  let J_pt := withOpQ (withAtomicSmp I₀) Emb tbl stbl
  let J_rs := reSampI (withBaseSmp J_pt) f
  let lReC : ∀ {Δ u}, _root_.ReductionDsl.Comp _ (withAtomicSmp I₀) Δ u →
      _root_.ReductionDsl.Comp _ J_rs Δ u :=
    fun c => reSampC f (dropSamplePtC (J := J_pt)
      (liftC (withAtomicSmp I₀) Emb tbl stbl c) (hnoC c))
  have hlReC_ren : ∀ {Δ Θ u} (c : _root_.ReductionDsl.Comp _ (withAtomicSmp I₀) Δ u)
      (ξ : ∀ ⦃r⦄, _root_.ReductionDsl.Var Δ r → _root_.ReductionDsl.Var Θ r),
      lReC (c.renameM ξ) = (lReC c).renameM ξ := fun c ξ => by
    dsimp only [lReC]
    have h1 := Computational.Proofs.WordRAM.Session.SpkSessOKLib.liftC_renameM_eq
      (withAtomicSmp I₀) Emb tbl stbl c ξ
    generalize hnoC (c.renameM ξ) = p
    revert p; rw [h1]; intro p
    exact (congrArg (reSampC f)
      (Computational.Proofs.WordRAM.Session.SpkSessOKLib.dropSamplePtC_renameM_eq
        (J := J_pt) _ (hnoC c) ξ p)).trans
      (Computational.Proofs.WordRAM.Session.SpkSessOKLib.reSampC_renameM_eq f _ ξ)
  have hStaticC : ∀ {Γ : List (_root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt))}
      {t : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
      (c : _root_.ReductionDsl.Comp _ (withAtomicSmp I₀) Γ t) (ρ : _root_.ReductionDsl.Env Γ),
      wireEval (lReC (elimDynComp L (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticC c)))
        (appendEnv ρ (.cons (idA, idB) .nil)) =
      wireEval (lReC (instDynComp L idA idB
        (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticC c))) ρ := by
    intro Γ t c ρ
    rw [Computational.Proofs.WordRAM.Session.SpkSessOKLib.elimDynComp_liftStaticC,
      Computational.Proofs.WordRAM.Session.DynIdBase.instDynComp_liftStaticC, hlReC_ren]
    exact wireEval_renameM _ _ _ _ fun _ v =>
      Computational.Proofs.WordRAM.Session.DynIdBase.appendEnv_get_wkBotVar
        (u := IdsT ℓ Pt) ρ (idA, idB) v
  have hQFreeBase : ∀ {Γ : List (_root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt))}
      {t : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
      (e : _root_.ReductionDsl.Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
        Γ t)
      (ρ : _root_.ReductionDsl.Env Γ),
      qFree tbl (instDynExpr L idA idB e) = true →
      wireEval (lReC (.ret (elimDynExpr L e))) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (lReC (.ret (instDynExpr L idA idB e))) ρ := by
    intro Γ t e ρ hqf
    have hqfe : qFree tbl (elimDynExpr L e) = true := by
      rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]; exact hqf
    have hli : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (instDynExpr L idA idB e)) =
        .ret (instDynExpr L idA idB e) :=
      Computational.Proofs.WordRAM.Session.SpkSessOKLib.liftE_of_qFree_local
        (withAtomicSmp I₀) Emb tbl stbl _ hqf
    have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L e)) =
        .ret (elimDynExpr L e) :=
      Computational.Proofs.WordRAM.Session.SpkSessOKLib.liftE_of_qFree_local
        (withAtomicSmp I₀) Emb tbl stbl _ hqfe
    have hce : lReC (.ret (elimDynExpr L e)) = .ret (elimDynExpr L e) := by
      dsimp only [lReC]
      generalize hnoC (.ret (elimDynExpr L e)) = p; revert p; rw [hle]; intro; rfl
    have hci : lReC (.ret (instDynExpr L idA idB e)) = .ret (instDynExpr L idA idB e) := by
      dsimp only [lReC]
      generalize hnoC (.ret (instDynExpr L idA idB e)) = p; revert p; rw [hli]; intro; rfl
    rw [hce, hci]
    exact congrArg pure
      (Computational.Proofs.WordRAM.Session.DynIdBase.elimDynExpr_eval L idA idB e ρ)
  let PE : ∀ {Γ t},
      _root_.ReductionDsl.Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t →
        Prop :=
    fun e => ∀ ρ,
      wireEval (lReC (.ret (elimDynExpr L e))) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (lReC (.ret (instDynExpr L idA idB e))) ρ
  let PC : ∀ {Γ t},
      _root_.ReductionDsl.Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
        (withAtomicSmp I₀) Γ t → Prop :=
    fun c => ∀ ρ,
      wireEval (lReC (elimDynComp L c)) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (lReC (instDynComp L idA idB c)) ρ
  intro Γ t c₀
  exact patchIdsInComp_ind_local PE PC
    (fun e ρ => hStaticC (.ret e) ρ)
    (fun ae be _ _ iha ihb ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.pair ae be)) = true
      · exact hQFreeBase (.pair ae be) ρ hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.pair ae be)) = false := by
          rw [qFree_elimDynExpr_eq L tbl hPure idA idB (.pair ae be)]; exact hqf
        have hli : liftC (withAtomicSmp I₀) Emb tbl stbl
            (.ret (instDynExpr L idA idB (.pair ae be))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB ae))
              (.bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB be)).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [instDynExpr] at hqf
          dsimp only [liftC, instDynExpr, liftE, guardQ]
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L (.pair ae be))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L ae))
              (.bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L be)).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [elimDynExpr] at hqfe
          dsimp only [liftC, elimDynExpr, liftE, guardQ]
          simp only [hqfe, Bool.false_eq_true, ↓reduceIte]
        have hce : lReC (.ret (elimDynExpr L (.pair ae be))) =
            .bind (lReC (.ret (elimDynExpr L ae)))
              (.bind (lReC (.ret (elimDynExpr L be))).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (elimDynExpr L (.pair ae be))) = p; revert p; rw [hle]; intro
          dsimp only [dropSamplePtC, reSampC, _root_.ReductionDsl.Comp.wk1]
          congr 1; congr 1
          exact (congrArg (reSampC f)
            (Computational.Proofs.WordRAM.Session.SpkSessOKLib.dropSamplePtC_renameM_eq
              (J := J_pt) _ _ _ _)).trans
            (Computational.Proofs.WordRAM.Session.SpkSessOKLib.reSampC_renameM_eq f _ _)
        have hci : lReC (.ret (instDynExpr L idA idB (.pair ae be))) =
            .bind (lReC (.ret (instDynExpr L idA idB ae)))
              (.bind (lReC (.ret (instDynExpr L idA idB be))).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (instDynExpr L idA idB (.pair ae be))) = p; revert p; rw [hli]
          intro
          dsimp only [dropSamplePtC, reSampC, _root_.ReductionDsl.Comp.wk1]
          congr 1; congr 1
          exact (congrArg (reSampC f)
            (Computational.Proofs.WordRAM.Session.SpkSessOKLib.dropSamplePtC_renameM_eq
              (J := J_pt) _ _ _ _)).trans
            (Computational.Proofs.WordRAM.Session.SpkSessOKLib.reSampC_renameM_eq f _ _)
        rw [hce, hci]
        dsimp only [wireEval]
        rw [iha ρ]
        refine bind_congr fun va => ?_
        have hξe : ∀ ⦃r⦄ (vr : _root_.ReductionDsl.Var (_ ++ [IdsT ℓ Pt]) r),
            (_root_.ReductionDsl.Env.cons va (appendEnv ρ (.cons (idA, idB) .nil))).get (.succ vr) =
              (appendEnv ρ (.cons (idA, idB) .nil)).get vr := fun _ _ => rfl
        have hξi : ∀ ⦃r⦄ (vr : _root_.ReductionDsl.Var _ r),
            (_root_.ReductionDsl.Env.cons va ρ).get (.succ vr) = ρ.get vr := fun _ _ => rfl
        rw [(wireEval_renameM _ _ _ _ hξe).trans ((ihb ρ).trans (wireEval_renameM _ _ _ _ hξi).symm)]
        exact bind_congr fun _ => rfl)
    (fun ea _ iha ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.fst ea)) = true
      · exact hQFreeBase (.fst ea) ρ hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.fst ea)) = false := by
          rw [qFree_elimDynExpr_eq L tbl hPure idA idB (.fst ea)]; exact hqf
        have hli : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (instDynExpr L idA idB (.fst ea))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB ea))
              (.ret (.fst (.var .zero))) := by
          dsimp only [instDynExpr] at hqf
          dsimp only [liftC, instDynExpr, liftE, guardQ]
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L (.fst ea))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L ea))
              (.ret (.fst (.var .zero))) := by
          dsimp only [elimDynExpr] at hqfe
          dsimp only [liftC, elimDynExpr, liftE, guardQ]
          simp only [hqfe, Bool.false_eq_true, ↓reduceIte]
        have hce : lReC (.ret (elimDynExpr L (.fst ea))) =
            .bind (lReC (.ret (elimDynExpr L ea))) (.ret (.fst (.var .zero))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (elimDynExpr L (.fst ea))) = p; revert p; rw [hle]; intro; rfl
        have hci : lReC (.ret (instDynExpr L idA idB (.fst ea))) =
            .bind (lReC (.ret (instDynExpr L idA idB ea))) (.ret (.fst (.var .zero))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (instDynExpr L idA idB (.fst ea))) = p; revert p; rw [hli]
          intro; rfl
        rw [hce, hci]
        dsimp only [wireEval]; rw [iha ρ]
        exact bind_congr fun _ => rfl)
    (fun ea eb _ _ iha ihb ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.letE ea eb)) = true
      · exact hQFreeBase (.letE ea eb) ρ hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.letE ea eb)) = false := by
          rw [qFree_elimDynExpr_eq L tbl hPure idA idB (.letE ea eb)]; exact hqf
        have hli : liftC (withAtomicSmp I₀) Emb tbl stbl
            (.ret (instDynExpr L idA idB (.letE ea eb))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB ea))
              (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB eb)) := by
          dsimp only [instDynExpr] at hqf
          dsimp only [liftC, instDynExpr, liftE, guardQ]
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L (.letE ea eb))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L ea))
              (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L eb)) := by
          dsimp only [elimDynExpr] at hqfe
          dsimp only [liftC, elimDynExpr, liftE, guardQ]
          simp only [hqfe, Bool.false_eq_true, ↓reduceIte]
        have hce : lReC (.ret (elimDynExpr L (.letE ea eb))) =
            .bind (lReC (.ret (elimDynExpr L ea))) (lReC (.ret (elimDynExpr L eb))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (elimDynExpr L (.letE ea eb))) = p; revert p; rw [hle]; intro; rfl
        have hci : lReC (.ret (instDynExpr L idA idB (.letE ea eb))) =
            .bind (lReC (.ret (instDynExpr L idA idB ea)))
              (lReC (.ret (instDynExpr L idA idB eb))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (instDynExpr L idA idB (.letE ea eb))) = p; revert p; rw [hli]
          intro; rfl
        rw [hce, hci]
        dsimp only [wireEval]; rw [iha ρ]; exact bind_congr fun x => ihb (.cons x ρ))
    (fun {Γ₀} ρ => by
      have hIdsQ : qFree tbl (instDynExpr (Γ := Γ₀) L idA idB
          (.pair (dynIdKeyE false) (dynIdKeyE true))) = true := by
        dsimp only [instDynExpr, dynIdKeyE, qFree]
        rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure,
          L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure]
        rfl
      exact hQFreeBase _ ρ hIdsQ)
    (fun c ρ => hStaticC c ρ)
    (fun _ h => h)
    (fun _ _ ihc ihk ρ => by
      dsimp only [elimDynComp, instDynComp, lReC, liftC, dropSamplePtC, reSampC, wireEval]
      rw [ihc ρ]; exact bind_congr fun x => ihk (.cons x ρ))
    c₀

private theorem wireEval_dynPatchInit_eq {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ι₀ ι₁ : Type}
    {T₀ : OracleSpec ι₀} {T₁ : OracleSpec ι₁}
    (I₀ : _root_.ReductionDsl.Iface (_root_.ReductionDsl.atomicSig ℓ Pt) T₀)
    (Emb : TEmbed T₀ T₁)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T₁)
    (hPure : ∀ p : _root_.ReductionDsl.AtomicPureOp,
      qFree tbl ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (stbl : SampQTbl (withAtomicSmp I₀) T₁)
    (hbad : ∀ s : (withAtomicSmp I₀).smp.Samp, isSamplePt s = true → (stbl s).isSome = true)
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    {rIn σ : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (init₀ init₁ : _root_.ReductionDsl.Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp I₀) [rIn] (.prod .unit σ))
    (hdl₀ : _root_.ReductionDsl.Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp I₀) [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : _root_.ReductionDsl.Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp I₀) [σ, .bool] .bool)
    (idA' idB' : IdentityKey) (x₀ : rIn.denote)
    (hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
      (patchIdsInComp init₀) = init₁)
    (hnoDyn : noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        ({ σ := σ, init := init₀, handle := hdl₀, finish := fin₀ } :
          CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            (withAtomicSmp I₀) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)).init) = true)
    (hnoStat : noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl init₁) = true) :
    wireEval
      (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp I₀) Emb tbl stbl
          (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
            ({ σ := σ, init := init₀, handle := hdl₀, finish := fin₀ } :
              CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
                (withAtomicSmp I₀) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)).init)
        hnoDyn))
      (.cons ((idA', idB'), x₀) .nil) =
    wireEval
      (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp I₀) Emb tbl stbl init₁)
        hnoStat))
      (.cons x₀ .nil) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have htr := elimDyn_liftC_patchIdsInComp_wireEval_eq I₀ Emb tbl hPure stbl hbad f
    idA' idB' init₀ (.cons x₀ .nil)
  rw [hInst] at htr
  let hno0 := Computational.Proofs.WordRAM.Session.SpkSessOKLib.noSamp_liftC_local
    (withAtomicSmp I₀) Emb tbl stbl isSamplePt hbad (elimDynComp L (patchIdsInComp init₀))
  let ce := reSampC f (dropSamplePtC
    (liftC (withAtomicSmp I₀) Emb tbl stbl (elimDynComp L (patchIdsInComp init₀))) hno0)
  let ren2₀ : ∀ ⦃u⦄, _root_.ReductionDsl.Var [rIn, IdsT ℓ Pt] u →
      _root_.ReductionDsl.Var [rIn, IdsT ℓ Pt, .prod (IdsT ℓ Pt) rIn] u :=
    ren2 (Γ := [.prod (IdsT ℓ Pt) rIn])
  have hren2 : ∀ {p}, reSampC f (dropSamplePtC
      (liftC (withAtomicSmp I₀) Emb tbl stbl
        ((elimDynComp L (patchIdsInComp init₀)).renameM ren2₀)) p) =
      ce.renameM ren2₀ := by
    intro p
    have h1 := Computational.Proofs.WordRAM.Session.SpkSessOKLib.liftC_renameM_eq
      (withAtomicSmp I₀) Emb tbl stbl (elimDynComp L (patchIdsInComp init₀)) ren2₀
    revert p; rw [h1]; intro p
    exact (congrArg (reSampC f)
      (Computational.Proofs.WordRAM.Session.SpkSessOKLib.dropSamplePtC_renameM_eq
        (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) _ hno0 ren2₀ p)).trans
      (Computational.Proofs.WordRAM.Session.SpkSessOKLib.reSampC_renameM_eq f _ ren2₀)
  have hDynInitEq :
      reSampC f (dropSamplePtC
        (liftC (withAtomicSmp I₀) Emb tbl stbl
          (dynPatchInitOnlyRed L
            ({ σ := σ, init := init₀, handle := hdl₀, finish := fin₀ } :
              CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
                (withAtomicSmp I₀) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)).init)
        hnoDyn) =
      .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1)) (ce.renameM ren2₀)) := by
    dsimp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, liftC]
    have hf0 : ∀ {p}, reSampC f (dropSamplePtC
        (liftE (withAtomicSmp I₀) Emb tbl stbl (Γ := [dynInTy rIn]) (.fst .v0)) p) =
        .ret (.fst .v0) := fun {_} => rfl
    have hs1 : ∀ {p}, reSampC f (dropSamplePtC
        (liftE (withAtomicSmp I₀) Emb tbl stbl (Γ := [IdsT ℓ Pt, dynInTy rIn]) (.snd .v1)) p) =
        .ret (.snd .v1) := fun {_} => rfl
    dsimp only [dropSamplePtC, reSampC]
    rw [hf0, hs1, hren2]
  have hξ2 : ∀ ⦃u⦄ (v : _root_.ReductionDsl.Var [rIn, IdsT ℓ Pt] u),
      (_root_.ReductionDsl.Env.cons x₀ (_root_.ReductionDsl.Env.cons (t := IdsT ℓ Pt) (idA', idB')
        (_root_.ReductionDsl.Env.cons (t := .prod (IdsT ℓ Pt) rIn) ((idA', idB'), x₀) .nil))).get
          (ren2₀ v) =
        (appendEnv (.cons x₀ .nil)
          (_root_.ReductionDsl.Env.cons (t := IdsT ℓ Pt) (idA', idB') .nil)).get v := by
    intro _ v; rcases v with _ | ⟨_ | w⟩ <;> first | rfl | exact nomatch w
  rw [hDynInitEq]
  dsimp only [wireEval, _root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v0,
    _root_.ReductionDsl.Expr.v1, env_get_zero, env_get_succ]
  simp only [pure_bind]
  exact (wireEval_renameM ce ren2₀ _ _ hξ2).trans htr

private theorem dynPatch_coin_init_post {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn σ : Ty (atomicSig ℓ Pt)}
    (_hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
        [rIn] (.prod .unit σ))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [σ, .bool] .bool)
    (_hOps_id : ∀ idA' idB', RedOps (fun o => sessOkOpB o = true)
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool))
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hRun' : ∀ idA' idB', Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool))
    (idA' idB' : IdentityKey) (x₀ : rIn.denote) (v₀ : (Ty.prod .unit σ).denote) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R₀' : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
      { σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
    v₀ ∈ gsupp (reSampI J f)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
          (dynPatchInitOnlyRed L R₀'))).init
        (.cons ((idA', idB'), x₀) .nil)) →
    (hRun' idA' idB').Reach x₀ q v₀.2 := by
  intro hw0 J f L R₀' hv
  have hbad : ∀ s : (withAtomicSmp (coinOnlyIface ℓ Pt)).smp.Samp,
      isSamplePt s = true → (ptStblC ℓ Pt s).isSome = true := by
    rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
  have hwEq := wireEval_dynPatchInit_eq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
    (sessTblC ℓ Pt C K Dh encPt encT decT lam) (fun _ => rfl) (ptStblC ℓ Pt) hbad f
    (init_id defaultIdKey defaultIdKey) (init_id idA' idB') hdl₀ fin₀ idA' idB' x₀
    (hInstPatch idA' idB')
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam (dynPatchInitOnlyRed L R₀').init)
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam (init_id idA' idB'))
  have hUq := unqueryPtEqC_coin_local hw0 (init_id idA' idB') (hNoPtStatic idA' idB')
  exact (hRun' idA' idB').reachInit x₀ v₀
    (gsupp_mem_of_eq (I := reSampI J f)
      (P := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (hwEq.trans (congrArg (fun cm => wireEval cm (.cons x₀ .nil)) hUq.symm)) hv)

private theorem dynPatch_coin_init_sessOK {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn σ : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
        [rIn] (.prod .unit σ))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [σ, .bool] .bool)
    (hOps_id : ∀ idA' idB', RedOps (fun o => sessOkOpB o = true)
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool))
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hRun' : ∀ idA' idB', Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R₀' : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
      { σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
    SessOK (I := reSampI J f) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
      (fun _ => True)
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
        (dynPatchInitOnlyRed L R₀'))).init
      (fun ρ v => (hRun' (ρ.get .zero).1.1 (ρ.get .zero).1.2).Reach (ρ.get .zero).2 q v.2)
      (spkSessXI ℓ q n) := by
  intro hw0 J f L R₀'
  exact
    { fits := fun ρ _ _ => by
        rcases ρ with _ | ⟨x, _ | _⟩
        exact (dynPatch_coin_init_fits_and_dyn hLaw hPt768 hWin hInFit init_id hdl₀ fin₀
          hOps_id hNoPtStatic hInstPatch hRun' x).1
      post := fun ρ _ _ v hv => by
        rcases ρ with _ | ⟨⟨⟨idA', idB'⟩, x₀⟩, _ | _⟩
        exact dynPatch_coin_init_post hLaw hPt768 hWin hInFit init_id hdl₀ fin₀
          hOps_id hNoPtStatic hInstPatch hRun' idA' idB' x₀ v hv
      dyn := fun ρ _ _ => by
        rcases ρ with _ | ⟨x, _ | _⟩
        exact (dynPatch_coin_init_fits_and_dyn hLaw hPt768 hWin hInFit init_id hdl₀ fin₀
          hOps_id hNoPtStatic hInstPatch hRun' x).2 }

/-- Opaque-reduction transfer helper for `Hop2CoinRuntimeBounds` across `dynPatchInitOnlyRed`:
keeps `init_id`, `hdl₀`, and `fin₀` as opaque variables so `rw` / `kabstract` never inspects the
5,000-node `spkHop2PrgProgHaltedReal` AST. -/
private noncomputable def hop2CoinRuntimeBounds_dynPatch_of_noPtEqInit {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn σ : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
        [rIn] (.prod .unit σ))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [σ, .bool] .bool)
    (hOps_id : ∀ idA' idB', RedOps (fun o => sessOkOpB o = true)
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool))
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hRun' : ∀ idA' idB', Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)) :
    Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        ({ σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ } :
          CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let R₀' : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
    { σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
  let R_id' : IdentityKey → IdentityKey →
      CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
    fun idA' idB' => { σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ }
  have hNoPtDyn : noPtEqC (dynPatchInitOnlyRed L R₀').init = true := by
    dsimp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, noPtEqC, noPtEqE]
    rw [noPtEqC_renameM, noPtEqC_elimDynComp_of_ext (patchIdsInComp R₀'.init)
      (noLIdsC_patchIdsInComp R₀'.init)
      (noPtEqExtC_patchIdsInComp (hNoPtStatic defaultIdKey defaultIdKey))]
    rfl
  exact hop2CoinRuntimeBounds_dynPatchInitOnlyRed n q hLaw hPt768 hWin hInFit R₀'
    (hOps_id defaultIdKey defaultIdKey) hNoPtDyn R_id'
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hRun'
    (dynPatch_coin_init_sessOK hLaw hPt768 hWin hInFit init_id hdl₀ fin₀
      hOps_id hNoPtStatic hInstPatch hRun')

private theorem dynPatch_base_init_fits_and_dyn {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn σ : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [rIn] (.prod .unit σ))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [σ, .bool] .bool)
    (hOps_id : ∀ idA' idB', RedOps (fun o => sessOkOpB o = true)
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
          rIn .unit .bool .bool))
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hRun' : ∀ idA' idB', Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
          rIn .unit .bool .bool))
    (x : (dynInTy rIn).denote) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R₀' : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        rIn .unit .bool .bool :=
      { σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
    Computational.Proofs.WordRAM.Compile.Spec.compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀'))).init
      (.cons x .nil) ∧
    Computational.Proofs.WordRAM.Compile.DynSites.dynX (I := reSampI J f)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀'))).init
      (.cons x .nil) ≤ spkSessXI ℓ q n := by
  intro hw0 J f L R₀'
  let R₀_dummy : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool :=
    { σ := σ
      init := init_id defaultIdKey defaultIdKey
      handle := .ret (.pair (.pair .none (.pair .none .none)) (.var .zero))
      finish := .ret (.bool false) }
  let R_id_dummy : IdentityKey → IdentityKey →
      CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        rIn .unit .bool .bool :=
    fun idA' idB' =>
      { σ := σ
        init := init_id idA' idB'
        handle := .ret (.pair (.pair .none (.pair .none .none)) (.var .zero))
        finish := .ret (.bool false) }
  have hOps₀_dummy : RedOps (fun o => sessOkOpB o = true) R₀_dummy :=
    ⟨(hOps_id defaultIdKey defaultIdKey).1, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩
  have hUqStatic : ∀ idA' idB',
      (unqueryPtEqR (J := reSampI J f) ptEqTagBase?
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt)
          ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
            CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
              (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
              rIn .unit .bool .bool)))).init =
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) (R_id_dummy idA' idB'))).init :=
    fun idA' idB' => unqueryPtEqC_base_local hw0 (init_id idA' idB') (hNoPtStatic idA' idB')
  have hW_eq := hop2PtPrfDynKit_W_eq ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1
  let hRun_dummy : ∀ idA' idB', SessBaseTightRuntimeBounds n q hLaw hWin (R_id_dummy idA' idB') :=
    fun idA' idB' =>
      have hOpsD := reSamp_liftSessBaseRedPt_redOps_spqrSplit f
        (show RedOps (fun o => sessOkOpB o = true) (R_id_dummy idA' idB') from
          ⟨(hOps_id idA' idB').1, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩)
      { Reach := fun _ _ _ => True
        hio := fun x =>
          { sitesInit := sitesOK_of_compOps _ _ _ hOpsD.1
            dynInit := by
              have hd := ((hRun' idA' idB').hio x).dynInit
              dsimp only [J, f] at hUqStatic hd ⊢
              rw [hUqStatic idA' idB', hW_eq] at hd
              exact hd
            sitesStep := fun _ _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsD.2.1
            dynStep := fun _ _ _ _ _ _ => Nat.zero_le _
            sitesFin := fun _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsD.2.2
            dynFin := fun _ _ _ _ _ => Nat.zero_le _ }
        smR := fun _ _ t _ _ _ _ v hv => by
          cases mem_gsupp_pure hv
          exact smRBits_none_len_le ℓ t
        fitsInit := fun x => by
          have hf := (hRun' idA' idB').fitsInit x
          dsimp only [J, f] at hUqStatic hf ⊢
          rwa [hUqStatic idA' idB'] at hf
        fitsStep := fun _ _ _ _ _ _ _ => ⟨⟨trivial, trivial, trivial⟩, trivial⟩
        fitsFin := fun _ _ _ _ _ _ => trivial
        reachInit := fun _ _ _ => trivial
        reachStep := fun _ _ _ _ _ _ _ _ _ => trivial }
  let hDynDummy : SessBaseTightRuntimeBounds n q hLaw hWin (dynPatchInitOnlyRed L R₀_dummy) :=
    sessBaseTightRuntimeBounds_dynPatchInitOnlyRed n q hLaw hWin hInFit R₀_dummy hOps₀_dummy
      R_id_dummy (fun _ _ => rfl) hInstPatch (fun _ _ => rfl) (fun _ _ => rfl) hRun_dummy
  have hInitDummy :
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀'))).init =
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀_dummy))).init := rfl
  exact ⟨fitsComp_of_comp_eq hInitDummy (hDynDummy.fitsInit x),
    (dynCost_eq_of_comp_eq hInitDummy (.cons x .nil)).trans_le ((hDynDummy.hio x).dynInit)⟩

private theorem dynPatch_base_init_post {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn σ : Ty (atomicSig ℓ Pt)}
    (_hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [rIn] (.prod .unit σ))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [σ, .bool] .bool)
    (_hOps_id : ∀ idA' idB', RedOps (fun o => sessOkOpB o = true)
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
          rIn .unit .bool .bool))
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hRun' : ∀ idA' idB', Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
          rIn .unit .bool .bool))
    (idA' idB' : IdentityKey) (x₀ : rIn.denote) (v₀ : (Ty.prod .unit σ).denote) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R₀' : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        rIn .unit .bool .bool :=
      { σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
    v₀ ∈ gsupp (reSampI J f)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀'))).init
        (.cons ((idA', idB'), x₀) .nil)) →
    (hRun' idA' idB').Reach x₀ q v₀.2 := by
  intro hw0 J f L R₀' hv
  have hbad : ∀ s : (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)).smp.Samp,
      isSamplePt s = true →
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt) s).isSome = true := by
    rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
  have hwEq := wireEval_dynPatchInit_eq (extractPtPrfBaseIface ℓ Pt)
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) (fun _ => rfl)
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) hbad f
    (init_id defaultIdKey defaultIdKey) (init_id idA' idB') hdl₀ fin₀ idA' idB' x₀
    (hInstPatch idA' idB')
    (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀').init)
    (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) (init_id idA' idB'))
  have hUq := unqueryPtEqC_base_local hw0 (init_id idA' idB') (hNoPtStatic idA' idB')
  exact (hRun' idA' idB').reachInit x₀ v₀
    (gsupp_mem_of_eq (I := reSampI J f)
      (P := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (hwEq.trans (congrArg (fun cm => wireEval cm (.cons x₀ .nil)) hUq.symm)) hv)

private theorem dynPatch_base_init_sessOK {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn σ : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [rIn] (.prod .unit σ))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [σ, .bool] .bool)
    (hOps_id : ∀ idA' idB', RedOps (fun o => sessOkOpB o = true)
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
          rIn .unit .bool .bool))
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hRun' : ∀ idA' idB', Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
          rIn .unit .bool .bool)) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R₀' : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        rIn .unit .bool .bool :=
      { σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
    SessOK (I := reSampI J f) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
      (fun _ => True)
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀'))).init
      (fun ρ v => (hRun' (ρ.get .zero).1.1 (ρ.get .zero).1.2).Reach (ρ.get .zero).2 q v.2)
      (spkSessXI ℓ q n) := by
  intro hw0 J f L R₀'
  exact
    { fits := fun ρ _ _ => by
        rcases ρ with _ | ⟨x, _ | _⟩
        exact (dynPatch_base_init_fits_and_dyn hLaw hPt768 hWin hInFit init_id hdl₀ fin₀
          hOps_id hNoPtStatic hInstPatch hRun' x).1
      post := fun ρ _ _ v hv => by
        rcases ρ with _ | ⟨⟨⟨idA', idB'⟩, x₀⟩, _ | _⟩
        exact dynPatch_base_init_post hLaw hPt768 hWin hInFit init_id hdl₀ fin₀
          hOps_id hNoPtStatic hInstPatch hRun' idA' idB' x₀ v hv
      dyn := fun ρ _ _ => by
        rcases ρ with _ | ⟨x, _ | _⟩
        exact (dynPatch_base_init_fits_and_dyn hLaw hPt768 hWin hInFit init_id hdl₀ fin₀
          hOps_id hNoPtStatic hInstPatch hRun' x).2 }

/-- Opaque-reduction transfer helper for `Hop2BaseRuntimeBounds` across `dynPatchInitOnlyRed`:
keeps `init_id`, `hdl₀`, and `fin₀` as opaque variables so `rw` / `kabstract` never inspects the
5,000-node `spkHop2PrfProgHaltedReal` AST. -/
private noncomputable def hop2BaseRuntimeBounds_dynPatch_of_noPtEqInit {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn σ : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [rIn] (.prod .unit σ))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [σ, .bool] .bool)
    (hOps_id : ∀ idA' idB', RedOps (fun o => sessOkOpB o = true)
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
          rIn .unit .bool .bool))
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hRun' : ∀ idA' idB', Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      ({ σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
          rIn .unit .bool .bool)) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        ({ σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ } :
          CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
            rIn .unit .bool .bool)) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let R₀' : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool :=
    { σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
  let R_id' : IdentityKey → IdentityKey →
      CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        rIn .unit .bool .bool :=
    fun idA' idB' => { σ := σ, init := init_id idA' idB', handle := hdl₀, finish := fin₀ }
  have hNoPtDyn : noPtEqC (dynPatchInitOnlyRed L R₀').init = true := by
    dsimp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, noPtEqC, noPtEqE]
    rw [noPtEqC_renameM, noPtEqC_elimDynComp_of_ext (patchIdsInComp R₀'.init)
      (noLIdsC_patchIdsInComp R₀'.init)
      (noPtEqExtC_patchIdsInComp (hNoPtStatic defaultIdKey defaultIdKey))]
    rfl
  exact hop2BaseRuntimeBounds_dynPatchInitOnlyRed n q hLaw hPt768 hWin hInFit R₀'
    (hOps_id defaultIdKey defaultIdKey) hNoPtDyn R_id'
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hRun'
    (dynPatch_base_init_sessOK hLaw hPt768 hWin hInFit init_id hdl₀ fin₀
      hOps_id hNoPtStatic hInstPatch hRun')

/-- **Closed dynamic `#28` (`dynHop2PrgRedKTier1`) `Hop2CoinRuntimeBounds`** (`0` residual
hypotheses). -/
noncomputable def dynHop2PrgRedKTier1_runtimeBounds {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {j : ℕ} (hj : j < spkSwapHybridCount) :
    Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j) := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hTierEq : ∀ idA' idB',
      spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA' idB' lam ℓ q
        (qepClamp qep q) j =
      spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA' idB' lam ℓ q
        (qepClamp qep q) j := fun _ _ => by
    unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
  have hR_id : ∀ idA' idB',
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA' idB' Dh encPt encT decT lam qep q).hop2PrgRedK j =
        spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA' idB' lam ℓ q
          (qepClamp qep q) j := fun idA' idB' => by
    dsimp only [v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hj]
    exact hTierEq idA' idB'
  exact hop2CoinRuntimeBounds_of_eq
    (congrArg (dynPatchInitOnlyRed L) (hTierEq defaultIdKey defaultIdKey))
    (hop2CoinRuntimeBounds_dynPatch_of_noPtEqInit hLaw hPt768 hWin
      (fun x : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (hop2ChallTy ℓ Pt)).denote =>
        ⟨valFitsW_bv256 hWin.1 x.1, valFitsW_bv256 hWin.1 x.2.1, valFitsW_bv256 hWin.1 x.2.2⟩)
      _ _ _
      (fun idA' idB' => by
        have h := v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
          C K idA' idB' Dh encPt encT decT lam qep q hj
        rwa [hR_id] at h)
      (fun idA' idB' => noPtEqC_hop2InitBodyTrackC C K Dh encPt encT decT idA' idB' lam j)
      (fun idA' idB' =>
        instDynComp_patch_hop2InitBodyTrackC_local ℓ C K Dh encPt encT decT lam idA' idB' j)
      (fun idA' idB' => by
        have hr := hop2PrgRedK_runtimeBounds hLaw hPt768 hWin hW hℓ C K idA' idB'
          Dh encPt encT decT lam hj
        rwa [hR_id] at hr))

/-- **Closed dynamic `#29` (`dynHop2PrfRedKTier1`) `Hop2BaseRuntimeBounds`** (`0` residual
hypotheses). -/
noncomputable def dynHop2PrfRedKTier1_runtimeBounds {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {j : ℕ} (hj : j < spkSwapHybridCount) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j) := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hTierEq : ∀ idA' idB',
      spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA' idB' lam ℓ q
        (qepClamp qep q) j =
      spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA' idB' lam ℓ q
        (qepClamp qep q) j := fun _ _ => by
    unfold spkHop2PrfProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
  have hR_id : ∀ idA' idB',
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA' idB' Dh encPt encT decT lam qep q).hop2PrfRedK j =
        spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA' idB' lam ℓ q
          (qepClamp qep q) j := fun idA' idB' => by
    dsimp only [v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hj]
    exact hTierEq idA' idB'
  exact hop2BaseRuntimeBounds_of_eq
    (congrArg (dynPatchInitOnlyRed L) (hTierEq defaultIdKey defaultIdKey))
    (hop2BaseRuntimeBounds_dynPatch_of_noPtEqInit hLaw hPt768 hWin
      (valFitsW_bv256 hWin.1)
      _ _ _
      (fun idA' idB' => by
        have h := v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
          C K idA' idB' Dh encPt encT decT lam qep q hj
        rwa [hR_id] at h)
      (fun idA' idB' => noPtEqC_hop2InitPrfTrackC C K Dh encPt encT decT idA' idB' lam j)
      (fun idA' idB' =>
        instDynComp_patch_hop2InitPrfTrackC_local ℓ C K Dh encPt encT decT lam idA' idB' j)
      (fun idA' idB' => by
        have hr := hop2PrfRedK_runtimeBounds hLaw hPt768 hWin hW hℓ C K idA' idB'
          Dh encPt encT decT lam hj
        rwa [hR_id] at hr))


/-- **Closed `PrgEq` agreement for dynamic `#28` (`dynHop2PrgRedKTier1`) on
`dynSessionRAMRedsTight`**. -/
theorem dynHop2PrgRedKTier1_agree_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      (dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q)
      hop2PrfParams xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
      PrgEq (M.spk.hop2PrgRedK j s X) (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X) := by
  intro hw0 P_args R_dyn M R_spk j hj s X hX rc
  obtain ⟨hSz, hcI, hcS, hcF⟩ := dynHop2PrgRedKTier1_size_and_costs hWin hW hℓ
    C K Dh encPt encT decT 0 hj
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
    obtain ⟨k, hk512, hk⟩ := hPtFixed
    exact fun p => (hk p).le.trans (by omega)
  have hR_id : R_spk.hop2PrgRedK j =
      spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB 0 ℓ q
        (qepClamp qep q) j := by
    dsimp only [R_spk, v1SpkHaltedTier1]; exact mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hj
  have hRes := compileHop2Prg_runCoin_at hLaw hPtFixed hWin hW hℓ
    (rIn := dynInTy (.prod BV256 (hop2ChallTy ℓ Pt)))
    (fun x => ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), x.2.2)))
    (spkFlatInputTy2048_dynInTy_hop2Chall ℓ w n Pt hWin.2)
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j)
    (dynHop2PrgRedKTier1_redOps_spqrSplit C K Dh encPt encT decT 0 qep q hj)
    hSz hcI hcS hcF
    (dynHop2PrgRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT 0 qep q hj)
    (dynHop2PrgRedKTier1_runtimeBounds hLaw hPt768 hWin hW hℓ C K Dh encPt encT decT 0 hj)
    ((idA, idB), (s, rc)) X hX
  dsimp only [evalSpkSwapPrgHybrid]
  rw [hR_id, ← dynHop2PrgRedKTier1_eval ℓ C K idA idB Dh encPt encT decT 0 qep q j (s, rc)
    (fun _ => X)]
  exact hRes

/-- **Closed `AdvEq` agreement for dynamic `#29` (`dynHop2PrfRedKTier1`) on
`dynSessionRAMRedsTight`**. -/
theorem dynHop2PrfRedKTier1_agree_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      hop2PrgParams
      (dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q)
      xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
      AdvEq (M.spk.hop2PrfRedK j s X) (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X) := by
  intro hw0 P_args R_dyn M R_spk j hj s X hX
  obtain ⟨hSz, hcI, hcS, hcF⟩ := dynHop2PrfRedKTier1_size_and_costs hWin hW hℓ
    C K Dh encPt encT decT 0 hj
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
    obtain ⟨k, hk512, hk⟩ := hPtFixed
    exact fun p => (hk p).le.trans (by omega)
  have hR_id : R_spk.hop2PrfRedK j =
      spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB 0 ℓ q
        (qepClamp qep q) j := by
    dsimp only [R_spk, v1SpkHaltedTier1]; exact mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hj
  have hRes := compileHop2Prf_runAdv hLaw hPtFixed hWin hW hℓ
    (rIn := dynInTy BV256)
    ((defaultIdKey, defaultIdKey), (0 : BitVec 256))
    (spkFlatInputTy2048_dynInTy_bv256 ℓ w n Pt hWin.2)
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j)
    (dynHop2PrfRedKTier1_redOps_spqrSplit C K Dh encPt encT decT 0 qep q hj)
    hSz hcI hcS hcF
    (dynHop2PrfRedKTier1_totalQueries_le C K Dh encPt encT decT 0 qep q hj)
    (dynHop2PrfRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT 0 qep q hj)
    (dynHop2PrfRedKTier1_runtimeBounds hLaw hPt768 hWin hW hℓ C K Dh encPt encT decT 0 hj)
    ((idA, idB), s) X hX
  dsimp only [evalSpkSwapPrfHybrid]
  rw [hR_id, ← dynHop2PrfRedKTier1_eval ℓ C K idA idB Dh encPt encT decT 0 qep q j s
    (fun _ => X)]
  exact hRes

end DynamicRuntimeAndAgree

/-! ## §4. Closed `SessHonestAns (128 * ℓ + 2 ^ 27) w` on `dynEpoch0Red` (`#25`) & `dynUniformStartRed` (`#26`) -/

section HonestAns

/-- Direct `reSampC ∘ dropSamplePtC ∘ liftE` on `coinOnlyIface ℓ Pt` (avoiding `spkCoinLiftCtx`
projection unfolding during `whnf`). -/
private noncomputable def liftCoinReE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)) Γ t :=
  reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
    (dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
      (liftE (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) e)
      (noSamp_liftE_local (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) isSamplePt e))

/-- Direct `reSampC ∘ dropSamplePtC ∘ liftC` on `coinOnlyIface ℓ Pt`, definitionally equal (`rfl`)
to `(reSampR f (liftSessCoinBaseRed … R)).handle`. -/
private noncomputable def liftCoinReC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)) Γ t :=
  reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
    (dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
      (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c)
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c))

private theorem liftCoinRe_congr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) isSamplePt c₁ = true)
    (h₂ : noSamp (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) isSamplePt c₂ = true) :
    reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
      (dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) c₁ h₁) =
    reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
      (dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) c₂ h₂) := by
  subst heq; rfl

private theorem liftCoinReC_ret {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    liftCoinReC hw0 (.ret e) = liftCoinReE hw0 e := rfl

private theorem liftCoinReC_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ a)
    (k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      (a :: Γ) b) :
    liftCoinReC hw0 (.bind c k) = .bind (liftCoinReC hw0 c) (liftCoinReC hw0 k) := rfl

private theorem liftCoinReE_of_qFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hq : qFree (sessTblC ℓ Pt C K Dh encPt encT decT lam) e = true) :
    liftCoinReE hw0 e = .ret e :=
  liftCoinRe_congr hw0
    (liftE_of_qFree_local (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) e hq)
    _ rfl

private theorem liftCoinReC_ite_of_qFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t)
    (hq : qFree (sessTblC ℓ Pt C K Dh encPt encT decT lam) b = true) :
    liftCoinReC hw0 (.ite b c d) = .ite b (liftCoinReC hw0 c) (liftCoinReC hw0 d) := by
  have hl : liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) (.ite b c d) =
      .ite b
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c)
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) d) := by
    dsimp only [liftC]; simp only [hq, ↓reduceIte]
  exact liftCoinRe_congr hw0 hl _
    (Bool.and_eq_true_iff.mpr
      ⟨noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c,
       noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam d⟩)

private theorem liftCoinReC_caseOpt_of_qFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (n : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t)
    (s : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) (a :: Γ) t)
    (hq : qFree (sessTblC ℓ Pt C K Dh encPt encT decT lam) e = true) :
    liftCoinReC hw0 (.caseOpt e n s) = .caseOpt e (liftCoinReC hw0 n) (liftCoinReC hw0 s) := by
  have hl : liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) (.caseOpt e n s) =
      .caseOpt e
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) n)
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) s) := by
    dsimp only [liftC]; simp only [hq, ↓reduceIte]
  exact liftCoinRe_congr hw0 hl _
    (Bool.and_eq_true_iff.mpr
      ⟨noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam n,
       noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam s⟩)

private theorem liftCoinReC_caseSum_of_qFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (l : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) (a :: Γ) t)
    (r : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) (b :: Γ) t)
    (hq : qFree (sessTblC ℓ Pt C K Dh encPt encT decT lam) e = true) :
    liftCoinReC hw0 (.caseSum e l r) = .caseSum e (liftCoinReC hw0 l) (liftCoinReC hw0 r) := by
  have hl : liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) (.caseSum e l r) =
      .caseSum e
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) l)
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) r) := by
    dsimp only [liftC]; simp only [hq, ↓reduceIte]
  exact liftCoinRe_congr hw0 hl _
    (Bool.and_eq_true_iff.mpr
      ⟨noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam l,
       noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam r⟩)

private theorem liftCoinReC_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    liftCoinReC hw0 (c.renameM ξ) = (liftCoinReC hw0 c).renameM ξ := by
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  have h1 := liftC_renameM_eq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
    (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c ξ
  have hno := (noSamp_renameM_eq (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
    isSamplePt
    (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c)
    (Δ := Δ) ξ).trans (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c)
  exact (liftCoinRe_congr hw0 h1 _ hno).trans
    ((congrArg (reSampC f) (dropSamplePtC_renameM_eq
      (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam) _
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c) ξ hno)).trans
      (reSampC_renameM_eq f _ ξ))

private theorem reSampR_liftSessCoinBase_handle_eq_liftCoinReC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
      (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).handle =
    liftCoinReC hw0 R.handle := rfl

/-- For any `.ret (.pair a b)` whose first component `a` is `qFree`, every pair `v` in the guarded
wire support of `liftCoinReC hw0 (.ret (.pair a b))` satisfies `v.1 = a.eval ρ`, regardless of `b`. -/
private theorem gsupp_liftCoinReC_ret_pair_fst_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb : Ty (atomicSig ℓ Pt)}
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ ta)
    (b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ tb)
    (hqa : qFree (sessTblC ℓ Pt C K Dh encPt encT decT lam) a = true)
    (ρ : Env Γ) {v : (Ty.prod ta tb).denote}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 (.ret (.pair a b))) ρ)) :
    v.1 = a.eval ρ := by
  let tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam
  let J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  by_cases hqp : qFree tbl (.pair a b) = true
  · rw [liftCoinReC_ret, liftCoinReE_of_qFree hw0 (.pair a b) hqp] at hv
    cases mem_gsupp_pure hv
    rfl
  · have hl : liftE (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt)
        (.pair a b) =
        .bind (.ret a)
          (.bind (liftE (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl
            (ptStblC ℓ Pt) b).wk1
            (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      dsimp only [liftE, guardQ]
      simp only [hqp, Bool.false_eq_true, ↓reduceIte,
        liftE_of_qFree_local (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl
          (ptStblC ℓ Pt) a hqa]
    have hno_b_wk : noSamp (J := J) isSamplePt
        ((liftE (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) b).wk1
          (a := ta)) = true :=
      (noSamp_renameM_eq (J := J) isSamplePt
        (liftE (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) b)
        (Δ := ta :: Γ) (fun ⦃_⦄ u => .succ u)).trans
        (noSamp_liftE_local (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl
          (ptStblC ℓ Pt) isSamplePt b)
    have hno_rhs : noSamp (J := J) isSamplePt
        (.bind (.ret a)
          (.bind ((liftE (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl
              (ptStblC ℓ Pt) b).wk1 (a := ta))
            (.ret (.pair (.var (.succ .zero)) (.var .zero))))) = true :=
      Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨hno_b_wk, rfl⟩⟩
    have hre : liftCoinReC hw0 (.ret (.pair a b)) =
        .bind (.ret a)
          (.bind (reSampC f (dropSamplePtC (J := J)
              ((liftE (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl
                (ptStblC ℓ Pt) b).wk1 (a := ta)) hno_b_wk))
            (.ret (.pair (.var (.succ .zero)) (.var .zero)))) :=
      liftCoinRe_congr hw0 hl _ hno_rhs
    rw [hre] at hv
    obtain ⟨xa, hxa, hv1⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hxa
    obtain ⟨xb, _, hv2⟩ := mem_gsupp_bind hv1
    cases mem_gsupp_pure hv2
    rfl

/-- Branch disjunction for `gsupp` of `liftCoinReC hw0 (.ite b c d)` with no `qFree` condition on `b`
(implicit `b, c, d, ρ` so unification inspects `hv` first). -/
private theorem mem_gsupp_liftCoinReC_ite_any {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t}
    {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 (.ite b c d)) ρ)) :
    v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 c) ρ) ∨
    v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 d) ρ) := by
  let tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam
  let J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  by_cases hqb : qFree tbl b = true
  · rw [liftCoinReC_ite_of_qFree hw0 b c d hqb] at hv
    dsimp only [wireEval] at hv
    split at hv
    · exact Or.inl hv
    · exact Or.inr hv
  · have hl : liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt)
        (.ite b c d) =
        .bind (liftE (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) b)
          (.ite (.var .zero)
            ((liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) c).wk1
              (a := .bool))
            ((liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) d).wk1
              (a := .bool))) := by
      dsimp only [liftC]; simp only [hqb, Bool.false_eq_true, ↓reduceIte]
    have hno_c_wk : noSamp (J := J) isSamplePt
        ((liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) c).wk1
          (a := .bool)) = true :=
      (noSamp_renameM_eq (J := J) isSamplePt
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) c)
        (Δ := .bool :: Γ) (fun ⦃_⦄ u => .succ u)).trans
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c)
    have hno_d_wk : noSamp (J := J) isSamplePt
        ((liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) d).wk1
          (a := .bool)) = true :=
      (noSamp_renameM_eq (J := J) isSamplePt
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) d)
        (Δ := .bool :: Γ) (fun ⦃_⦄ u => .succ u)).trans
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam d)
    have hwkC : reSampC f (dropSamplePtC (J := J)
        ((liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) c).wk1
          (a := .bool)) hno_c_wk) =
        (liftCoinReC hw0 c).wk1 :=
      (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J)
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) c)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c)
        (fun ⦃_⦄ u => .succ u) hno_c_wk)).trans
        (reSampC_renameM_eq f _ _)
    have hwkD : reSampC f (dropSamplePtC (J := J)
        ((liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) d).wk1
          (a := .bool)) hno_d_wk) =
        (liftCoinReC hw0 d).wk1 :=
      (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J)
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) d)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam d)
        (fun ⦃_⦄ u => .succ u) hno_d_wk)).trans
        (reSampC_renameM_eq f _ _)
    have hno_rhs : noSamp (J := J) isSamplePt
        (.bind (liftE (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) b)
          (.ite (.var .zero)
            ((liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) c).wk1
              (a := .bool))
            ((liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl (ptStblC ℓ Pt) d).wk1
              (a := .bool)))) = true :=
      Bool.and_eq_true_iff.mpr
        ⟨noSamp_liftE_local (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) tbl
          (ptStblC ℓ Pt) isSamplePt b,
         Bool.and_eq_true_iff.mpr ⟨hno_c_wk, hno_d_wk⟩⟩
    have hre : liftCoinReC hw0 (.ite b c d) =
        .bind (liftCoinReE hw0 b)
          (.ite (.var .zero) (liftCoinReC hw0 c).wk1 (liftCoinReC hw0 d).wk1) := by
      refine (liftCoinRe_congr hw0 hl _ hno_rhs).trans ?_
      dsimp only [dropSamplePtC, reSampC]
      rw [hwkC, hwkD]
      rfl
    rw [hre] at hv
    obtain ⟨bv, _, hvb⟩ := mem_gsupp_bind hv
    cases bv
    · right
      have hw := wireEval_renameM (Δ := .bool :: Γ) (liftCoinReC hw0 d) (fun ⦃_⦄ u => .succ u)
        ρ (.cons (false : Ty.bool.denote) ρ) (fun _ _ => rfl)
      exact hw ▸ hvb
    · left
      have hw := wireEval_renameM (Δ := .bool :: Γ) (liftCoinReC hw0 c) (fun ⦃_⦄ u => .succ u)
        ρ (.cons (true : Ty.bool.denote) ρ) (fun _ _ => rfl)
      exact hw ▸ hvb

-- Seal `liftCoinReE` and `liftCoinReC` so unification / `whnf` never unfolds `liftC` on large ASTs!
attribute [local irreducible] liftCoinReE liftCoinReC

/-- First-order syntactic `liftExpr (.pair a b)` specialization of `gsupp_liftCoinReC_ret_pair_fst_eq`
(implicit `a, b, ρ` so unification inspects `hv` first without unfolding `liftExpr b`). -/
private theorem gsupp_liftCoinReC_ret_liftPair_fst_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ₀ : List (Ty (e2eSig ℓ))} {ta tb : Ty (e2eSig ℓ)}
    {a : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ₀ ta}
    {b : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ₀ tb}
    {ρ : Env (liftCtx (Pt := Pt) Γ₀)}
    {v : (Ty.prod (liftTy (Pt := Pt) ta) (liftTy (Pt := Pt) tb)).denote}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0
        (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (.pair a b)))) ρ))
    (hqa : qFree (sessTblC ℓ Pt C K Dh encPt encT decT lam)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) a) = true) :
    v.1 = (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) a).eval ρ :=
  gsupp_liftCoinReC_ret_pair_fst_eq hw0 _ _ hqa ρ hv

private theorem gsupp_caseOpt_some_mem {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {a outT : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (cn : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ outT)
    (cs : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      (a :: Γ) outT)
    (hqe : qFree (sessTblC ℓ Pt C K Dh encPt encT decT lam) e = true)
    (ρ : Env Γ) {x : a.denote} (he : e.eval ρ = some x) {v : outT.denote}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 (.caseOpt e cn cs)) ρ)) :
    v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 cs) (.cons x ρ)) := by
  rw [liftCoinReC_caseOpt_of_qFree hw0 e cn cs hqe] at hv
  dsimp only [wireEval] at hv
  rw [he] at hv
  exact hv

/-- Every `.accepted t' i' m?` response in the guarded wire support of `epoch0IjArmC` (lifted via
`liftCompCoins` under `liftCoinReC`) satisfies `t' ≤ qep' + 1`. -/
private theorem gsupp_epoch0IjArmC_accepted_epoch_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (q Δ qep' : ℕ)
    {cArm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ)))}
    (hcArm : cArm = liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
      (epoch0IjArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
        (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt))
        q Δ qep'
        (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
        (.fst .v0) (.snd .v0)))
    (arg : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))).denote)
    {v : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote}
    {t' i' : ℕ} {m? : Option (Plain ℓ)}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 cArm) (.cons arg .nil)))
    (hAcc : v.1.2.1 = some (.inr (t', (i', m?)))) :
    t' ≤ qep' + 1 := by
  rw [hcArm] at hv
  dsimp only [epoch0IjArmC, liftCompCoins] at hv
  rw [liftCoinReC_bind] at hv
  obtain ⟨p0, _, hv1⟩ := mem_gsupp_bind hv
  rcases mem_gsupp_liftCoinReC_ite_any hw0 hv1 with hRef | hGo
  · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hRef rfl
    dsimp only [liftExpr, smRRecvE, Expr.eval] at hfst
    rw [hfst] at hAcc; cases hAcc
  · rw [liftCoinReC_bind] at hGo
    obtain ⟨r256, _, hv2⟩ := mem_gsupp_bind hGo
    rw [liftCoinReC_bind] at hv2
    obtain ⟨outOpt, _, hv3⟩ := mem_gsupp_bind hv2
    rcases outOpt with _ | quad
    · rw [liftCoinReC_caseOpt_of_qFree hw0 _ _ _ rfl] at hv3
      have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hv3 rfl
      dsimp only [liftExpr, smRRecvE, recvResultRejE, Expr.eval] at hfst
      rw [hfst] at hAcc; cases Option.some.inj hAcc
    · have hv4 := gsupp_caseOpt_some_mem hw0 _ _ _ rfl _ (x := quad) rfl hv3
      rw [liftCoinReC_ite_of_qFree hw0 _ _ _ rfl] at hv4
      dsimp only [wireEval] at hv4
      split at hv4
      · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hv4 rfl
        dsimp only [liftExpr, smRRecvE, recvResultRejE, Expr.eval] at hfst
        rw [hfst] at hAcc; cases Option.some.inj hAcc
      · next hltF =>
        have hle : quad.2.1 ≤ qep' + 1 :=
          Nat.not_lt.1 fun hlt => hltF (decide_eq_true hlt)
        rcases mem_gsupp_liftCoinReC_ite_any hw0 hv4 with hAccBr | hRejBr
        · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hAccBr rfl
          dsimp only [liftExpr, smRRecvE, recvResultAccE, Expr.eval, Env.get, Expr.v0] at hfst
          rw [hfst] at hAcc
          cases hAcc
          exact hle
        · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hRejBr rfl
          dsimp only [liftExpr, smRRecvE, recvResultRejE, Expr.eval] at hfst
          rw [hfst] at hAcc; cases Option.some.inj hAcc

/-- Every `.accepted t' i' m?` response in the guarded wire support of `drIjArmC` (lifted via
`liftCompCoins` under `liftCoinReC`) satisfies `t' ≤ qep' + 1`. -/
private theorem gsupp_drIjArmC_accepted_epoch_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (q Δ qep' : ℕ)
    {cArm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ)))}
    (hcArm : cArm = liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
      (drIjArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
        (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt))
        q Δ qep'
        (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
        (.fst .v0) (.snd .v0)))
    (arg : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))).denote)
    {v : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote}
    {t' i' : ℕ} {m? : Option (Plain ℓ)}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 cArm) (.cons arg .nil)))
    (hAcc : v.1.2.1 = some (.inr (t', (i', m?)))) :
    t' ≤ qep' + 1 := by
  rw [hcArm] at hv
  dsimp only [drIjArmC, liftCompCoins] at hv
  rw [liftCoinReC_bind] at hv
  obtain ⟨p0, _, hv1⟩ := mem_gsupp_bind hv
  rcases mem_gsupp_liftCoinReC_ite_any hw0 hv1 with hRef | hGo
  · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hRef rfl
    dsimp only [liftExpr, smRRecvE, Expr.eval] at hfst
    rw [hfst] at hAcc; cases hAcc
  · rw [liftCoinReC_bind] at hGo
    obtain ⟨r256, _, hv2⟩ := mem_gsupp_bind hGo
    rw [liftCoinReC_bind] at hv2
    obtain ⟨outOpt, _, hv3⟩ := mem_gsupp_bind hv2
    rcases outOpt with _ | quad
    · rw [liftCoinReC_caseOpt_of_qFree hw0 _ _ _ rfl] at hv3
      have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hv3 rfl
      dsimp only [liftExpr, smRRecvE, recvResultRejE, Expr.eval] at hfst
      rw [hfst] at hAcc; cases Option.some.inj hAcc
    · have hv4 := gsupp_caseOpt_some_mem hw0 _ _ _ rfl _ (x := quad) rfl hv3
      rw [liftCoinReC_ite_of_qFree hw0 _ _ _ rfl] at hv4
      dsimp only [wireEval] at hv4
      split at hv4
      · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hv4 rfl
        dsimp only [liftExpr, smRRecvE, recvResultRejE, Expr.eval] at hfst
        rw [hfst] at hAcc; cases Option.some.inj hAcc
      · next hltF =>
        have hle : quad.2.1 ≤ qep' + 1 :=
          Nat.not_lt.1 fun hlt => hltF (decide_eq_true hlt)
        rcases mem_gsupp_liftCoinReC_ite_any hw0 hv4 with hAccBr | hRejBr
        · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hAccBr rfl
          dsimp only [liftExpr, smRRecvE, recvResultAccE, Expr.eval, Env.get, Expr.v0] at hfst
          rw [hfst] at hAcc
          cases hAcc
          exact hle
        · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hRejBr rfl
          dsimp only [liftExpr, smRRecvE, recvResultRejE, Expr.eval] at hfst
          rw [hfst] at hAcc; cases Option.some.inj hAcc

private theorem qepClamp_add_one_lt_pow_w_sub_two {w qep q : ℕ}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    qepClamp qep q + 1 < 2 ^ (w - 2) := by
  have h1 : qepClamp qep q + 1 < 2 ^ 62 := by
    unfold qepClamp
    have : min qep (q + 4) ≤ q + 4 := Nat.min_le_right _ _
    omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))

private theorem eval_classifyQryE_ij_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {σ : Ty (atomicSig ℓ Pt)} (s0 : σ.denote) (ij : CryptoGames.Party × Bytes) :
    (classifyQryE (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := [σ, smQT]) .v1).eval
      (.cons s0 (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil)) =
    .inr (.inr (.inl (ReductionDsl.partyToBool ij.1, ij.2))) := rfl

private theorem gsupp_bind_ret_qFree_mem {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) (a :: Γ) b)
    (hqe : qFree (sessTblC ℓ Pt C K Dh encPt encT decT lam) e = true) (ρ : Env Γ) {v : b.denote}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 (.bind (.ret e) k)) ρ)) :
    v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 k) (.cons (e.eval ρ) ρ)) := by
  rw [liftCoinReC_bind, liftCoinReC_ret, liftCoinReE_of_qFree hw0 e hqe] at hv
  obtain ⟨x, hx, hv1⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure hx
  exact hv1

private theorem gsupp_caseSum_inr_mem {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {a b outT : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (cl : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      (a :: Γ) outT)
    (cr : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      (b :: Γ) outT)
    (hqe : qFree (sessTblC ℓ Pt C K Dh encPt encT decT lam) e = true)
    (ρ : Env Γ) {y : b.denote} (he : e.eval ρ = .inr y)
    {v : outT.denote}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 (.caseSum e cl cr)) ρ)) :
    v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 cr) (.cons y ρ)) := by
  rw [liftCoinReC_caseSum_of_qFree hw0 e cl cr hqe] at hv
  dsimp only [wireEval] at hv
  rw [he] at hv
  exact hv

private theorem gsupp_caseSum_inl_mem {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {a b outT : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (cl : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      (a :: Γ) outT)
    (cr : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      (b :: Γ) outT)
    (hqe : qFree (sessTblC ℓ Pt C K Dh encPt encT decT lam) e = true)
    (ρ : Env Γ) {x : a.denote} (he : e.eval ρ = .inl x)
    {v : outT.denote}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 (.caseSum e cl cr)) ρ)) :
    v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 cl) (.cons x ρ)) := by
  rw [liftCoinReC_caseSum_of_qFree hw0 e cl cr hqe] at hv
  dsimp only [wireEval] at hv
  rw [he] at hv
  exact hv

private theorem gsupp_call1C_mem {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {t₀ outT : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) [t₀] outT)
    (arg : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t₀)
    (ρ : Env Γ) {v : outT.denote}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 (call1C c arg)) ρ)) :
    ∃ x : t₀.denote,
      v ∈ gsupp
        (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval (liftCoinReC hw0 c) (.cons x .nil)) := by
  dsimp only [call1C] at hv
  rw [liftCoinReC_bind] at hv
  obtain ⟨x, _, hv1⟩ := mem_gsupp_bind hv
  rw [renComp_eq_renameM, liftCoinReC_renameM,
    wireEval_renameM (liftCoinReC hw0 c) _ (.cons x .nil) (.cons x ρ)
      (fun _ u => by cases u with | zero => rfl | succ w' => cases w')] at hv1
  exact ⟨x, hv1⟩

private theorem gsupp_callSub1C_mem {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {t₀ outT : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) [t₀] outT)
    (arg : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t₀)
    (ρ : Env Γ) {v : outT.denote}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 (callSub1C c arg)) ρ)) :
    ∃ x : t₀.denote,
      v ∈ gsupp
        (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval (liftCoinReC hw0 c) (.cons x .nil)) := by
  dsimp only [callSub1C] at hv
  rw [liftCoinReC_bind] at hv
  obtain ⟨x, _, hv1⟩ := mem_gsupp_bind hv
  rw [renComp_eq_renameM, liftCoinReC_renameM,
    wireEval_renameM (liftCoinReC hw0 c) _ (.cons x .nil) (.cons x ρ)
      (fun _ u => by cases u with | zero => rfl | succ w' => cases w')] at hv1
  exact ⟨x, hv1⟩

private theorem gsupp_liftGsArmTrackC_fst_mem {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {argT : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (cArm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) argT]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))))
    (stE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (epoch0HaltedStTy ℓ Pt))
    (argE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ argT)
    (ρ : Env Γ) {v : (Ty.prod (smRATy ℓ Pt) (epoch0HaltedStTy ℓ Pt)).denote}
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0 (liftGsArmTrackC cArm stE argE)) ρ)) :
    ∃ (callArg : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) argT).denote)
      (armOut : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote),
      armOut ∈ gsupp
        (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval (liftCoinReC hw0 cArm) (.cons callArg .nil)) ∧
      v.1 = armOut.1 := by
  dsimp only [liftGsArmTrackC] at hv
  rw [liftCoinReC_bind] at hv
  obtain ⟨pairSt, _, hv1⟩ := mem_gsupp_bind hv
  rw [liftCoinReC_bind] at hv1
  obtain ⟨armOut, harmOut, hv2⟩ := mem_gsupp_bind hv1
  obtain ⟨callArg, hMem⟩ := gsupp_call1C_mem hw0 cArm _ _ harmOut
  rw [liftCoinReC_ret, liftCoinReE_of_qFree hw0 _ rfl] at hv2
  exact ⟨callArg, armOut, hMem, congrArg Prod.fst (mem_gsupp_pure hv2)⟩

private theorem gsupp_epoch0Step_ij_epoch_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (q qep' : ℕ)
    (s0 : (epoch0HaltedStTy ℓ Pt).denote) (ij : CryptoGames.Party × Bytes)
    (t' i' : ℕ) (m? : Option (Plain ℓ))
    (v0 : (Ty.prod (smRT GhostStT) (epoch0HaltedStTy ℓ Pt)).denote)
    (hv0 : v0 ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0
        (epoch0OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) qep'
          (Γ := [epoch0HaltedStTy ℓ Pt, smQT]) .v0 .v1))
        (.cons s0 (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil))))
    (hAcc0 : v0.1.2.1 = some (.inr (t', (i', m?)))) :
    t' ≤ qep' + 1 := by
  unfold epoch0OracleStepTrackC at hv0
  have hv1 := gsupp_bind_ret_qFree_mem hw0 _ _ rfl _ hv0
  have hv2 := gsupp_caseSum_inr_mem hw0 _ _ _ rfl _ rfl hv1
  have hv3 := gsupp_caseSum_inr_mem hw0 _ _ _ rfl _ rfl hv2
  have hv4 := gsupp_caseSum_inr_mem hw0 _ _ _ rfl _ rfl hv3
  have hv5 := gsupp_caseSum_inl_mem hw0 _ _ _ rfl _ rfl hv4
  obtain ⟨callArg, armOut, hMem, hv01⟩ := gsupp_liftGsArmTrackC_fst_mem hw0 _ _ _ _ hv5
  rw [hv01] at hAcc0
  exact gsupp_epoch0IjArmC_accepted_epoch_le hw0 q (2 + 1) qep' rfl callArg hMem hAcc0

private theorem gsupp_r1Step_ij_epoch_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (q qep' : ℕ)
    (s0 : (sessionHaltedStTy ℓ Pt).denote) (ij : CryptoGames.Party × Bytes)
    (t' i' : ℕ) (m? : Option (Plain ℓ))
    (v0 : (Ty.prod (smRT GhostStT) (sessionHaltedStTy ℓ Pt)).denote)
    (hv0 : v0 ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval (liftCoinReC hw0
        (r1OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) qep'))
        (.cons s0 (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil))))
    (hAcc0 : v0.1.2.1 = some (.inr (t', (i', m?)))) :
    t' ≤ qep' + 1 := by
  unfold r1OracleStepTrackC at hv0
  have hv1 := gsupp_caseSum_inr_mem hw0 _ _ _ rfl _
    (eval_classifyQryE_ij_local s0 ij) hv0
  have hv2 := gsupp_caseSum_inr_mem hw0 _ _ _ rfl _ rfl hv1
  have hv3 := gsupp_caseSum_inl_mem hw0 _ _ _ rfl _ rfl hv2
  rw [liftCoinReC_bind] at hv3
  obtain ⟨armOut, harmOut, hv4⟩ := mem_gsupp_bind hv3
  obtain ⟨callArg, hMem⟩ := gsupp_callSub1C_mem hw0 _ _ _ harmOut
  rw [liftCoinReC_ret, liftCoinReE_of_qFree hw0 _ rfl] at hv4
  have hv01 : v0.1 = armOut.1 := congrArg Prod.fst (mem_gsupp_pure hv4)
  rw [hv01] at hAcc0
  exact gsupp_drIjArmC_accepted_epoch_le hw0 q (2 + 1) qep' rfl callArg hMem hAcc0

private theorem ijEpoch_transfer_of_eq {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn₂ σ₀ : Ty (atomicSig ℓ Pt)}
    {R₁ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy rIn₂) .unit .bool .bool}
    {init₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) [rIn₂] (.prod .unit σ₀)}
    {hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) [σ₀, smQT] (.prod (smRT GhostStT) σ₀)}
    {fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) [σ₀, .bool] .bool}
    (h : R₁ = dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      ({ σ := σ₀, init := init₀, handle := hdl₀, finish := fin₀ } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn₂ .unit .bool .bool))
    (h₂ : ∀ (s : σ₀.denote) (ij : CryptoGames.Party × Bytes) (t' i' : ℕ)
        (m? : Option (Plain ℓ)) (v : (Ty.prod (smRT GhostStT) σ₀).denote),
      v ∈ gsupp
        (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval (liftCoinReC hw0 hdl₀)
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil))) →
      v.1.2.1 = some (.inr (t', (i', m?))) →
      t' ≤ qepClamp qep q + 1)
    (s : R₁.σ.denote) (ij : CryptoGames.Party × Bytes) (t' i' : ℕ) (m? : Option (Plain ℓ))
    (v : (Ty.prod (e2eSessionCodec ℓ Pt).R R₁.σ).denote)
    (hv : v ∈ gsupp
      (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (wireEval
        (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
          (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R₁)).handle
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil))))
    (hv2 : v.1.2.1 = some (.inr (t', (i', m?)))) :
    t' ≤ qepClamp qep q + 1 := by
  subst h
  rw [reSampR_liftSessCoinBase_handle_eq_liftCoinReC hw0 _] at hv
  exact h₂ s ij t' i' m? v hv hv2

/-- Generic `SessHonestAns (128 * ℓ + 2 ^ 27) w` closer parameterized over an opaque
`CostedReduction` `R` (avoiding any `whnf` unfolding of `v1SessionRedsHaltedClamped`). -/
private theorem sessHonestAns_of_tightRuntime {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRun : SessCoinTightRuntimeBounds n q hLaw hWin R)
    (x : rIn.denote) (k : ℕ) (t : (SessG ℓ).Domain) (s : R.σ.denote)
    (hk : k < q) (ht : (BitCodec.encode t).length ≤ n)
    (hR : hRun.Reach x (k + 1) s)
    (hsFit : ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hIjEpoch :
      ∀ (ij : CryptoGames.Party × Bytes) (t' i' : ℕ) (m? : Option (Plain ℓ))
        (v : (Ty.prod (e2eSessionCodec ℓ Pt).R R.σ).denote),
        v ∈ gsupp
          (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w
            (pos_of_ramWordWindow hWin)))
          (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
          (wireEval
            (reSampR
              (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w
                (pos_of_ramWordWindow hWin))
              (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).handle
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil))) →
        v.1.2.1 = some (.inr (t', (i', m?))) →
        t' ≤ qepClamp qep q + 1) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∀ v ∈ gsupp (reSampI _ f)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      SessHonestAns (128 * ℓ + 2 ^ 27) w t ((e2eSessionCodec ℓ Pt).rdec t v.1) := by
  intro hw0 f R_rs v hv
  have hsm := hRun.smR x k t s hk ht hR v hv
  rcases t with (((tr | ch) | dl) | ij) | cr
  · dsimp only [e2eSessionCodec, ReductionDsl.smRdec]
    rcases hv1 : v.1.1 with _ | wire
    · trivial
    · dsimp only [SessHonestAns]
      have hEq : smRBits (.inl (.inl (.inl (.inl tr)))) v.1 = BitCodec.encode v.1.1 := rfl
      rw [hEq, hv1] at hsm
      change (true :: BitCodec.encode wire).length ≤ 128 * ℓ + 2 ^ 27 at hsm
      rw [List.length_cons] at hsm; omega
  · dsimp only [e2eSessionCodec, ReductionDsl.smRdec]
    rcases hv1 : v.1.1 with _ | wire
    · trivial
    · dsimp only [SessHonestAns]
      have hEq : smRBits (.inl (.inl (.inl (.inr ch)))) v.1 = BitCodec.encode v.1.1 := rfl
      rw [hEq, hv1] at hsm
      change (true :: BitCodec.encode wire).length ≤ 128 * ℓ + 2 ^ 27 at hsm
      rw [List.length_cons] at hsm; omega
  · trivial
  · dsimp only [e2eSessionCodec, ReductionDsl.smRdec]
    rcases hv2 : v.1.2.1 with _ | (⟨⟩ | ⟨t', i', m?⟩)
    · trivial
    · trivial
    · dsimp only [recvResultDec, Option.map_some, SessHonestAns]
      obtain ⟨_, _, _, _, _, hnFit⟩ := hop2_fits_bundle hWin hW hℓ
      have hQFit := (valFitsW_smQT Pt hWin.1 hℓ hnFit (.inl (.inr ij)) ht).1
      have hvFit := compFitsW_val
        (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
        w (aEnc ℓ Pt)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil))
        ⟨hsFit, hQFit, trivial⟩
        (hRun.fitsStep x k (.inl (.inr ij)) s hk ht hR) v hv
      have hiFit : i' < 2 ^ w := by
        have h21 := hvFit.1.2.1
        rw [hv2] at h21
        exact h21.2.1
      exact ⟨lt_of_le_of_lt (hIjEpoch ij t' i' m? v hv hv2)
        (qepClamp_add_one_lt_pow_w_sub_two hWin.1 hq32), hiFit⟩
  · trivial

/-- **Closed `SessHonestAns (128 * ℓ + 2 ^ 27) w` on `dynEpoch0Red` (`#25`)** for every step-phase
answer in the guarded wire support of `R_rs.handle` (parameterized over `{R} (hR_eq : R = dynEpoch0Red …)`
so `R.σ.denote` stays opaque to `whnf` and `linter.constructorNameAsVariable`). -/
theorem dynEpoch0Red_sessHonestAns {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (_hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)) .unit .bool .bool}
    (hR_eq : R = dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (hRunDyn : SessCoinTightRuntimeBounds n q hLaw hWin R)
    (x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote)
    (k : ℕ) (t : (SessG ℓ).Domain)
    (s : R.σ.denote)
    (hk : k < q) (ht : (BitCodec.encode t).length ≤ n)
    (hR : hRunDyn.Reach x (k + 1) s)
    (hsFit : ValFitsW w (aEnc ℓ Pt) R.σ s) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∀ v ∈ gsupp (reSampI _ f)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      SessHonestAns (128 * ℓ + 2 ^ 27) w t ((e2eSessionCodec ℓ Pt).rdec t v.1) := by
  refine sessHonestAns_of_tightRuntime hLaw hWin hW hℓ hq32 R hRunDyn x k t s hk ht hR hsFit ?_
  intro ij t' i' m? v hv hv2
  let hw0 := pos_of_ramWordWindow hWin
  have hReal : R =
      dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
          defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q)) := by
    refine hR_eq.trans ?_
    dsimp only [dynEpoch0Red]
    rw [v1SessionRedsHaltedClamped_epoch0Red]
    unfold epoch0DistinguisherProgHalted
    simp only [hℓ, ↓reduceIte]
  refine ijEpoch_transfer_of_eq hw0 hReal
    (gsupp_epoch0Step_ij_epoch_le hw0 q (qepClamp qep q)) s ij t' i' m? v hv hv2

/-- **Closed `SessHonestAns (128 * ℓ + 2 ^ 27) w` on `dynUniformStartRed` (`#26`)** for every
step-phase answer in the guarded wire support of `R_rs.handle` (parameterized over `{R} (hR_eq : R = dynUniformStartRed …)`
so `R.σ.denote` stays opaque to `whnf` and `linter.constructorNameAsVariable`). -/
theorem dynUniformStartRed_sessHonestAns {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (_hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)) .unit .bool .bool}
    (hR_eq : R = dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (hRunDyn : SessCoinTightRuntimeBounds n q hLaw hWin R)
    (x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote)
    (k : ℕ) (t : (SessG ℓ).Domain)
    (s : R.σ.denote)
    (hk : k < q) (ht : (BitCodec.encode t).length ≤ n)
    (hR : hRunDyn.Reach x (k + 1) s)
    (hsFit : ValFitsW w (aEnc ℓ Pt) R.σ s) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∀ v ∈ gsupp (reSampI _ f)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      SessHonestAns (128 * ℓ + 2 ^ 27) w t ((e2eSessionCodec ℓ Pt).rdec t v.1) := by
  refine sessHonestAns_of_tightRuntime hLaw hWin hW hℓ hq32 R hRunDyn x k t s hk ht hR hsFit ?_
  intro ij t' i' m? v hv hv2
  let hw0 := pos_of_ramWordWindow hWin
  have hReal : R =
      dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (uniformStartRedHaltedReal (Pt := Pt) C K Dh encPt encT decT
          defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q)) := by
    refine hR_eq.trans ?_
    dsimp only [dynUniformStartRed]
    rw [v1SessionRedsHaltedClamped_uniformStartRed]
    unfold uniformStartRedHalted
    simp only [hℓ, ↓reduceIte]
  refine ijEpoch_transfer_of_eq hw0 hReal
    (gsupp_r1Step_ij_epoch_le hw0 q (qepClamp qep q)) s ij t' i' m? v hv hv2

end HonestAns

/-! ## §5. Named Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20`) & Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130`) Witnesses -/

section RegimeWitnesses


end RegimeWitnesses

end Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
