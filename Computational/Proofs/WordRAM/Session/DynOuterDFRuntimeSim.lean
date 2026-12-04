/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CanonQueries  -- proof-setup: allow-public-import WireQDom appears in exported WireQDom theorems
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ  -- proof-setup: allow-public-import sessChalQDom appears in exported WireQDom theorems
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynSimFig8 and dynSimDeliverForge appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynSessPhaseCodecCode, mkDynOuterSessRedParams, and dynSessionRAMReds appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSessAdvSimHolesAt, dynCanonicalWFits, and dynSessionMapsAt appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in exported agreement and witness theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import OuterSimPkg, Q_sess, and liftSessReC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit  -- proof-setup: allow-public-import DFReach appears in exported dynamic Reach invariants
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import F8Reach appears in exported dynamic Reach invariants
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile  -- proof-setup: allow-public-import SessHonestAns appears in exported honest-answer theorems
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.ReductionDsl.OpQueryWire
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.ClassesInst
import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynSessionBounded
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOK
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.PrependConstIds
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dynamic Outer-Simulator Runtime Bounds, `AdvEqW` Agreements, `WireQDom`, & `SessHonestAns` (`#51` & `#52`)

**Not trusted.** Transfers static `OuterSimPkg` runtime certificates (`OuterDFSimF8SOK`,
`OuterDFSimDFSOK`) across `elimDynRed` + `liftSessReC` + `dynSessPhaseCodecCode` for dynamic `#51`
(`dynSimFig8`) and `#52` (`dynSimDeliverForge`) with **zero** static handler re-walks:

1. **`noLIdsC = true`, `1×` `size`/`cost`, & `1×` `wOpSamp` Query Bounds (`§1`):**
   * Proves `noLIdsC = true` across `dynSimFig8Ext` and `dynSimDeliverForgeExt`, giving `maxLIdsC = 0`
     (`0` extra `CompXB` fuel), phase `.size ≤ 2 ^ 25 + 25` (`compReq ≤ 1024 * (2 ^ 25 + 25) < 2 ^ 36`),
     phase `.cost ≤ 2 ^ 28 * (q + 2) + 25`, and exact `1×` `wOpSamp` primitive-query bounds
     `≤ ratchetCostBudgetN q (qep + 1)`.
2. **`liftSessReC` + `elimDynRed` Semantics & Runtime Transfer (`§2`):**
   * Commutes `reSampC f (dropSamplePtC …)` into `liftC` so `ElimDynTransferEval` and
     `ElimDynTransfer` apply directly on `reSampI (sessBaseIface …) f`, transferring `wireEval` (`=`),
     `gsupp` (`=`), `compFitsW` (via general `compFitsW_gsupp`), `exactX` (`+ 0` on `noLIdsC`), and
     `compQFit` (`↔`) across `elimDynRed`'s `.init`, `.handle`, and `.finish` wrappers.
3. **`dynSessPhaseCodec_natHoles_tight`, `Extra`-Parameterized `NatCodecHolesRB`, & `WireQDom` (`§3`):**
   * Proves all 6 codec obligations for `dynSessPhaseCodecCode` (`dynInTy .unit` `desInit` + 5
     `sessPhaseCodec_natHoles_tight` obligations).
   * Exports `Extra`-parameterized dynamic `NatCodecHolesRB` (`dynSimFig8_natCodecHolesRB_extra`,
     `dynSimDeliverForge_natCodecHolesRB_extra` on concrete `F8Reach` / `DFReach`) and
     static-to-dynamic `compQFit` / `WireQDom` bridges (`dynSimFig8_wireQDom_of_stepQFit`,
     `dynSimDeliverForge_wireQDom_of_stepQFit`).
4. **Closed `DynSessAdvSimHolesAt`, `AdvEqW` Agreements, & `SessHonestAns (128 * ℓ + 2 ^ 27) w` (`§4`):**
   * Exports closed `dynSimFig8_simHoles`, `dynSimDeliverForge_simHoles`, and `AdvEqW` agreements on
     both `dynSessionRAMReds` (closing the first two conjuncts of `outerDF_rest_congr_and_agree`)
     and `dynSessionRAMRedsTight`.
   * Proves closed `dynSimFig8_sessHonestAns` and `dynSimDeliverForge_sessHonestAns`
     (`SessHonestAns (128 * ℓ + 2 ^ 27) w` on all `gsupp` outputs of `R_dyn_re.handle`).
5. **Named Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20, q = 100, qep = 105`) & Regime B
   (`w = 192, ℓ = 999999, n = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 5`) Witnesses (`§5`).**
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded vecU8)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G PtPrfG SessG SessPrimArgs advWire gameOf
  sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK
  RAMWordWindow TransducerWireSpec packBits wordsFor)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp CostedReduction Env Expr GameCodec GhostStT
  IdKey Iface Ops PK PlainT SMTagDF Sig Ty U32 Var atomicFig8Ops atomicSamplers atomicSessionOps
  atomicSig e2eSessionCodec extractPtPrfBaseIface fig8CtT fig8SmIface fig8SmIfaceDF fig8StT
  fsRecvStT liftRen lpubT recvResultDec recvResultT smQT smQenc smRT)
open SessionPrim (sessPrimSpec)
open CryptoGames.SM (isSomeE minN orE pGet pSet sendsInE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH
  dfHaltedT dfStepHaltedC simDeliverForgeFinishHaltedC simDeliverForgeInitHaltedC
  simDeliverForgeRedProgHalted smRRecvPackEH wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfStepT
  fwdHookC fwdNoneOutE fwdOrElseOptE fwdRejOutE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfIsSomeE dfOrE
  dfSendCorrStateT dfSmRCorrSomeE dfSmRNoneE dfSmRSendSomeE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (kDecOutT orElseOptE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (callSub2C extractHaltedRecvOptE
  isHaltedSendOrChallE simFig8HaltedFinishC simFig8HaltedInitC simFig8HaltedRawStepC
  simFig8RedProgHalted simFig8RedProgHaltedReal simHaltedStepDispatchC simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (f8Cur f8Gamma f8Id f8Mk f8Root
  f8Tcur f8VR f8VS keptOfStAtomicE sanRSAtomicE senderToFreshVrAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (keptT sentEntryT simBaseT
  simFullT simMirT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet getChainDE ghostRejectsE
  mAfterCorrFastE mEpMgmtE mEpoch mIdx mInWinE mNoBobEpoch0E mRecordE mSafeChE mSafeInjE mTL mWin
  scBase scKept scMk scSent scSnaps ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq
  ssStopped ssUnackA)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (corrNoneReplyE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C noneOutE
  recvNewEvictedE recvNewInpT recvNewRangeBadE recvNewSCAmbE recvNewSaltEqE recvOutT rejOutE
  wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (fwaC' fwaCi? fwaIsDel
  fwaPk fwaPq' fwaQ fwaSC fwaW fwdHookInpT fwhC' fwhCi? fwhHonest fwhIsDel fwhPk fwhPq' fwhQ fwhSC
  fwhToAnsInp fwhW isResAcceptedE poI poLct poPk poPq' poT? recvSameInpT rsmCi rsmHonest rsmIsDel
  rsmParsed rsmQ rsmSC rsmW rsyC rsyCi? rsyPk rsyPq' rsyQ rsyR rsySC rsyW)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (unpackSendQE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_unit_length
  lawfulBitCodec_bitVec lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.Fig8Atomic (defaultEExpr)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom compQFit_of_queriesIn
  wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompGen (eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr ValFitsW ansGuard
  exprFitsW gsupp regHp wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI
  reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdKey
  dynExtOps dynIdKeyE dynInTy elimDynComp elimDynExpr elimDynRed instDynComp instDynComp_cost
  instDynComp_liftStaticC instDynExpr instDynRed liftStaticC liftStaticE noLIdsC noLIdsE
  pureOpLiftSession ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1
  valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (corrSomeOutEExt dfCorrStepCExt
  dfPostSendStateEExt dfRecvHookCExt dfSendStepHaltedCExt dfStepHaltedCExt dynSimDeliverForge
  dynSimDeliverForgeExt dynSimDeliverForge_eval dynSimDeliverForge_redOps dynSimFig8 dynSimFig8Ext
  dynSimFig8_eval dynSimFig8_redOps evalCKSAtomicCExt fig8ReceiveAtomicEExt fig8SendStepAtomicEExt
  fsReceiveAtomicEExt fwdAnswerCExt fwdEvalCKSCExt fwdEvictCExt fwdHookCExt fwdRecvNewCExt
  fwdRecvSameCExt fwdResyncCExt fwdScAcceptUpdateEExt kDecryptAtomicEExt keptEvalAtomicEExt
  keptRecvAtomicEExt keptSendAtomicEExt knownSeedDecryptAtomicFastCExt
  liftRed_dynSimDeliverForge_totalQueries_eq liftRed_dynSimFig8_totalQueries_eq liftStaticRed
  recvHookOfBranchesCExt recvNewOfFwdCExt recvSameBranchAtomicCExt runFig8WithIdsExt sOpPureExt
  sOpSymExt scPostSendAtomicEExt scUpdateKeptRecvExt semFwdAnswerAtomicCExt semFwdHookAtomicCExt
  semResyncAtomicCExt sentEvalAtomicEExt simFig8HaltedRawStepCExt simFig8HaltedSendHookCExt
  simFig8HaltedStepSendCExt simFig8StepCorrCExt toGhostEExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynSessPhaseCodecCode
  dynSessionRAMReds mkDynOuterSessRedParams phaseDesCode_dynInUnit_desOK)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSessAdvSimHolesAt
  compileDynSessAdv_runAdv_wOpSamp dynCanonicalWFits dynSessAdvSimHolesAt_of_redHolesRB_opCap)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_renameM_iff
  compQFit_renameM_iff exactX_le_of_compXB exactX_renameM_eq nat_sSup_le reSampC_elimDynComp
  reSampC_instDynComp reSampC_renameM wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (compQFit_liftC_elimDynComp_iff
  maxLIdsC_eq_zero_of_noLIds pureOpEmbSession wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat
  sharedWF_f8_imp_fig8ChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileSessAdv dropSamplePtC isSamplePt
  liftSessBaseRed noSamp noSamplePt_liftC ptStbl reSampEC sessBaseIface sessPtIface sessReSampFn
  sessReSampWireBij withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessBaseExtCodeC)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (outerDFQOutBounds_of_bounded)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
  (liftRed_totalQueries_wOpSamp_le_totalCost wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeAll_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmDF_fwdU
  fig8SmWireBij fig8Sm_fwdU)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap sessQueryMaxF8
  sessionClassesAbs sharedWF_df sharedWF_f8)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfDefault_chalAns_at
  sharedWF_df_imp_dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCodeAll_tight)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (boolPhaseDesOK boolPhaseSerNatOKP
  nativeWire_decodeOut_encode smRTFitsTS smRT_decR smRT_serNatOKP unitPhaseSerNatOKP)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (sitesOK_true)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_simDeliverForge_eq v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (OuterSimPkg Q_sess liftSessReC
  liftSessReC_cost_le outerSessTD_covers sessSpqrDynKit1600 sessSpqr_liftSessReC_compReq_le_size
  smQT_phaseDesOK_tight valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (f8Default_chalAns_at)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  dfCryptoQuerySuite_opCap f8CryptoQuerySuite_opCap fits_wire_of_ramWidthOK
  knownSeedDecryptAtomicFastC_sessOK mkPubAtomicC_sessOK parseRecvAtomicC_pw_sessOK
  pq_len_le_3600000_of_sat_pqShp wireSnapMkPubAtomicC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOK (ramWidthOK_mono_qep)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj
  dfSessQueryCodeAll_tight_XQ_le_of_sat natCap outerPrimCap skCap spqrSiteD1600)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite DFReach
  dfReach_valFitsW sessOpAnsCapLocal sessOpOfBaseTagLocal simDeliverForgeClamped_cost_le
  simDeliverForgeClamped_size_le simDeliverForgeFinishHaltedC_sessOK
  simDeliverForgeInitHaltedC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv (KnownSeedDFSpec ParseRecvDFSpec
  classifySmQEH_df_sessOK dfRecvHookC_sessOK dfStepHaltedC_sessOK_succ)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase (noGrow_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend (WireSnapMkPubDFSessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach f8Reach_valFitsW
  f8SessQueryCodeAll_opCap_suite simFig8Clamped_cost_le simFig8Clamped_size_le
  simFig8FinishHaltedC_sessOK simFig8InitHaltedC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew (extractHaltedRecvOptE_sessOK
  recvHookOfBranchesC_sessOK simHaltedStepDispatchC_recv_opCap_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame (liftSessReC_caseOpt_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr (MkPubF8SessOK
  simHaltedStepDispatchC_sendCorr_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessRedGenOK1_spqrExtCode
  sessSpqrExtCode sessSpqrExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCodeAll_opCap_queryR
  f8SessQueryCodeAll_opCap_queryR fits_fig8AnsCap fits_fig8CapNat fits_fig8DFAnsCap
  fits_outerPrimCap outerDst outerFB outerHB outerSessTD outerSessTS outerSessXF outerSessXI
  outerSessXS)
open Computational.Proofs.WordRAM.Session.PrependConstIds (dynIdsBitLen encode_idKeyPair_length
  encode_pair_length)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (SessHonestAns)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfSessQueryCodeAll_opCap
  dfSessQueryCodeAll_opCap_ok df_gsuppFiniteAll_opCap f8SessQueryCodeAll_opCap
  f8SessQueryCodeAll_opCap_ok f8_gsuppFiniteAll_opCap fig8ChalAnsA_opCap fits_sessOpAnsCap
  sessAnsPred_opCap sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_leafPremises_regimeA
  e0_leafPremises_regimeB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB SerNatOKP
  blockAt_finN_des blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des
  blockAt_stepN_ser nativeRC)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (mkSpkSessBaseParamsSpqr
  mkSpkSessCoinParamsSpqr)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessClass_allGameQueries
  sessClass_queryBound)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (liftC_renameM_eq liftE_renameM_eq)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (nativeRC_reSampR_eq)

namespace Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim

/-! ## §1. `noLIdsC = true`, `1×` `size` / `cost`, & `1×` `wOpSamp` Query Bounds -/

section NoLIdsSizeCostQueries

section NoLIdsBasic
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}

private theorem noLIdsE_liftStaticE :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      noLIdsE (liftStaticE e) = true
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => noLIdsE_liftStaticE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b
  | _, _, .tget a b => by simp only [liftStaticE, noLIdsE, noLIdsE_liftStaticE a, noLIdsE_liftStaticE b, Bool.and_self]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by simp only [liftStaticE, noLIdsE, noLIdsE_liftStaticE c, noLIdsE_liftStaticE a, noLIdsE_liftStaticE b, Bool.and_self]

private theorem noLIdsC_liftStaticC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      noLIdsC (liftStaticC c) = true
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => noLIdsE_liftStaticE e
  | _, _, .bind c k => by simp only [liftStaticC, noLIdsC, noLIdsC_liftStaticC c, noLIdsC_liftStaticC k, Bool.and_self]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by simp only [liftStaticC, noLIdsC, noLIdsE_liftStaticE b, noLIdsC_liftStaticC c, noLIdsC_liftStaticC d, Bool.and_self]
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body => by simp only [liftStaticC, noLIdsC, noLIdsE_liftStaticE e, noLIdsC_liftStaticC body, Bool.and_self]
  | _, _, .consumeFirstM _ l p mk => by simp only [liftStaticC, noLIdsC, noLIdsE_liftStaticE l, noLIdsC_liftStaticC p, noLIdsE_liftStaticE mk, Bool.and_self]
  | _, _, .foldM _ l z f => by simp only [liftStaticC, noLIdsC, noLIdsE_liftStaticE l, noLIdsE_liftStaticE z, noLIdsC_liftStaticC f, Bool.and_self]

private theorem noLIdsE_renameM :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t), noLIdsE (e.renameM ξ) = noLIdsE e := by
  intro Γ Δ ξ t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih ξ
  | op o _ ih => rcases o with _ | (_ | _) <;> first | exact ih ξ | rfl
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 => simp only [Expr.renameM, noLIdsE, ih1 ξ, ih2 ξ]
  | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 => simp only [Expr.renameM, noLIdsE, ih1 ξ, ih2 (liftRen ξ)]
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => simp only [Expr.renameM, noLIdsE, ih1 ξ, ih2 ξ, ih3 ξ]
  | caseOpt _ _ _ ih1 ih2 ih3 => simp only [Expr.renameM, noLIdsE, ih1 ξ, ih2 ξ, ih3 (liftRen ξ)]
  | caseSum _ _ _ ih1 ih2 ih3 => simp only [Expr.renameM, noLIdsE, ih1 ξ, ih2 (liftRen ξ), ih3 (liftRen ξ)]
  | foldrB _ _ _ _ ih1 ih2 ih3 => simp only [Expr.renameM, noLIdsE, ih1 ξ, ih2 ξ, ih3 (liftRen (liftRen ξ))]

private theorem noLIdsC_renameM {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t), noLIdsC (c.renameM ξ) = noLIdsC c := by
  intro Γ Δ ξ t c
  induction c generalizing Δ with
  | ret e | sample _ e | query _ e => exact noLIdsE_renameM ξ e
  | bind _ _ ih1 ih2 => simp only [Comp.renameM, noLIdsC, ih1 ξ, ih2 (liftRen ξ)]
  | ite b _ _ ih1 ih2 => simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ b, ih1 ξ, ih2 ξ]
  | caseOpt b _ _ ih1 ih2 => simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ b, ih1 ξ, ih2 (liftRen ξ)]
  | caseSum b _ _ ih1 ih2 => simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ b, ih1 (liftRen ξ), ih2 (liftRen ξ)]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih => simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ e, ih (liftRen ξ)]
  | consumeFirstM _ l _ mk ih => simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ l, ih (liftRen ξ), noLIdsE_renameM (liftRen ξ) mk]
  | foldM _ l z _ ih => simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ l, noLIdsE_renameM ξ z, ih (liftRen (liftRen ξ))]

private theorem noLIdsC_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC (reSampC f c) = noLIdsC c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by simp only [reSampC, noLIdsC, noLIdsC_reSampC f c, noLIdsC_reSampC f k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by simp only [reSampC, noLIdsC, noLIdsC_reSampC f b]

private theorem noLIdsE_v0 {a : Ty (atomicSig ℓ Pt)} {Γ} : noLIdsE (O := O) (Expr.v0 : Expr (dynExtOps O) (a :: Γ) a) = true := rfl
private theorem noLIdsE_v1 {a b : Ty (atomicSig ℓ Pt)} {Γ} : noLIdsE (O := O) (Expr.v1 : Expr (dynExtOps O) (a :: b :: Γ) b) = true := rfl
private theorem noLIdsE_v2 {a b c : Ty (atomicSig ℓ Pt)} {Γ} : noLIdsE (O := O) (Expr.v2 : Expr (dynExtOps O) (a :: b :: c :: Γ) c) = true := rfl
private theorem noLIdsE_v3 {a b c d : Ty (atomicSig ℓ Pt)} {Γ} : noLIdsE (O := O) (Expr.v3 : Expr (dynExtOps O) (a :: b :: c :: d :: Γ) d) = true := rfl
private theorem noLIdsE_v4 {a b c d e : Ty (atomicSig ℓ Pt)} {Γ} : noLIdsE (O := O) (Expr.v4 : Expr (dynExtOps O) (a :: b :: c :: d :: e :: Γ) e) = true := rfl
private theorem noLIdsE_v5 {a b c d e f : Ty (atomicSig ℓ Pt)} {Γ} : noLIdsE (O := O) (Expr.v5 : Expr (dynExtOps O) (a :: b :: c :: d :: e :: f :: Γ) f) = true := rfl
private theorem noLIdsE_v6 {a b c d e f g : Ty (atomicSig ℓ Pt)} {Γ} : noLIdsE (O := O) (Expr.v6 : Expr (dynExtOps O) (a :: b :: c :: d :: e :: f :: g :: Γ) g) = true := rfl
private theorem noLIdsE_v7 {a b c d e f g h : Ty (atomicSig ℓ Pt)} {Γ} : noLIdsE (O := O) (Expr.v7 : Expr (dynExtOps O) (a :: b :: c :: d :: e :: f :: g :: h :: Γ) h) = true := rfl
private theorem noLIdsE_dynIdKeyE (isB : Bool) {Γ : List (Ty (atomicSig ℓ Pt))} : noLIdsE (O := O) (dynIdKeyE (O := O) (Γ := Γ) isB) = true := rfl

end NoLIdsBasic

@[local simp] private theorem noLIdsE_sOpPureExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (p : AtomicPureOp) {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ (p.dom ℓ Pt)) :
    noLIdsE (sOpPureExt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) p a) = noLIdsE a := rfl

@[local simp] private theorem noLIdsE_sOpSymExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (s : ReductionDsl.AtomicSymOp) {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ (s.dom ℓ Pt)) :
    noLIdsE (sOpSymExt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) s a) = noLIdsE a := rfl

attribute [local simp] noLIdsE_liftStaticE noLIdsC_liftStaticC noLIdsE_renameM noLIdsC_renameM
  noLIdsE_v0 noLIdsE_v1 noLIdsE_v2 noLIdsE_v3 noLIdsE_v4 noLIdsE_v5 noLIdsE_v6 noLIdsE_v7 noLIdsE_dynIdKeyE

section Group5NoLIds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "SOpsExt" => dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)

local macro "unfold_f8_common" : tactic => `(tactic|
  dsimp only [eLet, pGet, pSet, orE, isSomeE, minN, dfOrE, dfIsSomeE,
    CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.maxOptE, CryptoGames.SM.boolEq,
    CryptoGames.SM.otherE, CryptoGames.SM.posEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch,
    CryptoGames.SM.posIdx, CryptoGames.SM.healedByE,
    scBase, scKept, scSent, scSnaps, scMk, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains,
    ssAmb, ssStopped, ssMk,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mMk,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mB,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.srecPos,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mTrans,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mChall,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mComp,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mMaxAcc,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mLeaks,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mCorrs,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mLeakE,
    mWin, mInWinE, mNoBobEpoch0E, mEpMgmtE, mSafeChE, mSafeInjE, mRecordE, mEpoch, mIdx, mTL,
    f8Mk, f8Id, f8Root, f8VS, f8VR, f8Gamma, f8Cur, f8Tcur, sendsInE, trE_cand])

private theorem noLIdsE_toGhostEExt (B_skip : ℕ) {Γ : List (Ty ASig)} (sE : Expr SOpsExt Γ (simBaseT ℓ Pt)) (qE : Expr SOpsExt Γ .bool) (stE : Expr SOpsExt Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    noLIdsE (toGhostEExt C K Dh encPt encT decT lam B_skip sE qE stE) = (noLIdsE sE && (noLIdsE qE && noLIdsE stE)) := by
  dsimp only [toGhostEExt, pGet]; simp [noLIdsE]

private theorem noLIdsE_runFig8WithIdsExt {Γ : List (Ty ASig)} {a b : Ty ASig}
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b) (arg : Expr SOpsExt Γ a) :
    noLIdsE (runFig8WithIdsExt C K Dh encPt encT decT lam f arg) = noLIdsE arg := by
  dsimp only [runFig8WithIdsExt]; simp [noLIdsE]

private theorem noLIdsE_kDecryptAtomicEExt (B_cap : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32)) (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (seedE : Expr SOpsExt Γ (B 32)) :
    noLIdsE (kDecryptAtomicEExt C K Dh encPt encT decT lam B_cap qBE wE c'E seedE) =
      (noLIdsE qBE && (noLIdsE wE && (noLIdsE c'E && noLIdsE seedE))) := by
  dsimp only [kDecryptAtomicEExt, minN, CryptoGames.SM.leN]; simp [noLIdsE]

private theorem noLIdsE_fig8SendStepAtomicEExt (B_cl : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) (mcOptE : Expr SOpsExt Γ (.opt (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) BV256))) :
    noLIdsE (fig8SendStepAtomicEExt C K Dh encPt encT decT lam B_cl stE mcOptE) = (noLIdsE stE && noLIdsE mcOptE) := by
  dsimp only [fig8SendStepAtomicEExt, senderToFreshVrAtomicE, sanRSAtomicE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept.sanAtAtomicE, defaultEExpr]
  unfold_f8_common; simp [noLIdsE, noLIdsE_runFig8WithIdsExt]

private theorem noLIdsE_fsReceiveAtomicEExt (B0 B_cl : ℕ) {Γ : List (Ty ASig)}
    (vE : Expr SOpsExt Γ (fsRecvStT (ℓ := ℓ) (Pt := Pt))) (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    noLIdsE (fsReceiveAtomicEExt C K Dh encPt encT decT lam B0 B_cl vE cE) = (noLIdsE vE && noLIdsE cE) := by
  dsimp only [fsReceiveAtomicEExt]; simp [noLIdsE, noLIdsE_runFig8WithIdsExt]

private theorem noLIdsE_fig8ReceiveAtomicEExt (B0 B_cl : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    noLIdsE (fig8ReceiveAtomicEExt C K Dh encPt encT decT lam B0 B_cl stE cE) = (noLIdsE stE && noLIdsE cE) := by
  dsimp only [fig8ReceiveAtomicEExt, sanRSAtomicE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept.sanAtAtomicE, defaultEExpr]
  unfold_f8_common; simp [noLIdsE, noLIdsE_runFig8WithIdsExt, noLIdsE_fsReceiveAtomicEExt]

private theorem noLIdsE_keptSendAtomicEExt {Γ : List (Ty ASig)} (kE : Expr SOpsExt Γ (keptT ℓ Pt)) :
    noLIdsE (keptSendAtomicEExt C K Dh encPt encT decT lam kE) = noLIdsE kE := by
  dsimp only [keptSendAtomicEExt]; unfold_f8_common; simp [noLIdsE, noLIdsE_fig8SendStepAtomicEExt]

private theorem noLIdsE_keptRecvAtomicEExt (T : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt)) (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    noLIdsE (keptRecvAtomicEExt C K Dh encPt encT decT lam T kE cE) = (noLIdsE kE && noLIdsE cE) := by
  dsimp only [keptRecvAtomicEExt, sanRSAtomicE, Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept.sanAtAtomicE]
  unfold_f8_common; simp [noLIdsE, noLIdsE_fsReceiveAtomicEExt, noLIdsE_fig8ReceiveAtomicEExt]

private theorem noLIdsE_keptEvalAtomicEExt (T B_cl : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt)) (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    noLIdsE (keptEvalAtomicEExt C K Dh encPt encT decT lam T B_cl kE cE) = (noLIdsE kE && noLIdsE cE) := by
  dsimp only [keptEvalAtomicEExt, sanRSAtomicE, Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept.sanAtAtomicE]
  unfold_f8_common; simp [noLIdsE, noLIdsE_fsReceiveAtomicEExt, noLIdsE_fig8ReceiveAtomicEExt]

private theorem noLIdsE_sentEvalAtomicEExt (L B_cl : ℕ) {Γ : List (Ty ASig)}
    (sentE : Expr SOpsExt Γ (.list (sentEntryT ℓ Pt))) (cE c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    noLIdsE (sentEvalAtomicEExt C K Dh encPt encT decT lam L B_cl sentE cE c'E) =
      (noLIdsE sentE && (noLIdsE cE && noLIdsE c'E)) := by
  dsimp only [sentEvalAtomicEExt, senderToFreshVrAtomicE]; unfold_f8_common; simp [noLIdsE, noLIdsE_fsReceiveAtomicEExt]

private theorem noLIdsC_knownSeedDecryptAtomicFastCExt (L Kc B_cap : ℕ) {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T) {Γ : List (Ty ASig)}
    (snapsE : Expr SOpsExt Γ (.list (snapT ℓ Pt))) (qBE : Expr SOpsExt Γ .bool) (tE : Expr SOpsExt Γ .nat)
    (wE : Expr SOpsExt Γ (B 32)) (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    noLIdsC (knownSeedDecryptAtomicFastCExt C K Dh encPt encT decT lam L Kc B_cap I' snapsE qBE tE wE c'E) =
      ((noLIdsE snapsE && (noLIdsE qBE && (noLIdsE tE && (noLIdsE wE && noLIdsE c'E)))) && true) := by
  dsimp only [knownSeedDecryptAtomicFastCExt, eLet]; simp [noLIdsC, noLIdsE, noLIdsE_kDecryptAtomicEExt]

private theorem noLIdsE_scPostSendAtomicEExt {Γ : List (Ty ASig)}
    (sCE : Expr SOpsExt Γ (simFullT ℓ Pt)) (s1E : Expr SOpsExt Γ (simMirT ℓ Pt))
    (qBE : Expr SOpsExt Γ .bool) (m0E : Expr SOpsExt Γ PlainT) (chBE : Expr SOpsExt Γ .bool)
    (pq'E : Expr SOpsExt Γ (B 32)) (pnE : Expr SOpsExt Γ U32) (cVE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    noLIdsE (scPostSendAtomicEExt C K Dh encPt encT decT lam sCE s1E qBE m0E chBE pq'E pnE cVE) =
      (noLIdsE sCE && (noLIdsE s1E && (noLIdsE qBE && (noLIdsE m0E && (noLIdsE chBE && (noLIdsE pq'E && (noLIdsE pnE && noLIdsE cVE))))))) := by
  dsimp only [scPostSendAtomicEExt]; unfold_f8_common; simp [noLIdsE, noLIdsE_keptSendAtomicEExt]

variable [SampleableType Pt]

private theorem noLIdsC_simFig8HaltedStepSendCExt (qep q : ℕ) :
    noLIdsC (simFig8HaltedStepSendCExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q) = true := by
  dsimp only [simFig8HaltedStepSendCExt, simFig8HaltedSendHookCExt, unpackSendQE, Expr.v0]
  unfold_f8_common; simp [noLIdsC, noLIdsE, noLIdsE_scPostSendAtomicEExt]

private theorem noLIdsC_simFig8StepCorrCExt (q : ℕ) :
    noLIdsC (simFig8StepCorrCExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q) = true := by
  dsimp only [simFig8StepCorrCExt, corrSomeOutEExt, corrNoneReplyE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr.corrBlockedE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr.corrChainsUpdE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mCorrAllowedFastE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.revealSpkChainsE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.compTblOfListE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.compTblEmptyE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.compTblInsertE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.compTblGetE,
    mAfterCorrFastE, keptOfStAtomicE]
  unfold_f8_common; simp [noLIdsC, noLIdsE, noLIdsE_toGhostEExt]

private theorem noLIdsC_semFwdHookAtomicCExt (L qep B_cap T Kc : ℕ) {Γ : List (Ty ASig)} (inpE : Expr SOpsExt Γ (fwdHookInpT ℓ Pt)) :
    noLIdsC (semFwdHookAtomicCExt C K Dh encPt encT decT lam L qep B_cap T Kc inpE) = noLIdsE inpE := by
  dsimp only [semFwdHookAtomicCExt, semFwdAnswerAtomicCExt, semResyncAtomicCExt, evalCKSAtomicCExt,
    scUpdateKeptRecvExt, orElseOptE, isResAcceptedE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.inTransitHonestE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost.mkCE,
    fwhHonest, fwhToAnsInp, fwhC', fwhIsDel, fwhSC, fwhQ, fwhW, fwhCi?, fwhPk, fwhPq', fwaSC,
    fwaQ, fwaW, fwaIsDel, fwaCi?, fwaPk, fwaPq', fwaC', rsySC, rsyQ, rsyW, rsyCi?, rsyPk, rsyPq', rsyC, rsyR, rejOutE]
  unfold_f8_common
  simp [noLIdsC, noLIdsE, noLIdsC_knownSeedDecryptAtomicFastCExt, noLIdsE_keptRecvAtomicEExt,
    noLIdsE_keptEvalAtomicEExt, noLIdsE_sentEvalAtomicEExt]

private theorem noLIdsC_recvSameBranchAtomicCExt (L qep B_cap T Kc : ℕ) {Γ : List (Ty ASig)} (inpE : Expr SOpsExt Γ (recvSameInpT ℓ Pt)) :
    noLIdsC (recvSameBranchAtomicCExt C K Dh encPt encT decT lam L qep B_cap T Kc inpE) = noLIdsE inpE := by
  dsimp only [recvSameBranchAtomicCExt,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.listGetDConstE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.unconsB, ghostRejectsE, getChainDE,
    rejOutE, rsmSC, rsmQ, rsmW, rsmIsDel, rsmParsed, rsmHonest, rsmCi, poPq', poI, poPk, poT?, poLct]
  unfold_f8_common; simp [noLIdsC, noLIdsE, noLIdsC_semFwdHookAtomicCExt]

private theorem noLIdsC_recvNewOfFwdCExt (fwdHookC : Comp SOpsExt (fig8SmIface ℓ Pt) [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    noLIdsC (recvNewOfFwdCExt C K Dh encPt encT decT lam fwdHookC) = noLIdsC fwdHookC := by
  dsimp only [recvNewOfFwdCExt, callSub1C, wkTop1Comp, rejOutE, recvNewSCAmbE, recvNewRangeBadE,
    recvNewEvictedE, recvNewSaltEqE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost.recvRefuseE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.anyChainKeyNoneE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.scSetBase,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.ssSetAmb]
  unfold_f8_common; simp [noLIdsC, noLIdsE]

private theorem noLIdsC_recvHookOfBranchesCExt (Lq : ℕ)
    (sameBranchC : Comp SOpsExt (fig8SmIface ℓ Pt) [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp SOpsExt (fig8SmIface ℓ Pt) [recvNewInpT ℓ Pt] (recvOutT ℓ Pt)) :
    noLIdsC (recvHookOfBranchesCExt C K Dh encPt encT decT lam Lq sameBranchC newBranchC) =
      (noLIdsC sameBranchC && noLIdsC newBranchC) := by
  dsimp only [recvHookOfBranchesCExt, callSub1C, wkTop1Comp, noneOutE, rejOutE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost.honestLookupE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.findChainIdxE]
  unfold_f8_common; simp [noLIdsC, noLIdsE]; exact Bool.and_comm _ _

theorem noLIdsC_simFig8HaltedRawStepCExt (qep q : ℕ) :
    noLIdsC (simFig8HaltedRawStepCExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q) = true := by
  dsimp only [simFig8HaltedRawStepCExt, callSub1C, callSub2C, wkTop1Comp, Comp.wkTop2, eLet,
    extractHaltedRecvOptE, isHaltedSendOrChallE, scBase, ssHonest]
  simp [noLIdsC, noLIdsE, noLIdsC_simFig8HaltedStepSendCExt, noLIdsC_simFig8StepCorrCExt,
    noLIdsC_recvHookOfBranchesCExt, noLIdsC_recvSameBranchAtomicCExt, noLIdsC_recvNewOfFwdCExt, noLIdsC_semFwdHookAtomicCExt]

private theorem noLIdsC_dfSendStepHaltedCExt (qep q : ℕ) {Γ : List (Ty ASig)}
    (stHaltedE : Expr SOpsExt Γ (dfHaltedT ℓ Pt)) (qE : Expr SOpsExt Γ .bool) (m0E : Expr SOpsExt Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (chalE : Expr SOpsExt Γ (.opt (PlainT (ℓ := ℓ) (Pt := Pt)))) (rE : Expr SOpsExt Γ (.opt (BV512 (ℓ := ℓ) (Pt := Pt)))) :
    noLIdsC (dfSendStepHaltedCExt C K Dh encPt encT decT lam qep q stHaltedE qE m0E chalE rE) =
      (noLIdsE stHaltedE && (noLIdsE qE && (noLIdsE m0E && (noLIdsE chalE && noLIdsE rE)))) := by
  dsimp only [dfSendStepHaltedCExt, dfPostSendStateEExt,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost.dfIdxPredU32E,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost.dfNatNeE,
    dfSmRNoneE, dfSmRSendSomeE]
  unfold_f8_common; simp [noLIdsC, noLIdsE, noLIdsE_keptSendAtomicEExt]

private theorem noLIdsC_dfCorrStepCExt (q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr SOpsExt Γ .bool) :
    noLIdsC (dfCorrStepCExt C K Dh encPt encT decT lam q stE qE) = (noLIdsE stE && noLIdsE qE) := by
  dsimp only [dfCorrStepCExt, dfSmRNoneE, dfSmRCorrSomeE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr.corrBlockedE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr.corrChainsUpdE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mCorrAllowedFastE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.revealSpkChainsE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.compTblOfListE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.compTblEmptyE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.compTblInsertE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.compTblGetE,
    mAfterCorrFastE, keptOfStAtomicE]
  unfold_f8_common; simp [noLIdsC, noLIdsE, noLIdsE_toGhostEExt]

private theorem noLIdsC_fwdResyncCExt (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (ci?E : Expr SOpsExt Γ (.opt .nat)) (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ (B 32))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (rE : Expr SOpsExt Γ (.opt (kDecOutT ℓ Pt))) :
    noLIdsC (fwdResyncCExt C K Dh encPt encT decT lam qep Lq T stE qBE wE ci?E pkE pq'E cE rE) =
      (noLIdsE stE && (noLIdsE qBE && (noLIdsE wE && (noLIdsE ci?E && (noLIdsE pkE && (noLIdsE pq'E && (noLIdsE cE && noLIdsE rE))))))) := by
  dsimp only [fwdResyncCExt, fwdScAcceptUpdateEExt,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdOnAcceptC,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdProbeC,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdMkCE, fwdRejOutE]
  unfold_f8_common; simp [noLIdsC, noLIdsE, noLIdsE_keptRecvAtomicEExt]

private theorem noLIdsC_fwdAnswerCExt (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (isDelE : Expr SOpsExt Γ .bool) (ci?E : Expr SOpsExt Γ (.opt .nat)) (pkE : Expr SOpsExt Γ PK)
    (pq'E : Expr SOpsExt Γ (B 32)) (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    noLIdsC (fwdAnswerCExt C K Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E) =
      (noLIdsE stE && (noLIdsE qBE && (noLIdsE wE && (noLIdsE isDelE && (noLIdsE ci?E && (noLIdsE pkE && (noLIdsE pq'E && noLIdsE c'E))))))) := by
  dsimp only [fwdAnswerCExt, fwdScAcceptUpdateEExt,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdOnAcceptC,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdProbeC,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdMkCE, fwdRejOutE]
  unfold_f8_common; simp [noLIdsC, noLIdsE, noLIdsE_keptRecvAtomicEExt]

private theorem noLIdsC_fwdHookCExt (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (isDelE : Expr SOpsExt Γ .bool) (ci?E : Expr SOpsExt Γ (.opt .nat)) (pkE : Expr SOpsExt Γ PK)
    (pq'E : Expr SOpsExt Γ (B 32)) (honestCE : Expr SOpsExt Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    noLIdsC (fwdHookCExt C K Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E honestCE c'E) =
      (noLIdsE stE && (noLIdsE qBE && (noLIdsE wE && (noLIdsE isDelE && (noLIdsE ci?E && (noLIdsE pkE && (noLIdsE pq'E && (noLIdsE honestCE && noLIdsE c'E)))))))) := by
  dsimp only [fwdHookCExt, fwdEvalCKSCExt, fwdOrElseOptE, fwdRejOutE]; unfold_f8_common
  simp [noLIdsC, noLIdsE, noLIdsC_fwdAnswerCExt, noLIdsC_knownSeedDecryptAtomicFastCExt,
    noLIdsC_fwdResyncCExt, noLIdsE_keptEvalAtomicEExt, noLIdsE_sentEvalAtomicEExt]

private theorem noLIdsC_fwdEvictCExt (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (isDelE : Expr SOpsExt Γ .bool) (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ (B 32))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    noLIdsC (fwdEvictCExt C K Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E) =
      (noLIdsE stE && (noLIdsE qBE && (noLIdsE wE && (noLIdsE isDelE && (noLIdsE pkE && (noLIdsE pq'E && noLIdsE c'E)))))) := by
  dsimp only [fwdEvictCExt, fwdRejOutE]; unfold_f8_common; simp [noLIdsC, noLIdsE, noLIdsC_fwdAnswerCExt]

private theorem noLIdsC_fwdRecvNewCExt (qep q : ℕ) :
    noLIdsC (fwdRecvNewCExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q) = true := by
  dsimp only [fwdRecvNewCExt, fwdRejOutE,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdNewGuardRejectE,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdRefuseE,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdScAmbE,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdSaltEqE,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdEvictedE,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdInTE]
  unfold_f8_common; simp [noLIdsC, noLIdsE, noLIdsC_fwdEvictCExt, noLIdsC_fwdHookCExt]

private theorem noLIdsC_fwdRecvSameCExt (qep q : ℕ) :
    noLIdsC (fwdRecvSameCExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q) = true := by
  dsimp only [fwdRecvSameCExt, fwdRejOutE,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdHonestCE,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.fwdInTE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.listGetDConstE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.unconsB, ghostRejectsE, getChainDE]
  unfold_f8_common; simp [noLIdsC, noLIdsE, noLIdsC_fwdHookCExt]

private theorem noLIdsC_dfRecvHookCExt (qep q : ℕ) :
    noLIdsC (dfRecvHookCExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q) = true := by
  dsimp only [dfRecvHookCExt, fwdNoneOutE, fwdRejOutE,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.singletonWk,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost.honestLookupE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.findChainIdxE]
  unfold_f8_common; simp [noLIdsC, noLIdsE, noLIdsC_fwdRecvNewCExt, noLIdsC_fwdRecvSameCExt]

theorem noLIdsC_dfStepHaltedCExt (qep q : ℕ) :
    noLIdsC (dfStepHaltedCExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q) = true := by
  dsimp only [dfStepHaltedCExt, classifySmQEH, smRRecvPackEH, wkTop1CompH, eLet, scBase, ssHonest]
  simp [noLIdsC, noLIdsE, noLIdsC_dfSendStepHaltedCExt, noLIdsC_dfRecvHookCExt, noLIdsC_dfCorrStepCExt]

theorem noLIds_dynSimFig8Ext (qep q : ℕ) :
    let R := dynSimFig8Ext (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q
    noLIdsC R.init = true ∧ noLIdsC R.handle = true ∧ noLIdsC R.finish = true := by
  intro R; dsimp only [R]; by_cases h : ℓ < 10 ^ 6
  · have hR : dynSimFig8Ext (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q =
        { σ := simHaltedT ℓ Pt, init := liftStaticC (simFig8HaltedInitC C K Dh encPt encT decT lam),
          handle := simFig8HaltedRawStepCExt C K Dh encPt encT decT lam (min qep (q + 4)) q,
          finish := liftStaticC (simFig8HaltedFinishC C K Dh encPt encT decT lam) } := by
      unfold dynSimFig8Ext; simp only [h, ↓reduceIte]
    rw [hR]
    exact ⟨noLIdsC_liftStaticC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _,
      noLIdsC_simFig8HaltedRawStepCExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam _ q,
      noLIdsC_liftStaticC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _⟩
  · have hR : dynSimFig8Ext (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q =
        liftStaticRed (Game.PromotedCostedReds.SessionProgCommon.dummyBoolSessionRed (fig8SmIface ℓ Pt) Ty.unit) := by
      unfold dynSimFig8Ext; simp only [h, ↓reduceIte]
    rw [hR]
    exact ⟨noLIdsC_liftStaticC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _,
      noLIdsC_liftStaticC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _,
      noLIdsC_liftStaticC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _⟩

theorem noLIds_dynSimDeliverForgeExt (qep q : ℕ) :
    let R := dynSimDeliverForgeExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q
    noLIdsC R.init = true ∧ noLIdsC R.handle = true ∧ noLIdsC R.finish = true := by
  intro R; dsimp only [R]; by_cases h : ℓ < 10 ^ 6
  · have hR : dynSimDeliverForgeExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q =
        { σ := dfHaltedT ℓ Pt, init := liftStaticC (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam),
          handle := dfStepHaltedCExt C K Dh encPt encT decT lam (min qep (q + 4)) q,
          finish := liftStaticC (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) } := by
      unfold dynSimDeliverForgeExt; simp only [h, ↓reduceIte]
    rw [hR]
    exact ⟨noLIdsC_liftStaticC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _,
      noLIdsC_dfStepHaltedCExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam _ q,
      noLIdsC_liftStaticC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _⟩
  · have hR : dynSimDeliverForgeExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q =
        liftStaticRed (Game.PromotedCostedReds.SessionProgCommon.dummyBoolSessionRed (fig8SmIfaceDF ℓ Pt) Ty.unit) := by
      unfold dynSimDeliverForgeExt; simp only [h, ↓reduceIte]
    rw [hR]
    exact ⟨noLIdsC_liftStaticC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _,
      noLIdsC_liftStaticC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _,
      noLIdsC_liftStaticC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _⟩

end Group5NoLIds

attribute [local irreducible] simFig8HaltedRawStepCExt dfStepHaltedCExt

section SizeCostBounds
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}

private theorem elimDynExpr_size_cost_le_of_noLIds (L : PureOpLift ℓ Pt O)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (hno : noLIdsE e = true) :
    (elimDynExpr L e).size ≤ e.size ∧ (elimDynExpr L e).cost ≤ e.cost := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact ⟨by simp [elimDynExpr, Expr.size], by simp [elimDynExpr, Expr.cost]⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih | fst _ ih | snd _ ih =>
      obtain ⟨hs, hc⟩ := ih hno; dsimp only [elimDynExpr, Expr.size, Expr.cost]; exact ⟨by omega, by omega⟩
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | letE _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno; obtain ⟨hs1, hc1⟩ := ih1 hno.1; obtain ⟨hs2, hc2⟩ := ih2 hno.2
      dsimp only [elimDynExpr, Expr.size, Expr.cost]; exact ⟨by omega, by omega⟩
  | findB K _ _ ih1 ih2 | anyB K _ _ ih1 ih2 | mapB K _ _ ih1 ih2 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno; obtain ⟨hs1, hc1⟩ := ih1 hno.1; obtain ⟨hs2, hc2⟩ := ih2 hno.2
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hs2 1); have := Nat.mul_le_mul_left K (Nat.add_le_add_right hc2 1)
      dsimp only [elimDynExpr, Expr.size, Expr.cost]; exact ⟨by omega, by omega⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno; obtain ⟨hs1, hc1⟩ := ih1 hno.1.1; obtain ⟨hs2, hc2⟩ := ih2 hno.1.2; obtain ⟨hs3, hc3⟩ := ih3 hno.2
      have := max_le_max hc2 hc3; dsimp only [elimDynExpr, Expr.size, Expr.cost]; exact ⟨by omega, by omega⟩
  | foldrB K _ _ _ ih1 ih2 ih3 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno; obtain ⟨hs1, hc1⟩ := ih1 hno.1.1; obtain ⟨hs2, hc2⟩ := ih2 hno.1.2; obtain ⟨hs3, hc3⟩ := ih3 hno.2
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hs3 1); have := Nat.mul_le_mul_left K (Nat.add_le_add_right hc3 1)
      dsimp only [elimDynExpr, Expr.size, Expr.cost]; exact ⟨by omega, by omega⟩
  | tset _ _ _ ih1 ih2 ih3 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno; obtain ⟨hs1, hc1⟩ := ih1 hno.1.1; obtain ⟨hs2, hc2⟩ := ih2 hno.1.2; obtain ⟨hs3, hc3⟩ := ih3 hno.2
      dsimp only [elimDynExpr, Expr.size, Expr.cost]; exact ⟨by omega, by omega⟩
  | op o _ ih =>
      rcases o with o | (isB | _)
      · obtain ⟨hs, hc⟩ := ih hno; dsimp only [elimDynExpr, dynExtOps, Expr.size, Expr.cost]; exact ⟨by omega, by omega⟩
      · obtain ⟨hs, hc⟩ := ih hno; cases isB <;> (simp only [elimDynExpr, dynExtOps, ↓reduceIte, Bool.false_eq_true, Expr.size, Expr.cost]; exact ⟨by omega, by omega⟩)
      · exact Bool.noConfusion hno

private theorem elimDynComp_size_cost_le_of_noLIds (L : PureOpLift ℓ Pt O)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (hno : noLIdsC c = true) :
    (elimDynComp L c).size ≤ c.size ∧ (elimDynComp L c).cost ≤ c.cost := by
  induction c with
  | ret e | sample _ e | query _ e =>
      obtain ⟨hs, hc⟩ := elimDynExpr_size_cost_le_of_noLIds L e hno; dsimp only [elimDynComp, Comp.size, Comp.cost]; exact ⟨by omega, by omega⟩
  | bind _ _ ih1 ih2 =>
      simp only [noLIdsC, Bool.and_eq_true] at hno; obtain ⟨hs1, hc1⟩ := ih1 hno.1; obtain ⟨hs2, hc2⟩ := ih2 hno.2
      dsimp only [elimDynComp, Comp.size, Comp.cost]; exact ⟨by omega, by omega⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      simp only [noLIdsC, Bool.and_eq_true] at hno; obtain ⟨hsb, hcb⟩ := elimDynExpr_size_cost_le_of_noLIds L b hno.1.1
      obtain ⟨hs1, hc1⟩ := ih1 hno.1.2; obtain ⟨hs2, hc2⟩ := ih2 hno.2; have := max_le_max hc1 hc2
      dsimp only [elimDynComp, Comp.size, Comp.cost]; exact ⟨by omega, by omega⟩
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at hno; obtain ⟨hse, hce⟩ := elimDynExpr_size_cost_le_of_noLIds L e hno.1; obtain ⟨hs, hc⟩ := ih hno.2
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hs 1); have := Nat.mul_le_mul_left K (Nat.add_le_add_right hc 1)
      dsimp only [elimDynComp, Comp.size, Comp.cost]; exact ⟨by omega, by omega⟩
  | consumeFirstM K l _ mk ih =>
      simp only [noLIdsC, Bool.and_eq_true] at hno; obtain ⟨hsl, hcl⟩ := elimDynExpr_size_cost_le_of_noLIds L l hno.1.1
      obtain ⟨hs, hc⟩ := ih hno.1.2; obtain ⟨hsm, hcm⟩ := elimDynExpr_size_cost_le_of_noLIds L mk hno.2
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add hs hsm) 1)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hs 1)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add hc hcm) 1)
      dsimp only [elimDynComp, Comp.size, Comp.cost]; exact ⟨by omega, by omega⟩
  | foldM K l z _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at hno; obtain ⟨hsl, hcl⟩ := elimDynExpr_size_cost_le_of_noLIds L l hno.1.1
      obtain ⟨hsz, hcz⟩ := elimDynExpr_size_cost_le_of_noLIds L z hno.1.2; obtain ⟨hs, hc⟩ := ih hno.2
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hs 1); have := Nat.mul_le_mul_left K (Nat.add_le_add_right hc 1)
      dsimp only [elimDynComp, Comp.size, Comp.cost]; exact ⟨by omega, by omega⟩

private theorem le_instDynExpr_size (L : PureOpLift ℓ Pt O)
    (hSzPure : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp) (e : Expr O Γ (p.dom ℓ Pt)), (L.mkPure p e).size = e.size + p.opSize + 1)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t) :
    e.size ≤ (instDynExpr L idA idB e).size := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp [instDynExpr, Expr.size]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih | fst _ ih | snd _ ih => dsimp only [instDynExpr, Expr.size]; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | letE _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 => dsimp only [instDynExpr, Expr.size]; omega
  | findB K _ _ ih1 ih2 | anyB K _ _ ih1 ih2 | mapB K _ _ ih1 ih2 =>
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right ih2 1); dsimp only [instDynExpr, Expr.size]; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 => dsimp only [instDynExpr, Expr.size]; omega
  | foldrB K _ _ _ ih1 ih2 ih3 =>
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right ih3 1); dsimp only [instDynExpr, Expr.size]; omega
  | op o _ ih =>
      rcases o with o | (isB | odd)
      · dsimp only [instDynExpr, dynExtOps, Expr.size]; omega
      · dsimp only [instDynExpr, dynExtOps, Expr.size]; rw [hSzPure, hSzPure]
        have : (vecU8 (if isB then idB else idA).publicKey.bytes).length = 32 := by simp [vecU8, CryptoVerification.E2E.toU8, (if isB then idB else idA).publicKey.bytes.toList_length]
        dsimp only [AtomicPureOp.opSize]; omega
      · dsimp only [instDynExpr, dynExtOps, Expr.size]; rw [hSzPure]
        have : (CryptoGames.Ratchet.LibsignalInst.lIds (CryptoVerification.E2E.idsOf idA idB) (if odd then 1 else 0)).toList.length = 66 :=
          (CryptoGames.Ratchet.LibsignalInst.lIds (CryptoVerification.E2E.idsOf idA idB) (if odd then 1 else 0)).toList_length
        dsimp only [AtomicPureOp.opSize]; omega

private theorem le_instDynComp_size (L : PureOpLift ℓ Pt O)
    (hSzPure : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp) (e : Expr O Γ (p.dom ℓ Pt)), (L.mkPure p e).size = e.size + p.opSize + 1)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t) :
    c.size ≤ (instDynComp L idA idB c).size := by
  induction c with
  | ret e | sample _ e | query _ e => have := le_instDynExpr_size L hSzPure idA idB e; dsimp only [instDynComp, Comp.size]; omega
  | bind _ _ ih1 ih2 => dsimp only [instDynComp, Comp.size]; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 => have := le_instDynExpr_size L hSzPure idA idB b; dsimp only [instDynComp, Comp.size]; omega
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
      have := le_instDynExpr_size L hSzPure idA idB e; have := Nat.mul_le_mul_left K (Nat.add_le_add_right ih 1); dsimp only [instDynComp, Comp.size]; omega
  | consumeFirstM K l _ mk ih =>
      have := le_instDynExpr_size L hSzPure idA idB l; have hm0 := le_instDynExpr_size L hSzPure idA idB mk
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right ih 1); have := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add ih hm0) 1)
      dsimp only [instDynComp, Comp.size]; omega
  | foldM K l z _ ih =>
      have := le_instDynExpr_size L hSzPure idA idB l; have := le_instDynExpr_size L hSzPure idA idB z
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right ih 1); dsimp only [instDynComp, Comp.size]; omega

end SizeCostBounds

private theorem expr_renameM_size {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) : (e.renameM ξ).size = e.size := by induction e generalizing Δ <;> simp only [Expr.renameM, Expr.size, *]
private theorem comp_renameM_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) : (c.renameM ξ).size = c.size := by induction c generalizing Δ <;> simp only [Comp.renameM, Comp.size, expr_renameM_size, *]
private theorem expr_renameM_cost {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) : (e.renameM ξ).cost = e.cost := by induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]
private theorem comp_renameM_cost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) : (c.renameM ξ).cost = c.cost := by induction c generalizing Δ <;> simp only [Comp.renameM, Comp.cost, expr_renameM_cost, *]

/-- Phase-by-phase `size` (`≤ R_stat.*.size + 25`) and `cost` (`≤ R_stat.*.cost + 25`) bounds on
`elimDynRed` for any `noLIdsC = true` reduction over `atomicSessionOps`. -/
theorem elimDynRed_phases_size_cost_le_of_noLIds {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey)
    (R_ext : CostedReduction
      (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I G Cd rIn aIn aOut out)
    (hno : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL R_ext
    let R_stat := instDynRed SL idA idB R_ext
    R_dyn.init.size ≤ R_stat.init.size + 25 ∧
    R_dyn.handle.size ≤ R_stat.handle.size + 25 ∧
    R_dyn.finish.size ≤ R_stat.finish.size + 25 ∧
    R_dyn.init.cost ≤ R_stat.init.cost + 25 ∧
    R_dyn.handle.cost ≤ R_stat.handle.cost + 25 ∧
    R_dyn.finish.cost ≤ R_stat.finish.cost + 25 := by
  intro SL R_dyn R_stat
  have hSzPure : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp) (e : Expr _ Γ (p.dom ℓ Pt)), (SL.mkPure p e).size = e.size + p.opSize + 1 := fun _ _ => rfl
  obtain ⟨hsI0, hcI0⟩ := elimDynComp_size_cost_le_of_noLIds SL R_ext.init hno.1
  obtain ⟨hsS0, hcS0⟩ := elimDynComp_size_cost_le_of_noLIds SL R_ext.handle hno.2.1
  obtain ⟨hsF0, hcF0⟩ := elimDynComp_size_cost_le_of_noLIds SL R_ext.finish hno.2.2
  have hsI := hsI0.trans (le_instDynComp_size SL hSzPure idA idB R_ext.init)
  have hsS := hsS0.trans (le_instDynComp_size SL hSzPure idA idB R_ext.handle)
  have hsF := hsF0.trans (le_instDynComp_size SL hSzPure idA idB R_ext.finish)
  rw [← instDynComp_cost SL idA idB R_ext.init] at hcI0
  rw [← instDynComp_cost SL idA idB R_ext.handle] at hcS0
  rw [← instDynComp_cost SL idA idB R_ext.finish] at hcF0
  dsimp only [R_dyn, R_stat, elimDynRed, instDynRed, Comp.size, Expr.size, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [comp_renameM_size, comp_renameM_cost]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem ptStbl_sCost_pos_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (s : (withAtomicSmp I).smp.Samp) (hs : (ptStbl ℓ Pt W I s).isSome = true) :
    1 ≤ (withAtomicSmp I).smp.sCost s := by
  rcases s with _ | _ | (_ | _ | _ | _) <;>
    simp [ptStbl, withAtomicSmp, atomicSamplers, ReductionDsl.unifSamplers, ReductionDsl.AtomicUnifBase.cost] at hs ⊢

/-- Exact `1×` `wOpSamp` primitive-query bound (`≤ ratchetCostBudgetN q (qep + 1)`) for dynamic `#51`
(`dynSimFig8`). -/
theorem dynSimFig8_wOpSamp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    (liftRed (withAtomicSmp (fig8SmIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
      (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt))
      (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)).totalQueries
        (wOpSamp (withAtomicSmp (fig8SmIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
          (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rw [liftRed_dynSimFig8_totalQueries_eq C K Dh encPt encT decT lam defaultIdKey defaultIdKey qep q
    (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ)) (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt)) (fun _ => rfl) _ (fun _ => 0) q]
  exact (liftRed_totalQueries_wOpSamp_le_totalCost
    (I := withAtomicSmp (fig8SmIface ℓ Pt)) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
    (tbl := sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt))
    (fun o _ => Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped.atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o)
    (ptStbl_sCost_pos_local (Fig8G Pt ℓ) (fig8SmIface ℓ Pt)) _ q).trans
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.2.2.1.1

/-- Exact `1×` `wOpSamp` primitive-query bound (`≤ ratchetCostBudgetN q (qep + 1)`) for dynamic `#52`
(`dynSimDeliverForge`). -/
theorem dynSimDeliverForge_wOpSamp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    (liftRed (withAtomicSmp (fig8SmIfaceDF ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
      (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt))
      (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)).totalQueries
        (wOpSamp (withAtomicSmp (fig8SmIfaceDF ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
          (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rw [liftRed_dynSimDeliverForge_totalQueries_eq C K Dh encPt encT decT lam defaultIdKey defaultIdKey qep q
    (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ)) (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) (fun _ => rfl) _ (fun _ => 0) q]
  exact (liftRed_totalQueries_wOpSamp_le_totalCost
    (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
    (tbl := sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt))
    (fun o _ => Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped.atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o)
    (ptStbl_sCost_pos_local (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) _ q).trans
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.2.2.2.1.1

end NoLIdsSizeCostQueries

/-! ## §2. `liftSessReC` + `elimDynRed` Semantics & Runtime Transfer -/

section LiftSessReTransfer

/-- Extend a base-sampler `SampFn` (`withBaseSmp J₁`) to `atomicSamplers ℓ Pt`. -/
@[expose] def extendAtomicSampFn {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {J₁ : Iface (atomicSig ℓ Pt) T₁}
    (f : SampFn (withBaseSmp J₁)) :
    (s : (atomicSamplers ℓ Pt).Samp) → ((atomicSamplers ℓ Pt).sDom s).denote →
      ProbComp ((atomicSamplers ℓ Pt).sTy s).denote
  | .bool, x => f .bool x
  | .index n, x => f (.index n) x
  | .base .bv128, x => f (.base .bv128) x
  | .base .bv256, x => f (.base .bv256) x
  | .base .bv512, x => f (.base .bv512) x
  | .base .pt, x => (atomicSamplers ℓ Pt).samp (.base .pt) x

/-- Extend an `ExtCodeC` on `reSampI (withBaseSmp J) f` to
`reSampI (withAtomicSmp J) (extendAtomicSampFn f)` with dummy `0`-cost `.base .pt` sampler entry. -/
@[expose] def extendAtomicExtCodeC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (f : SampFn (withBaseSmp J))
    (EC : ExtCodeC O (reSampI (withBaseSmp J) f)) :
    ExtCodeC O (reSampI (withAtomicSmp J) (extendAtomicSampFn f)) where
  ite := EC.ite
  iteLen := EC.iteLen
  iteReq := EC.iteReq
  caseOpt := EC.caseOpt
  caseOptLen := EC.caseOptLen
  caseOptReq := EC.caseOptReq
  caseSum := EC.caseSum
  caseSumLen := EC.caseSumLen
  caseSumReq := EC.caseSumReq
  sample
    | .bool => EC.sample .bool
    | .index n => EC.sample (.index n)
    | .base .bv128 => EC.sample (.base .bv128)
    | .base .bv256 => EC.sample (.base .bv256)
    | .base .bv512 => EC.sample (.base .bv512)
    | .base .pt => fun _ _ _ _ _ => []
  sampleLen
    | .bool => EC.sampleLen .bool
    | .index n => EC.sampleLen (.index n)
    | .base .bv128 => EC.sampleLen (.base .bv128)
    | .base .bv256 => EC.sampleLen (.base .bv256)
    | .base .bv512 => EC.sampleLen (.base .bv512)
    | .base .pt => 0
  sampleReq
    | .bool => EC.sampleReq .bool
    | .index n => EC.sampleReq (.index n)
    | .base .bv128 => EC.sampleReq (.base .bv128)
    | .base .bv256 => EC.sampleReq (.base .bv256)
    | .base .bv512 => EC.sampleReq (.base .bv512)
    | .base .pt => 0
  query := EC.query
  queryLen := EC.queryLen
  queryReq := EC.queryReq
  iter := EC.iter
  iterLen := EC.iterLen
  iterReq := EC.iterReq
  findM := EC.findM
  findMLen := EC.findMLen
  findMReq := EC.findMReq
  anyM := EC.anyM
  anyMLen := EC.anyMLen
  anyMReq := EC.anyMReq
  mapM := EC.mapM
  mapMLen := EC.mapMLen
  mapMReq := EC.mapMReq
  consumeFirstM := EC.consumeFirstM
  consumeFirstMLen := EC.consumeFirstMLen
  consumeFirstMReq := EC.consumeFirstMReq
  foldM := EC.foldM
  foldMLen := EC.foldMLen
  foldMReq := EC.foldMReq
  sampX
    | .bool => EC.sampX .bool
    | .index n => EC.sampX (.index n)
    | .base .bv128 => EC.sampX (.base .bv128)
    | .base .bv256 => EC.sampX (.base .bv256)
    | .base .bv512 => EC.sampX (.base .bv512)
    | .base .pt => fun _ => 0
  queryX := EC.queryX


section DropSamplePtTransfer
variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
  {J : Iface (atomicSig ℓ Pt) T} (f : SampFn (withBaseSmp J))

private theorem wireEval_reSamp_dropSamplePtC_eq :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) (ρ : Env Γ),
      wireEval (reSampC f (dropSamplePtC c h)) ρ =
        wireEval (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) c) ρ
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .sample s _, h, _ => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | _, _, .bind c k, h, ρ => by
      simp only [dropSamplePtC, reSampC, wireEval, wireEval_reSamp_dropSamplePtC_eq c (Bool.and_eq_true_iff.mp h).1 ρ]
      exact bind_congr fun x => wireEval_reSamp_dropSamplePtC_eq k (Bool.and_eq_true_iff.mp h).2 (.cons x ρ)
  | _, _, .ite _ c d, h, ρ => by
      simp only [dropSamplePtC, reSampC, wireEval, wireEval_reSamp_dropSamplePtC_eq c (Bool.and_eq_true_iff.mp h).1 ρ,
        wireEval_reSamp_dropSamplePtC_eq d (Bool.and_eq_true_iff.mp h).2 ρ]; rfl
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [dropSamplePtC, reSampC, wireEval]
      cases e.eval ρ <;> [exact wireEval_reSamp_dropSamplePtC_eq n (Bool.and_eq_true_iff.mp h).1 ρ;
        exact wireEval_reSamp_dropSamplePtC_eq s (Bool.and_eq_true_iff.mp h).2 (.cons _ ρ)]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [dropSamplePtC, reSampC, wireEval]
      cases e.eval ρ <;> [exact wireEval_reSamp_dropSamplePtC_eq l (Bool.and_eq_true_iff.mp h).1 (.cons _ ρ);
        exact wireEval_reSamp_dropSamplePtC_eq r (Bool.and_eq_true_iff.mp h).2 (.cons _ ρ)]
  | _, _, .iter _ _ b, h, ρ | _, _, .findM _ _ b, h, ρ | _, _, .anyM _ _ b, h, ρ
  | _, _, .mapM _ _ b, h, ρ | _, _, .consumeFirstM _ _ b _, h, ρ => by
      have hb := funext fun x => wireEval_reSamp_dropSamplePtC_eq b h (.cons x ρ)
      simp only [dropSamplePtC, reSampC, wireEval, hb]; rfl
  | _, _, .foldM _ _ _ g, h, ρ => by
      have hg := funext fun x => funext fun acc => wireEval_reSamp_dropSamplePtC_eq g h (.cons x (.cons acc ρ))
      simp only [dropSamplePtC, reSampC, wireEval, hg]; rfl

private theorem gsupp_reSamp_withBase_eq_withAtomic (A : AnsPred J) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (reSampI (withAtomicSmp J) (extendAtomicSampFn f))) α) :
    gsupp (reSampI (withBaseSmp J) f) A oa = gsupp (reSampI (withAtomicSmp J) (extendAtomicSampFn f)) A oa := by
  have hguard : ansGuard (reSampI (withBaseSmp J) f) A = ansGuard (reSampI (withAtomicSmp J) (extendAtomicSampFn f)) A := by
    funext q; rcases q with _ | ⟨_, _⟩ <;> rfl
  dsimp only [gsupp]; rw [hguard]; rfl

private theorem compFitsW_reSamp_dropSamplePtC_iff {w : ℕ}
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool) (A : AnsPred J) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) (ρ : Env Γ),
      compFitsW (I := reSampI (withBaseSmp J) f) w enc A (reSampC f (dropSamplePtC c h)) ρ ↔
        compFitsW (I := reSampI (withAtomicSmp J) (extendAtomicSampFn f)) w enc A (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) c) ρ
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ => Iff.rfl
  | _, _, .sample s _, h, _ => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Iff.rfl | exact nomatch h
  | _, _, .bind c k, h, ρ => by
      simp only [dropSamplePtC, reSampC, compFitsW, wireEval_reSamp_dropSamplePtC_eq f c (Bool.and_eq_true_iff.mp h).1 ρ]
      rw [gsupp_reSamp_withBase_eq_withAtomic f A]
      exact and_congr (compFitsW_reSamp_dropSamplePtC_iff enc A c (Bool.and_eq_true_iff.mp h).1 ρ)
        (forall_congr' fun x => imp_congr_right fun _ => and_congr_right fun _ => compFitsW_reSamp_dropSamplePtC_iff enc A k (Bool.and_eq_true_iff.mp h).2 (.cons x ρ))
  | _, _, .ite _ c d, h, ρ => by
      simp only [dropSamplePtC, reSampC, compFitsW]; refine and_congr_right fun _ => ?_
      split_ifs <;> [exact compFitsW_reSamp_dropSamplePtC_iff enc A c (Bool.and_eq_true_iff.mp h).1 ρ;
        exact compFitsW_reSamp_dropSamplePtC_iff enc A d (Bool.and_eq_true_iff.mp h).2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [dropSamplePtC, reSampC, compFitsW]; refine and_congr_right fun _ => ?_
      cases e.eval ρ <;> [exact compFitsW_reSamp_dropSamplePtC_iff enc A n (Bool.and_eq_true_iff.mp h).1 ρ;
        exact compFitsW_reSamp_dropSamplePtC_iff enc A s (Bool.and_eq_true_iff.mp h).2 (.cons _ ρ)]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [dropSamplePtC, reSampC, compFitsW]; refine and_congr_right fun _ => ?_
      cases e.eval ρ <;> [exact compFitsW_reSamp_dropSamplePtC_iff enc A l (Bool.and_eq_true_iff.mp h).1 (.cons _ ρ);
        exact compFitsW_reSamp_dropSamplePtC_iff enc A r (Bool.and_eq_true_iff.mp h).2 (.cons _ ρ)]
  | _, _, .iter _ _ body, h, ρ => by
      have hb : (fun a => wireEval (reSampC f (dropSamplePtC body h)) (.cons a ρ)) =
          (fun a => wireEval (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) body) (.cons a ρ)) :=
        funext fun a => wireEval_reSamp_dropSamplePtC_eq f body h (.cons a ρ)
      simp only [dropSamplePtC, reSampC, compFitsW, hb]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun a =>
        imp_congr (congrArg (a ∈ ·) (gsupp_reSamp_withBase_eq_withAtomic f A _)).to_iff
          (and_congr_right fun _ => compFitsW_reSamp_dropSamplePtC_iff enc A body h (.cons a ρ))
  | _, _, .findM _ _ p, h, ρ | _, _, .anyM _ _ p, h, ρ | _, _, .mapM _ _ p, h, ρ => by
      simp only [dropSamplePtC, reSampC, compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => compFitsW_reSamp_dropSamplePtC_iff enc A p h (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, h, ρ => by
      simp only [dropSamplePtC, reSampC, compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => and_congr_left fun _ => compFitsW_reSamp_dropSamplePtC_iff enc A p h (.cons x ρ)
  | _, _, .foldM _ _ _ g, h, ρ => by
      have hg : (fun x acc => wireEval (reSampC f (dropSamplePtC g h)) (.cons x (.cons acc ρ))) =
          (fun x acc => wireEval (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) g) (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc => wireEval_reSamp_dropSamplePtC_eq f g h (.cons x (.cons acc ρ))
      simp only [dropSamplePtC, reSampC, compFitsW, hg]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
        forall_congr' fun x => imp_congr_right fun _ => forall_congr' fun acc =>
          imp_congr (congrArg (acc ∈ ·) (gsupp_reSamp_withBase_eq_withAtomic f A _)).to_iff
            (and_congr_right fun _ => compFitsW_reSamp_dropSamplePtC_iff enc A g h (.cons x (.cons acc ρ)))

private theorem compQFit_reSamp_dropSamplePtC_iff (A : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) (ρ : Env Γ),
      compQFit (I := reSampI (withBaseSmp J) f) A Q (reSampC f (dropSamplePtC c h)) ρ ↔
        compQFit (I := reSampI (withAtomicSmp J) (extendAtomicSampFn f)) A Q (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) c) ρ
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ => Iff.rfl
  | _, _, .sample s _, h, _ => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Iff.rfl | exact nomatch h
  | _, _, .bind c k, h, ρ => by
      simp only [dropSamplePtC, reSampC, compQFit, wireEval_reSamp_dropSamplePtC_eq f c (Bool.and_eq_true_iff.mp h).1 ρ]
      rw [gsupp_reSamp_withBase_eq_withAtomic f A]
      exact and_congr (compQFit_reSamp_dropSamplePtC_iff A Q c (Bool.and_eq_true_iff.mp h).1 ρ)
        (forall_congr' fun x => imp_congr_right fun _ => compQFit_reSamp_dropSamplePtC_iff A Q k (Bool.and_eq_true_iff.mp h).2 (.cons x ρ))
  | _, _, .ite _ c d, h, ρ => by
      simp only [dropSamplePtC, reSampC, compQFit]
      split_ifs <;> [exact compQFit_reSamp_dropSamplePtC_iff A Q c (Bool.and_eq_true_iff.mp h).1 ρ;
        exact compQFit_reSamp_dropSamplePtC_iff A Q d (Bool.and_eq_true_iff.mp h).2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [dropSamplePtC, reSampC, compQFit]
      cases e.eval ρ <;> [exact compQFit_reSamp_dropSamplePtC_iff A Q n (Bool.and_eq_true_iff.mp h).1 ρ;
        exact compQFit_reSamp_dropSamplePtC_iff A Q s (Bool.and_eq_true_iff.mp h).2 (.cons _ ρ)]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [dropSamplePtC, reSampC, compQFit]
      cases e.eval ρ <;> [exact compQFit_reSamp_dropSamplePtC_iff A Q l (Bool.and_eq_true_iff.mp h).1 (.cons _ ρ);
        exact compQFit_reSamp_dropSamplePtC_iff A Q r (Bool.and_eq_true_iff.mp h).2 (.cons _ ρ)]
  | _, _, .iter _ _ body, h, ρ => by
      have hb : (fun a => wireEval (reSampC f (dropSamplePtC body h)) (.cons a ρ)) =
          (fun a => wireEval (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) body) (.cons a ρ)) :=
        funext fun a => wireEval_reSamp_dropSamplePtC_eq f body h (.cons a ρ)
      simp only [dropSamplePtC, reSampC, compQFit, hb]
      exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun a =>
        imp_congr (congrArg (a ∈ ·) (gsupp_reSamp_withBase_eq_withAtomic f A _)).to_iff
          (compQFit_reSamp_dropSamplePtC_iff A Q body h (.cons a ρ))
  | _, _, .findM _ _ p, h, ρ | _, _, .anyM _ _ p, h, ρ | _, _, .mapM _ _ p, h, ρ | _, _, .consumeFirstM _ _ p _, h, ρ => by
      simp only [dropSamplePtC, reSampC, compQFit]
      exact forall_congr' fun x => imp_congr_right fun _ => compQFit_reSamp_dropSamplePtC_iff A Q p h (.cons x ρ)
  | _, _, .foldM _ _ _ g, h, ρ => by
      have hg : (fun x acc => wireEval (reSampC f (dropSamplePtC g h)) (.cons x (.cons acc ρ))) =
          (fun x acc => wireEval (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) g) (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc => wireEval_reSamp_dropSamplePtC_eq f g h (.cons x (.cons acc ρ))
      simp only [dropSamplePtC, reSampC, compQFit, hg]
      exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => forall_congr' fun acc =>
        imp_congr (congrArg (acc ∈ ·) (gsupp_reSamp_withBase_eq_withAtomic f A _)).to_iff
          (compQFit_reSamp_dropSamplePtC_iff A Q g h (.cons x (.cons acc ρ)))

private theorem exactX_reSamp_dropSamplePtC_eq (A : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O (reSampI (withBaseSmp J) f)) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) (ρ : Env Γ),
      exactX (I := reSampI (withBaseSmp J) f) A E EC (reSampC f (dropSamplePtC c h)) ρ =
        exactX (I := reSampI (withAtomicSmp J) (extendAtomicSampFn f)) A E (extendAtomicExtCodeC f EC)
          (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) c) ρ
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .sample s _, h, _ => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | _, _, .bind c k, h, ρ => by
      simp only [dropSamplePtC, reSampC, exactX, exactX_reSamp_dropSamplePtC_eq A E EC c (Bool.and_eq_true_iff.mp h).1 ρ,
        wireEval_reSamp_dropSamplePtC_eq f c (Bool.and_eq_true_iff.mp h).1 ρ]
      rw [gsupp_reSamp_withBase_eq_withAtomic f A]; congr 1; congr 1; ext v; simp only [Set.mem_image]
      exact exists_congr fun x => and_congr_right fun _ => by rw [exactX_reSamp_dropSamplePtC_eq A E EC k (Bool.and_eq_true_iff.mp h).2 (.cons x ρ)]
  | _, _, .ite _ c d, h, ρ => by
      simp only [dropSamplePtC, reSampC, exactX, exactX_reSamp_dropSamplePtC_eq A E EC c (Bool.and_eq_true_iff.mp h).1 ρ,
        exactX_reSamp_dropSamplePtC_eq A E EC d (Bool.and_eq_true_iff.mp h).2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [dropSamplePtC, reSampC, exactX]
      cases e.eval ρ <;> simp only [Option.elim, exactX_reSamp_dropSamplePtC_eq A E EC n (Bool.and_eq_true_iff.mp h).1 ρ,
        exactX_reSamp_dropSamplePtC_eq A E EC s (Bool.and_eq_true_iff.mp h).2 (.cons _ ρ)]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [dropSamplePtC, reSampC, exactX]
      cases e.eval ρ <;> simp only [Sum.elim, exactX_reSamp_dropSamplePtC_eq A E EC l (Bool.and_eq_true_iff.mp h).1 (.cons _ ρ),
        exactX_reSamp_dropSamplePtC_eq A E EC r (Bool.and_eq_true_iff.mp h).2 (.cons _ ρ)]
  | _, _, .iter _ _ body, h, ρ => by
      have hb : (fun a => wireEval (reSampC f (dropSamplePtC body h)) (.cons a ρ)) =
          (fun a => wireEval (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) body) (.cons a ρ)) :=
        funext fun a => wireEval_reSamp_dropSamplePtC_eq f body h (.cons a ρ)
      simp only [dropSamplePtC, reSampC, exactX, hb]; congr 2; congr 1; ext v
      exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun a =>
        and_congr (congrArg (a ∈ ·) (gsupp_reSamp_withBase_eq_withAtomic f A _)).to_iff
          (by rw [exactX_reSamp_dropSamplePtC_eq A E EC body h (.cons a ρ)])
  | _, _, .findM _ _ p, h, ρ | _, _, .anyM _ _ p, h, ρ | _, _, .mapM _ _ p, h, ρ => by
      have hp : (fun x => exactX (I := reSampI (withBaseSmp J) f) A E EC (reSampC f (dropSamplePtC p h)) (.cons x ρ)) =
          (fun x => exactX (I := reSampI (withAtomicSmp J) (extendAtomicSampFn f)) A E (extendAtomicExtCodeC f EC) (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) p) (.cons x ρ)) :=
        funext fun x => exactX_reSamp_dropSamplePtC_eq A E EC p h (.cons x ρ)
      simp only [dropSamplePtC, reSampC, exactX, hp]
  | _, _, .consumeFirstM _ _ p mk, h, ρ => by
      have hp : (fun x => exactX (I := reSampI (withBaseSmp J) f) A E EC (reSampC f (dropSamplePtC p h)) (.cons x ρ) + exprExtra E mk (.cons x ρ)) =
          (fun x => exactX (I := reSampI (withAtomicSmp J) (extendAtomicSampFn f)) A E (extendAtomicExtCodeC f EC) (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) p) (.cons x ρ) + exprExtra E mk (.cons x ρ)) :=
        funext fun x => by rw [exactX_reSamp_dropSamplePtC_eq A E EC p h (.cons x ρ)]
      simp only [dropSamplePtC, reSampC, exactX, hp]
  | _, _, .foldM _ _ _ g, h, ρ => by
      have hg : (fun x acc => wireEval (reSampC f (dropSamplePtC g h)) (.cons x (.cons acc ρ))) =
          (fun x acc => wireEval (reSampC (I := withAtomicSmp J) (extendAtomicSampFn f) g) (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc => wireEval_reSamp_dropSamplePtC_eq f g h (.cons x (.cons acc ρ))
      simp only [dropSamplePtC, reSampC, exactX, hg]; congr 2; congr 1; ext v
      exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => exists_congr fun acc =>
        and_congr (congrArg (acc ∈ ·) (gsupp_reSamp_withBase_eq_withAtomic f A _)).to_iff
          (by rw [exactX_reSamp_dropSamplePtC_eq A E EC g h (.cons x (.cons acc ρ))])

private theorem dropSamplePtC_renameM_eq :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty (atomicSig ℓ Pt)} (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ
  | _, _, _, _, .ret _, _, _ | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, _, .sample s _, h, _ => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | _, _, ξ, _, .bind c k, h, h' => congrArg₂ Comp.bind (dropSamplePtC_renameM_eq ξ c (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h').1) (dropSamplePtC_renameM_eq (liftRen ξ) k (Bool.and_eq_true_iff.mp h).2 (Bool.and_eq_true_iff.mp h').2)
  | _, _, ξ, _, .ite _ c d, h, h' => congrArg₂ (Comp.ite _) (dropSamplePtC_renameM_eq ξ c (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h').1) (dropSamplePtC_renameM_eq ξ d (Bool.and_eq_true_iff.mp h).2 (Bool.and_eq_true_iff.mp h').2)
  | _, _, ξ, _, .caseOpt _ c d, h, h' => congrArg₂ (Comp.caseOpt _) (dropSamplePtC_renameM_eq ξ c (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h').1) (dropSamplePtC_renameM_eq (liftRen ξ) d (Bool.and_eq_true_iff.mp h).2 (Bool.and_eq_true_iff.mp h').2)
  | _, _, ξ, _, .caseSum _ c d, h, h' => congrArg₂ (Comp.caseSum _) (dropSamplePtC_renameM_eq (liftRen ξ) c (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h').1) (dropSamplePtC_renameM_eq (liftRen ξ) d (Bool.and_eq_true_iff.mp h).2 (Bool.and_eq_true_iff.mp h').2)
  | _, _, ξ, _, .iter _ _ b, h, h' | _, _, ξ, _, .findM _ _ b, h, h' | _, _, ξ, _, .anyM _ _ b, h, h'
  | _, _, ξ, _, .mapM _ _ b, h, h' | _, _, ξ, _, .consumeFirstM _ _ b _, h, h' => by simp only [Comp.renameM, dropSamplePtC, dropSamplePtC_renameM_eq (liftRen ξ) b h h']
  | _, _, ξ, _, .foldM _ _ _ b, h, h' => by simp only [Comp.renameM, dropSamplePtC, dropSamplePtC_renameM_eq (liftRen (liftRen ξ)) b h h']

end DropSamplePtTransfer

private theorem mem_gsupp_bind_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {A : AnsPred I} {α β : Type}
    {oa : OracleComp (unifSpec + wireSpec I) α} {f : α → OracleComp (unifSpec + wireSpec I) β} {y : β} :
    y ∈ gsupp I A (oa >>= f) ↔ ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (f x) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM, mem_support_bind_iff]
  exact ⟨fun ⟨ox, hox, hy⟩ => by rcases ox with _ | x; simp at hy; exact ⟨x, hox, hy⟩, fun ⟨x, hx, hy⟩ => ⟨some x, hx, hy⟩⟩

private theorem mem_gsupp_pure_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {A : AnsPred I} {α : Type} {v y : α} :
    y ∈ gsupp I A (pure v) ↔ y = v := by simp [gsupp, OptionT.run_pure]

private theorem mem_gsupp_coin {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (A : AnsPred I) (u : ℕ) (z : unifSpec.Range u) :
    z ∈ gsupp I A (query (spec := unifSpec + wireSpec I) (.inl u)) := by
  change some z ∈ support (simulateQ (ansGuard I A) (query (spec := unifSpec + wireSpec I) (.inl u))).run
  rw [simulateQ_HasQuery_query]; simp [ansGuard, OptionT.lift]

private theorem mem_gsupp_wire_query_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (A : AnsPred I)
    (g : I.Tag) (x : (I.dom g).denote) (z : (I.cod g).denote) :
    z ∈ gsupp I A (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩)) ↔ A g x z :=
  ⟨fun hz => Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A g x hz,
   Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query A g x z⟩

section MapOpQTransfer
variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} (f : SampFn I) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')

private def reSampStbl : SampQTbl (reSampI I f) T' :=
  fun s => match stbl s with | none => none | some sq => some { q := sq.q, dec := sq.dec }

private theorem isSome_reSampStbl_eq (s : I.smp.Samp) : (reSampStbl f stbl s).isSome = (stbl s).isSome := by
  dsimp only [reSampStbl]; cases stbl s <;> rfl

private def mapOpQTagC : {Γ : List (Ty S)} → {t : Ty S} →
    Comp O (reSampI (withOpQ I Emb tbl stbl) f) Γ t → Comp O (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (mapOpQTagC c) (mapOpQTagC k)
  | _, _, .ite b c d => .ite b (mapOpQTagC c) (mapOpQTagC d)
  | _, _, .caseOpt e n s => .caseOpt e (mapOpQTagC n) (mapOpQTagC s)
  | _, _, .caseSum e l r => .caseSum e (mapOpQTagC l) (mapOpQTagC r)
  | _, _, .sample s e => .sample (I := withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) s e
  | _, _, .query (Sum.inl g) e => .query (I := withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (Sum.inl g) e
  | _, _, .query (Sum.inr (Sum.inl ⟨s, h⟩)) e => .query (I := withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl_eq f stbl s).trans h⟩)) e
  | _, _, .query (Sum.inr (Sum.inr g)) e => .query (I := withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (Sum.inr (Sum.inr g)) e
  | _, _, .iter n e body => .iter n e (mapOpQTagC body)
  | _, _, .findM K l p => .findM K l (mapOpQTagC p)
  | _, _, .anyM K l p => .anyM K l (mapOpQTagC p)
  | _, _, .mapM K l g => .mapM K l (mapOpQTagC g)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (mapOpQTagC p) mk
  | _, _, .foldM K l z g => .foldM K l z (mapOpQTagC g)

private theorem mapOpQTagC_renameM :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O (reSampI (withOpQ I Emb tbl stbl) f) Γ t),
      mapOpQTagC f Emb tbl stbl (c.renameM ξ) = (mapOpQTagC f Emb tbl stbl c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, _, .query g _ => by rcases g with _ | (⟨_, _⟩ | _) <;> rfl
  | _, _, ξ, _, .bind c k => by simp only [Comp.renameM, mapOpQTagC, mapOpQTagC_renameM ξ c, mapOpQTagC_renameM (liftRen ξ) k]
  | _, _, ξ, _, .ite _ c d => by simp only [Comp.renameM, mapOpQTagC, mapOpQTagC_renameM ξ c, mapOpQTagC_renameM ξ d]
  | _, _, ξ, _, .caseOpt _ c d => by simp only [Comp.renameM, mapOpQTagC, mapOpQTagC_renameM ξ c, mapOpQTagC_renameM (liftRen ξ) d]
  | _, _, ξ, _, .caseSum _ c d => by simp only [Comp.renameM, mapOpQTagC, mapOpQTagC_renameM (liftRen ξ) c, mapOpQTagC_renameM (liftRen ξ) d]
  | _, _, ξ, _, .iter _ _ b | _, _, ξ, _, .findM _ _ b | _, _, ξ, _, .anyM _ _ b
  | _, _, ξ, _, .mapM _ _ b | _, _, ξ, _, .consumeFirstM _ _ b _ => by simp only [Comp.renameM, mapOpQTagC, mapOpQTagC_renameM (liftRen ξ) b]
  | _, _, ξ, _, .foldM _ _ _ b => by simp only [Comp.renameM, mapOpQTagC, mapOpQTagC_renameM (liftRen (liftRen ξ)) b]

private def pullReOpQAns (A : AnsPred (reSampI (withOpQ I Emb tbl stbl) f)) : AnsPred (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl))
  | Sum.inl g, x, y => A (Sum.inl g) x y
  | Sum.inr (Sum.inl ⟨s, h⟩), x, y => A (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl_eq f stbl s).symm.trans h⟩)) x y
  | Sum.inr (Sum.inr g), x, y => A (Sum.inr (Sum.inr g)) x y

private def pullReOpQQ (Q : ∀ g : (reSampI (withOpQ I Emb tbl stbl) f).Tag, ((reSampI (withOpQ I Emb tbl stbl) f).dom g).denote → Prop) :
    ∀ g : (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)).Tag, ((withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)).dom g).denote → Prop
  | Sum.inl g, x => Q (Sum.inl g) x
  | Sum.inr (Sum.inl ⟨s, h⟩), x => Q (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl_eq f stbl s).symm.trans h⟩)) x
  | Sum.inr (Sum.inr g), x => Q (Sum.inr (Sum.inr g)) x

private def pullReOpQEC (EC : ExtCodeC O (reSampI (withOpQ I Emb tbl stbl) f)) :
    ExtCodeC O (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) where
  ite := EC.ite; iteLen := EC.iteLen; iteReq := EC.iteReq
  caseOpt := EC.caseOpt; caseOptLen := EC.caseOptLen; caseOptReq := EC.caseOptReq
  caseSum := EC.caseSum; caseSumLen := EC.caseSumLen; caseSumReq := EC.caseSumReq
  sample := EC.sample; sampleLen := EC.sampleLen; sampleReq := EC.sampleReq
  query | Sum.inl g => EC.query (Sum.inl g) | Sum.inr (Sum.inl ⟨s, h⟩) => EC.query (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl_eq f stbl s).symm.trans h⟩)) | Sum.inr (Sum.inr g) => EC.query (Sum.inr (Sum.inr g))
  queryLen | Sum.inl g => EC.queryLen (Sum.inl g) | Sum.inr (Sum.inl ⟨s, h⟩) => EC.queryLen (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl_eq f stbl s).symm.trans h⟩)) | Sum.inr (Sum.inr g) => EC.queryLen (Sum.inr (Sum.inr g))
  queryReq | Sum.inl g => EC.queryReq (Sum.inl g) | Sum.inr (Sum.inl ⟨s, h⟩) => EC.queryReq (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl_eq f stbl s).symm.trans h⟩)) | Sum.inr (Sum.inr g) => EC.queryReq (Sum.inr (Sum.inr g))
  iter := EC.iter; iterLen := EC.iterLen; iterReq := EC.iterReq
  findM := EC.findM; findMLen := EC.findMLen; findMReq := EC.findMReq
  anyM := EC.anyM; anyMLen := EC.anyMLen; anyMReq := EC.anyMReq
  mapM := EC.mapM; mapMLen := EC.mapMLen; mapMReq := EC.mapMReq
  consumeFirstM := EC.consumeFirstM; consumeFirstMLen := EC.consumeFirstMLen; consumeFirstMReq := EC.consumeFirstMReq
  foldM := EC.foldM; foldMLen := EC.foldMLen; foldMReq := EC.foldMReq
  sampX := EC.sampX
  queryX | Sum.inl g => EC.queryX (Sum.inl g) | Sum.inr (Sum.inl ⟨s, h⟩) => EC.queryX (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl_eq f stbl s).symm.trans h⟩)) | Sum.inr (Sum.inr g) => EC.queryX (Sum.inr (Sum.inr g))

private def bwdReOpQ :
    QueryImpl (unifSpec + wireSpec (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)))
      (OracleComp (unifSpec + wireSpec (reSampI (withOpQ I Emb tbl stbl) f)))
  | Sum.inl u => (query (spec := unifSpec + wireSpec (reSampI (withOpQ I Emb tbl stbl) f)) (Sum.inl u) : OracleComp _ (unifSpec.Range u))
  | Sum.inr ⟨Sum.inl g, x⟩ => (query (spec := unifSpec + wireSpec (reSampI (withOpQ I Emb tbl stbl) f)) (Sum.inr ⟨Sum.inl g, x⟩) : OracleComp _ _)
  | Sum.inr ⟨Sum.inr (Sum.inl ⟨s, h⟩), x⟩ => (query (spec := unifSpec + wireSpec (reSampI (withOpQ I Emb tbl stbl) f)) (Sum.inr ⟨Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl_eq f stbl s).symm.trans h⟩), x⟩) : OracleComp _ _)
  | Sum.inr ⟨Sum.inr (Sum.inr g), x⟩ => (query (spec := unifSpec + wireSpec (reSampI (withOpQ I Emb tbl stbl) f)) (Sum.inr ⟨Sum.inr (Sum.inr g), x⟩) : OracleComp _ _)

private theorem wireEval_mapOpQTagC :
    ∀ {Γ : List (Ty S)} {t : Ty S} (d : Comp O (reSampI (withOpQ I Emb tbl stbl) f) Γ t) (ρ : Env Γ),
      simulateQ (bwdReOpQ f Emb tbl stbl) (wireEval (mapOpQTagC f Emb tbl stbl d) ρ) = wireEval d ρ := by
  let I₁ := reSampI (withOpQ I Emb tbl stbl) f; let I₂ := withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)
  let bwd := bwdReOpQ f Emb tbl stbl
  have hIter : ∀ {t : Ty S} (f₂ : t.denote → OracleComp (unifSpec + wireSpec I₂) t.denote) (f₁ : t.denote → OracleComp (unifSpec + wireSpec I₁) t.denote),
      (∀ a, simulateQ bwd (f₂ a) = f₁ a) → ∀ n a, simulateQ bwd (ReductionDsl.iterM f₂ n a) = ReductionDsl.iterM f₁ n a := by
    intro _ f₂ f₁ hf n; induction n with
    | zero => intro _; simp [ReductionDsl.iterM]
    | succ _ ih => intro a; dsimp only [ReductionDsl.iterM]; rw [simulateQ_bind, hf a]; exact bind_congr fun b => ih b
  have hFind : ∀ {t : Ty S} (p₂ : t.denote → OracleComp (unifSpec + wireSpec I₂) Bool) (p₁ : t.denote → OracleComp (unifSpec + wireSpec I₁) Bool),
      (∀ x, simulateQ bwd (p₂ x) = p₁ x) → ∀ xs, simulateQ bwd (ReductionDsl.findML p₂ xs) = ReductionDsl.findML p₁ xs := by
    intro _ p₂ p₁ hp xs; induction xs with | nil => simp [ReductionDsl.findML] | cons x _ ih => dsimp only [ReductionDsl.findML]; rw [simulateQ_bind, hp x]; exact bind_congr fun b => by cases b <;> simp [ih]
  have hAny : ∀ {t : Ty S} (p₂ : t.denote → OracleComp (unifSpec + wireSpec I₂) Bool) (p₁ : t.denote → OracleComp (unifSpec + wireSpec I₁) Bool),
      (∀ x, simulateQ bwd (p₂ x) = p₁ x) → ∀ xs, simulateQ bwd (ReductionDsl.anyML p₂ xs) = ReductionDsl.anyML p₁ xs := by
    intro _ p₂ p₁ hp xs; induction xs with | nil => simp [ReductionDsl.anyML] | cons x _ ih => dsimp only [ReductionDsl.anyML]; rw [simulateQ_bind, hp x]; exact bind_congr fun b => by cases b <;> simp [ih]
  have hMap : ∀ {t u : Ty S} (g₂ : t.denote → OracleComp (unifSpec + wireSpec I₂) u.denote) (g₁ : t.denote → OracleComp (unifSpec + wireSpec I₁) u.denote),
      (∀ x, simulateQ bwd (g₂ x) = g₁ x) → ∀ xs, simulateQ bwd (ReductionDsl.mapML g₂ xs) = ReductionDsl.mapML g₁ xs := by
    intro _ _ g₂ g₁ hg xs; induction xs with | nil => simp [ReductionDsl.mapML] | cons x _ ih => dsimp only [ReductionDsl.mapML]; rw [simulateQ_bind, hg x]; exact bind_congr fun _ => by rw [simulateQ_bind, ih]; simp
  have hCfm : ∀ {t : Ty S} (p₂ : t.denote → OracleComp (unifSpec + wireSpec I₂) Bool) (p₁ : t.denote → OracleComp (unifSpec + wireSpec I₁) Bool) (mk : t.denote → t.denote),
      (∀ x, simulateQ bwd (p₂ x) = p₁ x) → ∀ xs, simulateQ bwd (ReductionDsl.consumeFirstML p₂ mk xs) = ReductionDsl.consumeFirstML p₁ mk xs := by
    intro _ p₂ p₁ _ hp xs; induction xs with | nil => simp [ReductionDsl.consumeFirstML] | cons x _ ih => dsimp only [ReductionDsl.consumeFirstML]; rw [simulateQ_bind, hp x]; exact bind_congr fun b => by cases b <;> simp [ih]
  have hFold : ∀ {t u : Ty S} (g₂ : t.denote → u.denote → OracleComp (unifSpec + wireSpec I₂) u.denote) (g₁ : t.denote → u.denote → OracleComp (unifSpec + wireSpec I₁) u.denote),
      (∀ x acc, simulateQ bwd (g₂ x acc) = g₁ x acc) → ∀ xs z0, simulateQ bwd (ReductionDsl.foldML g₂ z0 xs) = ReductionDsl.foldML g₁ z0 xs := by
    intro _ _ g₂ g₁ hg xs; induction xs with | nil => intro _; simp [ReductionDsl.foldML] | cons x _ ih => intro z0; dsimp only [ReductionDsl.foldML]; rw [simulateQ_bind, hg x z0]; exact bind_congr fun acc => ih acc
  intro Γ t d
  induction d with
  | ret _ => intro ρ; simp [mapOpQTagC, wireEval]
  | sample s e =>
      intro ρ; dsimp only [mapOpQTagC, wireEval]
      have hcoins : ∀ {α : Type} (p : ProbComp α), simulateQ bwd (simulateQ (wireCoins I₂) p) = simulateQ (wireCoins I₁) p := by
        intro _ p; induction p using OracleComp.inductionOn with
        | pure _ => simp
        | query_bind u _ ih =>
            rw [simulateQ_query_bind, simulateQ_query_bind, simulateQ_bind]
            change (simulateQ bwd (query (spec := unifSpec + wireSpec I₂) (.inl u)) >>= _) = _
            rw [simulateQ_HasQuery_query]; exact bind_congr fun x => ih x
      exact hcoins (f s (e.eval ρ))
  | query g e =>
      intro ρ; rcases g with g | (⟨s, h⟩ | g) <;> exact simulateQ_HasQuery_query (impl := bwd) _
  | bind _ _ ihc ihk => intro ρ; dsimp only [mapOpQTagC, wireEval]; rw [simulateQ_bind, ihc ρ]; exact bind_congr fun x => ihk (.cons x ρ)
  | ite _ _ _ ihc ihd => intro ρ; dsimp only [mapOpQTagC, wireEval]; split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; dsimp only [mapOpQTagC, wireEval]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr => intro ρ; dsimp only [mapOpQTagC, wireEval]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | iter n e _ ihb => intro ρ; dsimp only [mapOpQTagC, wireEval]; exact hIter _ _ (fun a => ihb (.cons a ρ)) n (e.eval ρ)
  | findM K l _ ihp => intro ρ; dsimp only [mapOpQTagC, wireEval]; exact hFind _ _ (fun x => ihp (.cons x ρ)) ((l.eval ρ).take K)
  | anyM K l _ ihp => intro ρ; dsimp only [mapOpQTagC, wireEval]; exact hAny _ _ (fun x => ihp (.cons x ρ)) ((l.eval ρ).take K)
  | mapM K l _ ihg => intro ρ; dsimp only [mapOpQTagC, wireEval]; exact hMap _ _ (fun x => ihg (.cons x ρ)) ((l.eval ρ).take K)
  | consumeFirstM K l _ _ ihp => intro ρ; dsimp only [mapOpQTagC, wireEval]; exact hCfm _ _ _ (fun x => ihp (.cons x ρ)) ((l.eval ρ).take K)
  | foldM K l z _ ihg => intro ρ; dsimp only [mapOpQTagC, wireEval]; exact hFold _ _ (fun x acc => ihg (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)

private theorem gsupp_pullReOpQAns_eq (A : AnsPred (reSampI (withOpQ I Emb tbl stbl) f)) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl))) α) :
    gsupp (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A) oa =
      gsupp (reSampI (withOpQ I Emb tbl stbl) f) A (simulateQ (bwdReOpQ f Emb tbl stbl) oa) := by
  let I₁ := reSampI (withOpQ I Emb tbl stbl) f; let I₂ := withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)
  induction oa using OracleComp.inductionOn with
  | pure _ => ext; simp [gsupp, OptionT.run_pure]
  | query_bind q _ ih =>
      rw [simulateQ_query_bind]; ext y; rw [mem_gsupp_bind_iff, mem_gsupp_bind_iff]
      refine exists_congr fun z => and_congr ?_ (by rw [ih z]; rfl)
      rcases q with u | ⟨g, x⟩
      · exact iff_of_true (mem_gsupp_coin (I := I₂) _ u z) (mem_gsupp_coin (I := I₁) A u z)
      · rcases g with g | (⟨s, h⟩ | g)
        · dsimp only [bwdReOpQ, pullReOpQAns]
          exact Iff.trans (mem_gsupp_wire_query_iff (I := I₂) (pullReOpQAns f Emb tbl stbl A) (Sum.inl g) x z)
            (mem_gsupp_wire_query_iff (I := I₁) A (Sum.inl g) x z).symm
        · dsimp only [bwdReOpQ, pullReOpQAns]
          exact Iff.trans (mem_gsupp_wire_query_iff (I := I₂) (pullReOpQAns f Emb tbl stbl A) (Sum.inr (Sum.inl ⟨s, h⟩)) x z)
            (mem_gsupp_wire_query_iff (I := I₁) A (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl_eq f stbl s).symm.trans h⟩)) x z).symm
        · dsimp only [bwdReOpQ, pullReOpQAns]
          exact Iff.trans (mem_gsupp_wire_query_iff (I := I₂) (pullReOpQAns f Emb tbl stbl A) (Sum.inr (Sum.inr g)) x z)
            (mem_gsupp_wire_query_iff (I := I₁) A (Sum.inr (Sum.inr g)) x z).symm

private theorem gsupp_mapOpQTagC_eq (A : AnsPred (reSampI (withOpQ I Emb tbl stbl) f)) {Γ : List (Ty S)} {t : Ty S}
    (d : Comp O (reSampI (withOpQ I Emb tbl stbl) f) Γ t) (ρ : Env Γ) :
    gsupp (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A) (wireEval (mapOpQTagC f Emb tbl stbl d) ρ) =
      gsupp (reSampI (withOpQ I Emb tbl stbl) f) A (wireEval d ρ) := by
  rw [gsupp_pullReOpQAns_eq, wireEval_mapOpQTagC]

private theorem compFitsW_mapOpQTagC_iff (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred (reSampI (withOpQ I Emb tbl stbl) f)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (d : Comp O (reSampI (withOpQ I Emb tbl stbl) f) Γ t) (ρ : Env Γ),
      compFitsW (I := reSampI (withOpQ I Emb tbl stbl) f) w enc A d ρ ↔
        compFitsW (I := withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) w enc (pullReOpQAns f Emb tbl stbl A) (mapOpQTagC f Emb tbl stbl d) ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ => Iff.rfl
  | _, _, .query g _, _ => by rcases g with _ | (⟨_, _⟩ | _) <;> exact Iff.rfl
  | _, _, .bind c k, ρ => by
      dsimp only [mapOpQTagC, compFitsW]; rw [gsupp_mapOpQTagC_eq f Emb tbl stbl A c ρ]
      exact and_congr (compFitsW_mapOpQTagC_iff w enc A c ρ) (forall_congr' fun x => imp_congr_right fun _ => and_congr_right fun _ => compFitsW_mapOpQTagC_iff w enc A k (.cons x ρ))
  | _, _, .ite _ c d, ρ => by
      dsimp only [mapOpQTagC, compFitsW]; refine and_congr_right fun _ => ?_
      split_ifs <;> [exact compFitsW_mapOpQTagC_iff w enc A c ρ; exact compFitsW_mapOpQTagC_iff w enc A d ρ]
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [mapOpQTagC, compFitsW]; refine and_congr_right fun _ => ?_
      cases e.eval ρ <;> [exact compFitsW_mapOpQTagC_iff w enc A n ρ; exact compFitsW_mapOpQTagC_iff w enc A s (.cons _ ρ)]
  | _, _, .caseSum e l r, ρ => by
      dsimp only [mapOpQTagC, compFitsW]; refine and_congr_right fun _ => ?_
      cases e.eval ρ <;> [exact compFitsW_mapOpQTagC_iff w enc A l (.cons _ ρ); exact compFitsW_mapOpQTagC_iff w enc A r (.cons _ ρ)]
  | _, _, .iter _ e body, ρ => by
      have hIt : ∀ k, gsupp (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A)
          (ReductionDsl.iterM (fun a => wireEval (mapOpQTagC f Emb tbl stbl body) (.cons a ρ)) k (e.eval ρ)) =
        gsupp (reSampI (withOpQ I Emb tbl stbl) f) A (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) := fun k => by
        simpa only [mapOpQTagC, wireEval] using gsupp_mapOpQTagC_eq f Emb tbl stbl A (.iter k e body) ρ
      dsimp only [mapOpQTagC, compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun _ => by
        rw [hIt k]; exact forall_congr' fun a => imp_congr_right fun _ => and_congr_right fun _ => compFitsW_mapOpQTagC_iff w enc A body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ => by
      dsimp only [mapOpQTagC, compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => compFitsW_mapOpQTagC_iff w enc A p (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, ρ => by
      dsimp only [mapOpQTagC, compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => and_congr_left fun _ => compFitsW_mapOpQTagC_iff w enc A p (.cons x ρ)
  | _, _, .foldM _ l z g, ρ => by
      have hFl : ∀ k, gsupp (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A)
          (ReductionDsl.foldML (fun x acc => wireEval (mapOpQTagC f Emb tbl stbl g) (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) =
        gsupp (reSampI (withOpQ I Emb tbl stbl) f) A (ReductionDsl.foldML (fun x acc => wireEval g (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) := fun k => by
        simpa only [mapOpQTagC, wireEval, Expr.eval, List.take_take, min_self] using gsupp_mapOpQTagC_eq f Emb tbl stbl A (.foldM k (.take (.nat k) l) z g) ρ
      dsimp only [mapOpQTagC, compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun _ =>
        forall_congr' fun x => imp_congr_right fun _ => by rw [hFl k]; exact forall_congr' fun acc => imp_congr_right fun _ => and_congr_right fun _ => compFitsW_mapOpQTagC_iff w enc A g (.cons x (.cons acc ρ))

private theorem compQFit_mapOpQTagC_iff (A : AnsPred (reSampI (withOpQ I Emb tbl stbl) f))
    (Q : ∀ g : (reSampI (withOpQ I Emb tbl stbl) f).Tag, ((reSampI (withOpQ I Emb tbl stbl) f).dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (d : Comp O (reSampI (withOpQ I Emb tbl stbl) f) Γ t) (ρ : Env Γ),
      compQFit (I := reSampI (withOpQ I Emb tbl stbl) f) A Q d ρ ↔
        compQFit (I := withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A) (pullReOpQQ f Emb tbl stbl Q) (mapOpQTagC f Emb tbl stbl d) ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ => Iff.rfl
  | _, _, .query g _, _ => by rcases g with _ | (⟨_, _⟩ | _) <;> exact Iff.rfl
  | _, _, .bind c k, ρ => by
      dsimp only [mapOpQTagC, compQFit]; rw [gsupp_mapOpQTagC_eq f Emb tbl stbl A c ρ]
      exact and_congr (compQFit_mapOpQTagC_iff A Q c ρ) (forall_congr' fun x => imp_congr_right fun _ => compQFit_mapOpQTagC_iff A Q k (.cons x ρ))
  | _, _, .ite _ c d, ρ => by dsimp only [mapOpQTagC, compQFit]; split_ifs <;> [exact compQFit_mapOpQTagC_iff A Q c ρ; exact compQFit_mapOpQTagC_iff A Q d ρ]
  | _, _, .caseOpt e n s, ρ => by dsimp only [mapOpQTagC, compQFit]; cases e.eval ρ <;> [exact compQFit_mapOpQTagC_iff A Q n ρ; exact compQFit_mapOpQTagC_iff A Q s (.cons _ ρ)]
  | _, _, .caseSum e l r, ρ => by dsimp only [mapOpQTagC, compQFit]; cases e.eval ρ <;> [exact compQFit_mapOpQTagC_iff A Q l (.cons _ ρ); exact compQFit_mapOpQTagC_iff A Q r (.cons _ ρ)]
  | _, _, .iter _ e body, ρ => by
      have hIt : ∀ k, gsupp (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A)
          (ReductionDsl.iterM (fun a => wireEval (mapOpQTagC f Emb tbl stbl body) (.cons a ρ)) k (e.eval ρ)) =
        gsupp (reSampI (withOpQ I Emb tbl stbl) f) A (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) := fun k => by
        simpa only [mapOpQTagC, wireEval] using gsupp_mapOpQTagC_eq f Emb tbl stbl A (.iter k e body) ρ
      dsimp only [mapOpQTagC, compQFit]
      exact forall_congr' fun k => imp_congr_right fun _ => by rw [hIt k]; exact forall_congr' fun a => imp_congr_right fun _ => compQFit_mapOpQTagC_iff A Q body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ | _, _, .consumeFirstM _ _ p _, ρ => by
      dsimp only [mapOpQTagC, compQFit]; exact forall_congr' fun x => imp_congr_right fun _ => compQFit_mapOpQTagC_iff A Q p (.cons x ρ)
  | _, _, .foldM _ l z g, ρ => by
      have hFl : ∀ k, gsupp (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A)
          (ReductionDsl.foldML (fun x acc => wireEval (mapOpQTagC f Emb tbl stbl g) (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) =
        gsupp (reSampI (withOpQ I Emb tbl stbl) f) A (ReductionDsl.foldML (fun x acc => wireEval g (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) := fun k => by
        simpa only [mapOpQTagC, wireEval, Expr.eval, List.take_take, min_self] using gsupp_mapOpQTagC_eq f Emb tbl stbl A (.foldM k (.take (.nat k) l) z g) ρ
      dsimp only [mapOpQTagC, compQFit]
      exact forall_congr' fun k => imp_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => by
        rw [hFl k]; exact forall_congr' fun acc => imp_congr_right fun _ => compQFit_mapOpQTagC_iff A Q g (.cons x (.cons acc ρ))

private theorem exactX_mapOpQTagC_eq (A : AnsPred (reSampI (withOpQ I Emb tbl stbl) f)) (E : ExtCode O) (EC : ExtCodeC O (reSampI (withOpQ I Emb tbl stbl) f)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (d : Comp O (reSampI (withOpQ I Emb tbl stbl) f) Γ t) (ρ : Env Γ),
      exactX (I := reSampI (withOpQ I Emb tbl stbl) f) A E EC d ρ =
        exactX (I := withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A) E (pullReOpQEC f Emb tbl stbl EC) (mapOpQTagC f Emb tbl stbl d) ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g _, _ => by rcases g with _ | (⟨_, _⟩ | _) <;> rfl
  | _, _, .bind c k, ρ => by
      dsimp only [mapOpQTagC, exactX]; rw [gsupp_mapOpQTagC_eq f Emb tbl stbl A c ρ, exactX_mapOpQTagC_eq A E EC c ρ]
      congr 1; congr 1; ext v; simp only [Set.mem_image]
      exact exists_congr fun x => and_congr_right fun _ => by rw [exactX_mapOpQTagC_eq A E EC k (.cons x ρ)]
  | _, _, .ite _ c d, ρ => by dsimp only [mapOpQTagC, exactX]; split_ifs <;> [rw [exactX_mapOpQTagC_eq A E EC c ρ]; rw [exactX_mapOpQTagC_eq A E EC d ρ]]
  | _, _, .caseOpt e n s, ρ => by dsimp only [mapOpQTagC, exactX]; cases e.eval ρ <;> simp only [Option.elim, exactX_mapOpQTagC_eq A E EC n ρ, exactX_mapOpQTagC_eq A E EC s (.cons _ ρ)]
  | _, _, .caseSum e l r, ρ => by dsimp only [mapOpQTagC, exactX]; cases e.eval ρ <;> simp only [Sum.elim, exactX_mapOpQTagC_eq A E EC l (.cons _ ρ), exactX_mapOpQTagC_eq A E EC r (.cons _ ρ)]
  | _, _, .iter _ e body, ρ => by
      have hIt : ∀ k, gsupp (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A)
          (ReductionDsl.iterM (fun a => wireEval (mapOpQTagC f Emb tbl stbl body) (.cons a ρ)) k (e.eval ρ)) =
        gsupp (reSampI (withOpQ I Emb tbl stbl) f) A (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) := fun k => by
        simpa only [mapOpQTagC, wireEval] using gsupp_mapOpQTagC_eq f Emb tbl stbl A (.iter k e body) ρ
      dsimp only [mapOpQTagC, exactX]; congr 2; congr 1; ext v
      exact exists_congr fun k => and_congr_right fun _ => by rw [hIt k]; exact exists_congr fun a => and_congr_right fun _ => by rw [exactX_mapOpQTagC_eq A E EC body (.cons a ρ)]
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ => by
      have hp : (fun x => exactX (I := reSampI (withOpQ I Emb tbl stbl) f) A E EC p (.cons x ρ)) =
          (fun x => exactX (I := withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A) E (pullReOpQEC f Emb tbl stbl EC) (mapOpQTagC f Emb tbl stbl p) (.cons x ρ)) :=
        funext fun x => exactX_mapOpQTagC_eq A E EC p (.cons x ρ)
      simp only [mapOpQTagC, exactX, hp]
  | _, _, .consumeFirstM _ _ p mk, ρ => by
      have hp : (fun x => exactX (I := reSampI (withOpQ I Emb tbl stbl) f) A E EC p (.cons x ρ) + exprExtra E mk (.cons x ρ)) =
          (fun x => exactX (I := withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A) E (pullReOpQEC f Emb tbl stbl EC) (mapOpQTagC f Emb tbl stbl p) (.cons x ρ) + exprExtra E mk (.cons x ρ)) :=
        funext fun x => by rw [exactX_mapOpQTagC_eq A E EC p (.cons x ρ)]
      simp only [mapOpQTagC, exactX, hp]
  | _, _, .foldM _ l z g, ρ => by
      have hFl : ∀ k, gsupp (withOpQ (reSampI I f) Emb tbl (reSampStbl f stbl)) (pullReOpQAns f Emb tbl stbl A)
          (ReductionDsl.foldML (fun x acc => wireEval (mapOpQTagC f Emb tbl stbl g) (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) =
        gsupp (reSampI (withOpQ I Emb tbl stbl) f) A (ReductionDsl.foldML (fun x acc => wireEval g (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) := fun k => by
        simpa only [mapOpQTagC, wireEval, Expr.eval, List.take_take, min_self] using gsupp_mapOpQTagC_eq f Emb tbl stbl A (.foldM k (.take (.nat k) l) z g) ρ
      dsimp only [mapOpQTagC, exactX]; congr 2; congr 1; ext v
      exact exists_congr fun k => and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => by
        rw [hFl k]; exact exists_congr fun acc => and_congr_right fun _ => by rw [exactX_mapOpQTagC_eq A E EC g (.cons x (.cons acc ρ))]

private theorem reSampC_opQ_renameM {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O (withOpQ I Emb tbl stbl) Γ t) :
    reSampC (I := withOpQ I Emb tbl stbl) f (c.renameM ξ) = (reSampC (I := withOpQ I Emb tbl stbl) f c).renameM ξ :=
  reSampC_renameM (I := withOpQ I Emb tbl stbl) f ξ c

end MapOpQTransfer

private theorem reSampC_liftE_eq {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (f : SampFn I) {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      mapOpQTagC f Emb tbl stbl (reSampC (I := withOpQ I Emb tbl stbl) f (liftE I Emb tbl stbl e)) =
        liftE (reSampI I f) Emb tbl (reSampStbl f stbl) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      dsimp only [liftE, guardQ]; split_ifs; rfl; simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b => by
      dsimp only [liftE, guardQ]; split_ifs; rfl
      simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f a, Comp.wk1, reSampC_opQ_renameM, mapOpQTagC_renameM, reSampC_liftE_eq I f b]
  | _, _, .letE a b => by dsimp only [liftE, guardQ]; split_ifs; rfl; simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f a, reSampC_liftE_eq I f b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b => by
      dsimp only [liftE, guardQ]; split_ifs; rfl
      simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f c, Comp.wk1, reSampC_opQ_renameM, mapOpQTagC_renameM, reSampC_liftE_eq I f a, reSampC_liftE_eq I f b]
  | _, _, .tset c a b => by
      dsimp only [liftE, guardQ]; split_ifs; rfl
      simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f c, Comp.wk1, Comp.wk2, reSampC_opQ_renameM, mapOpQTagC_renameM, reSampC_liftE_eq I f a, reSampC_liftE_eq I f b]
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p => by
      dsimp only [liftE, guardQ]; split_ifs; rfl
      simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f l, reSampC_opQ_renameM, mapOpQTagC_renameM, reSampC_liftE_eq I f p]
  | _, _, .foldrB _ l z g => by
      dsimp only [liftE, guardQ]; split_ifs; rfl
      simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f l, Comp.wk2, reSampC_opQ_renameM, mapOpQTagC_renameM, reSampC_liftE_eq I f z, reSampC_liftE_eq I f g]
  | _, _, .op _ a => by
      dsimp only [liftE, guardQ]; split_ifs
      · simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f a]; rfl
      · rfl
      · simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f a]

private theorem reSampC_liftC_eq {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (f : SampFn I) {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      mapOpQTagC f Emb tbl stbl (reSampC (I := withOpQ I Emb tbl stbl) f (liftC I Emb tbl stbl c)) =
        liftC (reSampI I f) Emb tbl (reSampStbl f stbl) (reSampC f c)
  | _, _, .ret e => reSampC_liftE_eq I f e
  | _, _, .bind c k => by simp only [liftC, reSampC, mapOpQTagC, reSampC_liftC_eq I f c, reSampC_liftC_eq I f k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftC, reSampC]; split_ifs
      · simp only [reSampC, mapOpQTagC, reSampC_liftC_eq I f c, reSampC_liftC_eq I f d]
      · simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f b, Comp.wk1, reSampC_opQ_renameM, mapOpQTagC_renameM, reSampC_liftC_eq I f c, reSampC_liftC_eq I f d]
  | _, _, .sample s e => by
      dsimp only [reSampC, liftC]
      have hqEq : @qFree S O ι' T' tbl _ ((reSampI I f).smp.sDom s) e = qFree tbl e := rfl
      rw [hqEq]; have hsEq := isSome_reSampStbl_eq f stbl s
      by_cases h1 : (stbl s).isSome = true
      · rw [dite_eq_left h1, dite_eq_left (hsEq.trans h1)]
        cases qFree tbl e
        · simp only [Bool.false_eq_true, ↓reduceIte, reSampC, mapOpQTagC, reSampC_liftE_eq I f e]; rfl
        · rfl
      · rw [dite_eq_right h1, dite_eq_right (by rw [hsEq]; exact h1)]
        cases qFree tbl e
        · simp only [Bool.false_eq_true, ↓reduceIte, reSampC, mapOpQTagC, reSampC_liftE_eq I f e]; rfl
        · rfl
  | _, _, .query g e => by
      dsimp only [reSampC, liftC]
      have hqEq : @qFree S O ι' T' tbl _ ((reSampI I f).dom g) e = qFree tbl e := rfl
      rw [hqEq]
      cases qFree tbl e
      · simp only [Bool.false_eq_true, ↓reduceIte, reSampC, mapOpQTagC, reSampC_liftE_eq I f e]; rfl
      · rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftC, reSampC]; split_ifs
      · simp only [reSampC, mapOpQTagC, reSampC_liftC_eq I f b]
      · simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f e, reSampC_opQ_renameM, mapOpQTagC_renameM, reSampC_liftC_eq I f b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftC, reSampC]; split_ifs
      · simp only [reSampC, mapOpQTagC, reSampC_liftC_eq I f p]
      · simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f l, reSampC_liftE_eq I f mk, reSampC_opQ_renameM, mapOpQTagC_renameM, reSampC_liftC_eq I f p]
  | _, _, .foldM _ l z g => by
      dsimp only [liftC, reSampC]; split_ifs
      · simp only [reSampC, mapOpQTagC, reSampC_liftC_eq I f g]
      · simp only [reSampC, mapOpQTagC, reSampC_liftE_eq I f l, reSampC_liftE_eq I f z, Comp.wk1, reSampC_opQ_renameM, mapOpQTagC_renameM, reSampC_liftC_eq I f g]

theorem liftSessReC_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (c.renameM ξ) =
      (liftSessReC C K Dh encPt encT decT lam I hw0 c).renameM ξ := by
  have hnoRen : ∀ {Γ' Δ' : List (Ty (atomicSig ℓ Pt))} (ξ' : ∀ ⦃u⦄, Var Γ' u → Var Δ' u)
      {t' : Ty (atomicSig ℓ Pt)}
      (x : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Γ' t'),
      noSamp isSamplePt (x.renameM ξ') = noSamp isSamplePt x := by
    intro Γ' Δ' ξ' t' x
    induction x generalizing Δ' <;> simp only [Comp.renameM, noSamp, *]
  have hDropCongr : ∀ {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Δ t}
      (_ : c₁ = c₂) (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true),
      dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) c₁ h₁ =
        dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) c₂ h₂ := by
    rintro _ _ rfl _ _; rfl
  dsimp only [liftSessReC]
  have hL := liftC_renameM_eq (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c ξ
  have hno' : noSamp isSamplePt
      ((liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c).renameM ξ) = true := by
    rw [hnoRen]; exact noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c
  have hDrop :
      dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (c.renameM ξ))
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (c.renameM ξ)) =
      (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c)
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c)).renameM ξ :=
    (hDropCongr hL _ hno').trans (dropSamplePtC_renameM_eq ξ _ _ hno')
  rw [hDrop, reSampC_renameM]


/-- Exact `wireEval` equality across `liftSessReC` between `elimDynComp` and `instDynComp`. -/
theorem wireEval_liftSessReC_elimDynComp_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) Γ t) (ρ : Env Γ) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL c))
        (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) =
      wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 (instDynComp SL idA idB c)) ρ := by
  intro SL
  let J_pt := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let f_at : SampFn (withAtomicSmp I) := extendAtomicSampFn f
  refine (wireEval_reSamp_dropSamplePtC_eq (J := J_pt)
      f _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (elimDynComp SL c))
      (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))).trans
    ((?_ :
      wireEval (reSampC
        (I := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (elimDynComp SL c)))
        (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) =
      wireEval (reSampC
        (I := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (instDynComp SL idA idB c)))
        ρ).trans
    (wireEval_reSamp_dropSamplePtC_eq (J := J_pt)
      f _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (instDynComp SL idA idB c))
      ρ).symm)
  rw [← wireEval_mapOpQTagC f_at (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I),
      ← wireEval_mapOpQTagC f_at (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I),
      reSampC_liftC_eq (withAtomicSmp I) f_at,
      reSampC_liftC_eq (withAtomicSmp I) f_at,
      reSampC_elimDynComp SL f_at c, reSampC_instDynComp SL f_at idA idB c]
  exact congrArg (simulateQ _) (wireEval_liftC_elimDynComp_eq
    (pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (withAtomicSmp I) f_at)
    (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
    (reSampStbl f_at (ptStbl ℓ Pt W I))
    (fun _ => rfl) idA idB (reSampC f_at c) ρ)


/-- `compFitsW` transfer across `liftSessReC` from `instDynComp` to `elimDynComp`. -/
theorem compFitsW_liftSessReC_elimDynComp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) Γ t) (ρ : Env Γ) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    compFitsW (I := J_re) w (aEnc ℓ Pt) A
      (liftSessReC C K Dh encPt encT decT lam I hw0 (instDynComp SL idA idB c)) ρ →
    compFitsW (I := J_re) w (aEnc ℓ Pt) A
      (liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL c))
      (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) := by
  intro SL J_re hInst
  let J_pt := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let f_at : SampFn (withAtomicSmp I) := extendAtomicSampFn f
  have hInst' : compFitsW
      (I := reSampI (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at)
      w (aEnc ℓ Pt) A
      (reSampC
        (I := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (instDynComp SL idA idB c))) ρ :=
    (compFitsW_reSamp_dropSamplePtC_iff (J := J_pt)
      f (aEnc ℓ Pt) A _
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (instDynComp SL idA idB c))
      ρ).mp hInst
  refine (compFitsW_reSamp_dropSamplePtC_iff (J := J_pt)
    f (aEnc ℓ Pt) A _
    (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (elimDynComp SL c))
    (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))).mpr ?_
  show compFitsW
    (I := reSampI (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at)
    w (aEnc ℓ Pt) A
    (reSampC
      (I := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (elimDynComp SL c))) (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))
  have hInst'' := (compFitsW_mapOpQTagC_iff (I := withAtomicSmp I) f_at
    (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt W I) w (aEnc ℓ Pt) A _ ρ).mp hInst'
  refine (compFitsW_mapOpQTagC_iff (I := withAtomicSmp I) f_at
    (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt W I) w (aEnc ℓ Pt) A _
    (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))).mpr ?_
  rw [reSampC_liftC_eq (withAtomicSmp I) f_at, reSampC_instDynComp SL f_at idA idB c] at hInst''
  rw [reSampC_liftC_eq (withAtomicSmp I) f_at, reSampC_elimDynComp SL f_at c]
  exact compFitsW_liftC_elimDynComp
    (pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam) hWin
    (reSampI (withAtomicSmp I) f_at)
    (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
    (reSampStbl f_at (ptStbl ℓ Pt W I))
    (fun _ => rfl) _ idA idB (reSampC f_at c) ρ hInst''


/-- `compQFit` equivalence across `liftSessReC` between `elimDynComp` and `instDynComp`. -/
theorem compQFit_liftSessReC_elimDynComp_iff {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Q : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) Γ t) (ρ : Env Γ) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    compQFit (I := J_re) A Q (liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL c))
        (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) ↔
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 (instDynComp SL idA idB c)) ρ := by
  intro SL J_re
  let J_pt := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let f_at : SampFn (withAtomicSmp I) := extendAtomicSampFn f
  refine (compQFit_reSamp_dropSamplePtC_iff (J := J_pt)
      f A Q _
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (elimDynComp SL c))
      (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))).trans
    (Iff.trans
      (?_ :
        compQFit
          (I := reSampI (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at) A Q
          (reSampC
            (I := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (elimDynComp SL c)))
          (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) ↔
        compQFit
          (I := reSampI (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at) A Q
          (reSampC
            (I := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
              (instDynComp SL idA idB c)))
          ρ)
      (compQFit_reSamp_dropSamplePtC_iff (J := J_pt)
        f A Q _
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (instDynComp SL idA idB c))
        ρ).symm)
  refine (compQFit_mapOpQTagC_iff (I := withAtomicSmp I) f_at
      (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt W I) A Q _
      (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))).trans
    (Iff.trans ?_
      (compQFit_mapOpQTagC_iff (I := withAtomicSmp I) f_at
        (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt W I) A Q _ ρ).symm)
  rw [reSampC_liftC_eq (withAtomicSmp I) f_at, reSampC_liftC_eq (withAtomicSmp I) f_at,
      reSampC_elimDynComp SL f_at c, reSampC_instDynComp SL f_at idA idB c]
  exact compQFit_liftC_elimDynComp_iff
    (pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (withAtomicSmp I) f_at)
    (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
    (reSampStbl f_at (ptStbl ℓ Pt W I))
    (fun _ => rfl) _ _ idA idB (reSampC f_at c) ρ


/-- Zero-overhead `exactX` transfer across `liftSessReC` when `noLIdsC c = true`. -/
theorem exactX_liftSessReC_elimDynComp_le_of_noLIds {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) A)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) Γ t) (hno : noLIdsC c = true) (ρ : Env Γ) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    exactX (I := J_re) A E EC (liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL c))
        (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) ≤
      exactX (I := J_re) A E EC
        (liftSessReC C K Dh encPt encT decT lam I hw0 (instDynComp SL idA idB c)) ρ := by
  intro SL J_re
  let J_pt := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let f_at : SampFn (withAtomicSmp I) := extendAtomicSampFn f
  let A_op : AnsPred (reSampI (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at) := A
  let EC_op : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at) :=
    extendAtomicExtCodeC (J := J_pt) f EC
  refine (exactX_reSamp_dropSamplePtC_eq (J := J_pt)
      f A E EC _
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (elimDynComp SL c))
      (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))).le.trans
    (le_trans
      (?_ :
        exactX
          (I := reSampI (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at) A_op E
          EC_op
          (reSampC
            (I := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (elimDynComp SL c)))
          (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) ≤
        exactX
          (I := reSampI (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at) A_op E
          EC_op
          (reSampC
            (I := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) f_at
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
              (instDynComp SL idA idB c)))
          ρ)
      (exactX_reSamp_dropSamplePtC_eq (J := J_pt)
        f A E EC _
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (instDynComp SL idA idB c))
        ρ).ge)
  refine (exactX_mapOpQTagC_eq (I := withAtomicSmp I) f_at
      (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt W I) A_op E EC_op _
      (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil))).le.trans
    (le_trans ?_
      (exactX_mapOpQTagC_eq (I := withAtomicSmp I) f_at
        (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt W I) A_op E EC_op _ ρ).ge)
  rw [reSampC_liftC_eq (withAtomicSmp I) f_at, reSampC_liftC_eq (withAtomicSmp I) f_at,
      reSampC_elimDynComp SL f_at c, reSampC_instDynComp SL f_at idA idB c]
  have hfin2 : GsuppFiniteAll
      (withOpQ (reSampI (withAtomicSmp I) f_at) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (reSampStbl f_at (ptStbl ℓ Pt W I)))
      (pullReOpQAns f_at (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) A_op) := fun {_} oa => by
    rw [gsupp_pullReOpQAns_eq]
    exact (gsupp_reSamp_withBase_eq_withAtomic f A _).symm ▸ hfin _
  have hle := exactX_liftC_elimDynComp_le
    (pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (withAtomicSmp I) f_at)
    (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
    (reSampStbl f_at (ptStbl ℓ Pt W I))
    (fun _ => rfl)
    (pullReOpQAns f_at (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) A_op)
    hfin2 E
    (pullReOpQEC f_at (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) EC_op)
    idA idB (reSampC f_at c) ρ
  have hmax0 : ElimDynTransferEval.maxLIdsC (reSampC f_at c) = 0 :=
    maxLIdsC_eq_zero_of_noLIds (reSampC f_at c) ((noLIdsC_reSampC f_at c).trans hno)
  rw [hmax0, Nat.mul_zero, Nat.add_zero] at hle
  exact hle


section SessReHelpers
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)

omit [BitCodec Pt] in
private theorem dropSamplePtC_congr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {x₁ x₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Γ t}
    (h : x₁ = x₂) (h₁ : noSamp isSamplePt x₁ = true) (h₂ : noSamp isSamplePt x₂ = true) :
    dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) x₁ h₁ =
      dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) x₂ h₂ := by subst h; rfl

private theorem liftSessReC_bind_local {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    (c₁ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t₁)
    (c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (t₁ :: Γ) t₂) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.bind c₁ c₂) =
      .bind (liftSessReC C K Dh encPt encT decT lam I hw0 c₁) (liftSessReC C K Dh encPt encT decT lam I hw0 c₂) := rfl

private theorem liftSessReC_ret_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = true) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.ret e) = .ret e := by
  dsimp only [liftSessReC]
  have h1 : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (.ret e) = .ret e := by
    cases e with
    | op _ _ => simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; simp [liftC, liftE, guardQ, qFree, hq.1, hq.2]
    | _ => simp [liftC, liftE, guardQ, hq]
  rw [dropSamplePtC_congr C K Dh encPt encT decT lam I h1 _ rfl]; rfl

private theorem liftSessReC_caseOpt_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = true)
    (c₁ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) t) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.caseOpt e c₁ c₂) =
      .caseOpt e (liftSessReC C K Dh encPt encT decT lam I hw0 c₁) (liftSessReC C K Dh encPt encT decT lam I hw0 c₂) := by
  dsimp only [liftSessReC]
  have h1 : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (.caseOpt e c₁ c₂) =
      .caseOpt e (liftC _ _ _ _ c₁) (liftC _ _ _ _ c₂) := by dsimp only [liftC]; rw [hq]; rfl
  rw [dropSamplePtC_congr C K Dh encPt encT decT lam I h1 _ (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I _ c₁, noSamplePt_liftC W I _ c₂⟩)]; rfl

private theorem liftSessReC_caseSum_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = true)
    (c₁ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) t)
    (c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (b :: Γ) t) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.caseSum e c₁ c₂) =
      .caseSum e (liftSessReC C K Dh encPt encT decT lam I hw0 c₁) (liftSessReC C K Dh encPt encT decT lam I hw0 c₂) := by
  dsimp only [liftSessReC]
  have h1 : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (.caseSum e c₁ c₂) =
      .caseSum e (liftC _ _ _ _ c₁) (liftC _ _ _ _ c₂) := by dsimp only [liftC]; rw [hq]; rfl
  rw [dropSamplePtC_congr C K Dh encPt encT decT lam I h1 _ (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I _ c₁, noSamplePt_liftC W I _ c₂⟩)]; rfl

end SessReHelpers

section ReSampLiftEq
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}

private theorem reSampR_liftSessBaseRed_init_eq (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) G Cd rIn aIn aOut out) :
    (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).init = liftSessReC C K Dh encPt encT decT lam I hw0 R.init := rfl
private theorem reSampR_liftSessBaseRed_handle_eq (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) G Cd rIn aIn aOut out) :
    (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).handle = liftSessReC C K Dh encPt encT decT lam I hw0 R.handle := rfl
private theorem reSampR_liftSessBaseRed_finish_eq (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) G Cd rIn aIn aOut out) :
    (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).finish = liftSessReC C K Dh encPt encT decT lam I hw0 R.finish := rfl

end ReSampLiftEq

/-- Full `wireEval` characterization of `liftSessReC … (elimDynRed SL R_ext).*` against
`liftSessReC … (instDynRed SL idA idB R_ext).*`. -/
theorem wireEval_liftSessReC_elimDynRed_phases {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey)
    (R_ext : CostedReduction
      (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) G Cd rIn aIn aOut out) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL R_ext
    let R_stat := instDynRed SL idA idB R_ext
    (∀ x : rIn.denote,
      wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.init)
          (Env.cons (t := dynInTy rIn) ((idA, idB), x) .nil) =
        (wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.init) (.cons x .nil)) >>=
          fun p => pure (p.1, (p.2, (idA, idB)))) ∧
    (∀ (s : R_ext.σ.denote) (qv : Cd.Q.denote),
      wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.handle)
          (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons qv .nil)) =
        (wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.handle)
          (.cons s (.cons qv .nil))) >>=
          fun p => pure (p.1, (p.2, (idA, idB)))) ∧
    (∀ (s : R_ext.σ.denote) (bv : aOut.denote),
      wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.finish)
          (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons bv .nil)) =
        wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.finish)
          (.cons s (.cons bv .nil))) := by
  intro SL R_dyn R_stat
  have hren2 : ∀ {x : rIn.denote} ⦃u⦄ (v : Var [rIn, IdsT ℓ Pt] u),
      (Env.cons x (Env.cons (t := IdsT ℓ Pt) (idA, idB) (Env.cons (t := dynInTy rIn) ((idA, idB), x) .nil))).get (ren2 v) =
      (appendEnv (.cons x .nil) (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v := by
    intro _ _ v; cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v
  have hren3 : ∀ {a : Ty (atomicSig ℓ Pt)} (s : R_ext.σ.denote) (x : a.denote) ⦃u⦄ (v : Var [R_ext.σ, a, IdsT ℓ Pt] u),
      (Env.cons s (.cons x (Env.cons (t := IdsT ℓ Pt) (idA, idB) (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons x .nil))))).get (ren3 v) =
      (appendEnv (.cons s (.cons x .nil)) (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v := by
    intro _ _ _ _ v; cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v
  refine ⟨fun x => ?_, fun s qv => ?_, fun s bv => ?_⟩
  · dsimp only [R_dyn, R_stat, elimDynRed, instDynRed]
    rw [liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_renameM]
    dsimp only [wireEval]; simp only [pure_bind, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ]
    change (wireEval ((liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.init)).renameM ren2) _ >>= fun p => pure (p.1, (p.2, (idA, idB)))) = _
    rw [wireEval_renameM_eq ren2 _ hren2, wireEval_liftSessReC_elimDynComp_eq]
  · dsimp only [R_dyn, R_stat, elimDynRed, instDynRed]
    rw [liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_renameM]
    dsimp only [wireEval]; simp only [pure_bind, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ]
    change (wireEval ((liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.handle)).renameM ren3) _ >>= fun p => pure (p.1, (p.2, (idA, idB)))) = _
    rw [wireEval_renameM_eq ren3 _ (hren3 s qv), wireEval_liftSessReC_elimDynComp_eq]
  · dsimp only [R_dyn, R_stat, elimDynRed, instDynRed]
    rw [liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_renameM]
    dsimp only [wireEval]; simp only [pure_bind, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ]
    change wireEval ((liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.finish)).renameM ren3) _ = _
    rw [wireEval_renameM_eq ren3 _ (hren3 s bv), wireEval_liftSessReC_elimDynComp_eq]

/-- Transfer `compFitsW`, `compQFit`, and `exactX` (`+ 0` under `noLIdsC`) across `elimDynRed`'s
three phases. -/
theorem elimDynRed_liftSessReC_runtime_transfer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) A)
    (Q : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (idA idB : IdentityKey)
    (R_ext : CostedReduction
      (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (hno : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL R_ext
    let R_stat := instDynRed SL idA idB R_ext
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (compFitsW (I := J_re) w (aEnc ℓ Pt) A
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.init) (.cons () .nil) →
      compFitsW (I := J_re) w (aEnc ℓ Pt) A
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.init)
        (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)) ∧
    (∀ s qv,
      ValFitsW w (aEnc ℓ Pt) R_ext.σ s →
      ValFitsW w (aEnc ℓ Pt) Cd.Q qv →
      compFitsW (I := J_re) w (aEnc ℓ Pt) A
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.handle) (.cons s (.cons qv .nil)) →
      compFitsW (I := J_re) w (aEnc ℓ Pt) A
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.handle)
        (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons qv .nil))) ∧
    (∀ s (b : Bool),
      ValFitsW w (aEnc ℓ Pt) R_ext.σ s →
      compFitsW (I := J_re) w (aEnc ℓ Pt) A
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.finish) (.cons s (.cons b .nil)) →
      compFitsW (I := J_re) w (aEnc ℓ Pt) A
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.finish)
        (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons b .nil))) ∧
    (compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.init)
        (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) ↔
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.init) (.cons () .nil)) ∧
    (∀ s qv,
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.handle)
        (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons qv .nil)) ↔
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.handle) (.cons s (.cons qv .nil))) ∧
    (∀ s (b : Bool),
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.finish)
        (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons b .nil)) ↔
      compQFit (I := J_re) A Q
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.finish) (.cons s (.cons b .nil))) ∧
    (exactX (I := J_re) A E EC
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.init)
        (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) ≤
      exactX (I := J_re) A E EC
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.init) (.cons () .nil)) ∧
    (∀ s qv,
      exactX (I := J_re) A E EC
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.handle)
        (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons qv .nil)) ≤
      exactX (I := J_re) A E EC
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.handle) (.cons s (.cons qv .nil))) ∧
    (∀ s (b : Bool),
      exactX (I := J_re) A E EC
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.finish)
        (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons b .nil)) ≤
      exactX (I := J_re) A E EC
        (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.finish) (.cons s (.cons b .nil))) := by
  intro SL R_dyn R_stat J_re
  have hids := valFitsW_idsT (ℓ := ℓ) (Pt := Pt) (w := w) (by have := hWin.1; omega) idA idB
  have hren2_init : ∀ ⦃u⦄ (v : Var [.unit, IdsT ℓ Pt] u),
      (Env.cons (t := .unit) () (Env.cons (t := IdsT ℓ Pt) (idA, idB)
        (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil))).get (ren2 v) =
      (appendEnv (Env.cons (t := .unit) () .nil) (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v :=
    fun _ v => by rcases v with _ | (_ | v) <;> first | rfl | exact nomatch v
  have hren3_pair : ∀ {a : Ty (atomicSig ℓ Pt)} (s : R_ext.σ.denote) (x : a.denote) ⦃u⦄
      (v : Var [R_ext.σ, a, IdsT ℓ Pt] u),
      (Env.cons s (.cons x (Env.cons (t := IdsT ℓ Pt) (idA, idB)
        (Env.cons (t := .prod R_ext.σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons x .nil))))).get (ren3 v) =
      (appendEnv (.cons s (.cons x .nil)) (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v :=
    fun _ _ _ v => by rcases v with _ | (_ | (_ | v)) <;> first | rfl | exact nomatch v
  have hUnfInit : liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.init =
      .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
        (.bind ((liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.init)).renameM ren2)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) := by
    dsimp only [R_dyn, elimDynRed]
    rw [liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_renameM]
  have hUnfStep : liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.handle =
      .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind ((liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.handle)).renameM ren3)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) := by
    dsimp only [R_dyn, elimDynRed]
    rw [liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_renameM]
  have hUnfFin : liftSessReC C K Dh encPt encT decT lam I hw0 R_dyn.finish =
      .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        ((liftSessReC C K Dh encPt encT decT lam I hw0 (elimDynComp SL R_ext.finish)).renameM ren3))) := by
    dsimp only [R_dyn, elimDynRed]
    rw [liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
      liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl, liftSessReC_renameM]
  have hFitsBindRet : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
      {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t}
      {k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re (t :: Γ) u} {ρ : Env Γ},
      exprFitsW w (aEnc ℓ Pt) e ρ → ValFitsW w (aEnc ℓ Pt) t (e.eval ρ) →
      compFitsW (I := J_re) w (aEnc ℓ Pt) A k (.cons (e.eval ρ) ρ) →
      compFitsW (I := J_re) w (aEnc ℓ Pt) A (.bind (.ret e) k) ρ :=
    fun he hv hk => ⟨he, fun _ h => by rw [eq_of_mem_gsupp_ret h]; exact ⟨hv, hk⟩⟩
  have hQFitBindRet : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
      {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t}
      {k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re (t :: Γ) u} {ρ : Env Γ},
      compQFit (I := J_re) A Q (.bind (.ret e) k) ρ ↔ compQFit (I := J_re) A Q k (.cons (e.eval ρ) ρ) :=
    fun {_ _ _ _ _ _} =>
      ⟨fun h => h.2 _ (mem_gsupp_pure_iff.2 rfl),
       fun hk => ⟨trivial, fun _ h => by rw [eq_of_mem_gsupp_ret h]; exact hk⟩⟩
  have hExBindRet : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
      (k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re (t :: Γ) u) (ρ : Env Γ),
      exprExtra E e ρ = 0 →
      exactX (I := J_re) A E EC (.bind (.ret e) k) ρ ≤ exactX (I := J_re) A E EC k (.cons (e.eval ρ) ρ) :=
    fun e k ρ he => by
      dsimp only [exactX]; rw [he, Nat.zero_add]
      refine nat_sSup_le ?_; rintro _ ⟨x, hx, rfl⟩; rw [eq_of_mem_gsupp_ret hx]
  have hExBindZeroTail : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re Γ t)
      (k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re (t :: Γ) u) (ρ : Env Γ),
      (∀ x, exactX (I := J_re) A E EC k (.cons x ρ) = 0) →
      exactX (I := J_re) A E EC (.bind c k) ρ ≤ exactX (I := J_re) A E EC c ρ :=
    fun c k ρ hk => by
      dsimp only [exactX]
      refine (Nat.add_le_add_left (nat_sSup_le ?_) _).trans (Nat.add_zero _).le
      rintro _ ⟨x, _, rfl⟩; exact Nat.le_of_eq (hk x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hSt
    rw [hUnfInit]
    have hDyn := compFitsW_liftSessReC_elimDynComp hWin C K Dh encPt encT decT lam I hw0 A idA idB R_ext.init (.cons () .nil) hSt
    refine hFitsBindRet trivial hids (hFitsBindRet trivial trivial
      ⟨(compFitsW_renameM_iff w (aEnc ℓ Pt) A ren2 _ hren2_init).2 hDyn, fun p hp => ?_⟩)
    simp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hp
    rw [wireEval_renameM_eq ren2 _ hren2_init, wireEval_liftSessReC_elimDynComp_eq] at hp
    exact ⟨compFitsW_val w (aEnc ℓ Pt) A _ (Env.cons (t := .unit) () .nil) (And.intro trivial trivial) hSt p hp, trivial, trivial, trivial⟩
  · intro s qv hs hq hSt
    rw [hUnfStep]
    have hDyn := compFitsW_liftSessReC_elimDynComp hWin C K Dh encPt encT decT lam I hw0 A idA idB R_ext.handle (.cons s (.cons qv .nil)) hSt
    refine hFitsBindRet trivial hids (hFitsBindRet trivial hq (hFitsBindRet trivial hs
      ⟨(compFitsW_renameM_iff w (aEnc ℓ Pt) A ren3 _ (hren3_pair s qv)).2 hDyn, fun p hp => ?_⟩))
    simp only [Expr.eval, Expr.v0, Expr.v2, Env.get] at hp
    rw [wireEval_renameM_eq ren3 _ (hren3_pair s qv), wireEval_liftSessReC_elimDynComp_eq] at hp
    exact ⟨compFitsW_val w (aEnc ℓ Pt) A _ (Env.cons s (Env.cons qv .nil)) (And.intro hs (And.intro hq trivial)) hSt p hp, trivial, trivial, trivial⟩
  · intro s b hs hSt
    rw [hUnfFin]
    have hDyn := compFitsW_liftSessReC_elimDynComp hWin C K Dh encPt encT decT lam I hw0 A idA idB R_ext.finish (.cons s (Env.cons (t := .bool) b .nil)) hSt
    refine hFitsBindRet trivial hids (hFitsBindRet trivial trivial (hFitsBindRet trivial hs ?_))
    simp only [Expr.eval, Expr.v0, Expr.v2, Env.get]
    exact (compFitsW_renameM_iff w (aEnc ℓ Pt) A ren3 _ (hren3_pair (a := .bool) s b)).2 hDyn
  · rw [hUnfInit, hQFitBindRet, hQFitBindRet]
    exact ⟨fun h => (compQFit_liftSessReC_elimDynComp_iff C K Dh encPt encT decT lam I hw0 A Q idA idB R_ext.init (.cons () .nil)).1
        ((compQFit_renameM_iff A Q ren2 _ hren2_init).1 h.1),
      fun hSt => ⟨(compQFit_renameM_iff A Q ren2 _ hren2_init).2
        ((compQFit_liftSessReC_elimDynComp_iff C K Dh encPt encT decT lam I hw0 A Q idA idB R_ext.init (.cons () .nil)).2 hSt),
        fun _ _ => trivial⟩⟩
  · intro s qv
    rw [hUnfStep, hQFitBindRet, hQFitBindRet, hQFitBindRet]
    exact ⟨fun h => (compQFit_liftSessReC_elimDynComp_iff C K Dh encPt encT decT lam I hw0 A Q idA idB R_ext.handle (.cons s (.cons qv .nil))).1
        ((compQFit_renameM_iff A Q ren3 _ (hren3_pair s qv)).1 h.1),
      fun hSt => ⟨(compQFit_renameM_iff A Q ren3 _ (hren3_pair s qv)).2
        ((compQFit_liftSessReC_elimDynComp_iff C K Dh encPt encT decT lam I hw0 A Q idA idB R_ext.handle (.cons s (.cons qv .nil))).2 hSt),
        fun _ _ => trivial⟩⟩
  · intro s b
    rw [hUnfFin, hQFitBindRet, hQFitBindRet, hQFitBindRet]
    exact (compQFit_renameM_iff A Q ren3 _ (hren3_pair (a := .bool) s b)).trans
      (compQFit_liftSessReC_elimDynComp_iff C K Dh encPt encT decT lam I hw0 A Q idA idB R_ext.finish (.cons s (Env.cons (t := .bool) b .nil)))
  · rw [hUnfInit]
    refine (hExBindRet _ _ _ rfl).trans ((hExBindRet _ _ _ rfl).trans ((hExBindZeroTail _ _ _ (fun _ => rfl)).trans ?_))
    simp only [Expr.eval, Expr.v0, Expr.v1, Env.get]
    rw [exactX_renameM_eq A E EC ren2 _ hren2_init]
    exact exactX_liftSessReC_elimDynComp_le_of_noLIds C K Dh encPt encT decT lam I hw0 A hfin E EC idA idB R_ext.init hno.1 (Env.cons (t := .unit) () .nil)
  · intro s qv
    rw [hUnfStep]
    refine (hExBindRet _ _ _ rfl).trans ((hExBindRet _ _ _ rfl).trans ((hExBindRet _ _ _ rfl).trans ((hExBindZeroTail _ _ _ (fun _ => rfl)).trans ?_)))
    simp only [Expr.eval, Expr.v0, Expr.v2, Env.get]
    rw [exactX_renameM_eq A E EC ren3 _ (hren3_pair s qv)]
    exact exactX_liftSessReC_elimDynComp_le_of_noLIds C K Dh encPt encT decT lam I hw0 A hfin E EC idA idB R_ext.handle hno.2.1 (.cons s (.cons qv .nil))
  · intro s b
    rw [hUnfFin]
    refine (hExBindRet _ _ _ rfl).trans ((hExBindRet _ _ _ rfl).trans ((hExBindRet _ _ _ rfl).trans ?_))
    simp only [Expr.eval, Expr.v0, Expr.v2, Env.get]
    rw [exactX_renameM_eq A E EC ren3 _ (hren3_pair (a := .bool) s b)]
    exact exactX_liftSessReC_elimDynComp_le_of_noLIds C K Dh encPt encT decT lam I hw0 A hfin E EC idA idB R_ext.finish hno.2.2 (.cons s (Env.cons (t := .bool) b .nil))

end LiftSessReTransfer

/-! ## §3. `dynSessPhaseCodec_natHoles_tight`, `Extra`-Parameterized `NatCodecHolesRB`, & `WireQDom` -/

section DynCodecAndNatHoles

/-- All 6 codec obligations of `NatCodecHolesRB` for `dynSessPhaseCodecCode` on `dynInTy .unit`
(`w + 2 ^ 19 ≤ tD`, `4 + leftTagTD65 (smQTagLay ℓ Pt) w qCap ≤ tD`, `142 ≤ tS`). -/
theorem dynSessPhaseCodec_natHoles_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} (hw64 : 64 ≤ w) (M : RAMMacros)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (dIn x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
    (FB HB dst xI xS xF Δ qFuel qCap tD tS : ℕ)
    (htDi : w + 2 ^ 19 ≤ tD)
    (htDq : 4 + Computational.Proofs.WordRAM.Session.OuterDFSimBridge.leftTagTD65
      (Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase.smQTagLay ℓ Pt) w qCap ≤ tD)
    (htSb : 142 ≤ tS)
    (ws : TransducerWireSpec (SessG ℓ) (wireSpec I) T
      ((IdentityKey × IdentityKey) × Unit) Unit Bool Bool)
    (hwsIn : ws.cIn = nativeWire dIn)
    (_hwsAIn : ws.cAIn = nativeWire ())
    (hwsAOut : ws.cAOut = nativeWire false)
    (hwsOut : ws.cOut = nativeWire false)
    (hwsGame : ws.game = gameOf (SessG ℓ))
    (hlI : (compileComp w E EC R.init [1] dst
      (1 + (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w (by omega) FB tD tS).desLen
        (dynInTy .unit) + 5)).length = compLen E EC R.init)
    (hlS : (compileComp w E EC R.handle [0, 1] dst
      ((dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w (by omega) FB tD tS).desLen
        (e2eSessionCodec ℓ Pt).Q + 5)).length = compLen E EC R.handle)
    (hlF : (compileComp w E EC R.finish [0, 1] dst
      ((dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w (by omega) FB tD tS).desLen .bool + 5)).length =
      compLen E EC R.finish)
    (hFB : FB + 1 < HB)
    (hHB512 : 1 + wordsFor w 512 ≤ HB)
    (hHBq : 1 + wordsFor w qCap ≤ HB)
    (hfQ : Fits w (qCap + 4)) :
    let hw0 : 0 < w := by omega
    let cc := dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 FB tD tS
    let rc := nativeRC E EC R cc FB HB dst xI xS xF
    let Q_in : (SessG ℓ).Domain → Prop := fun q => (BitCodec.encode q).length ≤ qCap
    (∃ InD : List Bool → (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote → Prop,
      DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.init R.init) 1 (cc.desLen (dynInTy .unit)) HB cc.tD
        (dynInTy .unit) InD ∧
      InD (ws.cIn.encode x) x ∧ InOK w HB (ws.cIn.encode x)) ∧
    (∃ InD : List Bool → (e2eSessionCodec ℓ Pt).Q.denote → Prop,
      DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.step R.handle) 0 (cc.desLen (e2eSessionCodec ℓ Pt).Q)
        HB cc.tD (e2eSessionCodec ℓ Pt).Q InD ∧
      ∀ q, Q_in q → InD (ws.game.encQ q) ((e2eSessionCodec ℓ Pt).qenc q) ∧
        InOK w HB (ws.game.encQ q)) ∧
    (∃ InD : List Bool → Bool → Prop,
      DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.fin R.finish) 0 (cc.desLen .bool) HB cc.tD .bool InD ∧
      ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)) ∧
    (∃ Out : List Bool → Unit → Prop,
      SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.init R.init)
        (1 + cc.desLen (dynInTy .unit) + 5 + compLen E EC R.init + 7 + 2) (cc.serLen .unit) HB
        (Hmax HB Δ qFuel) cc.tS .unit (fun _ => True) (fun _ => True) Out ∧
      ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r) ∧
    (∀ (q : (SessG ℓ).Domain),
      ∃ Out : List Bool → (e2eSessionCodec ℓ Pt).R.denote → Prop,
        SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt)
          (compilePhase w E EC rc.step R.handle)
          (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5 + compLen E EC R.handle + 7 + 2)
          (cc.serLen (e2eSessionCodec ℓ Pt).R) HB (Hmax HB Δ qFuel) cc.tS
          (e2eSessionCodec ℓ Pt).R (smRTFitsTS ℓ Pt tS q)
          (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
            (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1)))
          Out ∧
        ∀ bs v, Out bs v → ws.game.decR q bs = (e2eSessionCodec ℓ Pt).rdec q v) ∧
    (∃ (P_out : Bool → Prop) (Out : List Bool → Bool → Prop),
      (∀ v, P_out v) ∧
      SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.fin R.finish)
        (cc.desLen .bool + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen .bool) HB
        (Hmax HB Δ qFuel) cc.tS .bool P_out (fun _ => True) Out ∧
      ∀ bs v, Out bs v → ws.cOut.decodeOut bs = v) := by
  dsimp only
  set hw0 : 0 < w := by omega
  set cc := dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 FB tD tS
  set rc := nativeRC E EC R cc FB HB dst xI xS xF
  have hwf1 : wordsFor w 1 = 1 := by
    simp [wordsFor, show w ≠ 0 by omega, show 1 + w - 1 = w by omega, Nat.div_self hw0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun bs v => bs = BitCodec.encode v,
      phaseDesCode_dynInUnit_desOK hw0 hw64 hPt M _ 1 HB tD htDi
        (blockAt_initN_des w E EC R cc FB HB dst xI xS xF),
      by rw [hwsIn]; rfl, ?_⟩
    rw [hwsIn]
    rcases x with ⟨⟨idA, idB⟩, ⟨⟩⟩
    have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
      rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]; rfl
    have hencEq : (nativeWire dIn).encode ((idA, idB), ()) =
        BitCodec.encode ((idA, idB), ()) := rfl
    refine ⟨lt_of_lt_of_le (by rw [hencEq, hlen]; decide : _ < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw64), ?_⟩
    show (packBits w (BitCodec.encode ((idA, idB), ()))).length + 1 ≤ HB
    rw [packBits_length hw0, hlen]
    omega
  · refine ⟨fun bs v => ∃ q : (SessG ℓ).Domain,
        bs = BitCodec.encode q ∧ v = smQenc (ℓ := ℓ) (Pt := Pt) q ∧
        (BitCodec.encode q).length ≤ qCap,
      smQT_phaseDesOK_tight (by omega) hPt M _ 0 HB tD
        (fun bs v => ∃ q : (SessG ℓ).Domain,
          bs = BitCodec.encode q ∧ v = smQenc (ℓ := ℓ) (Pt := Pt) q ∧
          (BitCodec.encode q).length ≤ qCap)
        (fun bs v ⟨q, hbs, hv, hle⟩ => ⟨q, hbs, hv,
          fits_mono (show bs.length + 4 ≤ qCap + 4 by rw [hbs]; omega) hfQ, by
            have hmono : Computational.Proofs.WordRAM.Session.OuterDFSimBridge.leftTagTD65
                (Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase.smQTagLay ℓ Pt)
                w bs.length ≤
              Computational.Proofs.WordRAM.Session.OuterDFSimBridge.leftTagTD65
                (Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase.smQTagLay ℓ Pt)
                w qCap := by
              unfold Computational.Proofs.WordRAM.Session.OuterDFSimBridge.leftTagTD65
              rw [hbs]; omega
            omega⟩)
        (show _ ≤ tD by omega) (blockAt_stepN_des w E EC R cc FB HB dst xI xS xF),
      fun q hq => ⟨⟨q, by rw [hwsGame]; rfl, rfl, hq⟩, ?_⟩⟩
    rw [hwsGame]
    have hle : wordsFor w (BitCodec.encode q).length ≤ wordsFor w qCap := by
      unfold wordsFor
      simp only [show w ≠ 0 by omega, ↓reduceIte]
      exact Nat.div_le_div_right (by omega)
    refine ⟨fits_mono (show (BitCodec.encode q).length ≤ qCap + 4 by omega) hfQ, ?_⟩
    show (packBits w (BitCodec.encode q)).length + 1 ≤ HB
    rw [packBits_length hw0]; omega
  · refine ⟨fun bs b => bs = [b],
      boolPhaseDesOK hw0 hPt M _ 0 HB tD (show _ ≤ tD by omega)
        (blockAt_finN_des w E EC R cc FB HB dst xI xS xF),
      fun b => ⟨by rw [hwsAOut]; rfl, ?_⟩⟩
    rw [hwsAOut]
    refine ⟨Nat.one_lt_two_pow (by omega), ?_⟩
    show (packBits w [b]).length + 1 ≤ HB
    rw [packBits_length hw0, List.length_singleton, hwf1]; omega
  · refine ⟨fun bs _ => bs = [],
      unitPhaseSerNatOKP hw0 (show _ ≤ tS by omega)
        (blockAt_initN_ser w E EC R cc FB HB dst xI xS xF hlI),
      fun _ _ _ => rfl⟩
  · intro q
    refine ⟨fun bs v => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
        ((e2eSessionCodec ℓ Pt).rdec q v),
      smRT_serNatOKP (by omega) FB _ HB (Hmax HB Δ qFuel) tS hFB q
        (blockAt_stepN_ser w E EC R cc FB HB dst xI xS xF hlS),
      fun bs v hbs => by rw [hbs, hwsGame]; exact smRT_decR q v⟩
  · refine ⟨fun _ => True, fun bs b => bs = [b], fun _ => trivial,
      boolPhaseSerNatOKP hw0 htSb
        (blockAt_finN_ser w E EC R cc FB HB dst xI xS xF hlF),
      fun bs b hbs => by
        rw [hbs, hwsOut]
        exact (nativeWire_decodeOut_encode lawfulBitCodec_bool false b).1⟩


private theorem lay_room_dyn_le (fb req sz : ℕ) (hReq : req ≤ 1024 * sz) (hSz : sz ≤ 2 ^ 25 + 25) : fb + 4 + req ≤ fb + 2 ^ 36 := by
  have := hReq.trans (Nat.mul_le_mul_left 1024 hSz); omega

private theorem delta_init_dyn_le (td c c0 ℓ n q : ℕ) (hc : c ≤ 20 * c0) (hc0 : c0 ≤ 2 ^ 28 * (q + 2) + 25) :
    td + (35 * c + outerSessXI ℓ) ≤ td + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q := by
  dsimp only [outerSessXI, outerSessXS]
  have := Nat.mul_le_mul_left 35 (hc.trans (Nat.mul_le_mul_left 20 hc0)); omega

private theorem delta_fin_dyn_le (td c c0 ℓ n q : ℕ) (hc : c ≤ 20 * c0) (hc0 : c0 ≤ 2 ^ 28 * (q + 2) + 25) :
    td + (35 * c + outerSessXF) ≤ td + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q := by
  dsimp only [outerSessXF, outerSessXS]
  have := Nat.mul_le_mul_left 35 (hc.trans (Nat.mul_le_mul_left 20 hc0)); omega

section OuterSessPremisesExtra

attribute [local irreducible] liftSessReC gsupp

/-- Generic `OuterSimPkg` → **`InvN`-free (`Reach`-only) runtime premises** for
`dynOuterSess_f8_phases_closed` / `dynOuterSess_df_phases_closed`, parameterized by an arbitrary
state invariant `Extra : R_ext.σ.denote → Prop` preserved by static `init` and `handle`. -/
theorem dynOuterSimPkg_to_outerSessPremises_extra {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqcR : QueryR 32
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        qc))
    (idA idB : IdentityKey)
    (R_ext : CostedReduction
      (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (hno : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (pkg : OuterSimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q
      Ans qc (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
      (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext))
    (Extra : R_ext.σ.denote → Prop)
    (hExtraInit :
      let hw0 := pos_of_ramWordWindow hWin
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      let R_stat_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext))
      ∀ v ∈ gsupp J_re Ans (wireEval R_stat_re.init (.cons () .nil)), Extra v.2)
    (hExtraStep :
      let hw0 := pos_of_ramWordWindow hWin
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      let R_stat_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext))
      ∀ k s, k < q → pkg.Reach (k + 1) s → Extra s → ∀ t, Q_sess ℓ n t →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_stat_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          Extra v.2) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL R_ext
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI J f
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_dyn)
    let Reach_dyn : ℕ → R_dyn_re.σ.denote → Prop :=
      fun k s => s.2 = (idA, idB) ∧ pkg.Reach k s.1 ∧ Extra s.1
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_dyn_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_dyn_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_dyn_re.finish) ∧
    (35 * R_dyn_re.init.cost + outerSessXI ℓ ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) ∧
    (35 * R_dyn_re.handle.cost ≤ 2 ^ 40 * (q + 2)) ∧
    (35 * R_dyn_re.finish.cost + outerSessXF ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) ∧
    (∃ XI, CompXB Ans E_spqr EC_re R_dyn_re.init XI ∧
      XI (.cons ((idA, idB), ()) .nil) ≤ outerSessXI ℓ) ∧
    (∃ XS, CompXB Ans E_spqr EC_re R_dyn_re.handle XS ∧
      ∀ k t s, k < q → Q_sess ℓ n t → Reach_dyn (k + 1) s →
        XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ outerSessXS ℓ n q) ∧
    (∃ XF, CompXB Ans E_spqr EC_re R_dyn_re.finish XF ∧
      ∀ k s (b : Bool), k ≤ q → Reach_dyn k s →
        XF (.cons s (Env.cons (t := .bool) b .nil)) ≤ outerSessXF) ∧
    (∀ v ∈ gsupp J_re Ans (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil)),
      Reach_dyn q v.2) ∧
    (∀ k t s, k < q → Q_sess ℓ n t → Reach_dyn (k + 1) s →
      ∀ v ∈ gsupp J_re Ans
        (wireEval R_dyn_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        smRTFitsTS ℓ Pt (outerSessTS ℓ) t v.1 ∧ Reach_dyn k v.2) ∧
    compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.init (.cons ((idA, idB), ()) .nil) ∧
    (∀ k t s, k < q → Q_sess ℓ n t → Reach_dyn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.handle
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ k s (b : Bool), k ≤ q → Reach_dyn k s →
      compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.finish (.cons s (Env.cons (t := .bool) b .nil))) := by
  intro hw0 SL R_dyn J f J_re E_spqr EC_re R_dyn_re Reach_dyn
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨hsI_dyn, hsS_dyn, hsF_dyn, hcI_dyn, hcS_dyn, hcF_dyn⟩ :=
    elimDynRed_phases_size_cost_le_of_noLIds idA idB R_ext hno
  change R_dyn.init.size ≤ (instDynRed SL idA idB R_ext).init.size + 25 at hsI_dyn
  change R_dyn.handle.size ≤ (instDynRed SL idA idB R_ext).handle.size + 25 at hsS_dyn
  change R_dyn.finish.size ≤ (instDynRed SL idA idB R_ext).finish.size + 25 at hsF_dyn
  change R_dyn.init.cost ≤ (instDynRed SL idA idB R_ext).init.cost + 25 at hcI_dyn
  change R_dyn.handle.cost ≤ (instDynRed SL idA idB R_ext).handle.cost + 25 at hcS_dyn
  change R_dyn.finish.cost ≤ (instDynRed SL idA idB R_ext).finish.cost + 25 at hcF_dyn
  have hSzStat :
      (instDynRed SL idA idB R_ext).init.size +
        (instDynRed SL idA idB R_ext).handle.size +
        (instDynRed SL idA idB R_ext).finish.size ≤ 2 ^ 25 := pkg.sizeBound
  obtain ⟨hcI_stat, hcS_stat, hcF_stat⟩ := pkg.costBound
  let R_stat := instDynRed SL idA idB R_ext
  have hReqI := sessSpqr_liftSessReC_compReq_le_size (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 qc hqcR R_dyn.init
  have hReqS := sessSpqr_liftSessReC_compReq_le_size (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 qc hqcR R_dyn.handle
  have hReqF := sessSpqr_liftSessReC_compReq_le_size (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 qc hqcR R_dyn.finish
  have hHBpos : 0 < outerHB ℓ n :=
    Nat.lt_of_lt_of_le (by norm_num : 0 < 2 ^ 36) (Nat.le_add_left (2 ^ 36) (outerFB ℓ n))
  have hLayI : LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_dyn_re.init) := by
    dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_init_eq R_dyn]
    exact ⟨by decide, hHBpos, lay_room_dyn_le (outerFB ℓ n) _ R_dyn.init.size hReqI (by omega)⟩
  have hLayS : LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst
      (compReq E_spqr EC_re R_dyn_re.handle) := by
    dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_handle_eq R_dyn]
    exact ⟨by decide, hHBpos, lay_room_dyn_le (outerFB ℓ n) _ R_dyn.handle.size hReqS (by omega)⟩
  have hLayF : LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst
      (compReq E_spqr EC_re R_dyn_re.finish) := by
    dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_finish_eq R_dyn]
    exact ⟨by decide, hHBpos, lay_room_dyn_le (outerFB ℓ n) _ R_dyn.finish.size hReqF (by omega)⟩
  have hcI : R_dyn_re.init.cost ≤ 20 * R_dyn.init.cost := by
    dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_init_eq R_dyn]
    exact liftSessReC_cost_le C K Dh encPt encT decT lam I hw0 R_dyn.init
  have hcS : R_dyn_re.handle.cost ≤ 20 * R_dyn.handle.cost := by
    dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_handle_eq R_dyn]
    exact liftSessReC_cost_le C K Dh encPt encT decT lam I hw0 R_dyn.handle
  have hcF : R_dyn_re.finish.cost ≤ 20 * R_dyn.finish.cost := by
    dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_finish_eq R_dyn]
    exact liftSessReC_cost_le C K Dh encPt encT decT lam I hw0 R_dyn.finish
  have hcI0 : R_dyn.init.cost ≤ 2 ^ 28 * (q + 2) + 25 :=
    hcI_dyn.trans (Nat.add_le_add_right hcI_stat 25)
  have hcS0 : R_dyn.handle.cost ≤ 2 ^ 28 * (q + 2) + 25 :=
    hcS_dyn.trans (Nat.add_le_add_right hcS_stat 25)
  have hcF0 : R_dyn.finish.cost ≤ 2 ^ 28 * (q + 2) + 25 :=
    hcF_dyn.trans (Nat.add_le_add_right hcF_stat 25)
  have hCostI : 35 * R_dyn_re.init.cost + outerSessXI ℓ ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q := by
    have h0 := delta_init_dyn_le 0 _ _ ℓ n q hcI hcI0
    simpa only [Nat.zero_add] using h0
  have hCostS : 35 * R_dyn_re.handle.cost ≤ 2 ^ 40 * (q + 2) := by
    have hm := Nat.mul_le_mul_left 35 (hcS.trans (Nat.mul_le_mul_left 20 hcS0))
    have hc1 : 35 * 20 * (2 ^ 28 : ℕ) + 35 * 20 * 25 ≤ 2 ^ 40 := by norm_num
    have hq1 : 1 ≤ q + 2 := by omega
    nlinarith
  have hCostF : 35 * R_dyn_re.finish.cost + outerSessXF ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q := by
    have h0 := delta_fin_dyn_le 0 _ _ ℓ n q hcF hcF0
    simpa only [Nat.zero_add] using h0
  obtain ⟨hWE_init, hWE_step, _⟩ := wireEval_liftSessReC_elimDynRed_phases
    C K Dh encPt encT decT lam I hw0 idA idB R_ext
  obtain ⟨hFitI, hFitS, hFitF, _, _, _, hExI, hExS, hExF⟩ :=
    elimDynRed_liftSessReC_runtime_transfer hWin C K Dh encPt encT decT lam I hw0 Ans hfin
      (fun _ _ => True) E_spqr EC_re idA idB R_ext hno
  obtain ⟨XI_st, hXI_st, hbI_st⟩ := pkg.xInit
  obtain ⟨XS_st, hXS_st, hbS_st⟩ := pkg.xStep
  obtain ⟨XF_st, hXF_st, hbF_st⟩ := pkg.xFin
  rw [reSampR_liftSessBaseRed_init_eq R_stat] at hXI_st
  rw [reSampR_liftSessBaseRed_handle_eq R_stat] at hXS_st
  rw [reSampR_liftSessBaseRed_finish_eq R_stat] at hXF_st
  have hXB_I : CompXB Ans E_spqr EC_re R_dyn_re.init (exactX Ans E_spqr EC_re R_dyn_re.init) :=
    compXB_exactX Ans E_spqr EC_re hfin R_dyn_re.init
  have hXB_S : CompXB Ans E_spqr EC_re R_dyn_re.handle (exactX Ans E_spqr EC_re R_dyn_re.handle) :=
    compXB_exactX Ans E_spqr EC_re hfin R_dyn_re.handle
  have hXB_F : CompXB Ans E_spqr EC_re R_dyn_re.finish (exactX Ans E_spqr EC_re R_dyn_re.finish) :=
    compXB_exactX Ans E_spqr EC_re hfin R_dyn_re.finish
  refine ⟨hLayI, hLayS, hLayF, hCostI, hCostS, hCostF,
    ⟨exactX Ans E_spqr EC_re R_dyn_re.init, hXB_I, by
      dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_init_eq R_dyn]
      exact hExI.trans ((exactX_le_of_compXB hXI_st (.cons () .nil)).trans hbI_st)⟩,
    ⟨exactX Ans E_spqr EC_re R_dyn_re.handle, hXB_S,
      fun k t st0 hk ht hRd => by
        rcases st0 with ⟨s, ids⟩
        rcases hRd with ⟨hids, hR, _⟩
        cases hids
        dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_handle_eq R_dyn]
        exact (hExS s ((e2eSessionCodec ℓ Pt).qenc t)).trans
          ((exactX_le_of_compXB hXS_st
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))).trans
            (hbS_st k t s hk ht hR (pkg.reachVal (k + 1) s (Nat.succ_le_of_lt hk) hR)
              (pkg.qinVal t ht)))⟩,
    ⟨exactX Ans E_spqr EC_re R_dyn_re.finish, hXB_F,
      fun k st0 b hk hRd => by
        rcases st0 with ⟨s, ids⟩
        rcases hRd with ⟨hids, hR, _⟩
        cases hids
        dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_finish_eq R_dyn]
        exact (hExF s b).trans
          ((exactX_le_of_compXB hXF_st (.cons s (Env.cons (t := .bool) b .nil))).trans
            (hbF_st k s b hk hR (pkg.reachVal k s hk hR)))⟩,
    fun v hv => by
      have hWEEq : wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil) =
          ((wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.init) (.cons () .nil)) >>=
            fun p => pure (p.1, (p.2, (idA, idB)))) :=
        (congrArg (fun c => wireEval c _) (reSampR_liftSessBaseRed_init_eq R_dyn)).trans
          (hWE_init ())
      obtain ⟨p, hp, hv_eq⟩ :=
        mem_gsupp_bind_iff.mp ((congrArg (fun m => v ∈ gsupp J_re Ans m) hWEEq).mp hv)
      cases mem_gsupp_pure_iff.mp hv_eq
      have hp_st : p ∈ gsupp J_re Ans
          (wireEval (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_stat)).init
            (.cons () .nil)) :=
        (congrArg (fun c => p ∈ gsupp J_re Ans (wireEval c _))
          (reSampR_liftSessBaseRed_init_eq R_stat)).mpr hp
      exact ⟨rfl, pkg.reachInit p hp_st, hExtraInit p hp_st⟩,
    fun k t st0 hk ht hRd v hv => by
      rcases st0 with ⟨s, ids⟩
      rcases hRd with ⟨hids, hR, hEx⟩
      cases hids
      have hWEEq : wireEval R_dyn_re.handle
            (.cons (s, (idA, idB)) (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) =
          ((wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.handle)
              (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) >>=
            fun p => pure (p.1, (p.2, (idA, idB)))) :=
        (congrArg (fun c => wireEval c _) (reSampR_liftSessBaseRed_handle_eq R_dyn)).trans
          (hWE_step s ((e2eSessionCodec ℓ Pt).qenc t))
      obtain ⟨p, hp, hv_eq⟩ :=
        mem_gsupp_bind_iff.mp ((congrArg (fun m => v ∈ gsupp J_re Ans m) hWEEq).mp hv)
      cases mem_gsupp_pure_iff.mp hv_eq
      have hp_st : p ∈ gsupp J_re Ans
          (wireEval (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_stat)).handle
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) :=
        (congrArg (fun c => p ∈ gsupp J_re Ans (wireEval c _))
          (reSampR_liftSessBaseRed_handle_eq R_stat)).mpr hp
      exact ⟨pkg.outFitsTS k t s hk ht hR
          (pkg.reachVal (k + 1) s (Nat.succ_le_of_lt hk) hR) (pkg.qinVal t ht) p hp_st,
        rfl, pkg.reachStep k s hk hR t ht p hp_st, hExtraStep k s hk hR hEx t ht p hp_st⟩,
    by
      dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_init_eq R_dyn]
      refine hFitI ?_
      rw [← reSampR_liftSessBaseRed_init_eq (W := W) (w := w) (hw0 := hw0) R_stat]
      exact pkg.fitsInit,
    fun k t st0 hk ht hRd => by
      rcases st0 with ⟨s, ids⟩
      rcases hRd with ⟨hids, hR, _⟩
      cases hids
      dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_handle_eq R_dyn]
      refine hFitS s ((e2eSessionCodec ℓ Pt).qenc t)
        (pkg.reachVal (k + 1) s (Nat.succ_le_of_lt hk) hR) (pkg.qinVal t ht) ?_
      rw [← reSampR_liftSessBaseRed_handle_eq (W := W) (w := w) (hw0 := hw0) R_stat]
      exact pkg.fitsStep k t s hk ht hR
        (pkg.reachVal (k + 1) s (Nat.succ_le_of_lt hk) hR) (pkg.qinVal t ht),
    fun k st0 b hk hRd => by
      rcases st0 with ⟨s, ids⟩
      rcases hRd with ⟨hids, hR, _⟩
      cases hids
      dsimp only [R_dyn_re]; rw [reSampR_liftSessBaseRed_finish_eq R_dyn]
      refine hFitF s b (pkg.reachVal k s hk hR) ?_
      rw [← reSampR_liftSessBaseRed_finish_eq (W := W) (w := w) (hw0 := hw0) R_stat]
      exact pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)⟩

/-- Generic `OuterSimPkg → NatCodecHolesRB` transfer across `elimDynRed` + `dynSessPhaseCodecCode`,
parameterized by an arbitrary state invariant `Extra : R_ext.σ.denote → Prop` preserved by static
`init` and `handle`. -/
theorem dynOuterSimPkg_to_natCodecHolesRB_extra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqcR : QueryR 32
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        qc))
    (hqcOK :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @Computational.Proofs.WordRAM.Compile.CompCompileOn.QueryCodeOKOn _
        (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
        BR.domCodec BR.pairCodec w RAMMacros.none (aEnc ℓ Pt) Ans 35 (fun _ => True)
        (reSampQC f qc))
    (idA idB : IdentityKey)
    (R_ext : CostedReduction
      (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (hno : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (hOps : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps
      (fun o => OuterDFSimRedOps.sessOkOpB o = true)
      (elimDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R_ext))
    (pkg : OuterSimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q
      Ans qc (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
      (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext))
    (Extra : R_ext.σ.denote → Prop)
    (hExtraInit :
      let hw0 := pos_of_ramWordWindow hWin
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      let R_stat_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext))
      ∀ v ∈ gsupp J_re Ans (wireEval R_stat_re.init (.cons () .nil)), Extra v.2)
    (hExtraStep :
      let hw0 := pos_of_ramWordWindow hWin
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      let R_stat_re := reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext))
      ∀ k s, k < q → pkg.Reach (k + 1) s → Extra s → ∀ t, Q_sess ℓ n t →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_stat_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          Extra v.2) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL R_ext
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI J f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_dyn)
    let cc := dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerFB ℓ n) (outerSessTD n)
      (outerSessTS ℓ)
    let Δ := outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q
    let Reach_dyn : ℕ → R_dyn_re.σ.denote → Prop :=
      fun k s => s.2 = (idA, idB) ∧ pkg.Reach k s.1 ∧ Extra s.1
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans (Q_sess ℓ n) E_spqr EC_re R_dyn_re cc
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF Δ
      ((advWire ℓ Pt W (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge
        (wireBridgeT J_re))
      Reach_dyn ((idA, idB), ()) q := by
  intro hw0 SL R_dyn J f J_re BR E_spqr EC_re R_dyn_re cc Δ Reach_dyn
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hGen : @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans E_spqr EC_re R_dyn_re :=
    sessRedGenOK1_spqrExtCode hw64 hw192 (atomicSpqrStateSplitTbl ℓ Pt w)
      (Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit.atomicSpqrStateSplitTbl_OK
        ℓ Pt w 35 hw64)
      (Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit.atomicSpqrStateSplitTbl_covers_spqrStateSplit
        ℓ Pt w)
      hI qc R_dyn hOps hqcOK
  obtain ⟨hLayI, hLayS, hLayF, hCostI, hCostS, hCostF,
      ⟨XI, hXI, hbI⟩, ⟨XS, hXS, hbS⟩, ⟨XF, hXF, hbF⟩,
      hReachI, hOutStep, hFitsI, hFitsS, hFitsF⟩ :=
    dynOuterSimPkg_to_outerSessPremises_extra hWin hfin qc hqcR idA idB R_ext hno pkg Extra
      hExtraInit hExtraStep
  have hWidth := OuterDFSimBridge.sessionRAMTimeMax_fits_outerSess hw64 hℓ hW
  have hΔI : cc.tD + (35 * R_dyn_re.init.cost + outerSessXI ℓ) ≤ Δ := by
    show outerSessTD n + (35 * R_dyn_re.init.cost + outerSessXI ℓ) ≤
      outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hCostI _
  have hΔS : cc.tD + (35 * R_dyn_re.handle.cost + outerSessXS ℓ n q) ≤ Δ := by
    show outerSessTD n + (35 * R_dyn_re.handle.cost + outerSessXS ℓ n q) ≤
      outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_right hCostS _) _
  have hΔF : cc.tD + (35 * R_dyn_re.finish.cost + outerSessXF) ≤ Δ := by
    show outerSessTD n + (35 * R_dyn_re.finish.cost + outerSessXF) ≤
      outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hCostF _
  obtain ⟨_, htDq⟩ := outerSessTD_covers (ℓ := ℓ) (Pt := Pt) (n := n) hw192
  have htDi : w + 2 ^ 19 ≤ outerSessTD n := by
    dsimp only [outerSessTD]; omega
  have hlI := (hGen.init hXI).1 [1] outerDst (1 + cc.desLen (dynInTy .unit) + 5)
  have hlS := (hGen.handle hXS).1 [0, 1] outerDst (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5)
  have hlF := (hGen.finish hXF).1 [0, 1] outerDst (cc.desLen .bool + 5)
  have hHB512 : 1 + wordsFor w 512 ≤ outerHB ℓ n := by
    have hwf : wordsFor w 512 ≤ 512 + w := by
      unfold wordsFor; simp only [hw0.ne', ↓reduceIte]
      exact (Nat.div_le_self (512 + w - 1) w).trans (Nat.sub_le _ _)
    dsimp only [outerHB, outerFB, sessQueryMaxF8]; omega
  have hHBq : 1 + wordsFor w n ≤ outerHB ℓ n := by
    have hwf : wordsFor w n ≤ n + w := by
      unfold wordsFor; simp only [hw0.ne', ↓reduceIte]
      exact (Nat.div_le_self (n + w - 1) w).trans (Nat.sub_le _ _)
    dsimp only [outerHB, outerFB, sessQueryMaxF8]; omega
  have hfQ : Fits w (n + 4) := fits_mono (by
    have hn : n + 4 ≤ outerHB ℓ n := by dsimp only [outerHB, outerFB, sessQueryMaxF8]; omega
    dsimp only [Hmax]
    exact hn.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) hWidth
  obtain ⟨hdI, hdS, hdF, hsI, hsS, hsF⟩ := dynSessPhaseCodec_natHoles_tight (ℓ := ℓ) (Pt := Pt)
    hw64 RAMMacros.none hPt E_spqr EC_re R_dyn_re
    ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ())
    (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF Δ q n
    (outerSessTD n) (outerSessTS ℓ) htDi htDq
    (Nat.le_trans (by norm_num : 142 ≤ 2 ^ 32) (Nat.le_add_left (2 ^ 32) (4096 * ℓ)))
    ((advWire ℓ Pt W (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge
      (wireBridgeT J_re))
    rfl rfl rfl rfl rfl hlI hlS hlF
    (Nat.add_lt_add_left (by norm_num : 1 < 2 ^ 36) (outerFB ℓ n))
    hHB512 hHBq hfQ
  exact
    { hw0 := hw0
      extOK := sessSpqrExtCode_extOKOn_false (atomicSpqrStateSplitTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen
      xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k t _ st0 hk ht _ hRd => hbS k t st0 hk ht hRd⟩
      xFin := ⟨XF, hXF, fun k _ st0 b hk _ hRd => hbF k st0 b hk hRd⟩
      layInit := hLayI
      layStep := hLayS
      layFin := hLayF
      width := hWidth
      ΔInit := hΔI
      ΔStep := hΔS
      ΔFin := hΔF
      desInit := hdI
      desStep := hdS
      desFin := hdF
      serInit := hsI
      serStep := fun k t st0 hk ht hRd => by
        obtain ⟨Out, hSer, hDec⟩ := hsS t
        exact ⟨smRTFitsTS ℓ Pt (outerSessTS ℓ) t, Out,
          fun v hv => (hOutStep k t st0 hk ht hRd v hv).1, hSer,
          fun bs v _ hOut => hDec bs v.1 hOut⟩
      serFin := fun _ _ _ _ _ => by
        obtain ⟨P_out, Out, hP, hSer, hDec⟩ := hsF
        exact ⟨P_out, Out, fun v _ => hP v, hSer, fun bs v _ hOut => hDec bs v hOut⟩
      fitsInit := hFitsI
      fitsStep := fun k t _ st0 hk ht _ hRd => hFitsS k t st0 hk ht hRd
      fitsFin := fun k _ st0 b hk _ hRd => hFitsF k st0 b hk hRd
      reachInit := hReachI
      reachStep := fun k st0 hk hRd t ht v hv => (hOutStep k t st0 hk ht hRd v hv).2 }

end OuterSessPremisesExtra

/-- `@[expose]` real-branch `dynSimFig8Ext` (`ℓ < 10 ^ 6`) with definitionally transparent
`σ = simHaltedT ℓ Pt`. -/
@[expose] def dynSimFig8RealExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    CostedReduction (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (fig8SmIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool where
  σ := simHaltedT ℓ Pt
  init := liftStaticC (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)
  handle := simFig8HaltedRawStepCExt C K Dh encPt encT decT lam (min qep (q + 4)) q
  finish := liftStaticC (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)

/-- `@[expose]` real-branch `dynSimDeliverForgeExt` (`ℓ < 10 ^ 6`) with definitionally transparent
`σ = dfHaltedT ℓ Pt`. -/
@[expose] def dynSimDeliverForgeRealExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    CostedReduction (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (fig8SmIfaceDF ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool where
  σ := dfHaltedT ℓ Pt
  init := liftStaticC (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)
  handle := dfStepHaltedCExt C K Dh encPt encT decT lam (min qep (q + 4)) q
  finish := liftStaticC (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)

theorem dynSimFig8Ext_eq_real {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    dynSimFig8Ext (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q =
      dynSimFig8RealExt C K Dh encPt encT decT lam qep q := by
  unfold dynSimFig8Ext
  simp only [hℓ, ↓reduceIte]
  rfl

theorem dynSimDeliverForgeExt_eq_real {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    dynSimDeliverForgeExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q =
      dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q := by
  unfold dynSimDeliverForgeExt
  simp only [hℓ, ↓reduceIte]
  rfl

private theorem costedReduction_handle_heq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {G : OracleSpec ι'} {I : Iface S T} {gc : GameCodec S G}
    {inTy gIn outTy gOut : Ty S}
    {R₁ R₂ : CostedReduction O I G gc inTy gIn outTy gOut} (h : R₁ = R₂) :
    HEq R₁.handle R₂.handle := by
  subst h
  exact HEq.rfl

theorem instDynRed_dynSimFig8RealExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (dynSimFig8RealExt C K Dh encPt encT decT lam qep q) =
      simFig8RedProgHaltedReal (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (min qep (q + 4)) q := by
  rw [← dynSimFig8Ext_eq_real hℓ,
    Computational.Proofs.WordRAM.Session.DynIdsFsSim.dynSimFig8_inst,
    v1SessionRedsHaltedClamped_simFig8_eq]
  unfold simFig8RedProgHalted
  simp only [hℓ, ↓reduceIte]

theorem instDynRed_dynSimFig8RealExt_handle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (dynSimFig8RealExt C K Dh encPt encT decT lam qep q)).handle =
      simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (min qep (q + 4)) q :=
  eq_of_heq (costedReduction_handle_heq
    (instDynRed_dynSimFig8RealExt hℓ C K idA idB Dh encPt encT decT lam qep q))

theorem instDynRed_dynSimDeliverForgeRealExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q) =
      { σ := dfHaltedT ℓ Pt
        init := simDeliverForgeInitHaltedC C K Dh encPt encT decT lam
        handle := dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q
        finish := simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam } := by
  rw [← dynSimDeliverForgeExt_eq_real hℓ,
    Computational.Proofs.WordRAM.Session.DynIdsFsSim.dynSimDeliverForge_inst,
    v1SessionRedsHaltedClamped_simDeliverForge_eq]
  unfold Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted
    simDeliverForgeRedProgHalted
  simp only [hℓ, ↓reduceDIte]

theorem instDynRed_dynSimDeliverForgeRealExt_handle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q)).handle =
      dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q :=
  eq_of_heq (costedReduction_handle_heq
    (instDynRed_dynSimDeliverForgeRealExt hℓ C K idA idB Dh encPt encT decT lam qep q))

private theorem fits_qep'_succ {w qep q : ℕ} (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    Fits w (min qep (q + 4) + 1) :=
  lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_right (Nat.min_le_right qep (q + 4)) 1) (by omega : q + 5 < 2 ^ 64))
    (Nat.pow_le_pow_right (by decide) hw64)

private theorem sessOpAnsCap_le_outerPrimCap (ℓ : ℕ) (o) : sessOpAnsCap ℓ o ≤ outerPrimCap ℓ :=
  (sessOpAnsCap_le_primCap ℓ o).trans (by dsimp only [outerPrimCap]; exact Nat.add_le_add_right (Nat.mul_le_mul_right ℓ (by decide)) _)

private theorem mkPubF8_sessOK_local {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) A qc) :
    MkPubF8SessOK C K Dh encPt encT decT lam idA idB w (by omega) A qc := by
  intro Γ P sBaseE qBE rqE pnE hsb hq hrq hpn
  exact (mkPubAtomicC_sessOK hw64 hw192 hPt hℓ idA idB A qc hCrypto sBaseE qBE rqE pnE
    (hsb.conseq (fun _ h => h)
      (fun _ _ _ h => ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩) le_rfl)
    hq hrq hpn).conseq
    (fun _ h => h)
    (fun _ _ _ hy out hout => ⟨(hy out hout).2.1, (hy out hout).2.2.2.2⟩)
    (by
      have hc1 : (2 ^ 21 : ℕ) = 2097152 := by norm_num
      have hc2 : (2 ^ 39 : ℕ) = 549755813888 := by norm_num
      have hc3 : (2 ^ 40 : ℕ) = 1099511627776 := by norm_num
      linarith)

private theorem simFig8HaltedRawStepC_sessOK_local {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp) :
    let hw0 := pos_of_ramWordWindow hWin
    let A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) :=
      fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let qc := f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8AnsCap ℓ q n) fig8CapNat
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] =>
        F8Reach ℓ q (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q))
      (fun _ v => F8Reach ℓ q k v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  intro hw0 A qc
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hSuite := f8SessQueryCodeAll_opCap_suite (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hw192 (fig8AnsCap ℓ q n)
  have hCrypto := f8CryptoQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0
    (fig8AnsCap ℓ q n)
  have hcapTag : ∀ g₀, Fits w (fig8AnsCap ℓ q n g₀) := fits_fig8AnsCap hWin hℓ hq32 hW
  have hqep0 : Fits w qep := fits_mono (Nat.le_succ qep) hqep
  let P0 : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop :=
    fun ρ => F8Reach ℓ q (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp
  have hExtr := extractHaltedRecvOptE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (hw0 := by omega) (A := A) (qc := qc)
    inp hQ (P := P0) (fun _ hp => hp.2)
  have hSendCorr := simHaltedStepDispatchC_sendCorr_sessOK (n := n) (qep := qep) (q := q)
    (k := k + 1) hw64 hw192 hPt hℓ hq32 (Nat.succ_pos k) (Nat.succ_le_of_lt hk) hqep0
    idA idB (fig8AnsCap ℓ q n) hcapTag ⟨le_rfl, le_rfl⟩
    (by dsimp only [fig8AnsCap, skCap]; omega)
    A qc hSuite (mkPubF8_sessOK_local hw64 hw192 hPt hℓ idA idB A qc hCrypto) inp
    (P := P0) (fun _ hp => hp.1)
  have hRecv := simHaltedStepDispatchC_recv_opCap_sessOK (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (n := n) (qep := qep) (q := q) (k := k + 1)
    hw64 hw192 hPt hℓ hq32 (Nat.succ_pos k) (Nat.succ_le_of_lt hk) hW hqep
    idA idB (fig8AnsCap ℓ q n) hcapTag ⟨le_rfl, le_rfl⟩ inp (P0 := P0) (fun _ hp => hp.1)
  dsimp only [simFig8HaltedRawStepC, simHaltedStepDispatchC]
  exact (liftSessReC_caseOpt_sessOK hExtr
    (hSendCorr.conseq (fun _ hp => hp.1) (fun _ _ _ h => h) le_rfl)
    (hRecv.conseq (fun ρ' hp' => ⟨hp'.1, hp'.2 (envHd ρ') rfl⟩)
      (fun _ _ _ h => h) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- Local transparent `SessOK → OuterSimPkg` constructor so `(mkOuterSimPkg … Reach …).Reach = Reach`
by `rfl`. -/
private noncomputable def mkOuterSimPkg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {n q xI xS xF tS : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (hSize : R.size ≤ 2 ^ 25)
    (hCost : R.init.cost ≤ 2 ^ 28 * (q + 2) ∧ R.handle.cost ≤ 2 ^ 28 * (q + 2) ∧
      R.finish.cost ≤ 2 ^ 28 * (q + 2))
    (Reach : ℕ → R.σ.denote → Prop)
    (hQinVal : ∀ t, Q_sess ℓ n t →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    (hReachVal : ∀ k s, k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : SessOK w (aEnc ℓ Pt) Ans (sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc).W
      (fun _ => True)
      (liftSessReC C K Dh encPt encT decT lam I (by omega) R.init)
      (fun _ v => Reach q v.2) xI)
    (hHandle : ∀ k < q, ∀ t, Q_sess ℓ n t →
      SessOK w (aEnc ℓ Pt) Ans (sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc t)
        (liftSessReC C K Dh encPt encT decT lam I (by omega) R.handle)
        (fun _ v => Reach k v.2 ∧ smRTFitsTS ℓ Pt tS t v.1) xS)
    (hFin : ∀ k ≤ q,
      SessOK w (aEnc ℓ Pt) Ans (sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach k (envHd ρ))
        (liftSessReC C K Dh encPt encT decT lam I (by omega) R.finish)
        (fun _ _ => True) xF) :
    OuterSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc xI xS xF tS R :=
  let hw0 : 0 < w := by omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
  let kit := sessSpqrDynKit1600 hw64 hw192 RAMMacros.none hfin qc
  { Reach := Reach
    qinVal := hQinVal
    sizeBound := hSize
    costBound := hCost
    reachVal := hReachVal
    reachInit := fun v hv => hInit.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv
    reachStep := fun k s hk hR t ht v hv =>
      ((hHandle k hk t ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachVal (k + 1) s (by omega) hR, hQinVal t ht, trivial⟩ v hv).1
    fitsInit := hInit.fits (.cons () .nil) trivial ⟨trivial, trivial⟩
    fitsStep := fun k t s hk ht hR hs hq =>
      (hHandle k hk t ht).fits (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩
    fitsFin := fun k s b hk hR hs =>
      (hFin k hk).fits (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩
    xInit :=
      let ⟨XI, hXI, hbI⟩ := kit.xVD R_re.init
      ⟨XI, hXI, (hbI _ (sitesOK_true Ans R_re.init _)).trans
        (hInit.dyn (.cons () .nil) trivial ⟨trivial, trivial⟩)⟩
    xStep :=
      let ⟨XS, hXS, hbS⟩ := kit.xVD R_re.handle
      ⟨XS, hXS, fun k t s hk ht hR hs hq =>
        (hbS _ (sitesOK_true Ans R_re.handle _)).trans
          ((hHandle k hk t ht).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
            ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩)⟩
    xFin :=
      let ⟨XF, hXF, hbF⟩ := kit.xVD R_re.finish
      ⟨XF, hXF, fun k s b hk hR hs =>
        (hbF _ (sitesOK_true Ans R_re.finish _)).trans
          ((hFin k hk).dyn (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩)⟩
    outFitsTS := fun k t s hk ht hR hs hq v hv =>
      ((hHandle k hk t ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩ v hv).2 }


private noncomputable def simFig8Real_outerSimPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OuterSimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
      (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB (dynSimFig8RealExt C K Dh encPt encT decT lam qep q)) :=
  have hRedEq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8 =
      instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB (dynSimFig8RealExt C K Dh encPt encT decT lam qep q) := by
    rw [← Computational.Proofs.WordRAM.Session.DynIdsFsSim.dynSimFig8_inst, dynSimFig8Ext_eq_real hℓ]
  let A := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
  let qc := f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
  mkOuterSimPkg (Ans := A) hWin.1 hWin.2
    (fun {_} oa => f8_gsuppFiniteAll_opCap (w := w) (capNat := fig8CapNat) (capMax := outerPrimCap ℓ) hLawfulPt (sessOpAnsCap_le_outerPrimCap ℓ) (fig8AnsCap ℓ q n) _ oa)
    qc _ (by have h := simFig8Clamped_size_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32 C K idA idB Dh encPt encT decT lam; rwa [hRedEq] at h)
    (by have h := simFig8Clamped_cost_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32 C K idA idB Dh encPt encT decT lam; rwa [hRedEq] at h)
    (F8Reach ℓ q) (valFitsW_smQenc hWin.1 hℓ hW) (fun _ _ hk hR => f8Reach_valFitsW hWin.1 hℓ hq32 hk hR)
    (by have h0 := simFig8InitHaltedC_sessOK (q := q) hWin.1 hWin.2 hPt hℓ C K Dh encPt encT decT lam (fig8AnsCap ℓ q n) A qc (f8SessQueryCodeAll_opCap_suite (pos_of_ramWordWindow hWin) hWin.2 (fig8AnsCap ℓ q n)); dsimp only [instDynRed, dynSimFig8RealExt]; rw [instDynComp_liftStaticC]; exact h0)
    (fun _ hk t ht => by rw [instDynRed_dynSimFig8RealExt_handle hℓ]; exact simFig8HaltedRawStepC_sessOK_local hWin hPt hℓ hq32 hk (ramWidthOK_mono_qep (Nat.min_le_left qep (q + 4)) hW) (fits_qep'_succ hWin.1 hq32) C K idA idB Dh encPt encT decT lam t ht)
    (fun k _ => by dsimp only [instDynRed, dynSimFig8RealExt]; rw [instDynComp_liftStaticC]; exact simFig8FinishHaltedC_sessOK (q := q) (k := k) (hw0 := pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam A qc)

private theorem dfQuerySuite_opCap_local {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTagDF → ℕ) :
    DFQuerySuite (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 capTag
      (dfChalAnsA_opCap (ℓ := ℓ) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (dfSessQueryCodeAll_opCap (ℓ := ℓ) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) where
  ans_at g x y hy := by
    rcases g with g₁ | (g₂ | g₀)
    · dsimp only [dfChalAnsA_opCap, sessAnsPred_opCap] at hy
      cases h : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) with
      | none => rw [h] at hy; exact le_trans hy (Nat.zero_le _)
      | some o => rw [h] at hy; exact le_trans hy (sessOpAnsCap_le_primCap ℓ o)
    · exact le_trans hy (sessOpAnsCap_le_primCap ℓ .samplePt)
    · exact hy
  xq_le g sh x hx := by
    have hopEq : ∀ o, sessOpAnsCapLocal ℓ o = sessOpAnsCap ℓ o := fun o => by
      rcases o with o | o | o | _ | _ | o | _
      · cases o <;> rfl
      · cases o <;> rfl
      · cases o <;> rfl
      all_goals rfl
    have htagEq : sessOpOfBaseTagLocal g = sessOpOfBaseTag g := by
      rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
      · exact nomatch h
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rcases s with _ | _ | (_ | _ | _ | _)
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · rfl
      · rfl
    have hcapEq :
        (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) =
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0) := by
      rw [htagEq]
      cases sessOpOfBaseTag g with
      | none => rfl
      | some o => exact (hopEq o).symm
    have hxqEq :
        (dfSessQueryCodeAll_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag
          fig8CapNat).XQ g x =
        (dfSessQueryCodeAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0)
          capTag fig8CapNat).XQ g x := by
      change (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0)
          (SessOpAnsCap.dfChalQC_tight w hw0 capTag fig8CapNat)).XQ g x =
        (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0)
          (OuterDFDeliverForgeLift.dfChalQC_tight w hw0 capTag fig8CapNat)).XQ g x
      rw [hcapEq]; rfl
    rw [hxqEq]
    exact dfSessQueryCodeAll_tight_XQ_le_of_sat hw0 hw192 capTag g sh x hx

private theorem wireSnapMkPubDF_sessOK_local {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        w (by omega))))
    (qc : QueryCode
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega) A qc) :
    WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w (by omega) A qc := by
  intro Γ P inpE Be hinp
  exact (wireSnapMkPubAtomicC_sessOK hw64 hw192 hPt hℓ A qc hCrypto inpE
    (hinp.conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1.trans (by norm_num), h.2⟩) le_rfl)).conseq
    (fun _ h => h)
    (fun _ _ _ hy out hout => ⟨(hy out hout).2.1, (hy out hout).2.2.2.2⟩)
    (by
      have hc1 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
      have hc2 : (2 ^ 39 : ℕ) = 549755813888 := by norm_num
      have hc3 : (2 ^ 40 : ℕ) = 1099511627776 := by norm_num
      linarith)

private theorem parseRecvDF_sessOK_local {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hbW : Fits w (400 * bW + 2 ^ 31))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        w (by omega))))
    (qc : QueryCode
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega) A qc) :
    ParseRecvDFSpec (hw0 := by omega) A qc idA idB bW (1650 * bW + 2 ^ 40) := by
  intro Γ P qBE pqE wE hqQ hqPq hqW hPost
  have hBc : (2 ^ 32 : ℕ) < 2 ^ 64 := by norm_num
  exact (parseRecvAtomicC_pw_sessOK hw64 hw192 hPt hℓ hbW A qc hCrypto idA idB (2 ^ 32) hBc
    (Pw := fun ρ w0 => w0 = wE.eval ρ) qBE pqE wE
    (noGrow_sessOK qBE hqQ fun _ _ _ => trivial)
    (noGrow_sessOK pqE hqPq fun ρ hp _ => pq_len_le_3600000_of_sat_pqShp hℓ _ (hPost ρ hp).1)
    (noGrow_sessOK wE hqW fun ρ hp _ => ⟨(hPost ρ hp).2, rfl⟩)).conseq
    (fun _ h => h)
    (fun _ _ _ hy parsed hparsed => by
      obtain ⟨_, hpq, hctrB, hpt, hctr, w0, rfl, hctLen, _⟩ := hy parsed hparsed
      exact ⟨hpq, hctrB, hpt, hctr, by omega⟩)
    (by
      have hc1 : 25007 * 192 + 2 ^ 39 + 2 ^ 38 + 2 ^ 27 ≤ (2 ^ 40 : ℕ) := by norm_num
      have hwM : 25007 * w ≤ 25007 * 192 := Nat.mul_le_mul_left 25007 hw192
      linarith)

private theorem knownSeedDF_sessOK_local {ℓ w q j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j ≤ q)
    (hbHon : Fits w (400 * (L_honest ℓ + 8) + 2 ^ 31))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        w (by omega))))
    (qc : QueryCode
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega) A qc) :
    KnownSeedDFSpec (hw0 := by omega) A qc idA idB q
      (25001 * q + 25000) (2 ^ 32) q j (2 ^ 40 * (q + 1)) := by
  intro Γ P snapsE qBE tE wE c'E hqSn hqQ hqT hqW hqC' hPost
  have h32 : (2 ^ 32 : ℕ) = 4294967296 := by norm_num
  have h64 : (2 ^ 64 : ℕ) = 18446744073709551616 := by norm_num
  have hLs : q + 1 < 2 ^ 64 := by linarith
  have hKc : 25001 * q + 25000 < 2 ^ 64 := by linarith
  have hBcap : (2 ^ 32 : ℕ) < 2 ^ 64 := by norm_num
  have hbW : Fits w (400 * L_honest ℓ + 2 ^ 31) :=
    fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.le_add_right _ 8)) _) hbHon
  have hncLe62 : natCap j ≤ 2 ^ 62 := by
    dsimp only [natCap]
    have h60 : (2 ^ 60 : ℕ) = 1152921504606846976 := by norm_num
    have h62 : (2 ^ 62 : ℕ) = 4611686018427387904 := by norm_num
    have hjm : j * 25010 ≤ 4294967296 * 25010 := Nat.mul_le_mul_right 25010 (by linarith)
    linarith
  refine (knownSeedDecryptAtomicFastC_sessOK (bW := L_honest ℓ) (bC := L_honest ℓ)
    hw64 hw192 hPt hℓ hbW hbHon hLs hKc hBcap A qc hCrypto idA idB
    snapsE qBE tE wE c'E
    (noGrow_sessOK snapsE hqSn fun ρ hp _ e he => by
      have hmem := List.mem_of_mem_take he
      obtain ⟨hsat, hraw, _, _⟩ := hPost ρ hp
      exact ⟨(hsat.2 e hmem).2.1.trans hncLe62, hraw e hmem⟩)
    (noGrow_sessOK qBE hqQ fun _ _ _ => trivial)
    (noGrow_sessOK tE hqT fun _ _ _ => trivial)
    (noGrow_sessOK wE hqW fun ρ hp _ => (hPost ρ hp).2.2.1)
    (noGrow_sessOK c'E hqC' fun ρ hp _ => (hPost ρ hp).2.2.2)).conseq
    (fun _ h => h)
    (fun _ _ _ hy decOpt out hdec hout => by
      obtain ⟨h1, h2, _, _⟩ := hy decOpt out hdec hout
      exact ⟨h1, h2⟩)
    ?_
  have hLhBnd : 2200 * L_honest ℓ + 300 * L_honest ℓ ≤ 26000000000 := by
    dsimp only [L_honest]
    have hℓLe : 6 * ℓ + 2 ^ 22 ≤ 6 * 10 ^ 6 + 2 ^ 22 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_of_lt hℓ)) (2 ^ 22)
    have hm1 := Nat.mul_le_mul_left 2200 hℓLe
    have hm2 := Nat.mul_le_mul_left 300 hℓLe
    have hc : 2200 * (6 * 10 ^ 6 + 2 ^ 22) + 300 * (6 * 10 ^ 6 + 2 ^ 22) ≤ 26000000000 := by
      norm_num
    linarith
  have hqSlope : q * (3 * w + 2 ^ 37) + (25001 * q + 25001) * (w + 2 ^ 20) ≤
      170000000000 * q + 27000000000 := by
    have hw1 : 3 * w + 2 ^ 37 ≤ 137438954048 := by
      have h37 : (2 ^ 37 : ℕ) = 137438953472 := by norm_num
      rw [h37]; linarith
    have hw2 : w + 2 ^ 20 ≤ 1048768 := by
      have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
      rw [h20]; linarith
    have hm1 := Nat.mul_le_mul_left q hw1
    have hm2 := Nat.mul_le_mul_left (25001 * q + 25001) hw2
    linarith
  have hc40 : (2 ^ 40 : ℕ) = 1099511627776 := by norm_num
  have hc37 : (2 ^ 37 : ℕ) = 137438953472 := by norm_num
  rw [hc40, hc37]
  linarith

private theorem dfStepHaltedC_opCap_sessOK_local {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp) :
    let hw0 := pos_of_ramWordWindow hWin
    let A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) :=
      dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let qc := dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n) fig8CapNat
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] =>
        DFReach ℓ q (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q))
      (fun _ v => DFReach ℓ q k v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  intro hw0 A qc
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hSuite := dfQuerySuite_opCap_local (ℓ := ℓ) C K Dh encPt encT decT lam hw0 hw192
    (fig8DFAnsCap ℓ q n)
  have hCrypto := dfCryptoQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0
    (fig8DFAnsCap ℓ q n)
  have hcapTag : ∀ g₀, Fits w (fig8DFAnsCap ℓ q n g₀) := fits_fig8DFAnsCap hWin hℓ hq32 hW
  have hWire := fits_wire_of_ramWidthOK hℓ hW
  have hbW : Fits w (400 * L_inj ℓ n + 2 ^ 31) :=
    fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.le_add_right _ 8)) _) hWire.1
  exact dfStepHaltedC_sessOK_succ (qep₀ := qep) hw64 hw192 hPt hℓ hq32 hk hW hqep
    idA idB (fig8DFAnsCap ℓ q n) hcapTag
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, le_rfl⟩ le_rfl
    A qc hSuite
    (wireSnapMkPubDF_sessOK_local hw64 hw192 hPt hℓ A qc hCrypto)
    (parseRecvDF_sessOK_local hw64 hw192 hPt hℓ hbW idA idB A qc hCrypto)
    (knownSeedDF_sessOK_local hw64 hw192 hPt hℓ hq32 (Nat.sub_le q (k + 1)) hWire.2
      idA idB A qc hCrypto)
    (by
      have hm : 1650 * L_inj ℓ n ≤ 1800 * L_inj ℓ n :=
        Nat.mul_le_mul_right (L_inj ℓ n) (by norm_num)
      linarith)
    inp hQ


private noncomputable def simDeliverForgeReal_outerSimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OuterSimPkg C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
      (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q)) :=
  have hRedEq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simDeliverForge =
      instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q) := by
    rw [← Computational.Proofs.WordRAM.Session.DynIdsFsSim.dynSimDeliverForge_inst, dynSimDeliverForgeExt_eq_real hℓ]
  let A := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  let qc := dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  mkOuterSimPkg (Ans := A) hWin.1 hWin.2
    (fun {_} oa => df_gsuppFiniteAll_opCap (w := w) (capNat := fig8CapNat) (capMax := outerPrimCap ℓ) hLawfulPt (sessOpAnsCap_le_outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) _ oa)
    qc _ (by have h := simDeliverForgeClamped_size_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32 C K idA idB Dh encPt encT decT lam; rwa [hRedEq] at h)
    (by have h := simDeliverForgeClamped_cost_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32 C K idA idB Dh encPt encT decT lam; rwa [hRedEq] at h)
    (DFReach ℓ q) (valFitsW_smQenc hWin.1 hℓ hW) (fun _ _ hk hR => dfReach_valFitsW hWin.1 hℓ hq32 hk hR)
    (by have h0 := simDeliverForgeInitHaltedC_sessOK (q := q) hWin.1 hWin.2 hPt hℓ C K Dh encPt encT decT lam (fig8DFAnsCap ℓ q n) A qc (dfQuerySuite_opCap_local C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin) hWin.2 (fig8DFAnsCap ℓ q n)); dsimp only [instDynRed, dynSimDeliverForgeRealExt]; rw [instDynComp_liftStaticC]; exact h0)
    (fun _ hk t ht => by rw [instDynRed_dynSimDeliverForgeRealExt_handle hℓ]; exact dfStepHaltedC_opCap_sessOK_local hWin hPt hℓ hq32 hk (ramWidthOK_mono_qep (Nat.min_le_left qep (q + 4)) hW) (fits_qep'_succ hWin.1 hq32) C K idA idB Dh encPt encT decT lam t ht)
    (fun k _ => by dsimp only [instDynRed, dynSimDeliverForgeRealExt]; rw [instDynComp_liftStaticC]; exact simDeliverForgeFinishHaltedC_sessOK (q := q) (k := k) (hw0 := pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam A qc)

attribute [local irreducible] liftSessReC gsupp
  simFig8HaltedInitC simFig8HaltedFinishC
  simDeliverForgeInitHaltedC simDeliverForgeFinishHaltedC
  simFig8HaltedRawStepC dfStepHaltedC
  simFig8HaltedRawStepCExt dfStepHaltedCExt
  f8SessQueryCodeAll_opCap dfSessQueryCodeAll_opCap sessSpqrExtCode atomicSpqrStateSplitTbl

/-- **`Extra`-parameterized `InvN`-free runtime premises for dynamic `#51` (`dynSimFig8RealExt`)**
matching `dynOuterSess_f8_phases_closed` on `s.2 = (idA, idB) ∧ F8Reach ℓ q k s.1 ∧ Extra s.1`. -/
theorem dynSimFig8_outerSessPremises_extra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Extra : (simHaltedT ℓ Pt).denote → Prop)
    (hExtraInit :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let Ans : AnsPred (reSampI J f) :=
        fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
      ∀ v ∈ gsupp (reSampI J f) Ans (wireEval
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
            (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam))
          (Env.cons () .nil)),
        Extra v.2)
    (hExtraStep :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let Ans : AnsPred (reSampI J f) :=
        fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
      ∀ k s, k < q → F8Reach ℓ q (k + 1) s → Extra s → ∀ t, Q_sess ℓ n t →
        ∀ v ∈ gsupp (reSampI J f) Ans (wireEval
            (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
              (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
                (min qep (q + 4)) q))
            (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          Extra v.2) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimFig8RealExt C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI J f
    let Ans : AnsPred J_re :=
      fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let qc := f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8AnsCap ℓ q n) fig8CapNat
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R_dyn)
    let Reach_dyn : ℕ → R_dyn_re.σ.denote → Prop :=
      fun k s => s.2 = (idA, idB) ∧ F8Reach ℓ q k s.1 ∧ Extra s.1
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_dyn_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_dyn_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_dyn_re.finish) ∧
    (35 * R_dyn_re.init.cost + outerSessXI ℓ ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) ∧
    (35 * R_dyn_re.handle.cost ≤ 2 ^ 40 * (q + 2)) ∧
    (35 * R_dyn_re.finish.cost + outerSessXF ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) ∧
    (∃ XI, CompXB Ans E_spqr EC_re R_dyn_re.init XI ∧
      XI (.cons ((idA, idB), ()) .nil) ≤ outerSessXI ℓ) ∧
    (∃ XS, CompXB Ans E_spqr EC_re R_dyn_re.handle XS ∧
      ∀ k t s, k < q → Q_sess ℓ n t → Reach_dyn (k + 1) s →
        XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ outerSessXS ℓ n q) ∧
    (∃ XF, CompXB Ans E_spqr EC_re R_dyn_re.finish XF ∧
      ∀ k s (b : Bool), k ≤ q → Reach_dyn k s →
        XF (.cons s (Env.cons (t := .bool) b .nil)) ≤ outerSessXF) ∧
    (∀ v ∈ gsupp J_re Ans (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil)),
      Reach_dyn q v.2) ∧
    (∀ k t s, k < q → Q_sess ℓ n t → Reach_dyn (k + 1) s →
      ∀ v ∈ gsupp J_re Ans
        (wireEval R_dyn_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        smRTFitsTS ℓ Pt (outerSessTS ℓ) t v.1 ∧ Reach_dyn k v.2) ∧
    compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.init (.cons ((idA, idB), ()) .nil) ∧
    (∀ k t s, k < q → Q_sess ℓ n t → Reach_dyn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.handle
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ k s (b : Bool), k ≤ q → Reach_dyn k s →
      compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.finish (.cons s (Env.cons (t := .bool) b .nil))) := by
  intro hw0 SL R_dyn J f J_re Ans qc E_spqr EC_re R_dyn_re Reach_dyn
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  exact dynOuterSimPkg_to_outerSessPremises_extra hWin
    (fun {_} oa => f8_gsuppFiniteAll_opCap (w := w) (capNat := fig8CapNat) (capMax := outerPrimCap ℓ) hLawfulPt (sessOpAnsCap_le_outerPrimCap ℓ) (fig8AnsCap ℓ q n) f oa)
    qc (f8SessQueryCodeAll_opCap_queryR hw0 le_rfl (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n))
    idA idB (dynSimFig8RealExt C K Dh encPt encT decT lam qep q)
    ⟨noLIdsC_liftStaticC _, noLIdsC_simFig8HaltedRawStepCExt C K Dh encPt encT decT lam _ q, noLIdsC_liftStaticC _⟩
    (simFig8Real_outerSimPkg hWin hLawfulPt (fun p => (hPt p).le.trans hPt512) hℓ hq32 hW C K idA idB Dh encPt encT decT lam)
    Extra (fun v hv => by rw [reSampR_liftSessBaseRed_init_eq] at hv; dsimp only [instDynRed, dynSimFig8RealExt] at hv; rw [instDynComp_liftStaticC] at hv; exact hExtraInit v hv)
    (fun k s hk hR hEx t ht v hv => by rw [reSampR_liftSessBaseRed_handle_eq, instDynRed_dynSimFig8RealExt_handle hℓ] at hv; exact hExtraStep k s hk hR hEx t ht v hv)

/-- **`Extra`-parameterized `InvN`-free runtime premises for dynamic `#52`
(`dynSimDeliverForgeRealExt`)** matching `dynOuterSess_df_phases_closed` on
`s.2 = (idA, idB) ∧ DFReach ℓ q k s.1 ∧ Extra s.1`. -/
theorem dynSimDeliverForge_outerSessPremises_extra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Extra : (dfHaltedT ℓ Pt).denote → Prop)
    (hExtraInit :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        w hw0
      let Ans : AnsPred (reSampI J f) :=
        dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
      ∀ v ∈ gsupp (reSampI J f) Ans (wireEval
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
            (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam))
          (Env.cons () .nil)),
        Extra v.2)
    (hExtraStep :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        w hw0
      let Ans : AnsPred (reSampI J f) :=
        dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
      ∀ k s, k < q → DFReach ℓ q (k + 1) s → Extra s → ∀ t, Q_sess ℓ n t →
        ∀ v ∈ gsupp (reSampI J f) Ans (wireEval
            (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
              (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          Extra v.2) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI J f
    let Ans : AnsPred J_re :=
      dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let qc := dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n) fig8CapNat
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
    let Reach_dyn : ℕ → R_dyn_re.σ.denote → Prop :=
      fun k s => s.2 = (idA, idB) ∧ DFReach ℓ q k s.1 ∧ Extra s.1
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_dyn_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_dyn_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_dyn_re.finish) ∧
    (35 * R_dyn_re.init.cost + outerSessXI ℓ ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) ∧
    (35 * R_dyn_re.handle.cost ≤ 2 ^ 40 * (q + 2)) ∧
    (35 * R_dyn_re.finish.cost + outerSessXF ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) ∧
    (∃ XI, CompXB Ans E_spqr EC_re R_dyn_re.init XI ∧
      XI (.cons ((idA, idB), ()) .nil) ≤ outerSessXI ℓ) ∧
    (∃ XS, CompXB Ans E_spqr EC_re R_dyn_re.handle XS ∧
      ∀ k t s, k < q → Q_sess ℓ n t → Reach_dyn (k + 1) s →
        XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ outerSessXS ℓ n q) ∧
    (∃ XF, CompXB Ans E_spqr EC_re R_dyn_re.finish XF ∧
      ∀ k s (b : Bool), k ≤ q → Reach_dyn k s →
        XF (.cons s (Env.cons (t := .bool) b .nil)) ≤ outerSessXF) ∧
    (∀ v ∈ gsupp J_re Ans (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil)),
      Reach_dyn q v.2) ∧
    (∀ k t s, k < q → Q_sess ℓ n t → Reach_dyn (k + 1) s →
      ∀ v ∈ gsupp J_re Ans
        (wireEval R_dyn_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        smRTFitsTS ℓ Pt (outerSessTS ℓ) t v.1 ∧ Reach_dyn k v.2) ∧
    compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.init (.cons ((idA, idB), ()) .nil) ∧
    (∀ k t s, k < q → Q_sess ℓ n t → Reach_dyn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.handle
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ k s (b : Bool), k ≤ q → Reach_dyn k s →
      compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.finish (.cons s (Env.cons (t := .bool) b .nil))) := by
  intro hw0 SL R_dyn J f J_re Ans qc E_spqr EC_re R_dyn_re Reach_dyn
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  exact dynOuterSimPkg_to_outerSessPremises_extra hWin
    (fun {_} oa => df_gsuppFiniteAll_opCap (w := w) (capNat := fig8CapNat) (capMax := outerPrimCap ℓ) hLawfulPt (sessOpAnsCap_le_outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) f oa)
    qc (dfSessQueryCodeAll_opCap_queryR hw0 le_rfl (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n))
    idA idB (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q)
    ⟨noLIdsC_liftStaticC _, noLIdsC_dfStepHaltedCExt C K Dh encPt encT decT lam _ q, noLIdsC_liftStaticC _⟩
    (simDeliverForgeReal_outerSimPkg hWin hLawfulPt (fun p => (hPt p).le.trans hPt512) hℓ hq32 hW C K idA idB Dh encPt encT decT lam)
    Extra (fun v hv => by rw [reSampR_liftSessBaseRed_init_eq] at hv; dsimp only [instDynRed, dynSimDeliverForgeRealExt] at hv; rw [instDynComp_liftStaticC] at hv; exact hExtraInit v hv)
    (fun k s hk hR hEx t ht v hv => by rw [reSampR_liftSessBaseRed_handle_eq, instDynRed_dynSimDeliverForgeRealExt_handle hℓ] at hv; exact hExtraStep k s hk hR hEx t ht v hv)

/-- **`Extra`-parameterized `NatCodecHolesRB` for dynamic `#51` (`dynSimFig8RealExt`)** on
`s.2 = (idA, idB) ∧ F8Reach ℓ q k s.1 ∧ Extra s.1`. -/
theorem dynSimFig8_natCodecHolesRB_extra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Extra : (simHaltedT ℓ Pt).denote → Prop)
    (hExtraInit :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let Ans : AnsPred (reSampI J f) :=
        fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
      ∀ v ∈ gsupp (reSampI J f) Ans (wireEval
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
            (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam))
          (Env.cons () .nil)),
        Extra v.2)
    (hExtraStep :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let Ans : AnsPred (reSampI J f) :=
        fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
      ∀ k s, k < q → F8Reach ℓ q (k + 1) s → Extra s → ∀ t, Q_sess ℓ n t →
        ∀ v ∈ gsupp (reSampI J f) Ans (wireEval
            (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
              (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
                (min qep (q + 4)) q))
            (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          Extra v.2) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimFig8RealExt C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI J f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    let Ans : AnsPred J_re :=
      fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let qc := f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8AnsCap ℓ q n) fig8CapNat
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R_dyn)
    let cc := dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerFB ℓ n) (outerSessTD n)
      (outerSessTS ℓ)
    let Δ := outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans (Q_sess ℓ n) E_spqr EC_re R_dyn_re cc
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF Δ
      ((advWire ℓ Pt (Fig8G Pt ℓ) (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge
        (wireBridgeT J_re))
      (fun k s => s.2 = (idA, idB) ∧ F8Reach ℓ q k s.1 ∧ Extra s.1)
      ((idA, idB), ()) q := by
  intro hw0 SL R_dyn J f J_re BR Ans qc E_spqr EC_re R_dyn_re cc Δ
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  exact dynOuterSimPkg_to_natCodecHolesRB_extra hWin hPt hℓ hW (fig8SmWireBij ℓ Pt)
    (fun {_} oa => f8_gsuppFiniteAll_opCap (w := w) (capNat := fig8CapNat) (capMax := outerPrimCap ℓ) hLawfulPt (sessOpAnsCap_le_outerPrimCap ℓ) (fig8AnsCap ℓ q n) f oa)
    qc (f8SessQueryCodeAll_opCap_queryR hw0 le_rfl (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n))
    (f8SessQueryCodeAll_opCap_ok (B := 35) hw0 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ)) (fits_fig8AnsCap hWin hℓ hq32 hW) (fits_fig8CapNat hWin) hLawfulPt hPt RAMMacros.none)
    idA idB (dynSimFig8RealExt C K Dh encPt encT decT lam qep q)
    ⟨noLIdsC_liftStaticC _, noLIdsC_simFig8HaltedRawStepCExt C K Dh encPt encT decT lam _ q, noLIdsC_liftStaticC _⟩
    (by have h := dynSimFig8_redOps (ℓ := ℓ) C K Dh encPt encT decT lam qep q; dsimp only [dynSimFig8] at h; rwa [dynSimFig8Ext_eq_real hℓ] at h)
    (simFig8Real_outerSimPkg hWin hLawfulPt (fun p => (hPt p).le.trans hPt512) hℓ hq32 hW C K idA idB Dh encPt encT decT lam)
    Extra (fun v hv => by rw [reSampR_liftSessBaseRed_init_eq] at hv; dsimp only [instDynRed, dynSimFig8RealExt] at hv; rw [instDynComp_liftStaticC] at hv; exact hExtraInit v hv)
    (fun k s hk hR hEx t ht v hv => by rw [reSampR_liftSessBaseRed_handle_eq, instDynRed_dynSimFig8RealExt_handle hℓ] at hv; exact hExtraStep k s hk hR hEx t ht v hv)

/-- **`Extra`-parameterized `NatCodecHolesRB` for dynamic `#52` (`dynSimDeliverForgeRealExt`)** on
`s.2 = (idA, idB) ∧ DFReach ℓ q k s.1 ∧ Extra s.1`. -/
theorem dynSimDeliverForge_natCodecHolesRB_extra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (Extra : (dfHaltedT ℓ Pt).denote → Prop)
    (hExtraInit :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        w hw0
      let Ans : AnsPred (reSampI J f) :=
        dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
      ∀ v ∈ gsupp (reSampI J f) Ans (wireEval
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
            (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam))
          (Env.cons () .nil)),
        Extra v.2)
    (hExtraStep :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        w hw0
      let Ans : AnsPred (reSampI J f) :=
        dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
      ∀ k s, k < q → DFReach ℓ q (k + 1) s → Extra s → ∀ t, Q_sess ℓ n t →
        ∀ v ∈ gsupp (reSampI J f) Ans (wireEval
            (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
              (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          Extra v.2) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI J f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    let Ans : AnsPred J_re :=
      dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let qc := dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n) fig8CapNat
    let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
    let cc := dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerFB ℓ n) (outerSessTD n)
      (outerSessTS ℓ)
    let Δ := outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans (Q_sess ℓ n) E_spqr EC_re R_dyn_re cc
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF Δ
      ((advWire ℓ Pt (Fig8DFG Pt ℓ) (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge
        (wireBridgeT J_re))
      (fun k s => s.2 = (idA, idB) ∧ DFReach ℓ q k s.1 ∧ Extra s.1)
      ((idA, idB), ()) q := by
  intro hw0 SL R_dyn J f J_re BR Ans qc E_spqr EC_re R_dyn_re cc Δ
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  exact dynOuterSimPkg_to_natCodecHolesRB_extra hWin hPt hℓ hW (fig8SmDFWireBij ℓ Pt)
    (fun {_} oa => df_gsuppFiniteAll_opCap (w := w) (capNat := fig8CapNat) (capMax := outerPrimCap ℓ) hLawfulPt (sessOpAnsCap_le_outerPrimCap ℓ) (fig8DFAnsCap ℓ q n) f oa)
    qc (dfSessQueryCodeAll_opCap_queryR hw0 le_rfl (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n))
    (dfSessQueryCodeAll_opCap_ok (B := 35) hw0 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ)) (fits_fig8DFAnsCap hWin hℓ hq32 hW) (fits_fig8CapNat hWin) hLawfulPt hPt RAMMacros.none)
    idA idB (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q)
    ⟨noLIdsC_liftStaticC _, noLIdsC_dfStepHaltedCExt C K Dh encPt encT decT lam _ q, noLIdsC_liftStaticC _⟩
    (by have h := dynSimDeliverForge_redOps (ℓ := ℓ) C K Dh encPt encT decT lam qep q; dsimp only [dynSimDeliverForge] at h; rwa [dynSimDeliverForgeExt_eq_real hℓ] at h)
    (simDeliverForgeReal_outerSimPkg hWin hLawfulPt (fun p => (hPt p).le.trans hPt512) hℓ hq32 hW C K idA idB Dh encPt encT decT lam)
    Extra (fun v hv => by rw [reSampR_liftSessBaseRed_init_eq] at hv; dsimp only [instDynRed, dynSimDeliverForgeRealExt] at hv; rw [instDynComp_liftStaticC] at hv; exact hExtraInit v hv)
    (fun k s hk hR hEx t ht v hv => by rw [reSampR_liftSessBaseRed_handle_eq, instDynRed_dynSimDeliverForgeRealExt_handle hℓ] at hv; exact hExtraStep k s hk hR hEx t ht v hv)

end DynCodecAndNatHoles

/-! ## §4. Closed `DynSessAdvSimHolesAt`, `AdvEqW` Agreements, & `SessHonestAns (128 * ℓ + 2 ^ 27) w` -/

section SimHolesAgreeAndHonestAns

section OuterSimsAgree

attribute [local irreducible] liftSessReC
  simFig8HaltedInitC simFig8HaltedFinishC
  simDeliverForgeInitHaltedC simDeliverForgeFinishHaltedC
  simFig8HaltedRawStepCExt dfStepHaltedCExt
  simFig8HaltedRawStepC dfStepHaltedC
  f8SessQueryCodeAll_opCap dfSessQueryCodeAll_opCap sessSpqrExtCode atomicSpqrStateSplitTbl


private theorem mkOuterSimHoles {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hI : WireBij W I)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R_dyn R_real_dyn : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hEqDyn : R_dyn = R_real_dyn)
    (Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Reach_dyn : ℕ → R_real_dyn.σ.denote → Prop)
    (hNat : let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (Q_sess ℓ n)
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_real_dyn))
        (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerFB ℓ n) (outerSessTD n) (outerSessTS ℓ))
        (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF
        (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q)
        ((advWire ℓ Pt W (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q)
    {WF : ∀ t : W.Domain, W.Range t → Prop}
    (hPrim : ∀ g' x' y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) g' = some o →
      Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y →
      Ans g' x' y)
    (hDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hWF : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')), WF (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y)) :
    let hw0 := pos_of_ramWordWindow hWin
    let p := mkDynOuterSessRedParams C K Dh encPt encT decT lam I w hw0 n q (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn
    DynSessAdvSimHolesAt WF hI (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
      (sessionClassesAbs Pt ℓ w n q).sess p R_dyn := by
  intro hw0 p
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ := BR.domCodec; let _ := BR.pairCodec
  let Δ := outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q
  let p_real := mkDynOuterSessRedParams C K Dh encPt encT decT lam I w hw0 n q (atomicSpqrStateSplitTbl ℓ Pt w) qc R_real_dyn
  have hSimReal := dynSessAdvSimHolesAt_of_redHolesRB_opCap hI (gameOf (SessG ℓ))
    ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2 (sessionClassesAbs Pt ℓ w n q).sess p_real rfl R_real_dyn
    Ans (Q_sess ℓ n) (fun k snap s => InvN w (aEnc ℓ Pt) (outerHB ℓ n) Δ q R_real_dyn.σ k snap s) Reach_dyn
    (by dsimp only [p_real, mkDynOuterSessRedParams]; rw [(nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm]; exact hNat.toRB (by decide) (by have := hWin.2; omega))
    hPrim (fun pt => (hPt pt).le.trans hPt512) hDflt hWF (fun X hX => ⟨sessClass_queryBound X hX, sessClass_allGameQueries X hX⟩)
  dsimp only [p]; rw [hEqDyn]; exact hSimReal

/-- **Closed `#51` (`dynSimFig8`) `DynSessAdvSimHolesAt`** at `(dynSessionRAMReds …).simFig8`. -/
theorem dynSimFig8_simHoles {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WF_f8 t y → sharedWF_f8 Pt ℓ w n q t y) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8AnsCap ℓ q n) fig8CapNat
    let R_dyn := dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q
    let p := mkDynOuterSessRedParams C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q
      (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn
    DynSessAdvSimHolesAt WF_f8 (fig8SmWireBij ℓ Pt) (gameOf (SessG ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
      (sessionClassesAbs Pt ℓ w n q).sess p R_dyn := by
  intro hw0 qc R_dyn p
  exact mkOuterSimHoles hWin hPtF C K idA idB Dh encPt encT decT lam (fig8SmIface ℓ Pt) (fig8SmWireBij ℓ Pt) qc R_dyn (elimDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (dynSimFig8RealExt C K Dh encPt encT decT lam qep q))
    (by dsimp only [R_dyn, dynSimFig8]; rw [dynSimFig8Ext_eq_real hℓ])
    (fig8ChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
    (fun k s => s.2 = (idA, idB) ∧ F8Reach ℓ q k s.1 ∧ True)
    (dynSimFig8_natCodecHolesRB_extra hWin hLaw hPtF hℓ hq32 hW C K idA idB Dh encPt encT decT lam (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial))
    (fun g' _ _ o ho hy => by
      rcases g' with g₁ | (g₂ | _)
      · dsimp only [fig8ChalAnsA_opCap, sessAnsPred_opCap]; rw [ho]; exact hy
      · rcases g₂ with ⟨s, h⟩
        rcases s with _ | _ | (_ | _ | _ | _)
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · injection ho with hEq; subst hEq; exact hy
      · cases ho)
    (fun g₀ x' => f8Default_chalAns_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capPrim := 0) (capTag := fig8AnsCap ℓ q n) g₀ (by cases g₀ <;> simp only [fig8AnsCap] <;> omega) x')
    (fun g₀ x' y hy => sharedWF_f8_imp_fig8ChalAnsA_at (capPrim := 0) g₀ le_rfl x' y (hWF _ y hy))

/-- **Closed `#52` (`dynSimDeliverForge`) `DynSessAdvSimHolesAt`** at
`(dynSessionRAMReds …).simDeliverForge`. -/
theorem dynSimDeliverForge_simHoles {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WF_df t y → sharedWF_df Pt ℓ w n q t y) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n) fig8CapNat
    let R_dyn := dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q
    let p := mkDynOuterSessRedParams C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n q
      (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn
    DynSessAdvSimHolesAt WF_df (fig8SmDFWireBij ℓ Pt) (gameOf (SessG ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
      (sessionClassesAbs Pt ℓ w n q).sess p R_dyn := by
  intro hw0 qc R_dyn p
  exact mkOuterSimHoles hWin hPtF C K idA idB Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (fig8SmDFWireBij ℓ Pt) qc R_dyn (elimDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q))
    (by dsimp only [R_dyn, dynSimDeliverForge]; rw [dynSimDeliverForgeExt_eq_real hℓ])
    (dfChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    (fun k s => s.2 = (idA, idB) ∧ DFReach ℓ q k s.1 ∧ True)
    (dynSimDeliverForge_natCodecHolesRB_extra hWin hLaw hPtF hℓ hq32 hW C K idA idB Dh encPt encT decT lam (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial))
    (fun g' _ _ o ho hy => by
      rcases g' with g₁ | (g₂ | _)
      · dsimp only [dfChalAnsA_opCap, sessAnsPred_opCap]; rw [ho]; exact hy
      · rcases g₂ with ⟨s, h⟩
        rcases s with _ | _ | (_ | _ | _ | _)
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · injection ho with hEq; subst hEq; exact hy
      · cases ho)
    (dfDefault_chalAns_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capPrim := 0) (capTag := fig8DFAnsCap ℓ q n) (fun g₀ => by cases g₀ <;> simp only [fig8DFAnsCap] <;> omega))
    (fun g₀ x' y hy => sharedWF_df_imp_dfChalAnsA_at (capPrim := 0) g₀ le_rfl x' y (hWF _ y hy))

/-- **Closed `AdvEqW` agreement for dynamic `#51` (`simFig8`) + `#52` (`simDeliverForge`)** on
`dynSessionMapsAt … (dynSessionRAMReds …)` (discharging the first two conjuncts of
`DynSessionRemainingHoles.outerDF_rest_congr_and_agree`). -/
theorem dynSessionMapsAt_outerSims_agree {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun j => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) (atomicSpqrStateSplitTbl ℓ Pt w) n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun j => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) (atomicSpqrStateSplitTbl ℓ Pt w) n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let wf := dynCanonicalWFits Pt ℓ w n C qep q
    let Kc := sessionClassesAbs Pt ℓ w n q
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      (atomicSpqrStateSplitTbl ℓ Pt w) hop2PrgParams hop2PrfParams xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    (∀ X, Kc.sess X → AdvEqW wf.f8 (M.simFig8 X) (M_cl.simFig8 X)) ∧
    (∀ X, Kc.sess X → AdvEqW wf.df (M.simDeliverForge X) (M_cl.simDeliverForge X)) := by
  intro hw0 wf Kc P_args R_dyn M M_cl
  have hBId := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT 0 qep q
  have hQOut := outerDFQOutBounds_of_bounded n qep q hBId
  have hSessN : ∀ X, Kc.sess X → (qbClasses Pt ℓ n q).sess X :=
    fun _ hX => hX.1.1
  let qcF8 := f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := 0) w hw0 (sessOpAnsCap ℓ)
    (fig8AnsCap ℓ q n) fig8CapNat
  let rF8 := dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT 0 qep q
  let pF8 := mkDynOuterSessRedParams C K Dh encPt encT decT 0 (fig8SmIface ℓ Pt) w hw0 n q
    (atomicSpqrStateSplitTbl ℓ Pt w) qcF8 rF8
  let qcDF := dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := 0) w hw0 (sessOpAnsCap ℓ)
    (fig8DFAnsCap ℓ q n) fig8CapNat
  let rDF := dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT 0 qep q
  let pDF := mkDynOuterSessRedParams C K Dh encPt encT decT 0 (fig8SmIfaceDF ℓ Pt) w hw0 n q
    (atomicSpqrStateSplitTbl ℓ Pt w) qcDF rDF
  refine ⟨?_, ?_⟩
  · intro X hX
    exact compileDynSessAdv_runAdv_wOpSamp (rIn := dynInTy .unit)
      (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt)
      (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ())
      w q q (ratchetCostBudgetN q (qep + 1)) Kc.sess pF8 rF8
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).simFig8
      (fun Z => dynSimFig8_eval C K Dh encPt encT decT 0 idA idB qep q (fun _ => Z))
      (dynSimFig8_wOpSamp_le C K Dh encPt encT decT 0 qep q)
      (dynSimFig8_simHoles hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0
        (fun _ _ hy => hy))
      X hX (hQOut.simFig8 X (hSessN X hX))
  · intro X hX
    exact compileDynSessAdv_runAdv_wOpSamp (rIn := dynInTy .unit)
      (fig8SmDFWireBij ℓ Pt) (fig8SmDF_fwdU ℓ Pt)
      (gameOf (SessG ℓ)) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ())
      w q q (ratchetCostBudgetN q (qep + 1)) Kc.sess pDF rDF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT 0 qep q).simDeliverForge
      (fun Z => dynSimDeliverForge_eval C K Dh encPt encT decT 0 idA idB qep q (fun _ => Z))
      (dynSimDeliverForge_wOpSamp_le C K Dh encPt encT decT 0 qep q)
      (dynSimDeliverForge_simHoles hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0
        (fun _ _ hy => hy))
      X hX (hQOut.simDeliverForge X (hSessN X hX))


end OuterSimsAgree

private theorem fst_eq_of_mem_gsupp_liftSessReC_ret_pair {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {hw0 : 0 < w}
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    (e₁ : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t₁)
    (e₂ : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t₂)
    (hq₁ : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e₁ = true)
    (ρ : Env Γ) (resP : (Ty.prod t₁ t₂).denote)
    (h : resP ∈ gsupp
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      Ans
      (wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 (.ret (.pair e₁ e₂))) ρ)) :
    resP.1 = e₁.eval ρ := by
  by_cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.pair e₁ e₂) = true
  · rw [liftSessReC_ret_qFree C K Dh encPt encT decT lam I hw0 (.pair e₁ e₂) hq] at h
    rw [eq_of_mem_gsupp_ret h]; rfl
  · have he₁ : liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) e₁ = .ret e₁ := by
      cases e₁ with
      | op o a =>
          simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq₁
          simp [liftE, guardQ, qFree, hq₁.1, hq₁.2]
      | _ => simp [liftE, guardQ, hq₁]
    have h1 : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (.ret (.pair e₁ e₂)) =
        liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (.bind (.ret e₁)
            (.bind (.ret (e₂.renameM (fun ⦃_⦄ v => v.succ)))
              (.ret (.pair (.var (.succ .zero)) (.var .zero))))) := by
      dsimp only [liftC, liftE, guardQ, Comp.wk1]
      rw [Bool.eq_false_iff.mpr hq]
      simp only [Bool.false_eq_true, ↓reduceIte, he₁,
        ← liftE_renameM_eq (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          e₂ (fun ⦃_⦄ v => v.succ)]
      rfl
    have hDrop : ∀ {x₁ x₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Γ (.prod t₁ t₂)}
        (_ : x₁ = x₂) (hn₁ : noSamp isSamplePt x₁ = true) (hn₂ : noSamp isSamplePt x₂ = true),
        dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) x₁ hn₁ =
          dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) x₂ hn₂ := by
      rintro _ _ rfl _ _; rfl
    have hEq : liftSessReC C K Dh encPt encT decT lam I hw0 (.ret (.pair e₁ e₂)) =
        liftSessReC C K Dh encPt encT decT lam I hw0
          (.bind (.ret e₁)
            (.bind (.ret (e₂.renameM (fun ⦃_⦄ v => v.succ)))
              (.ret (.pair (.var (.succ .zero)) (.var .zero))))) := by
      dsimp only [liftSessReC]
      rw [hDrop h1 _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) _)]
    rw [hEq, liftSessReC_bind_local, liftSessReC_bind_local,
      liftSessReC_ret_qFree C K Dh encPt encT decT lam I hw0 e₁ hq₁,
      liftSessReC_ret_qFree C K Dh encPt encT decT lam I hw0
        (.pair (.var (.succ .zero)) (.var .zero)) rfl] at h
    dsimp only [wireEval] at h
    obtain ⟨x₁, hx₁, hrest⟩ := mem_gsupp_bind_iff.mp h
    obtain ⟨x₂, _, hret⟩ := mem_gsupp_bind_iff.mp hrest
    have hx₁Eq : x₁ = e₁.eval ρ := mem_gsupp_pure_iff.mp hx₁
    have hresEq : resP = (x₁, x₂) := mem_gsupp_pure_iff.mp hret
    rw [hresEq, hx₁Eq]

private theorem liftSessReC_eq_dfsokLift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    liftSessReC C K Dh encPt encT decT lam I hw0 c =
      Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC
        C K Dh encPt encT decT lam I hw0 c := rfl

attribute [local irreducible] liftSessReC
  Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC gsupp
  simFig8HaltedInitC simFig8HaltedFinishC
  simDeliverForgeInitHaltedC simDeliverForgeFinishHaltedC
  simFig8HaltedRawStepCExt dfStepHaltedCExt
  Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemOnDeliverPostAtomicE
  Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8HaltedStepSendC
  Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr.simFig8StepCorrC
  Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew.simFig8RecvNewSpec_of_fwd
  Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec
  Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec
  Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost.recvHookOfBranchesC
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfSendStepHaltedC
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd.dfRecvHookC
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr.simDeliverForgeSendCorrSpec
  Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost.dfCorrStepC
  f8SessQueryCodeAll_opCap dfSessQueryCodeAll_opCap sessSpqrExtCode atomicSpqrStateSplitTbl

/-! ### Closed `SessHonestAns (128 * ℓ + 2 ^ 27) w` on `dynSimFig8` & `dynSimDeliverForge` -/

private theorem dynRed_handle_gsupp_to_stat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {hw0 : 0 < w}
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (R_ext : CostedReduction (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (st : R_ext.σ.denote) (gq : (SessG ℓ).Domain)
    (v : ((e2eSessionCodec ℓ Pt).R.prod ((R_ext.σ.prod (IdsT ℓ Pt)))).denote)
    (hv : v ∈ gsupp
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      Ans
      (wireEval (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (elimDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R_ext))).handle
        (.cons (st, (idA, idB)) (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)))) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    ∃ resP ∈ gsupp J_re Ans
      (wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 (instDynRed SL idA idB R_ext).handle)
        (.cons st (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
      resP ∈ gsupp J_re Ans
        (wireEval (reSampR f
          (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (instDynRed SL idA idB R_ext))).handle
          (.cons st (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) ∧
      v.1 = resP.1 := by
  intro SL f J_re
  let R_dyn := elimDynRed SL R_ext
  let R_stat := instDynRed SL idA idB R_ext
  obtain ⟨_, hWE_step, _⟩ := wireEval_liftSessReC_elimDynRed_phases
    C K Dh encPt encT decT lam I hw0 idA idB R_ext
  have hWEEq : wireEval (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_dyn)).handle
        (.cons (st, (idA, idB)) (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) =
      ((wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 R_stat.handle)
          (.cons st (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) >>=
        fun p => pure (p.1, (p.2, (idA, idB)))) :=
    (congrArg (fun c => wireEval c _) (reSampR_liftSessBaseRed_handle_eq R_dyn)).trans
      (hWE_step st ((e2eSessionCodec ℓ Pt).qenc gq))
  obtain ⟨p, hp, hv_eq⟩ :=
    mem_gsupp_bind_iff.mp ((congrArg (fun m => v ∈ gsupp J_re Ans m) hWEEq).mp hv)
  cases mem_gsupp_pure_iff.mp hv_eq
  have hp_st : p ∈ gsupp J_re Ans
      (wireEval (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_stat)).handle
        (.cons st (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) :=
    (congrArg (fun c => p ∈ gsupp J_re Ans (wireEval c _))
      (reSampR_liftSessBaseRed_handle_eq R_stat)).mpr hp
  exact ⟨p, hp, hp_st, rfl⟩

private theorem sessHonestAns_of_smRTFitsTS_nonInject {ℓ w : ℕ} {Pt : Type}
    (gq : (SessG ℓ).Domain)
    (v1 : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote)
    (hTS : smRTFitsTS ℓ Pt (outerSessTS ℓ) gq v1)
    (hInj : ∀ ij t' i' m, gq = .inl (.inr ij) →
      (e2eSessionCodec ℓ Pt).rdec (.inl (.inr ij)) v1 = some (.accepted t' i' m) →
      t' < 2 ^ (w - 2) ∧ i' < 2 ^ w) :
    SessHonestAns (128 * ℓ + 2 ^ 27) w gq ((e2eSessionCodec ℓ Pt).rdec gq v1) := by
  rcases gq with (((tr | ch) | dl) | ij) | cr
  · cases hr : (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inl (.inl tr)))) v1 with
    | none => trivial
    | some c =>
        dsimp only [smRTFitsTS, outerSessTS] at hTS
        dsimp only [e2eSessionCodec] at hr
        rw [hr] at hTS
        have hlen : ((OracleRangeCodec.codec (G := SessG ℓ)
            (.inl (.inl (.inl (.inl tr))))).encode (some c)).length =
            (BitCodec.encode c).length + 1 := rfl
        rw [hlen] at hTS
        dsimp only [SessHonestAns]
        omega
  · cases hr : (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inl (.inr ch)))) v1 with
    | none => trivial
    | some c =>
        dsimp only [smRTFitsTS, outerSessTS] at hTS
        dsimp only [e2eSessionCodec] at hr
        rw [hr] at hTS
        have hlen : ((OracleRangeCodec.codec (G := SessG ℓ)
            (.inl (.inl (.inl (.inr ch))))).encode (some c)).length =
            (BitCodec.encode c).length + 1 := rfl
        rw [hlen] at hTS
        dsimp only [SessHonestAns]
        omega
  · trivial
  · cases hr : (e2eSessionCodec ℓ Pt).rdec (.inl (.inr ij)) v1 with
    | none => trivial
    | some rr =>
        cases rr with
        | rejected => trivial
        | accepted t' i' m => exact hInj ij t' i' m rfl hr
  · trivial

private theorem accepted_bounds_of_sat_recvResult {ℓ w q j : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    {rr? : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote}
    (hsat : Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
      ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?)
    {t' i' : ℕ} {m : Option (Plain ℓ)}
    (hr : rr?.map recvResultDec = some (.accepted t' i' m)) :
    t' < 2 ^ (w - 2) ∧ i' < 2 ^ w := by
  have hnc62 : natCap (j + 1) < 2 ^ 62 := by
    dsimp only [natCap]
    have hqlt : q + 1 < 2 ^ 32 := by linarith
    have hjm : (j + 1) * 25010 ≤ 2 ^ 32 * 25010 := Nat.mul_le_mul_right 25010 (by linarith)
    have hc : (2 : ℕ) ^ 60 + 2 ^ 32 * 25010 < 2 ^ 62 := by norm_num
    linarith
  have h62_w2 : 2 ^ 62 ≤ 2 ^ (w - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw2_w : 2 ^ (w - 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  rcases rr? with _ | (_ | ⟨ep, idx, _⟩)
  · cases hr
  · cases hr
  · dsimp only [Option.map, recvResultDec] at hr
    injection hr with hr'
    injection hr' with htEq hiEq _
    subst htEq; subst hiEq
    exact ⟨lt_of_le_of_lt hsat.1 (lt_of_lt_of_le hnc62 h62_w2),
      lt_of_le_of_lt hsat.2.1 (lt_of_lt_of_le hnc62 (h62_w2.trans hw2_w))⟩

private theorem wireEval_renameM_top1_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {a t : Ty S}
    {ξ : ∀ ⦃u⦄, Var [a] u → Var (a :: Γ) u}
    (c : Comp O I [a] t) (x : a.denote) (ρ : Env Γ) (hξ0 : ξ Var.zero = Var.zero) :
    wireEval (c.renameM ξ) (.cons x ρ) = wireEval c (.cons x .nil) :=
  wireEval_renameM_eq (ρ₁ := .cons x .nil) (ρ₂ := .cons x ρ) ξ c fun _ idx => by
    rcases idx with _ | w
    · rw [hξ0]; rfl
    · exact nomatch w

private theorem mem_gsupp_renameM_top1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (A : AnsPred I) {Γ : List (Ty S)} {a t : Ty S}
    {ξ : ∀ ⦃u⦄, Var [a] u → Var (a :: Γ) u}
    (c : Comp O I [a] t) (x : a.denote) {ρ : Env Γ} (outP : t.denote)
    (hout : outP ∈ gsupp I A (wireEval (c.renameM ξ) (.cons x ρ)))
    (hξ0 : ξ Var.zero = Var.zero) :
    outP ∈ gsupp I A (wireEval c (.cons x .nil)) :=
  (congrArg (fun m => outP ∈ gsupp I A m) (wireEval_renameM_top1_eq c x ρ hξ0)).mp hout

private theorem mem_gsupp_simHaltedStepDispatchC_inject {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {hw0 : 0 < w}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {Ans : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    (cSend : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt))
      [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt)))
    (cCorr : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt))
      [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (cRecv : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt))
      [Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost.recvHookInpT ℓ Pt]
      (recvOutT ℓ Pt))
    (st : (simHaltedT ℓ Pt).denote) (ij : CryptoGames.Party × Bytes)
    (resP : ((smRT (ℓ := ℓ) (Pt := Pt) GhostStT).prod (simHaltedT ℓ Pt)).denote)
    (hp : resP ∈ gsupp
      (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      Ans
      (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simHaltedStepDispatchC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) q cSend cCorr cRecv))
        (.cons st (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil)))) :
    ∃ outP ∈ gsupp
      (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      Ans
      (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 cRecv)
        (.cons (st.1, (ij.1 == .B, (ij.2, false))) .nil)),
      resP.1 = (none, (outP.1, none)) := by
  let ρ₀ : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] :=
    .cons st (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil)
  have hExtrVal : (extractHaltedRecvOptE (ℓ := ℓ) (Pt := Pt) :
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _).eval ρ₀ =
      some (ij.1 == .B, (ij.2, false)) := by
    rcases ij with ⟨pr, ct⟩; cases pr <;> rfl
  dsimp only [simHaltedStepDispatchC] at hp
  rw [liftSessReC_caseOpt_qFree _ _ _ _ _ _ _ _ _ _ rfl] at hp
  dsimp only [wireEval] at hp
  rw [hExtrVal] at hp
  dsimp only [callSub1C, wkTop1Comp] at hp
  rw [liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local,
    liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
    liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
    liftSessReC_renameM] at hp
  simp only [wireEval, mem_gsupp_bind_iff] at hp
  obtain ⟨jOpt, _, outP, ⟨argP, harg, hout⟩, hp_eq⟩ := hp
  have hp_ret : resP.1 = (none, (outP.1, none)) :=
    fst_eq_of_mem_gsupp_liftSessReC_ret_pair C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      _ _ rfl _ resP hp_eq
  have hargEq : argP = (st.1, (ij.1 == .B, (ij.2, false))) := mem_gsupp_pure_iff.mp harg
  subst hargEq
  exact ⟨outP, mem_gsupp_renameM_top1 _ Ans
    (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 cRecv)
    (st.1, (ij.1 == .B, (ij.2, false))) outP hout rfl, hp_ret⟩

private theorem mem_gsupp_dfStepHalted_inject {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {hw0 : 0 < w}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {Ans : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    {recvT idxT : Ty (atomicSig ℓ Pt)}
    (cSend : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt))
      (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfSendArgTH ℓ Pt ::
        [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfHaltedT ℓ Pt)))
    (eIdx : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfRecvArgTH ℓ Pt ::
        .sum
          (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfRecvArgTH ℓ Pt)
          .bool ::
        [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) idxT)
    (heIdxQ : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) eIdx = true)
    (cRecv : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt))
      [Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost.dfRecvInT ℓ Pt]
      (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) recvT))
    (eNextSt : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) recvT :: idxT ::
        Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfRecvArgTH ℓ Pt ::
        .sum
          (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfRecvArgTH ℓ Pt)
          .bool ::
        [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
      (dfHaltedT ℓ Pt))
    (cCorr : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt))
      (.bool ::
        .sum
          (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfRecvArgTH ℓ Pt)
          .bool ::
        [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfHaltedT ℓ Pt)))
    (st : (dfHaltedT ℓ Pt).denote) (ij : CryptoGames.Party × Bytes)
    (resP : ((smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))).prod (dfHaltedT ℓ Pt)).denote)
    (hp : resP ∈ gsupp
      (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))
      Ans
      (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (.caseSum (classifySmQEH (ℓ := ℓ) (Pt := Pt) (.var (.succ .zero))) cSend
          (.caseSum (.var .zero)
            (.bind (.ret eIdx)
              (.bind
                (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
                  (wkTop1CompH cRecv))
                (.ret (.pair (smRRecvPackEH (.fst (.var .zero))) eNextSt))))
            cCorr)))
        (.cons st (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil)))) :
    ∃ outP ∈ gsupp
      (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))
      Ans
      (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 cRecv)
        (.cons (st.1, (ij.1 == .B, (ij.2, false))) .nil)),
      resP.1 = (none, (outP.1, none)) := by
  let ρ₀ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] :=
    .cons st (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil)
  have hClsVal : (classifySmQEH (ℓ := ℓ) (Pt := Pt) (.var (.succ .zero)) :
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _).eval ρ₀ =
      .inr (.inl (ij.1 == .B, (ij.2, false))) := by
    rcases ij with ⟨pr, ct⟩; cases pr <;> rfl
  rw [liftSessReC_caseSum_qFree _ _ _ _ _ _ _ _ _ _ rfl] at hp
  dsimp only [wireEval] at hp
  rw [hClsVal] at hp
  rw [liftSessReC_caseSum_qFree _ _ _ _ _ _ _ _ _ _ rfl] at hp
  dsimp only [wireEval, Expr.eval, wkTop1CompH] at hp
  have hget0 : (Env.cons
      (t := (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfRecvArgTH ℓ Pt).sum .bool)
      (.inl (ij.1 == .B, (ij.2, false))) ρ₀).get .zero =
      .inl (ij.1 == .B, (ij.2, false)) := rfl
  rw [hget0] at hp
  dsimp only [] at hp
  rw [liftSessReC_bind_local, liftSessReC_bind_local, liftSessReC_bind_local,
    liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ heIdxQ,
    liftSessReC_ret_qFree _ _ _ _ _ _ _ _ _ _ rfl,
    liftSessReC_renameM] at hp
  simp only [wireEval, mem_gsupp_bind_iff] at hp
  obtain ⟨jOpt, _, outP, ⟨argP, harg, hout⟩, hp_eq⟩ := hp
  have hp_ret : resP.1 = (none, (outP.1, none)) :=
    fst_eq_of_mem_gsupp_liftSessReC_ret_pair C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      _ _ rfl _ resP hp_eq
  have hargEq : argP = (st.1, (ij.1 == .B, (ij.2, false))) := mem_gsupp_pure_iff.mp harg
  subst hargEq
  exact ⟨outP, mem_gsupp_renameM_top1 _ Ans
    (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 cRecv)
    (st.1, (ij.1 == .B, (ij.2, false))) outP hout rfl, hp_ret⟩

/-- **Closed `SessHonestAns (128 * ℓ + 2 ^ 27) w` on dynamic `#51` (`dynSimFig8RealExt`)**:
every `gsupp` output of `R_dyn_re.handle` on a reachable `F8Reach` state satisfies
`SessHonestAns (128 * ℓ + 2 ^ 27) w`. -/
private theorem inj_bytes_len_le {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] (ij : CryptoGames.Party × Bytes) (hQ : Q_sess ℓ n (Sum.inl (Sum.inr ij))) :
    ij.2.length ≤ L_inj ℓ n := by
  have henc : (false :: true :: (BitCodec.encode ij.1 ++ BitCodec.encode ij.2)).length ≤ n := hQ
  simp only [List.length_cons, List.length_append] at henc
  have hcLen : (BitCodec.encode ij.2).length = 9 * ij.2.length + 1 := Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length ℓ Pt 32 ij.2
  rw [hcLen] at henc
  exact ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)).trans (Nat.le_add_right _ _)

theorem dynSimFig8_sessHonestAns {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimFig8RealExt C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R_dyn)
    let Ans : AnsPred J_re :=
      fig8ChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
        (fig8AnsCap ℓ q n) fig8CapNat
    ∀ k (st0 : (simHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) gq,
      k < q → st0.2 = (idA, idB) → F8Reach ℓ q (k + 1) st0.1 → Q_sess ℓ n gq →
      ∀ v ∈ gsupp J_re Ans (wireEval R_dyn_re.handle
          (Env.cons st0 (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
        SessHonestAns (128 * ℓ + 2 ^ 27) w gq ((e2eSessionCodec ℓ Pt).rdec gq v.1) := by
  intro hw0 SL R_dyn J f J_re R_dyn_re Ans k ⟨st, ids⟩ gq hk hids hR hQ v hv; subst hids
  obtain ⟨hPt512, hPt0⟩ := ptBitsOf_spec hPtF; have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt0 p).le.trans hPt512
  obtain ⟨resP, hp, hp_st, hv1Eq⟩ := dynRed_handle_gsupp_to_stat (hw0 := hw0) (Ans := Ans) C K idA idB Dh encPt encT decT lam (fig8SmIface ℓ Pt) (dynSimFig8RealExt C K Dh encPt encT decT lam qep q) st gq v hv
  rw [hv1Eq]
  have hsVal := f8Reach_valFitsW hWin.1 hℓ hq32 (Nat.succ_le_of_lt hk) hR
  have hqVal := valFitsW_smQenc (Pt := Pt) hWin.1 hℓ hW gq hQ
  refine sessHonestAns_of_smRTFitsTS_nonInject gq resP.1 ((simFig8Real_outerSimPkg hWin hLawfulPt hPt hℓ hq32 hW C K idA idB Dh encPt encT decT lam).outFitsTS k gq st hk hQ hR hsVal hqVal resP hp_st) ?_
  intro ij t' i' m hgq hr; subst hgq
  rw [instDynRed_dynSimFig8RealExt_handle hℓ] at hp
  let qep' := min qep (q + 4); let j := q - (k + 1); have hjLt : j < q := by omega
  have hW' := ramWidthOK_mono_qep (Nat.min_le_left qep (q + 4)) hW
  have hWio : Fits w (400 * L_inj ℓ n + 2 ^ 31) := fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.le_add_right _ 8)) _) (fits_wire_of_ramWidthOK hℓ hW').1
  obtain ⟨outP, hout, hp_ret⟩ := mem_gsupp_simHaltedStepDispatchC_inject C K Dh encPt encT decT lam _ _ _ st ij resP hp
  have hhookOK := recvHookOfBranchesC_sessOK hWin.1 hWin.2 hPt hℓ idA idB (fig8AnsCap ℓ q n) (fits_fig8AnsCap hWin hℓ hq32 hW') Ans
    (f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
    (f8SessQueryCodeAll_opCap_suite hw0 hWin.2 (fig8AnsCap ℓ q n)) (f8CryptoQuerySuite_opCap C K Dh encPt encT decT lam hw0 (fig8AnsCap ℓ q n))
    qep' q j (L_inj ℓ n) hq32 hjLt (fits_qep'_succ hWin.1 hq32) (Nat.le_add_left _ _) hWio
    (P := fun ρh => envHd ρh = (st.1, (ij.1 == .B, (ij.2, false)))) (fun ρh hEq => by rw [hEq]; exact ⟨hR.1.1, hR.2, inj_bytes_len_le (Pt := Pt) ij hQ⟩)
  rw [liftSessReC_eq_dfsokLift] at hout
  have hsat := (hhookOK.post (.cons (st.1, (ij.1 == .B, (ij.2, false))) .nil) rfl ⟨⟨hsVal.1, by rcases ij with ⟨pr, _⟩; cases pr <;> exact ⟨trivial, hqVal.2, trivial⟩⟩, trivial⟩ outP hout).1
  exact accepted_bounds_of_sat_recvResult hWin.1 hq32 hjLt hsat (by rwa [hp_ret] at hr)

/-- **Closed `SessHonestAns (128 * ℓ + 2 ^ 27) w` on dynamic `#52` (`dynSimDeliverForgeRealExt`)**:
every `gsupp` output of `R_dyn_re.handle` on a reachable `DFReach` state satisfies
`SessHonestAns (128 * ℓ + 2 ^ 27) w`. -/
theorem dynSimDeliverForge_sessHonestAns {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f
      (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
    let Ans : AnsPred J_re :=
      dfChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
        (fig8DFAnsCap ℓ q n) fig8CapNat
    ∀ k (st0 : (dfHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) gq,
      k < q → st0.2 = (idA, idB) → DFReach ℓ q (k + 1) st0.1 → Q_sess ℓ n gq →
      ∀ v ∈ gsupp J_re Ans (wireEval R_dyn_re.handle
          (Env.cons st0 (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
        SessHonestAns (128 * ℓ + 2 ^ 27) w gq ((e2eSessionCodec ℓ Pt).rdec gq v.1) := by
  intro hw0 SL R_dyn J f J_re R_dyn_re Ans k ⟨st, ids⟩ gq hk hids hR hQ v hv; subst hids
  obtain ⟨hPt512, hPt0⟩ := ptBitsOf_spec hPtF; have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt0 p).le.trans hPt512
  obtain ⟨resP, hp, hp_st, hv1Eq⟩ := dynRed_handle_gsupp_to_stat (hw0 := hw0) (Ans := Ans) C K idA idB Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q) st gq v hv
  rw [hv1Eq]
  have hsVal := dfReach_valFitsW hWin.1 hℓ hq32 (Nat.succ_le_of_lt hk) hR
  have hqVal := valFitsW_smQenc (Pt := Pt) hWin.1 hℓ hW gq hQ
  refine sessHonestAns_of_smRTFitsTS_nonInject gq resP.1 ((simDeliverForgeReal_outerSimPkg hWin hLawfulPt hPt hℓ hq32 hW C K idA idB Dh encPt encT decT lam).outFitsTS k gq st hk hQ hR hsVal hqVal resP hp_st) ?_
  intro ij t' i' m hgq hr; subst hgq
  rw [instDynRed_dynSimDeliverForgeRealExt_handle hℓ] at hp
  let qep' := min qep (q + 4); let j := q - (k + 1); have hjLt : j < q := by omega
  have hW' := ramWidthOK_mono_qep (Nat.min_le_left qep (q + 4)) hW
  have hWire := fits_wire_of_ramWidthOK hℓ hW'
  have hbW : Fits w (400 * L_inj ℓ n + 2 ^ 31) := fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.le_add_right _ 8)) _) hWire.1
  let qc := dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  have hCrypto := dfCryptoQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0 (fig8DFAnsCap ℓ q n)
  obtain ⟨outP, hout, hp_ret⟩ := mem_gsupp_dfStepHalted_inject C K Dh encPt encT decT lam _ _ rfl _ _ _ st ij resP hp
  have hhookOK := dfRecvHookC_sessOK hWin.1 hWin.2 hPt hℓ idA idB (fig8DFAnsCap ℓ q n) (fits_fig8DFAnsCap hWin hℓ hq32 hW') Ans qc
    (dfQuerySuite_opCap_local (ℓ := ℓ) C K Dh encPt encT decT lam hw0 hWin.2 (fig8DFAnsCap ℓ q n)) qep' q j (L_inj ℓ n) (1650 * L_inj ℓ n + 2 ^ 40) (2 ^ 40 * (q + 1))
    hq32 hjLt (fits_qep'_succ hWin.1 hq32) (Nat.le_add_left _ _) hbW
    (parseRecvDF_sessOK_local hWin.1 hWin.2 hPt hℓ hbW idA idB Ans qc hCrypto)
    (knownSeedDF_sessOK_local hWin.1 hWin.2 hPt hℓ hq32 (Nat.le_of_lt hjLt) hWire.2 idA idB Ans qc hCrypto)
  rw [liftSessReC_eq_dfsokLift] at hout
  have hsat := (hhookOK.post (.cons (st.1, (ij.1 == .B, (ij.2, false))) .nil) ⟨hR.1.1, hR.2, inj_bytes_len_le (Pt := Pt) ij hQ⟩ ⟨⟨hsVal.1, by rcases ij with ⟨pr, _⟩; cases pr <;> exact ⟨trivial, hqVal.2, trivial⟩⟩, trivial⟩ outP hout).1
  exact accepted_bounds_of_sat_recvResult hWin.1 hq32 hjLt hsat (by rwa [hp_ret] at hr)

end SimHolesAgreeAndHonestAns

end Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim
