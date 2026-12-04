/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped, ratchetCostBudgetN, and Fig8AdvDF appear in public signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import TEmbed and liftRed appear in public signatures
public import Computational.Proofs.ReductionDsl.OpQuerySessBij  -- proof-setup: allow-public-import sessTblL appears in public signatures
public import Computational.Proofs.ReductionDsl.OpQueryWire  -- proof-setup: allow-public-import WireBij appears in public signatures
public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import compileCkaDFAtomic, compilePrngDFAtomic, and fig8CkaOpsShallow appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import CompXB and compReq appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import RedGenOK1 appears in public signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import QueryCode appears in public signatures
public import Computational.Proofs.WordRAM.Compile.InlineOps  -- proof-setup: allow-public-import InlineTbl appears in public default parameters
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in public default parameters
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, gsupp, and wireEval appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import Hmax and LayoutOK appear in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampI and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in public signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in public signatures
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.DslMaps  -- proof-setup: allow-public-import dslMaps appears in public congruence and agreement signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import castOpsComp, dynFig8SingleRed, and dynChallSimDF/dynBCka/dynBPrng/dynBCkaU/dynBPrngU appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8SmDFCodecCode, dynFig8XS, dynSessionRAMReds, and mkDynOuterDFRedParams appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import dynSessionMapsAt appears in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSinglePair, DynSessAdvSimHolesAt, and dynCanonicalWFits appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8CapNat appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, ptStbl, reSampEC, sessBaseIface, sessReSampFn, sessReSampWireBij, and withAtomicSmp appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessBaseExtCodeC and sessPureExtCode appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import wOpSamp appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8DFRMatch appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import ckaWireBij, fig8SmDFWireBij, and prngWireBij appear in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import wireBridgeT appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8DFAnsCap, sessQueryMaxF8, sessionClassesAbs, and sharedWF_df appear in public signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import AdvEq and AdvEqW appear in public signatures
public import Computational.Proofs.WordRAM.Session.NatFieldsFit  -- proof-setup: allow-public-import natFieldsFit appears in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import DFSimPkg, dfStepTD, and dfStepTS appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import outerDFQinOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerDFDelta, outerDFTD, outerDFTS, outerDFXF, outerDFXI, outerDFXS, outerDst, outerFB, and outerHB appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import ckaChalAnsA_opCap, ckaPrngAnsCap, ckaSessQueryCode_opCap, dfChalAnsA_opCap, dfSessQueryCode_opCap, prngChalAnsA_opCap, prngSessQueryCode_opCap, and sessOpAnsCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in public default parameters
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB appears in public signatures
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import mkSpkSessBaseParamsSpqr and mkSpkSessCoinParamsSpqr appear in public default parameters
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG
import Computational.Proofs.SessionCostedDF
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Session.ChallSimDFInst
import Computational.Proofs.WordRAM.Session.ClassesInst
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFCkaPkg
import Computational.Proofs.WordRAM.Session.OuterDFCkaUPkg
import Computational.Proofs.WordRAM.Session.OuterDFCongrW
import Computational.Proofs.WordRAM.Session.OuterDFPrngBucketPkg
import Computational.Proofs.WordRAM.Session.OuterDFPrngPkg
import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
import Computational.Proofs.WordRAM.Session.OuterDFReachWFSem
import Computational.Proofs.WordRAM.Session.OuterDFRedNodes
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Dynamic Single-Reduction `OuterDF` (`s4`, `Fig8DFG`) Closers (`Session/OuterDFDynSingleHoles`)

**Not trusted.** Discharges the per-reduction dynamic `DynSinglePair` witnesses, query and `wOpSamp`
bounds, standalone `LayoutOK` + `Δ` bounds, `NatCodecHolesRB` + `outMatch` + `InvN`-free step/finish
6-tuples, `DynSessAdvSimHolesAt` instances, and `AdvEq` congruence + agreement on `dynSessionMapsAt`
for all 5 `dynFig8SingleRed` dynamic `s4` (`Fig8DFG`) reductions (`#53–#55, #57–#58`):

1. **`§1. DynSinglePair` for `compileCkaDFAtomic`, `compilePrngDFAtomic`, and `#54, #55, #57, #58`**
   (alongside `#53` `DynSessionSlices.dynSinglePair_challSimDF`):
   relates `(v1SessionRedsHaltedClamped … defaultIdKey defaultIdKey …).<field>` and
   `(v1SessionRedsHaltedClamped … idA idB …).<field>` unconditionally.
2. **`§2. Lifted `wOpSamp`, syntactic `totalQueries`, and semantic `.eval` game-query bounds**:
   proves `(dynFig8SingleRed R₀).totalQueries = R₀.totalQueries`, syntactic game-query bounds
   (`≤ q` on `#53`, `≤ 2 + 2 * q` on `#54/#55/#57/#58`), semantic `.eval` `IsQueryBoundP` (`qOut`)
   bounds (`≤ q` on `#53`, `≤ 2 + 2 * q` on `#54/#57`, `≤ min (2 + 2 * q) (q + 3)` on `#55/#58`),
   and lifted `wOpSamp ≤ ratchetCostBudgetN q (qep + 1)` across all 5 families.
3. **`§3. Standalone `LayoutOK` + `Δ` bounds AND closed 6-tuple `NatCodecHolesRB` closers**:
   packages standalone `LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst` × 3 +
   `sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n`, standalone `outerDFTD ℓ n + (35 * cost + x) ≤
   outerDFDelta ℓ n q` × 3, and the 6-tuple `NatCodecHolesRB` + `Fig8DFRMatch ∧ Fig8ROutBound`
   (both at `q` and at `qep` under `q ≤ qep`) + `InvN`-free `xStep` / `xFin` / `fitsStep` /
   `fitsFin` on the shared `Reach_dyn` for `#53, #54, #55, #57, #58`.
4. **`§4. Closed `DynSessAdvSimHolesAt` & `AdvEq` congruence + agreement on `dynSessionMapsAt`**:
   discharges `DynSessAdvSimHolesAt` and end-to-end `AdvEq` RAM congruence + `dslMaps` agreement on
   `dynSessionMapsAt … (dynSessionRAMReds …)` for `#54` (`B_cka2`, `B_cka3`), `#55` (`B_prng2`,
   `B_prng3`), `#57` (`B_cka_u`), and `#58` (`B_prng_u`) (`0` open hypotheses).
5. **`§5. Named Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20`) & Regime B (`w = 192, ℓ = 999999,
   n = 2 ^ 130`) concrete `BitVec 256` witnesses**.

LEAVES: none (infrastructure for `s4` `BankedSessionSpecsS4` and `DynSessionSlices`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (FSAEADScheme Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun ckaHdrCtTy ckaIface ckaOps ckaSMCodecDF ckaSchemeOps ckaSig)
open CryptoGames.CKA.DDH (State)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (prngIface prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses boolEq isSomeE orE otherE pGet posEpoch posIdx
  posTy sendsInE)
open CryptoGames.SM.Construction (Header Mode bucketParPaperAuthCfgEC ckaRevealC fsEsTy healEpoch
  hooksCKABucketParPaperC hooksCKAC hooksCKAShiftedC hooksPRNGBucketSplitPaperC hooksPRNGC
  initPRNGBucketHybridEStateC isHonestHdrPRNGBucketE privValidUniE prngBucketHsLc
  prngBucketRevealSplitC prngBucketStartRecvSplitC prngBucketStartSendC
  redCKAAuthDFPaperBucketProgGen redCKAAuthDFPaperProg redCKAAuthDFShiftedPaperGenProg
  redPRNGAuthDFPaperBucketSplitProgGen redPRNGAuthDFPaperProg redPRNGAuthDFShiftedPaperGenProg)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy authOutE cAcceptE cAfterCorrE cAfterCorrShiftedE
  cAuthOKE cChallContainsE cCompContainsE cCorrAllowedE cCorrAllowedPaperE cEpMgmtE cGsB cGsEpoch
  cGsIdx cGsSetStP cGsSetWin cGsSt cGsTy cGsWin cInTransitE cMustBeCorrectE cRecMsg cRecPos cRecTy
  cRecordE cSafeChE cSafeInjE cTrivialB1E cTrivialE challEC commitEC corrDoomE corrECPaper
  corrECShiftedPaper deliverEC deliverForgeEC deliverForgeECB1 deliverForgeECGen esAbort esG esH
  esMk esSetAbort esSetG esSetH esTy hdrEqE implECDFPaper implECDFShiftedPaperGen implECPaper
  implECShiftedPaperGen injectEC injectECB1 injectECGen leakDoomE modeCfgEC optNatLit privValidE
  transmitEC vRecvC vRecvStep1C vSendC vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpTcur
  vpTcurNat vpTy vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes Fig8AdvDF idsOf ratchetCostBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG PrngG PtPrfG SessPrimArgs advWire gameOf runAdv
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK
  RAMWordWindow TransducerWireSpec nativeGameCodecR)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec IdKey Iface Ops Sig Ty Var
  atomicFig8Ops atomicPureOps atomicSessionOps atomicSig ckaTargetIface extractPtPrfBaseIface
  fig8SmCodec fig8SmCodecDF fig8SmIfaceDF liftRen prngTargetIface)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bitVec lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.Fig8Atomic (fsAtomicB idKeyLitExpr idKeyLitExpr_cost
  idKeyLitExpr_eval)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij liftRed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro ckaPureAuxBundle
  compileCkaDFAtomic compilePrngDFAtomic fig8CkaOpsShallow prngPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (redCKAAuthDFCasePaperAtomicProg
  redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyPrngDFShallowProg
  dummyPrngStage2AtomicProg redCKAAuthDFPaperBucketAtomicProg
  redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFRed clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (challSimDF_pkg_ruled
  outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (auxTailRen castOpsComp castOpsExpr
  dynBCka dynBCka_eval dynBCkaU dynBCkaU_eval dynBPrng dynBPrng_eval dynBPrngU dynBPrngU_eval
  dynChallSimDF dynChallSimDF_eval dynFig8SingleRed dynHop2PrfRedKTier1 dynHop2PrgRedKTier1
  dynPureAuxBind dynPureAuxInit mkInitOnlyDynRed valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynBCka_gen_session
  dynBCkaU_gen_session dynBPrng_gen_session dynBPrngU_gen_session dynChallSimDF_gen_session
  dynFig8SmDFCodecCode dynFig8XS dynSessionRAMReds mkDynOuterDFRedParams
  phaseDesCode_dynInUnit_desOK)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSessAdvSimHolesAt DynSinglePair
  compileDynFig8Adv_congrW_at compileDynFig8Adv_runAdv_wOpSamp dynCanonicalWFits
  dynChallSimDF_simHoles dynSessAdvSimHolesAt_of_redHolesRB_opCap dynSinglePair_challSimDF)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv fig8ToSessOps
  fig8ToSessOps_eval inlOpsE inlOpsE_cost inlOpsE_eval inlOpsRed liftSessBaseRed ptStbl reSampEC
  sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessRedParams reSampQC sessBaseExtCodeC
  sessPureExtCode sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (outerDFQOutBounds_clamped
  outerDFQOutBounds_of_bounded)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch fig8SmDFR_decR_eq_rdec
  fig8SmRTSer fig8SmSer_bool_serNatOKP fig8SmSer_unit_serNatOKP nativeWire_decodeOut_eq
  phaseDesCode_bool_desOK)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (compNodes_phases_le_fig8SrcNodes_of_le
  fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8_hQMaxFit)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmDFCodecCode_step_desOK_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaTarget_fwdU ckaWireBij fig8SmDFWireBij
  prngTarget_fwdU prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap sessQueryMaxF8 sessionClassesAbs
  sharedWF_df)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW advEqW_true_iff)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalQC_at dfChalQC_at_rQ_le)
open Computational.Proofs.WordRAM.Session.OuterDFCkaPkg (dfPkg_B_cka2 dfPkg_B_cka3)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUPkg (B_cka_u_pkg_ruled)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound
  dfStepTD dfStepTS fig8SmRSerCode_serNatOKP_outBound)
open Computational.Proofs.WordRAM.Session.OuterDFPrngBucketPkg (dfPkg_B_prng_u)
open Computational.Proofs.WordRAM.Session.OuterDFPrngPkg (dfPkg_B_prng2 dfPkg_B_prng3)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (
  allGameQueries_dfQueryFit_of_sessionClassesAbs dfQueryFit)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFSem (
  v1SessionRedsHaltedClamped_B_cka_dslRedWFit v1SessionRedsHaltedClamped_B_cka_u_dslRedWFit
  v1SessionRedsHaltedClamped_B_prng_dslRedWFit v1SessionRedsHaltedClamped_B_prng_u_dslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFRedNodes (ckaOpCap_queryR outerHLay_of_nodes
  prngOpCap_queryR)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_cka2 outerDFHCost_B_cka3
  outerDFHCost_B_cka_u outerDFHCost_B_prng2 outerDFHCost_B_prng3 outerDFHCost_B_prng_u
  outerDFHCost_challSimDF)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (OuterDFHCost outerDFClass_hAdv outerDFQinOf
  outerDFQinOf_hQin)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFDelta outerDFTD outerDFTS
  outerDFXF outerDFXI outerDFXS outerDst outerFB outerHB outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap cka_chalAns_opCap dfChalAnsA_opCap dfChalQC_tight dfSessQueryCode_opCap
  mkSessQueryCodeOfChal_opCap_queryR prngChalAnsA_opCap prngSessQueryCode_opCap prng_chalAns_opCap
  sessAnsPred_opCap sessOpAnsCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessInlineExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (mkSpkSessBaseParamsSpqr
  mkSpkSessCoinParamsSpqr)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (nativeRC_reSampR_eq)

namespace Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)

/-! ## §1. `DynSinglePair` for `compile{CkaDF,PrngDF}Atomic` and `#54, #55, #57, #58` -/

section CastPureAux

private theorem compilePureAuxExpr_castOpsExpr {S₁ S₂ : Sig} {Op : Type} {dom cod : Op → Ty S₁}
    {ev₁ ev₂ : (o : Op) → (dom o).denote → (cod o).denote} {cost₁ cost₂ : Op → ℕ} {sz₁ sz₂ : Op → ℕ}
    {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (fS : S₁.Base → Ty S₂) (opM₁ opM₂ : (o : Op) → Expr O₂ [mapTy fS (dom o), auxT] (mapTy fS (cod o)))
    (sM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy fS (I₁.smp.sDom s), auxT] (mapTy fS (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy fS (I₁.dom g), auxT] (mapTy fS (I₁.cod g))) (hop : ∀ o, opM₁ o = opM₂ o)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩ Γ t) : compilePureAuxExpr
      (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩) fS opM₁ sM qM) e =
      compilePureAuxExpr (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩) fS opM₂ sM qM)
        (castOpsExpr (ev₂ := ev₂) (cost₂ := cost₂) (sz₂ := sz₂) e) := by
  cases funext hop
  induction e <;> simp only [castOpsExpr, compilePureAuxExpr, *]

private theorem compilePureAuxComp_castOpsComp {S₁ S₂ : Sig} {Op : Type} {dom cod : Op → Ty S₁}
    {ev₁ ev₂ : (o : Op) → (dom o).denote → (cod o).denote} {cost₁ cost₂ : Op → ℕ} {sz₁ sz₂ : Op → ℕ}
    {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (fS : S₁.Base → Ty S₂) (opM₁ opM₂ : (o : Op) → Expr O₂ [mapTy fS (dom o), auxT] (mapTy fS (cod o)))
    (sM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy fS (I₁.smp.sDom s), auxT] (mapTy fS (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy fS (I₁.dom g), auxT] (mapTy fS (I₁.cod g))) (hop : ∀ o, opM₁ o = opM₂ o)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩ I₁ Γ t) : compilePureAuxComp
      (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩) fS opM₁ sM qM) c =
      compilePureAuxComp (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩) fS opM₂ sM qM)
        (castOpsComp (ev₂ := ev₂) (cost₂ := cost₂) (sz₂ := sz₂) c) := by
  induction c <;>
    simp only [castOpsComp, compilePureAuxComp,
      compilePureAuxExpr_castOpsExpr (ev₂ := ev₂) (cost₂ := cost₂) (sz₂ := sz₂)
        fS opM₁ opM₂ sM qM hop, *]

private theorem ckaOpMacro_idOf_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf₁ idOf₂ : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (o : CKAOp) :
    ckaOpMacro ℓ Pt C Dh encPt encT idOf₁ lam B0 o =
      ckaOpMacro ℓ Pt C Dh encPt encT idOf₂ lam B0 o := by
  cases o <;> rfl

end CastPureAux

section EngineCast

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  (fs₁ fs₂ : FSAEADScheme K SS RS (Header T) M E)
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S₀" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO₁" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fs₁.initSender fs₁.initReceiver fs₁.send fs₁.receive eqT eqI eqM eqE lam defaultE
local notation "OO₂" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fs₂.initSender fs₂.initReceiver fs₂.send fs₂.receive eqT eqI eqM eqE lam defaultE
local notation "II_cka" =>
  ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "II_prng" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

private def castE {Γ' : List (Ty S₀)} {t : Ty S₀} (e : Expr OO₁ Γ' t) : Expr OO₂ Γ' t := castOpsExpr e
private def castC {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec}
    {Γ' : List (Ty S₀)} {t : Ty S₀} (c : Comp OO₁ I' Γ' t) : Comp OO₂ I' Γ' t :=
  castOpsComp c

private theorem castE_var {Γ' : List (Ty S₀)} {t : Ty S₀} (v : Var Γ' t) :
    castE fs₁ fs₂ (Expr.var (O := OO₁) v) = Expr.var (O := OO₂) v := rfl
private theorem castE_unit {Γ'} : castE fs₁ fs₂ (.unit : Expr OO₁ Γ' .unit) = .unit := rfl
private theorem castE_bool {Γ'} (b : Bool) : castE fs₁ fs₂ (.bool b : Expr OO₁ Γ' .bool) = .bool b := rfl
private theorem castE_nat {Γ'} (n : ℕ) : castE fs₁ fs₂ (.nat n : Expr OO₁ Γ' .nat) = .nat n := rfl
private theorem castE_add {Γ'} (a b : Expr OO₁ Γ' .nat) :
    castE fs₁ fs₂ (.add a b) = .add (castE fs₁ fs₂ a) (castE fs₁ fs₂ b) := rfl
private theorem castE_sub {Γ'} (a b : Expr OO₁ Γ' .nat) :
    castE fs₁ fs₂ (.sub a b) = .sub (castE fs₁ fs₂ a) (castE fs₁ fs₂ b) := rfl
private theorem castE_lt {Γ'} (a b : Expr OO₁ Γ' .nat) :
    castE fs₁ fs₂ (.lt a b) = .lt (castE fs₁ fs₂ a) (castE fs₁ fs₂ b) := rfl
private theorem castE_eqN {Γ'} (a b : Expr OO₁ Γ' .nat) :
    castE fs₁ fs₂ (.eqN a b) = .eqN (castE fs₁ fs₂ a) (castE fs₁ fs₂ b) := rfl
private theorem castE_not {Γ'} (a : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (.not a) = .not (castE fs₁ fs₂ a) := rfl
private theorem castE_and {Γ'} (a b : Expr OO₁ Γ' .bool) :
    castE fs₁ fs₂ (.and a b) = .and (castE fs₁ fs₂ a) (castE fs₁ fs₂ b) := rfl
private theorem castE_ite {Γ' t} (c : Expr OO₁ Γ' .bool) (a b : Expr OO₁ Γ' t) : castE fs₁ fs₂ (.ite c a b) =
      .ite (castE fs₁ fs₂ c) (castE fs₁ fs₂ a) (castE fs₁ fs₂ b) := rfl
private theorem castE_pair {Γ' a b} (x : Expr OO₁ Γ' a) (y : Expr OO₁ Γ' b) :
    castE fs₁ fs₂ (.pair x y) = .pair (castE fs₁ fs₂ x) (castE fs₁ fs₂ y) := rfl
private theorem castE_fst {Γ' a b} (x : Expr OO₁ Γ' (.prod a b)) :
    castE fs₁ fs₂ (.fst x) = .fst (castE fs₁ fs₂ x) := rfl
private theorem castE_snd {Γ' a b} (x : Expr OO₁ Γ' (.prod a b)) :
    castE fs₁ fs₂ (.snd x) = .snd (castE fs₁ fs₂ x) := rfl
private theorem castE_inl {Γ' a b} (x : Expr OO₁ Γ' a) :
    castE fs₁ fs₂ (.inl x : Expr OO₁ Γ' (.sum a b)) = .inl (castE fs₁ fs₂ x) := rfl
private theorem castE_inr {Γ' a b} (x : Expr OO₁ Γ' b) :
    castE fs₁ fs₂ (.inr x : Expr OO₁ Γ' (.sum a b)) = .inr (castE fs₁ fs₂ x) := rfl
private theorem castE_none {Γ' a} : castE fs₁ fs₂ (.none : Expr OO₁ Γ' (.opt a)) = .none := rfl
private theorem castE_some {Γ' a} (x : Expr OO₁ Γ' a) : castE fs₁ fs₂ (.some x) = .some (castE fs₁ fs₂ x) := rfl
private theorem castE_caseOpt {Γ' a b} (e : Expr OO₁ Γ' (.opt a)) (n : Expr OO₁ Γ' b) (s : Expr OO₁ (a :: Γ') b) :
    castE fs₁ fs₂ (.caseOpt e n s) = .caseOpt (castE fs₁ fs₂ e) (castE fs₁ fs₂ n) (castE fs₁ fs₂ s) := rfl
private theorem castE_letE {Γ' a b} (e : Expr OO₁ Γ' a) (k : Expr OO₁ (a :: Γ') b) : castE fs₁ fs₂ (.letE e k) =
      .letE (castE fs₁ fs₂ e) (castE fs₁ fs₂ k) := rfl
private theorem castE_op {Γ' : List (Ty S₀)} (o : CKAOp) (a : Expr OO₁ Γ' ((OO₁).dom o)) :
    castE fs₁ fs₂ (Expr.op (O := OO₁) o a) = Expr.op (O := OO₂) o (castE fs₁ fs₂ a) := rfl
private theorem castE_tconst {Γ' a} (x : Expr OO₁ Γ' a) :
    castE fs₁ fs₂ (.tconst x) = .tconst (castE fs₁ fs₂ x) := rfl
private theorem castE_tget {Γ' a} (m : Expr OO₁ Γ' (.tbl a)) (i : Expr OO₁ Γ' .nat) : castE fs₁ fs₂ (.tget m i) =
      .tget (castE fs₁ fs₂ m) (castE fs₁ fs₂ i) := rfl
private theorem castE_tset {Γ' a} (m : Expr OO₁ Γ' (.tbl a)) (i : Expr OO₁ Γ' .nat) (x : Expr OO₁ Γ' a) :
    castE fs₁ fs₂ (.tset m i x) = .tset (castE fs₁ fs₂ m) (castE fs₁ fs₂ i) (castE fs₁ fs₂ x) := rfl

private theorem castC_ret {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec} {Γ' t}
    (e : Expr OO₁ Γ' t) : castC fs₁ fs₂ (.ret e : Comp OO₁ I' Γ' t) = .ret (castE fs₁ fs₂ e) := rfl
private theorem castC_bind {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec} {Γ' a b}
    (c : Comp OO₁ I' Γ' a) (k : Comp OO₁ I' (a :: Γ') b) : castC fs₁ fs₂ (.bind c k) =
      .bind (castC fs₁ fs₂ c) (castC fs₁ fs₂ k) := rfl
private theorem castC_ite {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec} {Γ' t}
    (b : Expr OO₁ Γ' .bool) (c d : Comp OO₁ I' Γ' t) : castC fs₁ fs₂ (.ite b c d) =
      .ite (castE fs₁ fs₂ b) (castC fs₁ fs₂ c) (castC fs₁ fs₂ d) := rfl
private theorem castC_caseOpt {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec}
    {Γ' a b} (e : Expr OO₁ Γ' (.opt a)) (n : Comp OO₁ I' Γ' b) (s : Comp OO₁ I' (a :: Γ') b) :
    castC fs₁ fs₂ (.caseOpt e n s) = .caseOpt (castE fs₁ fs₂ e) (castC fs₁ fs₂ n) (castC fs₁ fs₂ s) := rfl
private theorem castC_caseSum {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec}
    {Γ' a b c} (e : Expr OO₁ Γ' (.sum a b)) (l : Comp OO₁ I' (a :: Γ') c) (r : Comp OO₁ I' (b :: Γ') c) :
    castC fs₁ fs₂ (.caseSum e l r) = .caseSum (castE fs₁ fs₂ e) (castC fs₁ fs₂ l) (castC fs₁ fs₂ r) := rfl
private theorem castC_sample {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec} {Γ'}
    (s : I'.smp.Samp) (e : Expr OO₁ Γ' (I'.smp.sDom s)) : castC fs₁ fs₂ (.sample s e : Comp OO₁ I' Γ' _) =
      .sample s (castE fs₁ fs₂ e) := rfl
private theorem castC_query {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec} {Γ'}
    (g : I'.Tag) (e : Expr OO₁ Γ' (I'.dom g)) : castC fs₁ fs₂ (.query g e : Comp OO₁ I' Γ' _) =
      .query g (castE fs₁ fs₂ e) := rfl

private theorem castE_v0 {a Γ'} : castE fs₁ fs₂ (Expr.v0 (O := OO₁) : Expr OO₁ (a :: Γ') a) = Expr.v0 := rfl
private theorem castE_v1 {a b Γ'} : castE fs₁ fs₂ (Expr.v1 (O := OO₁) : Expr OO₁ (a :: b :: Γ') b) = Expr.v1 := rfl
private theorem castE_v2 {a b c Γ'} :
    castE fs₁ fs₂ (Expr.v2 (O := OO₁) : Expr OO₁ (a :: b :: c :: Γ') c) = Expr.v2 := rfl
private theorem castE_v3 {a b c d Γ'} :
    castE fs₁ fs₂ (Expr.v3 (O := OO₁) : Expr OO₁ (a :: b :: c :: d :: Γ') d) = Expr.v3 := rfl
private theorem castE_v4 {a b c d e Γ'} :
    castE fs₁ fs₂ (Expr.v4 (O := OO₁) : Expr OO₁ (a :: b :: c :: d :: e :: Γ') e) = Expr.v4 := rfl
private theorem castE_v5 {a b c d e f Γ'} :
    castE fs₁ fs₂ (Expr.v5 (O := OO₁) : Expr OO₁ (a :: b :: c :: d :: e :: f :: Γ') f) = Expr.v5 := rfl
private theorem castE_v6 {a b c d e f g Γ'} :
    castE fs₁ fs₂ (Expr.v6 (O := OO₁) : Expr OO₁ (a :: b :: c :: d :: e :: f :: g :: Γ') g) = Expr.v6 := rfl
private theorem castE_v7 {a b c d e f g h Γ'} :
    castE fs₁ fs₂ (Expr.v7 (O := OO₁) : Expr OO₁ (a :: b :: c :: d :: e :: f :: g :: h :: Γ') h) = Expr.v7 := rfl

private theorem castE_orE {Γ'} (a b : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (orE a b) =
      orE (castE fs₁ fs₂ a) (castE fs₁ fs₂ b) := rfl
private theorem castE_otherE {Γ'} (a : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (otherE a) =
      otherE (castE fs₁ fs₂ a) := rfl
private theorem castE_isSomeE {t : Ty S₀} {Γ'} (a : Expr OO₁ Γ' (.opt t)) : castE fs₁ fs₂ (isSomeE a) =
      isSomeE (castE fs₁ fs₂ a) := rfl
private theorem castE_boolEq {Γ'} (a b : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (boolEq a b) =
      boolEq (castE fs₁ fs₂ a) (castE fs₁ fs₂ b) := rfl
private theorem castE_pGet {t : Ty S₀} {Γ'} (a : Expr OO₁ Γ' (.prod t t)) (p : Expr OO₁ Γ' .bool) :
    castE fs₁ fs₂ (pGet a p) = pGet (castE fs₁ fs₂ a) (castE fs₁ fs₂ p) := rfl
private theorem castE_sendsInE {Γ'} (p : Expr OO₁ Γ' .bool) (t : Expr OO₁ Γ' .nat) : castE fs₁ fs₂ (sendsInE p t) =
      sendsInE (castE fs₁ fs₂ p) (castE fs₁ fs₂ t) := rfl
private theorem castE_posEpoch {Γ'} (pos : Expr OO₁ Γ' posTy) : castE fs₁ fs₂ (posEpoch pos) =
      posEpoch (castE fs₁ fs₂ pos) := rfl
private theorem castE_posIdx {Γ'} (pos : Expr OO₁ Γ' posTy) : castE fs₁ fs₂ (posIdx pos) =
      posIdx (castE fs₁ fs₂ pos) := rfl

private theorem castE_optNatLit {Γ'} (o : Option ℕ) : castE fs₁ fs₂ (optNatLit (O' := OO₁) (Γ' := Γ') o) =
      optNatLit (O' := OO₂) (Γ' := Γ') o := by
  cases o <;> rfl

private theorem castE_cEpMgmtE {vpT : Ty S₀} {Γ'} (Δ qep : ℕ)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (p bad : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (cEpMgmtE Δ qep g p bad) =
      cEpMgmtE Δ qep (castE fs₁ fs₂ g) (castE fs₁ fs₂ p) (castE fs₁ fs₂ bad) := rfl

private theorem castE_leakDoomE {vpT : Ty S₀} {Γ'} (L : ℕ) (π : Policy) (g g' : Expr OO₁ Γ' (cGsTy vpT)) :
    castE fs₁ fs₂ (leakDoomE L π g g') =
      leakDoomE L π (castE fs₁ fs₂ g) (castE fs₁ fs₂ g') := by
  rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl

private theorem castE_corrDoomE {vpT : Ty S₀} {Γ'} (π : Policy)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (corrDoomE π g p) =
      corrDoomE π (castE fs₁ fs₂ g) (castE fs₁ fs₂ p) := by
  rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl

private theorem castE_cRecordE {vpT : Ty S₀} {Γ'} (L Δ : ℕ)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) (st : Expr OO₁ Γ' vpT)
    (recE : Expr OO₁ Γ' cRecTy) (isCh : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (cRecordE L Δ g p st recE isCh) =
      cRecordE L Δ (castE fs₁ fs₂ g) (castE fs₁ fs₂ p)
        (castE fs₁ fs₂ st) (castE fs₁ fs₂ recE) (castE fs₁ fs₂ isCh) := rfl

private theorem castE_cSafeChE {vpT : Ty S₀} {Γ'} (Δ : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) :
    castE fs₁ fs₂ (cSafeChE Δ g p) = cSafeChE Δ (castE fs₁ fs₂ g) (castE fs₁ fs₂ p) := rfl

private theorem castE_cSafeInjE {vpT : Ty S₀} {Γ'} (Δ : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) :
    castE fs₁ fs₂ (cSafeInjE Δ g) = cSafeInjE Δ (castE fs₁ fs₂ g) := rfl

private theorem castE_cInTransitE {vpT : Ty S₀} {Γ'} (L : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool)
    (c : Expr OO₁ Γ' (ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)) : castE fs₁ fs₂ (cInTransitE L g p c) =
      cInTransitE L (castE fs₁ fs₂ g) (castE fs₁ fs₂ p) (castE fs₁ fs₂ c) := rfl

private theorem castE_cMustBeCorrectE {vpT : Ty S₀} {Γ'} (L maxSkip : ℕ)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) (r : Expr OO₁ Γ' cRecTy) :
    castE fs₁ fs₂ (cMustBeCorrectE L maxSkip g p r) =
      cMustBeCorrectE L maxSkip (castE fs₁ fs₂ g) (castE fs₁ fs₂ p) (castE fs₁ fs₂ r) := rfl

private theorem castE_cChallContainsE {vpT : Ty S₀} {Γ'} (L : ℕ)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (pos : Expr OO₁ Γ' posTy) : castE fs₁ fs₂ (cChallContainsE L g pos) =
      cChallContainsE L (castE fs₁ fs₂ g) (castE fs₁ fs₂ pos) := rfl

private theorem castE_cCompContainsE {vpT : Ty S₀} {Γ'} (L : ℕ)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (pos : Expr OO₁ Γ' posTy) : castE fs₁ fs₂ (cCompContainsE L g pos) =
      cCompContainsE L (castE fs₁ fs₂ g) (castE fs₁ fs₂ pos) := rfl

private theorem castE_cTrivialE {vpT : Ty S₀} {Γ'} (L Δ : ℕ)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (pos : Expr OO₁ Γ' posTy) : castE fs₁ fs₂ (cTrivialE L Δ g pos) =
      cTrivialE L Δ (castE fs₁ fs₂ g) (castE fs₁ fs₂ pos) := rfl

private theorem castE_cTrivialB1E {vpT : Ty S₀} {Γ'} (L tStar : ℕ)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (pos : Expr OO₁ Γ' posTy) : castE fs₁ fs₂ (cTrivialB1E L tStar g pos) =
      cTrivialB1E L tStar (castE fs₁ fs₂ g) (castE fs₁ fs₂ pos) := rfl

private theorem castE_hdrEqE {Γ'} (a b : Expr OO₁ Γ' (ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    castE fs₁ fs₂ (hdrEqE a b) = hdrEqE (castE fs₁ fs₂ a) (castE fs₁ fs₂ b) := rfl

private theorem castE_cAcceptE {vpT : Ty S₀} {Γ'} (L : ℕ) (s : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool)
    (new : Expr OO₁ Γ' vpT) (pos : Expr OO₁ Γ' posTy) : castE fs₁ fs₂ (cAcceptE L s p new pos) =
      cAcceptE L (castE fs₁ fs₂ s) (castE fs₁ fs₂ p) (castE fs₁ fs₂ new) (castE fs₁ fs₂ pos) := rfl

private theorem castE_cCorrAllowedE {vpT : Ty S₀} {Γ'} (L : ℕ)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (cCorrAllowedE L g p) =
      cCorrAllowedE L (castE fs₁ fs₂ g) (castE fs₁ fs₂ p) := rfl

private theorem castE_cCorrAllowedPaperE {vpT : Ty S₀} {Γ'} (L : ℕ)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (cCorrAllowedPaperE L g p) =
      cCorrAllowedPaperE L (castE fs₁ fs₂ g) (castE fs₁ fs₂ p) := rfl

private theorem castE_cAfterCorrE {vpT : Ty S₀} {Γ'} (L : ℕ)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (cAfterCorrE L g p) =
      cAfterCorrE L (castE fs₁ fs₂ g) (castE fs₁ fs₂ p) := rfl

private theorem castE_cAfterCorrShiftedE {vpT : Ty S₀} {Γ'} (L l : ℕ)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (cAfterCorrShiftedE L l g p) =
      cAfterCorrShiftedE L l (castE fs₁ fs₂ g) (castE fs₁ fs₂ p) := rfl

private theorem castE_cAuthOKE {vpT : Ty S₀} {Γ'} (L Δ : ℕ)
    (tL : Expr OO₁ Γ' (.opt .nat)) (tS : Expr OO₁ Γ' .nat) (g : Expr OO₁ Γ' (cGsTy vpT)) :
    castE fs₁ fs₂ (cAuthOKE L Δ tL tS g) =
      cAuthOKE L Δ (castE fs₁ fs₂ tL) (castE fs₁ fs₂ tS) (castE fs₁ fs₂ g) := rfl

private theorem castE_authOutE {vpT hsT : Ty S₀} {Γ'} (L Δ : ℕ) (π : Policy) (es : Expr OO₁ Γ' (esTy vpT hsT)) :
    castE fs₁ fs₂ (authOutE L Δ π es) = authOutE L Δ π (castE fs₁ fs₂ es) := by
  rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl

private theorem castE_privValidE {vpT hsT : Ty S₀} {Γ'} (L Δ : ℕ) (π : Policy) (es : Expr OO₁ Γ' (esTy vpT hsT)) :
    castE fs₁ fs₂ (privValidE L Δ π es) = privValidE L Δ π (castE fs₁ fs₂ es) := by
  rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl

private theorem castE_privValidUniE {Γ'} (L Δ t : ℕ)
    (es : Expr OO₁ Γ' (fsEsTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    castE fs₁ fs₂ (privValidUniE L Δ t es) = privValidUniE L Δ t (castE fs₁ fs₂ es) := rfl

private theorem castE_esAbort {vpT hsT : Ty S₀} {Γ'} (e : Expr OO₁ Γ' (esTy vpT hsT)) :
    castE fs₁ fs₂ (esAbort e) = esAbort (castE fs₁ fs₂ e) := rfl
private theorem castE_esG {vpT hsT : Ty S₀} {Γ'} (e : Expr OO₁ Γ' (esTy vpT hsT)) :
    castE fs₁ fs₂ (esG e) = esG (castE fs₁ fs₂ e) := rfl
private theorem castE_esH {vpT hsT : Ty S₀} {Γ'} (e : Expr OO₁ Γ' (esTy vpT hsT)) :
    castE fs₁ fs₂ (esH e) = esH (castE fs₁ fs₂ e) := rfl
private theorem castE_esMk {vpT hsT : Ty S₀} {Γ'}
    (g : Expr OO₁ Γ' (cGsTy vpT)) (h : Expr OO₁ Γ' hsT) (ab : Expr OO₁ Γ' .bool) : castE fs₁ fs₂ (esMk g h ab) =
      esMk (castE fs₁ fs₂ g) (castE fs₁ fs₂ h) (castE fs₁ fs₂ ab) := rfl
private theorem castE_esSetAbort {vpT hsT : Ty S₀} {Γ'} (e : Expr OO₁ Γ' (esTy vpT hsT)) (ab : Expr OO₁ Γ' .bool) :
    castE fs₁ fs₂ (esSetAbort e ab) = esSetAbort (castE fs₁ fs₂ e) (castE fs₁ fs₂ ab) := rfl
private theorem castE_esSetG {vpT hsT : Ty S₀} {Γ'}
    (e : Expr OO₁ Γ' (esTy vpT hsT)) (g : Expr OO₁ Γ' (cGsTy vpT)) :
    castE fs₁ fs₂ (esSetG e g) = esSetG (castE fs₁ fs₂ e) (castE fs₁ fs₂ g) := rfl
private theorem castE_esSetH {vpT hsT : Ty S₀} {Γ'} (e : Expr OO₁ Γ' (esTy vpT hsT)) (h : Expr OO₁ Γ' hsT) :
    castE fs₁ fs₂ (esSetH e h) = esSetH (castE fs₁ fs₂ e) (castE fs₁ fs₂ h) := rfl
private theorem castE_cGsWin {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) :
    castE fs₁ fs₂ (cGsWin g) = cGsWin (castE fs₁ fs₂ g) := rfl
private theorem castE_cGsB {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) :
    castE fs₁ fs₂ (cGsB g) = cGsB (castE fs₁ fs₂ g) := rfl
private theorem castE_cGsSt {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) :
    castE fs₁ fs₂ (cGsSt g) = cGsSt (castE fs₁ fs₂ g) := rfl
private theorem castE_cGsEpoch {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) :
    castE fs₁ fs₂ (cGsEpoch g) = cGsEpoch (castE fs₁ fs₂ g) := rfl
private theorem castE_cGsIdx {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) :
    castE fs₁ fs₂ (cGsIdx g) = cGsIdx (castE fs₁ fs₂ g) := rfl
private theorem castE_cGsSetWin {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) (w : Expr OO₁ Γ' .bool) :
    castE fs₁ fs₂ (cGsSetWin g w) = cGsSetWin (castE fs₁ fs₂ g) (castE fs₁ fs₂ w) := rfl
private theorem castE_cGsSetStP {vpT : Ty S₀} {Γ'}
    (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) (st : Expr OO₁ Γ' vpT) :
    castE fs₁ fs₂ (cGsSetStP g p st) = cGsSetStP (castE fs₁ fs₂ g) (castE fs₁ fs₂ p) (castE fs₁ fs₂ st) := rfl
private theorem castE_cRecPos {Γ'} (r : Expr OO₁ Γ' cRecTy) :
    castE fs₁ fs₂ (cRecPos r) = cRecPos (castE fs₁ fs₂ r) := rfl
private theorem castE_cRecMsg {Γ'} (r : Expr OO₁ Γ' cRecTy) :
    castE fs₁ fs₂ (cRecMsg r) = cRecMsg (castE fs₁ fs₂ r) := rfl
private theorem castE_vpId {γvT svT ssvT vrT : Ty S₀} {Γ'}
    (s : Expr OO₁ Γ' (@vpTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT vrT)) :
    castE fs₁ fs₂ (vpId s) = vpId (castE fs₁ fs₂ s) := rfl
private theorem castE_vpTcurNat {γvT svT ssvT vrT : Ty S₀} {Γ'}
    (s : Expr OO₁ Γ' (@vpTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT vrT)) :
    castE fs₁ fs₂ (vpTcurNat s) = vpTcurNat (castE fs₁ fs₂ s) := rfl
private theorem castE_vpTcur {γvT svT ssvT vrT : Ty S₀} {Γ'}
    (s : Expr OO₁ Γ' (@vpTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT vrT)) :
    castE fs₁ fs₂ (vpTcur s) = vpTcur (castE fs₁ fs₂ s) := rfl
private theorem castE_vpΓ {γvT svT ssvT vrT : Ty S₀} {Γ'}
    (s : Expr OO₁ Γ' (@vpTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT vrT)) :
    castE fs₁ fs₂ (vpΓ s) = vpΓ (castE fs₁ fs₂ s) := rfl
private theorem castE_vpRoot {γvT svT ssvT vrT : Ty S₀} {Γ'}
    (s : Expr OO₁ Γ' (@vpTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT vrT)) :
    castE fs₁ fs₂ (vpRoot s) = vpRoot (castE fs₁ fs₂ s) := rfl
private theorem castE_vpVS {γvT svT ssvT vrT : Ty S₀} {Γ'}
    (s : Expr OO₁ Γ' (@vpTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT vrT)) :
    castE fs₁ fs₂ (vpVS s) = vpVS (castE fs₁ fs₂ s) := rfl
private theorem castE_vpVR {γvT svT ssvT vrT : Ty S₀} {Γ'}
    (s : Expr OO₁ Γ' (@vpTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT vrT)) :
    castE fs₁ fs₂ (vpVR s) = vpVR (castE fs₁ fs₂ s) := rfl
private theorem castE_vpMk {γvT svT ssvT vrT : Ty S₀} {Γ'}
    (idE : Expr OO₁ Γ' .bool) (σE : Expr OO₁ Γ' svT) (vsE : Expr OO₁ Γ' (.opt ssvT))
    (vrE : Expr OO₁ Γ' vrT) (γE : Expr OO₁ Γ' γvT)
    (tcE : Expr OO₁ Γ' (.opt (.base .t))) (tcnE : Expr OO₁ Γ' .nat) :
    castE fs₁ fs₂ (vpMk idE σE vsE vrE γE tcE tcnE) =
      vpMk (castE fs₁ fs₂ idE) (castE fs₁ fs₂ σE) (castE fs₁ fs₂ vsE)
        (castE fs₁ fs₂ vrE) (castE fs₁ fs₂ γE) (castE fs₁ fs₂ tcE) (castE fs₁ fs₂ tcnE) := rfl
private theorem castE_vpSetVS {γvT svT ssvT vrT : Ty S₀} {Γ'}
    (s : Expr OO₁ Γ' (@vpTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT vrT)) (vsE : Expr OO₁ Γ' (.opt ssvT)) :
    castE fs₁ fs₂ (vpSetVS s vsE) = vpSetVS (castE fs₁ fs₂ s) (castE fs₁ fs₂ vsE) := rfl
private theorem castE_vpSetVR {γvT svT ssvT vrT : Ty S₀} {Γ'}
    (s : Expr OO₁ Γ' (@vpTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT vrT)) (vrE : Expr OO₁ Γ' vrT) :
    castE fs₁ fs₂ (vpSetVR s vrE) = vpSetVR (castE fs₁ fs₂ s) (castE fs₁ fs₂ vrE) := rfl

local macro "simp_cast" : tactic => `(tactic| simp only [
  castC_ret, castC_bind, castC_ite, castC_caseOpt, castC_caseSum, castC_sample, castC_query,
  castE_var, castE_unit, castE_bool, castE_nat, castE_add, castE_sub, castE_lt, castE_eqN,
  castE_not, castE_and, castE_ite, castE_pair, castE_fst, castE_snd, castE_inl, castE_inr,
  castE_none, castE_some, castE_caseOpt, castE_letE, castE_op, castE_tconst, castE_tget, castE_tset,
  castE_v0, castE_v1, castE_v2, castE_v3, castE_v4, castE_v5, castE_v6, castE_v7,
  castE_orE, castE_otherE, castE_isSomeE, castE_boolEq, castE_pGet, castE_sendsInE,
  castE_posEpoch, castE_posIdx, castE_optNatLit,
  castE_cEpMgmtE, castE_leakDoomE, castE_corrDoomE, castE_cRecordE, castE_cSafeChE, castE_cSafeInjE,
  castE_cInTransitE, castE_cMustBeCorrectE, castE_cChallContainsE, castE_cCompContainsE,
  castE_cTrivialE, castE_cTrivialB1E, castE_hdrEqE, castE_cAcceptE,
  castE_cCorrAllowedE, castE_cCorrAllowedPaperE, castE_cAfterCorrE, castE_cAfterCorrShiftedE,
  castE_cAuthOKE, castE_authOutE, castE_privValidE, castE_privValidUniE,
  castE_esAbort, castE_esG, castE_esH, castE_esMk, castE_esSetAbort, castE_esSetG, castE_esSetH,
  castE_cGsWin, castE_cGsB, castE_cGsSt, castE_cGsEpoch, castE_cGsIdx, castE_cGsSetWin,
  castE_cGsSetStP, castE_cRecPos, castE_cRecMsg,
  castE_vpId, castE_vpTcurNat, castE_vpTcur, castE_vpΓ, castE_vpRoot, castE_vpVS, castE_vpVR,
  castE_vpMk, castE_vpSetVS, castE_vpSetVR])

variable {fs₁ fs₂}

private def castHooksC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT} (hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT)
    (hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT) : Prop :=
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7, castC fs₁ fs₂ (hk₁.startSend (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7) =
      hk₂.startSend (castE fs₁ fs₂ e1) (castE fs₁ fs₂ e2) (castE fs₁ fs₂ e3) (castE fs₁ fs₂ e4) (castE fs₁ fs₂ e5)
        (castE fs₁ fs₂ e6) (castE fs₁ fs₂ e7)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7, castC fs₁ fs₂ (hk₁.startRecv (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7) =
      hk₂.startRecv (castE fs₁ fs₂ e1) (castE fs₁ fs₂ e2) (castE fs₁ fs₂ e3) (castE fs₁ fs₂ e4) (castE fs₁ fs₂ e5)
        (castE fs₁ fs₂ e6) (castE fs₁ fs₂ e7)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7 e8, castC fs₁ fs₂ (hk₁.fsSend (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7 e8) =
      hk₂.fsSend (castE fs₁ fs₂ e1) (castE fs₁ fs₂ e2) (castE fs₁ fs₂ e3) (castE fs₁ fs₂ e4) (castE fs₁ fs₂ e5)
        (castE fs₁ fs₂ e6) (castE fs₁ fs₂ e7) (castE fs₁ fs₂ e8)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7 e8, castC fs₁ fs₂ (hk₁.fsRecv (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7 e8) =
      hk₂.fsRecv (castE fs₁ fs₂ e1) (castE fs₁ fs₂ e2) (castE fs₁ fs₂ e3) (castE fs₁ fs₂ e4) (castE fs₁ fs₂ e5)
        (castE fs₁ fs₂ e6) (castE fs₁ fs₂ e7) (castE fs₁ fs₂ e8)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5, castC fs₁ fs₂ (hk₁.commit (Γ' := Γ') e1 e2 e3 e4 e5) =
      hk₂.commit (castE fs₁ fs₂ e1) (castE fs₁ fs₂ e2)
        (castE fs₁ fs₂ e3) (castE fs₁ fs₂ e4) (castE fs₁ fs₂ e5)) ∧
  (∀ {Γ'} e1 e2 e3 e4, castC fs₁ fs₂ (hk₁.reveal (Γ' := Γ') e1 e2 e3 e4) =
      hk₂.reveal (castE fs₁ fs₂ e1) (castE fs₁ fs₂ e2)
        (castE fs₁ fs₂ e3) (castE fs₁ fs₂ e4))

private def castConfigEC (cfg₁ : ConfigEC OO₁) (cfg₂ : ConfigEC OO₂) : Prop :=
  cfg₁.deliverWin = cfg₂.deliverWin ∧
  (∀ {Γ'} e, castE fs₁ fs₂ (cfg₁.injectFullE (Γ' := Γ') e) = cfg₂.injectFullE (castE fs₁ fs₂ e)) ∧
  (∀ {Γ'} e, castE fs₁ fs₂ (cfg₁.challOKE (Γ' := Γ') e) = cfg₂.challOKE (castE fs₁ fs₂ e)) ∧
  (∀ {Γ'} e1 e2 e3 e4, castE fs₁ fs₂ (cfg₁.challMsgE (Γ' := Γ') e1 e2 e3 e4) =
      cfg₂.challMsgE (castE fs₁ fs₂ e1) (castE fs₁ fs₂ e2)
        (castE fs₁ fs₂ e3) (castE fs₁ fs₂ e4))

private theorem castC_vSendStep1C {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) {Γ'} (h ctx p s r) :
    castC fs₁ fs₂ (vSendStep1C hk₁ (Γ' := Γ') h ctx p s r) =
      vSendStep1C hk₂ (castE fs₁ fs₂ h) (castE fs₁ fs₂ ctx)
        (castE fs₁ fs₂ p) (castE fs₁ fs₂ s) (castE fs₁ fs₂ r) := by
  dsimp only [vSendStep1C]; simp_cast; rw [hhk.1]; simp_cast

private theorem castC_vSendC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) {Γ'} (h ctx p s m pair r) :
    castC fs₁ fs₂ (vSendC hk₁ (Γ' := Γ') h ctx p s m pair r) =
      vSendC hk₂ (castE fs₁ fs₂ h) (castE fs₁ fs₂ ctx) (castE fs₁ fs₂ p) (castE fs₁ fs₂ s) (castE fs₁ fs₂ m)
        (castE fs₁ fs₂ pair) (castE fs₁ fs₂ r) := by
  dsimp only [vSendC]; simp_cast; rw [castC_vSendStep1C hhk]; simp_cast; rw [hhk.2.2.1]; simp_cast

private theorem castC_vRecvStep1C {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) {Γ'} (h ctx p s c) :
    castC fs₁ fs₂ (vRecvStep1C hk₁ (Γ' := Γ') h ctx p s c) =
      vRecvStep1C hk₂ (castE fs₁ fs₂ h) (castE fs₁ fs₂ ctx)
        (castE fs₁ fs₂ p) (castE fs₁ fs₂ s) (castE fs₁ fs₂ c) := by
  dsimp only [vRecvStep1C]; simp_cast; rw [hhk.2.1]; simp_cast

private theorem castC_vRecvC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) {Γ'} (h ctx p s c rec_) :
    castC fs₁ fs₂ (vRecvC hk₁ (Γ' := Γ') h ctx p s c rec_) =
      vRecvC hk₂ (castE fs₁ fs₂ h) (castE fs₁ fs₂ ctx)
        (castE fs₁ fs₂ p) (castE fs₁ fs₂ s) (castE fs₁ fs₂ c) (castE fs₁ fs₂ rec_) := by
  dsimp only [vRecvC]; simp_cast; rw [castC_vRecvStep1C hhk]; simp_cast; rw [hhk.2.2.2.1]; simp_cast

private theorem castC_commitEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (L : ℕ) {Γ'} (es s p old new pos) :
    castC fs₁ fs₂ (commitEC hk₁ L (Γ' := Γ') es s p old new pos) =
      commitEC hk₂ L (castE fs₁ fs₂ es) (castE fs₁ fs₂ s)
        (castE fs₁ fs₂ p) (castE fs₁ fs₂ old) (castE fs₁ fs₂ new) (castE fs₁ fs₂ pos) := by
  dsimp only [commitEC]; simp_cast; rw [hhk.2.2.2.2.1]; simp_cast

private theorem castC_transmitEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (L Δ qep : ℕ) (π : Policy) {Γ'} (es arg) : castC fs₁ fs₂ (transmitEC hk₁ L Δ qep π (Γ' := Γ') es arg) =
      transmitEC hk₂ L Δ qep π (castE fs₁ fs₂ es) (castE fs₁ fs₂ arg) := by
  dsimp only [transmitEC]; simp_cast; simp only [castC_vSendC hhk]; simp_cast

private theorem castC_challEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    {cfg₁ : ConfigEC OO₁} {cfg₂ : ConfigEC OO₂} (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L Δ qep : ℕ) (π : Policy) {Γ'} (es arg) : castC fs₁ fs₂ (challEC hk₁ L Δ qep cfg₁ π (Γ' := Γ') es arg) =
      challEC hk₂ L Δ qep cfg₂ π (castE fs₁ fs₂ es) (castE fs₁ fs₂ arg) := by
  dsimp only [challEC]; simp_cast; simp only [hcfg.2.2.1, hcfg.2.2.2, castC_vSendC hhk]; simp_cast

private theorem castC_deliverEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    {cfg₁ : ConfigEC OO₁} {cfg₂ : ConfigEC OO₂} (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L maxSkip : ℕ) {Γ'} (es arg) : castC fs₁ fs₂ (deliverEC hk₁ L maxSkip cfg₁ (Γ' := Γ') es arg) =
      deliverEC hk₂ L maxSkip cfg₂ (castE fs₁ fs₂ es) (castE fs₁ fs₂ arg) := by
  dsimp only [deliverEC]; simp_cast; simp only [castC_vRecvC hhk, castC_commitEC hhk, hcfg.1]; simp_cast

private theorem castC_injectEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    {cfg₁ : ConfigEC OO₁} {cfg₂ : ConfigEC OO₂} (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L Δ qep : ℕ) {Γ'} (es arg) : castC fs₁ fs₂ (injectEC hk₁ L Δ qep cfg₁ (Γ' := Γ') es arg) =
      injectEC hk₂ L Δ qep cfg₂ (castE fs₁ fs₂ es) (castE fs₁ fs₂ arg) := by
  dsimp only [injectEC]; simp_cast; simp only [castC_vRecvC hhk, castC_commitEC hhk, hcfg.2.1]; simp_cast

private theorem castC_injectECB1 {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    {cfg₁ : ConfigEC OO₁} {cfg₂ : ConfigEC OO₂} (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L qep tStar : ℕ) {Γ'} (es arg) : castC fs₁ fs₂ (injectECB1 hk₁ L qep tStar cfg₁ (Γ' := Γ') es arg) =
      injectECB1 hk₂ L qep tStar cfg₂ (castE fs₁ fs₂ es) (castE fs₁ fs₂ arg) := by
  dsimp only [injectECB1]; simp_cast; simp only [castC_vRecvC hhk, castC_commitEC hhk, hcfg.2.1]; simp_cast

private theorem castC_corrECPaper {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (L : ℕ) (π : Policy) {Γ'} (es p) : castC fs₁ fs₂ (corrECPaper hk₁ L π (Γ' := Γ') es p) =
      corrECPaper hk₂ L π (castE fs₁ fs₂ es) (castE fs₁ fs₂ p) := by
  dsimp only [corrECPaper]; simp_cast; simp only [hhk.2.2.2.2.2]; simp_cast

private theorem castC_corrECShiftedPaper {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (L l : ℕ) (π : Policy) {Γ'} (es p) : castC fs₁ fs₂ (corrECShiftedPaper hk₁ L l π (Γ' := Γ') es p) =
      corrECShiftedPaper hk₂ L l π (castE fs₁ fs₂ es) (castE fs₁ fs₂ p) := by
  dsimp only [corrECShiftedPaper]; simp_cast; simp only [hhk.2.2.2.2.2]; simp_cast

private theorem castC_deliverForgeEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    {cfg₁ : ConfigEC OO₁} {cfg₂ : ConfigEC OO₂} (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L Δ qep : ℕ) {Γ'} (es arg) : castC fs₁ fs₂ (deliverForgeEC hk₁ L Δ qep cfg₁ (Γ' := Γ') es arg) =
      deliverForgeEC hk₂ L Δ qep cfg₂ (castE fs₁ fs₂ es) (castE fs₁ fs₂ arg) := by
  dsimp only [deliverForgeEC]; simp_cast; simp only [castC_vRecvC hhk, castC_commitEC hhk, hcfg.2.1]; simp_cast

private theorem castC_deliverForgeECB1 {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    {cfg₁ : ConfigEC OO₁} {cfg₂ : ConfigEC OO₂} (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L qep tStar : ℕ) {Γ'} (es arg) : castC fs₁ fs₂ (deliverForgeECB1 hk₁ L qep tStar cfg₁ (Γ' := Γ') es arg) =
      deliverForgeECB1 hk₂ L qep tStar cfg₂ (castE fs₁ fs₂ es) (castE fs₁ fs₂ arg) := by
  dsimp only [deliverForgeECB1]; simp_cast; simp only [castC_vRecvC hhk, castC_commitEC hhk, hcfg.2.1]; simp_cast

private theorem castC_implECDFPaper {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    {cfg₁ : ConfigEC OO₁} {cfg₂ : ConfigEC OO₂} (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L Δ qep maxSkip : ℕ) (π : Policy) {Γ'} (es q) :
    castC fs₁ fs₂ (implECDFPaper hk₁ L Δ qep maxSkip cfg₁ π (Γ' := Γ') es q) =
      implECDFPaper hk₂ L Δ qep maxSkip cfg₂ π (castE fs₁ fs₂ es) (castE fs₁ fs₂ q) := by
  dsimp only [implECDFPaper, implECPaper]
  simp_cast
  simp only [castC_transmitEC hhk, castC_challEC hhk hcfg, castC_deliverEC hhk hcfg,
    castC_injectEC hhk hcfg, castC_corrECPaper hhk, castC_deliverForgeEC hhk hcfg]
  simp_cast

private theorem castC_implECDFShiftedPaperGen {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    {hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT} {hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT}
    {cfg₁ : ConfigEC OO₁} {cfg₂ : ConfigEC OO₂} (b1 : Bool) (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L l Δ qep maxSkip tStar : ℕ) (π : Policy) {Γ'} (es q) : castC fs₁ fs₂
      (implECDFShiftedPaperGen b1 hk₁ L l Δ qep maxSkip tStar cfg₁ π (Γ' := Γ') es q) =
      implECDFShiftedPaperGen b1 hk₂ L l Δ qep maxSkip tStar cfg₂ π
        (castE fs₁ fs₂ es) (castE fs₁ fs₂ q) := by
  cases b1 with
  | false =>
    dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, injectECGen, deliverForgeECGen]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp_cast
    simp only [castC_transmitEC hhk, castC_challEC hhk hcfg, castC_deliverEC hhk hcfg,
      castC_injectEC hhk hcfg, castC_corrECShiftedPaper hhk, castC_deliverForgeEC hhk hcfg]
    simp_cast
  | true =>
    dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, injectECGen, deliverForgeECGen]
    simp only [↓reduceIte]
    simp_cast
    simp only [castC_transmitEC hhk, castC_challEC hhk hcfg, castC_deliverEC hhk hcfg,
      castC_injectECB1 hhk hcfg, castC_corrECShiftedPaper hhk, castC_deliverForgeECB1 hhk hcfg]
    simp_cast

private theorem castConfigEC_modeCfgEC (mo : Mode) :
    castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) (modeCfgEC OO₁ mo) (modeCfgEC OO₂ mo) := by
  rcases mo with ⟨a, _, _⟩
  cases a <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

private theorem castConfigEC_bucketParPaperAuthCfgEC (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) :
    castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₁)
      (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₂) := by
  cases tL <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

private theorem castHooksC_hooksCKAC (B Δcka : ℕ) (mo : Mode) : castHooksC (fs₁ := fs₁) (fs₂ := fs₂)
      (hooksCKAC B Δcka mo : HooksC OO₁ II_cka _ _ _ _ _)
      (hooksCKAC B Δcka mo : HooksC OO₂ II_cka _ _ _ _ _) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem castHooksC_hooksPRNGC (B : ℕ) (mo : Mode) : castHooksC (fs₁ := fs₁) (fs₂ := fs₂)
      (hooksPRNGC B mo : HooksC OO₁ II_prng _ _ _ _ _)
      (hooksPRNGC B mo : HooksC OO₂ II_prng _ _ _ _ _) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem castHooksC_hooksCKAShiftedC (B l tStar : ℕ) : castHooksC (fs₁ := fs₁) (fs₂ := fs₂)
      (hooksCKAShiftedC B l tStar : HooksC OO₁ II_cka _ _ _ _ _)
      (hooksCKAShiftedC B l tStar : HooksC OO₂ II_cka _ _ _ _ _) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem castHooksC_hooksCKABucketParPaperC (B Δcka Δbucket : ℕ) (tL : Option ℕ) (par : Bool) :
    castHooksC (fs₁ := fs₁) (fs₂ := fs₂)
      (hooksCKABucketParPaperC B Δcka Δbucket tL par : HooksC OO₁ II_cka _ _ _ _ _)
      (hooksCKABucketParPaperC B Δcka Δbucket tL par : HooksC OO₂ II_cka _ _ _ _ _) := by
  cases tL <;>
    exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
           fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem castC_prngBucketStartSendC (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t0 : ℕ)
    {Γ'} (hE ctxE pE tE γE σvE rE) : castC fs₁ fs₂
      (prngBucketStartSendC L Δbucket tL par t0 (Γ' := Γ') hE ctxE pE tE γE σvE rE : Comp OO₁ II_prng _ _) =
      (prngBucketStartSendC L Δbucket tL par t0 (castE fs₁ fs₂ hE) (castE fs₁ fs₂ ctxE)
        (castE fs₁ fs₂ pE) (castE fs₁ fs₂ tE)
        (castE fs₁ fs₂ γE) (castE fs₁ fs₂ σvE)
        (castE fs₁ fs₂ rE) : Comp OO₂ II_prng _ _) := by
  cases tL <;> rfl

private theorem castC_prngBucketStartRecvSplitC (L Δbucket qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) {Γ'} (hE ctxE pE tE γE σvE tnE) : castC fs₁ fs₂
      (prngBucketStartRecvSplitC L Δbucket qep tL par gMain t0 (Γ' := Γ')
        hE ctxE pE tE γE σvE tnE : Comp OO₁ II_prng _ _) =
      (prngBucketStartRecvSplitC L Δbucket qep tL par gMain t0 (castE fs₁ fs₂ hE) (castE fs₁ fs₂ ctxE)
        (castE fs₁ fs₂ pE) (castE fs₁ fs₂ tE)
        (castE fs₁ fs₂ γE) (castE fs₁ fs₂ σvE)
        (castE fs₁ fs₂ tnE) : Comp OO₂ II_prng _ _) := by
  cases gMain <;> cases tL <;> rfl

private theorem castC_prngBucketRevealSplitC (tL : Option ℕ) (par gMain : Bool) {Γ'} (hE ctxE pE vpE) :
    castC fs₁ fs₂ (prngBucketRevealSplitC tL par gMain (Γ' := Γ') hE ctxE pE vpE : Comp OO₁ II_prng _ _) =
      (prngBucketRevealSplitC tL par gMain (castE fs₁ fs₂ hE) (castE fs₁ fs₂ ctxE)
        (castE fs₁ fs₂ pE) (castE fs₁ fs₂ vpE) : Comp OO₂ II_prng _ _) := by
  cases gMain <;> cases tL <;> rfl

private theorem castHooksC_hooksPRNGBucketSplitPaperC (L B Δbucket qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) : castHooksC (fs₁ := fs₁) (fs₂ := fs₂)
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 : HooksC OO₁ II_prng _ _ _ _ _)
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 : HooksC OO₂ II_prng _ _ _ _ _) :=
  ⟨fun a1 a2 a3 a4 a5 a6 a7 => castC_prngBucketStartSendC L Δbucket tL par t0 a1 a2 a3 a4 a5 a6 a7,
   fun a1 a2 a3 a4 a5 a6 a7 => castC_prngBucketStartRecvSplitC L Δbucket qep tL par gMain t0 a1 a2 a3 a4 a5 a6 a7,
   fun _ _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ => rfl,
   fun a1 a2 a3 a4 => castC_prngBucketRevealSplitC tL par gMain a1 a2 a3 a4⟩

private theorem castC_initPRNGBucketHybridEStateC (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) {Γ'} (bE : Expr OO₁ Γ' .bool) : castC fs₁ fs₂
      (initPRNGBucketHybridEStateC L Δbucket tL par t bE : Comp OO₁ II_prng _ _) =
      (initPRNGBucketHybridEStateC L Δbucket tL par t (castE fs₁ fs₂ bE) :
        Comp OO₂ II_prng _ _) := by
  cases par <;> cases tL <;> rfl

private theorem castC_ckaRevealC {Γ'} (hE ctxE pE vpE) :
    castC fs₁ fs₂ (ckaRevealC (Γ' := Γ') hE ctxE pE vpE : Comp OO₁ II_cka _ _) =
      (ckaRevealC (castE fs₁ fs₂ hE) (castE fs₁ fs₂ ctxE)
        (castE fs₁ fs₂ pE) (castE fs₁ fs₂ vpE) : Comp OO₂ II_cka _ _) := rfl

private theorem castE_isHonestHdrPRNGBucketE_df {Γ'} (hE hdrE) :
    castE fs₁ fs₂ (isHonestHdrPRNGBucketE (Γ' := Γ') hE hdrE : Expr OO₁ Γ' .bool) =
      (isHonestHdrPRNGBucketE (castE fs₁ fs₂ hE) (castE fs₁ fs₂ hdrE) : Expr OO₂ Γ' .bool) := rfl

private theorem castE_prngBucketHsLc {Γ'} (hE) : castE fs₁ fs₂ (prngBucketHsLc (O := OO₁) (Γ' := Γ') hE) =
      prngBucketHsLc (O := OO₂) (castE fs₁ fs₂ hE) := rfl

variable (fs₁ fs₂)

private structure CastRedEqData
    {ι κ : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec}
    {G : OracleSpec.{0, 0} κ} {Cd : GameCodec S₀ G} (P₁ : CostedReduction OO₁ I' G Cd .unit .unit .bool .bool)
    (P₂ : CostedReduction OO₂ I' G Cd .unit .unit .bool .bool) : Type where
  σ₀ : Ty S₀
  init₁ : Comp OO₁ I' [.unit] (.prod .unit σ₀)
  hdl₁ : Comp OO₁ I' [σ₀, Cd.Q] (.prod Cd.R σ₀)
  fin₁ : Comp OO₁ I' [σ₀, .bool] .bool
  init₂ : Comp OO₂ I' [.unit] (.prod .unit σ₀)
  hdl₂ : Comp OO₂ I' [σ₀, Cd.Q] (.prod Cd.R σ₀)
  fin₂ : Comp OO₂ I' [σ₀, .bool] .bool
  hP₁ : P₁ = ⟨σ₀, init₁, hdl₁, fin₁⟩
  hP₂ : P₂ = ⟨σ₀, init₂, hdl₂, fin₂⟩
  hInit : castOpsComp init₁ = init₂
  hHdl : castOpsComp hdl₁ = hdl₂
  hFin : castOpsComp fin₁ = fin₂

private def cast_redCKAAuthDFPaperProg
    (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) : CastRedEqData fs₁ fs₂
      (redCKAAuthDFPaperProg L B Δcka qep maxSkip tL t : CostedReduction OO₁ II_cka _ _ _ _ _ _)
      (redCKAAuthDFPaperProg L B Δcka qep maxSkip tL t : CostedReduction OO₂ II_cka _ _ _ _ _ _) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, rfl,
    by
      change castC fs₁ fs₂ _ = _
      rw [castC_implECDFPaper (castHooksC_hooksCKAC B Δcka _) (castConfigEC_modeCfgEC _)]; rfl,
    by change castC fs₁ fs₂ _ = _; simp_cast⟩

private def cast_redCKAAuthDFShiftedPaperGenProg
    (L B Δcka qep maxSkip l tStarH tStar : ℕ) : CastRedEqData fs₁ fs₂
      (redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar :
        CostedReduction OO₁ II_cka _ _ _ _ _ _)
      (redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar :
        CostedReduction OO₂ II_cka _ _ _ _ _ _) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, rfl,
    by
      change castC fs₁ fs₂ _ = _
      rw [castC_implECDFShiftedPaperGen _ (castHooksC_hooksCKAShiftedC B l tStarH)
        (castConfigEC_modeCfgEC _)]; rfl,
    by change castC fs₁ fs₂ _ = _; simp_cast⟩

private def cast_redPRNGAuthDFPaperProg
    (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) : CastRedEqData fs₁ fs₂
      (redPRNGAuthDFPaperProg L B Δcka qep maxSkip tL t : CostedReduction OO₁ II_prng _ _ _ _ _ _)
      (redPRNGAuthDFPaperProg L B Δcka qep maxSkip tL t : CostedReduction OO₂ II_prng _ _ _ _ _ _) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, rfl,
    by
      change castC fs₁ fs₂ _ = _
      rw [castC_implECDFPaper (castHooksC_hooksPRNGC B _) (castConfigEC_modeCfgEC _)]; rfl,
    by change castC fs₁ fs₂ _ = _; simp_cast⟩

private def cast_redPRNGAuthDFShiftedPaperGenProg
    (L B Δcka qep maxSkip l tStar : ℕ) (authH : Bool) : CastRedEqData fs₁ fs₂
      (redPRNGAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStar authH :
        CostedReduction OO₁ II_prng _ _ _ _ _ _)
      (redPRNGAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStar authH :
        CostedReduction OO₂ II_prng _ _ _ _ _ _) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, rfl,
    by
      change castC fs₁ fs₂ _ = _
      rw [castC_implECDFShiftedPaperGen _ (castHooksC_hooksPRNGC B _) (castConfigEC_modeCfgEC _)]
      rfl,
    by change castC fs₁ fs₂ _ = _; simp_cast⟩

private def cast_redCKAAuthDFPaperBucketProgGen
    (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) : CastRedEqData fs₁ fs₂
      (redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par : CostedReduction OO₁ II_cka _ _ _ _ _ _)
      (redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par :
        CostedReduction OO₂ II_cka _ _ _ _ _ _) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, rfl,
    by
      change castC fs₁ fs₂ _ = _
      have hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂)
          (hooksCKABucketParPaperC B Δcka Δbucket tL par : HooksC OO₁ II_cka _ _ _ _ _)
          (hooksCKABucketParPaperC B Δcka Δbucket tL par : HooksC OO₂ II_cka _ _ _ _ _) :=
        castHooksC_hooksCKABucketParPaperC B Δcka Δbucket tL par
      have hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₁)
          (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₂) :=
        castConfigEC_bucketParPaperAuthCfgEC Δbucket tL par
      simp_cast
      simp only [castC_vSendC hhk, castC_deliverEC hhk hcfg, castC_injectEC hhk hcfg,
        castC_deliverForgeEC hhk hcfg, castC_ckaRevealC]
      simp_cast,
    by change castC fs₁ fs₂ _ = _; simp_cast⟩

private def cast_redPRNGAuthDFPaperBucketSplitProgGen
    (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) : CastRedEqData fs₁ fs₂
      (redPRNGAuthDFPaperBucketSplitProgGen L B Δcka Δbucket qep maxSkip tL par gMain t0 :
        CostedReduction OO₁ II_prng _ _ _ _ _ _)
      (redPRNGAuthDFPaperBucketSplitProgGen L B Δcka Δbucket qep maxSkip tL par gMain t0 :
        CostedReduction OO₂ II_prng _ _ _ _ _ _) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl,
    by
      change castC fs₁ fs₂ _ = _
      simp_cast
      rw [castC_initPRNGBucketHybridEStateC]
      simp_cast,
    by
      change castC fs₁ fs₂ _ = _
      have hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂)
          (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 : HooksC OO₁ II_prng _ _ _ _ _)
          (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 : HooksC OO₂ II_prng _ _ _ _ _) :=
        castHooksC_hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0
      have hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₁)
          (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₂) :=
        castConfigEC_bucketParPaperAuthCfgEC Δbucket tL par
      simp_cast
      simp only [castC_vSendC hhk, castC_deliverEC hhk hcfg, castC_injectEC hhk hcfg,
        castC_deliverForgeEC hhk hcfg, castC_prngBucketRevealSplitC, castE_isHonestHdrPRNGBucketE_df]
      simp_cast,
    by
      change castC fs₁ fs₂ _ = _
      simp_cast
      simp only [castE_prngBucketHsLc]
      simp_cast⟩

private def cast_dummyPrngDFShallowProg {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idA idB : IdentityKey) (lam : Pt) : CastRedEqData
      (fsAtomicB C ℓ encT (idsOf idA idB) 0)
      (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) 0)
      (dummyPrngDFShallowProg Dh encPt C ℓ encT (idsOf idA idB) lam)
      (dummyPrngDFShallowProg Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

end EngineCast

/-- `DynSinglePair` for `compileCkaDFAtomic` (`B_cka`, `B_cka_u`). -/
def dynSinglePair_compileCkaDFAtomic {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (idA idB : IdentityKey) (R₀ : CostedReduction
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0)
      (ckaIface (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8DFG Pt ℓ)
      (ckaSMCodecDF (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (R_id : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
      (ckaIface (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8DFG Pt ℓ)
      (ckaSMCodecDF (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hσ : R_id.σ = R₀.σ) (hInit : castOpsComp R_id.init = hσ ▸ R₀.init)
    (hHdl : castOpsComp R_id.handle = hσ ▸ R₀.handle) (hFin : castOpsComp R_id.finish = hσ ▸ R₀.finish) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ) (Cd := fig8SmCodecDF ℓ Pt) idA idB
      (compileCkaDFAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R₀)
      (compileCkaDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R_id) := by
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩
  rcases R_id with ⟨σ₁, init₁, hdl₁, fin₁⟩
  dsimp only at hσ
  subst hσ
  dsimp only at hInit hHdl hFin
  have hop := ckaOpMacro_idOf_eq (ℓ := ℓ) C Dh encPt encT (idsOf idA idB) (idsOf defaultIdKey defaultIdKey) lam B0
  have hInitC : compilePureAuxComp
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 ($ᵗ (BitVec 256))) init₁ =
    compilePureAuxComp
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
        ($ᵗ (BitVec 256))) init₀ := by
    rw [← hInit]
    dsimp only [ckaPureAuxBundle, fig8CkaOpsShallow, ckaSchemeOps, ckaOps]
    exact compilePureAuxComp_castOpsComp _ _ _ _ _ hop init₁
  have hHdlC : compilePureAuxComp
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 ($ᵗ (BitVec 256))) hdl₁ =
    compilePureAuxComp
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
        ($ᵗ (BitVec 256))) hdl₀ := by
    rw [← hHdl]
    dsimp only [ckaPureAuxBundle, fig8CkaOpsShallow, ckaSchemeOps, ckaOps]
    exact compilePureAuxComp_castOpsComp _ _ _ _ _ hop hdl₁
  have hFinC : compilePureAuxComp
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 ($ᵗ (BitVec 256))) fin₁ =
    compilePureAuxComp
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
        ($ᵗ (BitVec 256))) fin₀ := by
    rw [← hFin]
    dsimp only [ckaPureAuxBundle, fig8CkaOpsShallow, ckaSchemeOps, ckaOps]
    exact compilePureAuxComp_castOpsComp _ _ _ _ _ hop fin₁
  unfold compileCkaDFAtomic guardRed
  split_ifs with hℓ
  · dsimp only [compilePureAuxRed]
    rw [hInitC, hHdlC, hFinC]
    exact DynSinglePair.splitTail _ _ _ _
  · exact DynSinglePair.dummyRet _ _
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])

/-- `DynSinglePair` for `compilePrngDFAtomic` (`B_prng`, `B_prng_u`). -/
def dynSinglePair_compilePrngDFAtomic {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (idA idB : IdentityKey) (R₀ : CostedReduction
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0)
      (prngIface (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8DFG Pt ℓ)
      (prngSMCodecDF (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (R_id : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
      (prngIface (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8DFG Pt ℓ)
      (prngSMCodecDF (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hσ : R_id.σ = R₀.σ) (hInit : castOpsComp R_id.init = hσ ▸ R₀.init)
    (hHdl : castOpsComp R_id.handle = hσ ▸ R₀.handle) (hFin : castOpsComp R_id.finish = hσ ▸ R₀.finish) :
    DynSinglePair (W := PrngG Pt) (I := prngTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ)
      (Cd := fig8SmCodecDF ℓ Pt) idA idB
      (compilePrngDFAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R₀)
      (compilePrngDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R_id) := by
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩
  rcases R_id with ⟨σ₁, init₁, hdl₁, fin₁⟩
  dsimp only at hσ
  subst hσ
  dsimp only at hInit hHdl hFin
  have hop := ckaOpMacro_idOf_eq (ℓ := ℓ) C Dh encPt encT (idsOf idA idB) (idsOf defaultIdKey defaultIdKey) lam B0
  have hInitC : compilePureAuxComp
      (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 ($ᵗ (BitVec 256))) init₁ =
    compilePureAuxComp
      (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
        ($ᵗ (BitVec 256))) init₀ := by
    rw [← hInit]
    dsimp only [prngPureAuxBundle, fig8CkaOpsShallow, ckaSchemeOps, ckaOps]
    exact compilePureAuxComp_castOpsComp _ _ _ _ _ hop init₁
  have hHdlC : compilePureAuxComp
      (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 ($ᵗ (BitVec 256))) hdl₁ =
    compilePureAuxComp
      (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
        ($ᵗ (BitVec 256))) hdl₀ := by
    rw [← hHdl]
    dsimp only [prngPureAuxBundle, fig8CkaOpsShallow, ckaSchemeOps, ckaOps]
    exact compilePureAuxComp_castOpsComp _ _ _ _ _ hop hdl₁
  have hFinC : compilePureAuxComp
      (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 ($ᵗ (BitVec 256))) fin₁ =
    compilePureAuxComp
      (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
        ($ᵗ (BitVec 256))) fin₀ := by
    rw [← hFin]
    dsimp only [prngPureAuxBundle, fig8CkaOpsShallow, ckaSchemeOps, ckaOps]
    exact compilePureAuxComp_castOpsComp _ _ _ _ _ hop fin₁
  unfold compilePrngDFAtomic guardRed
  split_ifs with hℓ
  · dsimp only [compilePureAuxRed]
    rw [hInitC, hHdlC, hFinC]
    exact DynSinglePair.splitTail _ _ _ _
  · exact DynSinglePair.dummyRet _ _
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])

private def pair_ckaDF_of_castData {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (idA idB : IdentityKey) (R₀ : CostedReduction
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0) _ _ _
      .unit .unit .bool .bool)
    (R_id : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) _ _ _
      .unit .unit .bool .bool)
    (hc : CastRedEqData (fsAtomicB C ℓ encT (idsOf idA idB) B0)
      (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0)
      R_id R₀) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ) (Cd := fig8SmCodecDF ℓ Pt) idA idB
      (compileCkaDFAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R₀)
      (compileCkaDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R_id) := by
  rcases hc with ⟨σ₀, init₁, hdl₁, fin₁, init₂, hdl₂, fin₂, rfl, rfl, hI, hH, hF⟩
  exact dynSinglePair_compileCkaDFAtomic C Dh encPt encT lam B0 idA idB _ _ rfl hI hH hF

private def pair_prngDF_of_castData {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (idA idB : IdentityKey) (R₀ : CostedReduction
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0) _ _ _
      .unit .unit .bool .bool)
    (R_id : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) _ _ _
      .unit .unit .bool .bool)
    (hc : CastRedEqData (fsAtomicB C ℓ encT (idsOf idA idB) B0)
      (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0)
      R_id R₀) :
    DynSinglePair (W := PrngG Pt) (I := prngTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ)
      (Cd := fig8SmCodecDF ℓ Pt) idA idB
      (compilePrngDFAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R₀)
      (compilePrngDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R_id) := by
  rcases hc with ⟨σ₀, init₁, hdl₁, fin₁, init₂, hdl₂, fin₂, rfl, rfl, hI, hH, hF⟩
  exact dynSinglePair_compilePrngDFAtomic C Dh encPt encT lam B0 idA idB _ _ rfl hI hH hF

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.B_cka tL t` (`#54`, covering both `B_cka2` and
`B_cka3` unconditionally across all `(tL, t)`). -/
def dynSinglePair_B_cka {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ) (Cd := fig8SmCodecDF ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).B_cka tL t)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).B_cka tL t) := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep', DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ)
        (Cd := fig8SmCodecDF ℓ Pt) idA idB
        (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)
        (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf idA idB) lam qep' q tL t) := by
    intro qep'
    unfold redCKAAuthDFCasePaperAtomicProg
    dsimp only []
    split_ifs
    · exact pair_ckaDF_of_castData C Dh encPt encT lam B0 idA idB _ _
        (cast_redCKAAuthDFShiftedPaperGenProg _ _ (q + 1) B0 0 qep' maxForwardJumps (t - 1) 0 t)
    · exact pair_ckaDF_of_castData C Dh encPt encT lam B0 idA idB _ _
        (cast_redCKAAuthDFShiftedPaperGenProg _ _ (q + 1) B0 1 qep' maxForwardJumps (t - 2) t t)
    · exact pair_ckaDF_of_castData C Dh encPt encT lam B0 idA idB _ _
        (cast_redCKAAuthDFPaperProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL t)
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact DynSinglePair.dummyRet _ _
        (by simp [Comp.cost, Expr.cost])
        (by simp [Comp.cost, Expr.cost])

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.B_prng tL t` (`#55`, covering both `B_prng2`
and `B_prng3` unconditionally across all `(tL, t)`). -/
def dynSinglePair_B_prng {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    DynSinglePair (W := PrngG Pt) (I := prngTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ)
      (Cd := fig8SmCodecDF ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).B_prng tL t)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).B_prng tL t) := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep', DynSinglePair (W := PrngG Pt) (I := prngTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ)
        (Cd := fig8SmCodecDF ℓ Pt) idA idB
        (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)
        (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf idA idB) lam qep' q tL t) := by
    intro qep'
    unfold redPRNGAuthDFCasePaperAtomicProg
    dsimp only []
    split_ifs
    · exact pair_prngDF_of_castData C Dh encPt encT lam B0 idA idB _ _
        (cast_redPRNGAuthDFShiftedPaperGenProg _ _ (q + 1) B0 0 qep' maxForwardJumps (t - 1) t false)
    · exact pair_prngDF_of_castData C Dh encPt encT lam B0 idA idB _ _
        (cast_redPRNGAuthDFShiftedPaperGenProg _ _ (q + 1) B0 1 qep' maxForwardJumps (t - 2) t true)
    · exact pair_prngDF_of_castData C Dh encPt encT lam B0 idA idB _ _
        (cast_redPRNGAuthDFPaperProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL t)
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact DynSinglePair.dummyRet _ _
        (by simp [Comp.cost, Expr.cost])
        (by simp [Comp.cost, Expr.cost])

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.B_cka_u tL par` (`#57`, unconditional across all
`(tL, par)`). -/
def dynSinglePair_B_cka_u {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ) (Cd := fig8SmCodecDF ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).B_cka_u tL par)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).B_cka_u tL par) := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep', DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ)
        (Cd := fig8SmCodecDF ℓ Pt) idA idB
        (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL par)
        (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf idA idB) lam qep' q tL par) := by
    intro qep'
    unfold redCKAAuthDFPaperBucketAtomicProg
    exact pair_ckaDF_of_castData C Dh encPt encT lam B0 idA idB _ _
      (cast_redCKAAuthDFPaperBucketProgGen _ _ (q + 1) B0 1 (3 + 1) qep' maxForwardJumps tL par)
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact DynSinglePair.dummyRet _ _
        (by simp [Comp.cost, Expr.cost])
        (by simp [Comp.cost, Expr.cost])

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.B_prng_u tL par t` (`#58`, unconditional across
all `(tL, par, t)`). -/
def dynSinglePair_B_prng_u {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    DynSinglePair (W := PrngG Pt) (I := prngTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ)
      (Cd := fig8SmCodecDF ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).B_prng_u tL par t)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).B_prng_u tL par t) := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep', DynSinglePair (W := PrngG Pt) (I := prngTargetIface ℓ Pt) (G := Fig8DFG Pt ℓ)
        (Cd := fig8SmCodecDF ℓ Pt) idA idB
        (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL par t)
        (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf idA idB) lam qep' q tL par t) := by
    intro qep'
    unfold redPRNGAuthDFPaperBucketHybridAtomicProg
    dsimp only []
    split_ifs
    · exact pair_prngDF_of_castData C Dh encPt encT lam B0 idA idB _ _
        (cast_redPRNGAuthDFPaperBucketSplitProgGen _ _ (q + 1) B0 1 (3 + 1) qep' maxForwardJumps tL par false t)
    · exact pair_prngDF_of_castData C Dh encPt encT lam B0 idA idB _ _
        (cast_redPRNGAuthDFPaperBucketSplitProgGen _ _
          (q + 1) B0 1 (3 + 1) qep' maxForwardJumps tL par true (t - 1))
    · unfold dummyPrngStage2AtomicProg
      exact pair_prngDF_of_castData C Dh encPt encT lam 0 idA idB _ _
        (cast_dummyPrngDFShallowProg ℓ C Dh encPt encT idA idB lam)
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact DynSinglePair.dummyRet _ _
        (by simp [Comp.cost, Expr.cost])
        (by simp [Comp.cost, Expr.cost])

/-! ## §2. Syntactic `totalQueries`, Semantic `.eval` `qOut`, and Lifted `wOpSamp` Bounds -/

section QueryAndWOpSampBounds

private theorem comp_queries_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (cm : Comp O I Γ t),
      (cm.renameM ξ).queries wTag wSamp = cm.queries wTag wSamp := by
  intro Γ Δ ξ t cm
  induction cm generalizing Δ <;> simp only [Comp.renameM, Comp.queries, *]

private theorem dynPureAuxInit_queries_eq {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) {t : Ty (atomicSig ℓ Pt)} (c : Comp O I [.unit] t) :
    (dynPureAuxInit c).queries wTag wSamp = c.queries wTag wSamp := by
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret e₁ =>
      dsimp only [dynPureAuxInit]
      unfold dynPureAuxBind
      split
      · simp only [Comp.queries, comp_queries_renameM, Nat.zero_add]
      · simp only [Comp.queries, comp_queries_renameM, Nat.zero_add]
    | _ => simp only [dynPureAuxInit, Comp.queries, comp_queries_renameM, Nat.zero_add]
  | _ => simp only [dynPureAuxInit, Comp.queries, comp_queries_renameM, Nat.zero_add]

/-- `dynFig8SingleRed` preserves `CostedReduction.totalQueries` with exact `=` for arbitrary
weights `(wTag, wSamp)` and fuel `qF`. -/
theorem dynFig8SingleRed_totalQueries_eq {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd .unit aIn aOut out) (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (qF : ℕ) :
    (dynFig8SingleRed R₀).totalQueries wTag wSamp qF = R₀.totalQueries wTag wSamp qF := by
  dsimp only [dynFig8SingleRed, mkInitOnlyDynRed, CostedReduction.totalQueries]
  rw [dynPureAuxInit_queries_eq]

private theorem ratchetCostBudgetN_ge_linear (q qep : ℕ) : 10 * q + 20 ≤ ratchetCostBudgetN q qep := by
  unfold ratchetCostBudgetN
  have h1 : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have h2 : 1 ≤ maxForwardJumps + (Nat.log 2 qep + 1) := by omega
  have h3 : 4096 * (q + 1) * 1 ≤ 2 ^ 12 * (q + 1) ^ 2 * (maxForwardJumps + (Nat.log 2 qep + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4096 h1) h2
  omega

/-- Syntactic target-game query bound (`≤ q`) for `#53` `dynChallSimDF`. -/
theorem dynChallSimDF_totalQueries_game_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q := by
  rw [dynChallSimDF, dynFig8SingleRed_totalQueries_eq]
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, hChallDF, _, _, _, _, _, _⟩
  exact hChallDF.2.2.1

/-- Syntactic target-game query bound (`≤ 2 + 2 * q`) for `#54` `dynBCka` (`B_cka2`). -/
theorem dynBCka2_totalQueries_game_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ 2 + 2 * q := by
  rw [dynBCka, dynFig8SingleRed_totalQueries_eq]
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, hC2, _, _, _, _, _⟩
  exact (hC2 t ht).1.2.2.1

/-- Syntactic target-game query bound (`≤ 2 + 2 * q`) for `#54` `dynBCka` (`B_cka3`). -/
theorem dynBCka3_totalQueries_game_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ 2 + 2 * q := by
  rw [dynBCka, dynFig8SingleRed_totalQueries_eq]
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, _, hC3, _, _, _, _⟩
  exact (hC3 t ht).1.2.2.1

theorem dynBCkaU_totalQueries_game_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ 2 + 2 * q := by
  rw [dynBCkaU, dynFig8SingleRed_totalQueries_eq]
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, _, _, hCU, _, _, _⟩
  exact (hCU tL htL par).1.2.2.1

private theorem df0_of_isQueryBoundP {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ q : ℕ} {Z : Fig8AdvDF Pt ℓ} (hZ : IsQueryBoundP Z (fun qy => qy.isRight = true) q) :
    (qbClasses Pt ℓ 0 q).df Z :=
  hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢

theorem dynBPrng2_eval_qOut {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (X : Fig8AdvDF Pt ℓ)
    (hX : IsQueryBoundP X (fun qy => qy.isRight = true) q) : IsQueryBoundP
      ((dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t).eval
        (fun _ => X) ((idA, idB), ()))
      (fun qy => qy.isRight = true) (min (2 + 2 * q) (q + 3)) := by
  rw [dynBPrng_eval ℓ C K idA idB Dh encPt encT decT lam qep q (some (t - 2)) t (fun _ => X)]
  have h0 := (outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT
    lam qep q).B_prng2 t ht X (df0_of_isQueryBoundP hX)
  rwa [fig8ToSessOps_eval] at h0

/-- Semantic `.eval` target-game query bound (`≤ min (2 + 2 * q) (q + 3)`) for `#55` `dynBPrng`
(`B_prng3`). -/
theorem dynBPrng3_eval_qOut {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (X : Fig8AdvDF Pt ℓ)
    (hX : IsQueryBoundP X (fun qy => qy.isRight = true) q) : IsQueryBoundP
      ((dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t).eval
        (fun _ => X) ((idA, idB), ()))
      (fun qy => qy.isRight = true) (min (2 + 2 * q) (q + 3)) := by
  rw [dynBPrng_eval ℓ C K idA idB Dh encPt encT decT lam qep q (some (t - 3)) t (fun _ => X)]
  have h0 := (outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT
    lam qep q).B_prng3 t ht X (df0_of_isQueryBoundP hX)
  rwa [fig8ToSessOps_eval] at h0

theorem dynBPrngU_eval_qOut {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (X : Fig8AdvDF Pt ℓ) (hX : IsQueryBoundP X (fun qy => qy.isRight = true) q) : IsQueryBoundP
      ((dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t).eval (fun _ => X) ((idA, idB), ()))
      (fun qy => qy.isRight = true) (min (2 + 2 * q) (q + 3)) := by
  rw [dynBPrngU_eval ℓ C K idA idB Dh encPt encT decT lam qep q tL par t (fun _ => X)]
  have h0 := (outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT
    lam qep q).B_prng_u tL htL par t ht X (df0_of_isQueryBoundP hX)
  rwa [fig8ToSessOps_eval] at h0

/-- Lifted `wOpSamp` query cap (`≤ ratchetCostBudgetN q (qep + 1)`) for `#53` `dynChallSimDF`. -/
theorem dynChallSimDF_wOpSamp_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (liftRed (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
      (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt))
      (fig8ToSessOps K decT (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q))).totalQueries
        (wOpSamp (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
          (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, hChallDF, _, _, _, _, _, _⟩
  exact (dynSinglePair_challSimDF (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).wOpSamp_le K decT hChallDF.1
    (ratchetCostBudgetN_ge_linear q (qep + 1))

/-- Lifted `wOpSamp` query cap (`≤ ratchetCostBudgetN q (qep + 1)`) for `#54` `dynBCka` (`B_cka2`). -/
theorem dynBCka2_wOpSamp_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) : (liftRed (withAtomicSmp (ckaTargetIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
      (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt))
      (fig8ToSessOps K decT (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t))).totalQueries
        (wOpSamp (withAtomicSmp (ckaTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
          (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, hC2, _, _, _, _, _⟩
  exact (dynSinglePair_B_cka (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q (some (t - 2)) t).wOpSamp_le K decT (hC2 t ht).1.1
    (ratchetCostBudgetN_ge_linear q (qep + 1))

/-- Lifted `wOpSamp` query cap (`≤ ratchetCostBudgetN q (qep + 1)`) for `#54` `dynBCka` (`B_cka3`). -/
theorem dynBCka3_wOpSamp_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) : (liftRed (withAtomicSmp (ckaTargetIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
      (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt))
      (fig8ToSessOps K decT (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t))).totalQueries
        (wOpSamp (withAtomicSmp (ckaTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
          (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, _, hC3, _, _, _, _⟩
  exact (dynSinglePair_B_cka (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q (some (t - 3)) t).wOpSamp_le K decT (hC3 t ht).1.1
    (ratchetCostBudgetN_ge_linear q (qep + 1))

/-- Lifted `wOpSamp` query cap (`≤ ratchetCostBudgetN q (qep + 1)`) for `#55` `dynBPrng` (`B_prng2`). -/
theorem dynBPrng2_wOpSamp_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) : (liftRed (withAtomicSmp (prngTargetIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
      (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt))
      (fig8ToSessOps K decT
        (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t))).totalQueries
        (wOpSamp (withAtomicSmp (prngTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
          (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, hC2, _, _, _, _, _⟩
  exact (dynSinglePair_B_prng (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q (some (t - 2)) t).wOpSamp_le K decT (hC2 t ht).2.1.1
    (ratchetCostBudgetN_ge_linear q (qep + 1))

/-- Lifted `wOpSamp` query cap (`≤ ratchetCostBudgetN q (qep + 1)`) for `#55` `dynBPrng` (`B_prng3`). -/
theorem dynBPrng3_wOpSamp_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) : (liftRed (withAtomicSmp (prngTargetIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
      (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt))
      (fig8ToSessOps K decT
        (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t))).totalQueries
        (wOpSamp (withAtomicSmp (prngTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
          (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, _, hC3, _, _, _, _⟩
  exact (dynSinglePair_B_prng (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q (some (t - 3)) t).wOpSamp_le K decT (hC3 t ht).2.1.1
    (ratchetCostBudgetN_ge_linear q (qep + 1))

/-- Lifted `wOpSamp` query cap (`≤ ratchetCostBudgetN q (qep + 1)`) for `#57` `dynBCkaU`. -/
theorem dynBCkaU_wOpSamp_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    (liftRed (withAtomicSmp (ckaTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
      (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt))
      (fig8ToSessOps K decT (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par))).totalQueries
        (wOpSamp (withAtomicSmp (ckaTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
          (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, _, _, hCU, _, _, _⟩
  exact (dynSinglePair_B_cka_u (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q tL par).wOpSamp_le K decT (hCU tL htL par).1.1
    (ratchetCostBudgetN_ge_linear q (qep + 1))

/-- Lifted `wOpSamp` query cap (`≤ ratchetCostBudgetN q (qep + 1)`) for `#58` `dynBPrngU`. -/
theorem dynBPrngU_wOpSamp_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) : (liftRed (withAtomicSmp (prngTargetIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
      (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt))
      (fig8ToSessOps K decT (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t))).totalQueries
        (wOpSamp (withAtomicSmp (prngTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
          (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, _, _, hCU, _, _, _⟩
  exact (dynSinglePair_B_prng_u (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q tL par t).wOpSamp_le K decT ((hCU tL htL par).2 t ht).1.1
    (ratchetCostBudgetN_ge_linear q (qep + 1))

end QueryAndWOpSampBounds

/-! ## §3. Standalone `LayoutOK` + `Δ` Lemmas AND 6-Tuple `NatCodecHolesRB` Closers -/

section DynInitTransferHelpers

private theorem exprExtra_renameM {S : Sig} {O : Ops S} (E : ExtCode O)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) : exprExtra E (e.renameM ξ) ρ₂ = exprExtra E e ρ₁ := by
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
      have hfx : (fun x acc => exprExtra E (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ₂))) =
          (fun x acc => exprExtra E f (.cons x (.cons acc ρ₁))) :=
        funext fun x => funext fun acc =>
          ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ₁)) (.cons x (.cons acc ρ₂))
            (fun _ v => by
              cases v with
              | zero => rfl
              | succ v => cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfe, hfx]

private theorem exprFitsW_renameM {S : Sig} {O : Ops S} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    exprFitsW w enc e ρ₁ → exprFitsW w enc (e.renameM ξ) ρ₂ := by
  induction e generalizing Δ with
  | var _ => intro _; trivial
  | unit | bool _ | nat _ | none | nil => intro h; exact h
  | add a b iha ihb =>
      rintro ⟨ha, hb, hc⟩
      simpa [Expr.renameM, exprFitsW, Expr.renameM_eval _ hρ] using ⟨iha ξ ρ₁ ρ₂ hρ ha, ihb ξ ρ₁ ρ₂ hρ hb, hc⟩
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
      simpa [Expr.renameM, exprFitsW, Expr.renameM_eval _ hρ] using ⟨iha ξ ρ₁ ρ₂ hρ ha, ihb ξ ρ₁ ρ₂ hρ hb, hc⟩
  | appendL _ a b iha ihb =>
      rintro ⟨hk, ha, hb⟩; exact ⟨hk, iha ξ ρ₁ ρ₂ hρ ha, ihb ξ ρ₁ ρ₂ hρ hb⟩
  | tset a b c iha ihb ihc =>
      rintro ⟨ha, hb, hc⟩; exact ⟨iha ξ ρ₁ ρ₂ hρ ha, ihb ξ ρ₁ ρ₂ hρ hb, ihc ξ ρ₁ ρ₂ hρ hc⟩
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

private theorem wireEval_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (cm : Comp O I Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ) (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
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
  | sample s e => dsimp only [Comp.renameM, wireEval]; rw [Expr.renameM_eval e hρ]
  | query g e => dsimp only [Comp.renameM, wireEval]; rw [Expr.renameM_eval e hρ]
  | iter n e body ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hρ]
      have hfn : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ₂)) =
          (fun a => wireEval body (.cons a ρ₁)) :=
        funext fun a => ih (liftRen ξ) (.cons a ρ₁) (.cons a ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]
  | findM K l p ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hρ]
      have hfn : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ₂)) = (fun x => wireEval p (.cons x ρ₁)) :=
        funext fun x => ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]
  | anyM K l p ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hρ]
      have hfn : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ₂)) = (fun x => wireEval p (.cons x ρ₁)) :=
        funext fun x => ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]
  | mapM K l f ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hρ]
      have hfn : (fun x => wireEval (f.renameM (liftRen ξ)) (.cons x ρ₂)) = (fun x => wireEval f (.cons x ρ₁)) :=
        funext fun x => ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]
  | consumeFirstM K l p mk ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hρ]
      have hfn1 : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ₂)) = (fun x => wireEval p (.cons x ρ₁)) :=
        funext fun x => ih (liftRen ξ) (.cons x ρ₁) (.cons x ρ₂)
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      have hfn2 : (fun x => (mk.renameM (liftRen ξ)).eval (.cons x ρ₂)) = (fun x => mk.eval (.cons x ρ₁)) :=
        funext fun x => Expr.renameM_eval mk
          (fun _ v => by cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn1, hfn2]
  | foldM K l z f ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hρ, Expr.renameM_eval z hρ]
      have hfn : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ₂))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ₁))) :=
        funext fun x => funext fun acc =>
          ih (liftRen (liftRen ξ)) (.cons x (.cons acc ρ₁)) (.cons x (.cons acc ρ₂))
            (fun _ v => by
              cases v with
              | zero => rfl
              | succ v => cases v with | zero => rfl | succ v => exact hρ v)
      rw [hfn]

private theorem compFitsW_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (cm : Comp O I Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    compFitsW w enc A cm ρ₁ → compFitsW w enc A (cm.renameM ξ) ρ₂ := by
  induction cm generalizing Δ with
  | ret e => exact exprFitsW_renameM w enc ξ e ρ₁ ρ₂ hρ
  | sample s e =>
      rintro ⟨he, hs⟩
      simpa [Comp.renameM, compFitsW, Expr.renameM_eval e hρ] using ⟨exprFitsW_renameM w enc ξ e ρ₁ ρ₂ hρ he, hs⟩
  | query g e =>
      rintro ⟨he, hq⟩
      simpa [Comp.renameM, compFitsW, Expr.renameM_eval e hρ] using ⟨exprFitsW_renameM w enc ξ e ρ₁ ρ₂ hρ he, hq⟩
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
      have hfn : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ₂))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ₁))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM (liftRen (liftRen ξ)) f (.cons x (.cons acc ρ₁))
            (.cons x (.cons acc ρ₂)) (fun _ v => by
              cases v with
              | zero => rfl
              | succ v => cases v with | zero => rfl | succ v => exact hρ v)
      rw [Expr.renameM_eval l hρ] at hx ha
      rw [Expr.renameM_eval z hρ, hfn] at ha
      exact ⟨(hstep j hj x hx acc ha).1, ih (liftRen (liftRen ξ)) (.cons x (.cons acc ρ₁)) (.cons x (.cons acc ρ₂))
          (fun _ v => by
            cases v with
            | zero => rfl
            | succ v => cases v with | zero => rfl | succ v => exact hρ v)
          (hstep j hj x hx acc ha).2⟩

private theorem compXB_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ} (hX : CompXB A E EC cm X) :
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
        (ihf (liftRen (liftRen ξ)) (fun | .cons x (.cons acc ρ₂) => .cons x (.cons acc (pull ρ₂))) (fun
            | .cons _ (.cons _ _), _, .zero => rfl
            | .cons _ (.cons _ _), _, .succ .zero => rfl
            | .cons _ (.cons _ ρ₂), _, .succ (.succ v) => hp ρ₂ v))
        (fun ρ₂ k hk x hx acc ha => ?_) (fun ρ₂ => ?_)
      · have hfn : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ₂))) =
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
      · rw [exprExtra_renameM E ξ l (pull ρ₂) ρ₂ (hp ρ₂), exprExtra_renameM E ξ z (pull ρ₂) ρ₂ (hp ρ₂)]
        exact hle (pull ρ₂)

private def sessIdKeyLitExpr (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (idK : IdentityKey) :
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [.unit] IdKey :=
  inlOpsE (inlOpsE (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idK))

private theorem sessIdKeyLitExpr_cost (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (idK : IdentityKey) :
    (sessIdKeyLitExpr ℓ (Pt := Pt) C K Dh encPt encT decT lam idK).cost = 98 := by
  dsimp only [sessIdKeyLitExpr]
  rw [inlOpsE_cost, inlOpsE_cost, idKeyLitExpr_cost]

private theorem sessIdKeyLitExpr_eval (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (idK : IdentityKey) (ρ : Env [.unit]) :
    (sessIdKeyLitExpr ℓ (Pt := Pt) C K Dh encPt encT decT lam idK).eval ρ = idK := by
  dsimp only [sessIdKeyLitExpr]
  rw [inlOpsE_eval, inlOpsE_eval, idKeyLitExpr_eval]

private theorem reSampR_fig8_hdl_fin_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {σ : Ty (atomicSig ℓ Pt)}
    (c_init₁ : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [dynInTy .unit] (.prod .unit σ))
    (c_init₂ : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [.unit] (.prod .unit σ))
    (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [σ, Cd.Q] (.prod Cd.R σ))
    (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [σ, .bool] .bool) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (⟨σ, c_init₁, hdl, fin⟩ :
          CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
            G Cd (dynInTy .unit) .unit .bool .bool)))).handle =
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (⟨σ, c_init₂, hdl, fin⟩ :
          CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
            G Cd .unit .unit .bool .bool)))).handle ∧
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (⟨σ, c_init₁, hdl, fin⟩ :
          CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
            G Cd (dynInTy .unit) .unit .bool .bool)))).finish =
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (⟨σ, c_init₂, hdl, fin⟩ :
          CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
            G Cd .unit .unit .bool .bool)))).finish := ⟨rfl, rfl⟩

private theorem dynPureAuxInit_lifted_cost_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id) {cap : ℕ} (hCap : 8 ≤ cap) (hCost :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_id))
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
        .bind (.ret (.pair .unit (.fst .v0))) (.bind (.ret .unit) (tail.renameM (auxTailRen (c := dynInTy .unit))))
      let c_id : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [.unit] (.prod .unit σ) :=
        .bind (.ret (.pair .unit (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
            (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail
      have hHF := reSampR_fig8_hdl_fin_eq hw0 C K Dh encPt encT decT lam I
        (G := G) (Cd := Cd) c_dyn c_id hdl fin
      have hHdlCost : R_dyn_re.handle.cost ≤ cap := by
        change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT ⟨σ, c_dyn, hdl, fin⟩))).handle.cost ≤ cap
        rw [hHF.1]; exact hCost.2.1
      have hFinCost : R_dyn_re.finish.cost ≤ cap := by
        change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT ⟨σ, c_dyn, hdl, fin⟩))).finish.cost ≤ cap
        rw [hHF.2]; exact hCost.2.2
      refine ⟨?_, hHdlCost, hFinCost⟩
      let tail_re := liftReC C K Dh encPt encT decT lam I hw0 tail
      have hRenEq : liftReC C K Dh encPt encT decT lam I hw0 (tail.renameM (auxTailRen (c := dynInTy .unit))) =
          tail_re.renameM (auxTailRen (c := dynInTy .unit)) :=
        liftReC_renameM C K Dh encPt encT decT lam I hw0 (auxTailRen (c := dynInTy .unit)) tail
      have hIdInit : (Comp.bind (.ret (.pair .unit (.pair (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idA)
                (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idB))))
            tail_re).cost ≤ cap := hCost.1
      change (Comp.bind (.ret (.pair .unit (.fst .v0))) (.bind (.ret .unit)
          (liftReC C K Dh encPt encT decT lam I hw0 (tail.renameM (auxTailRen (c := dynInTy .unit)))))).cost ≤ cap
      rw [hRenEq]
      have hca := sessIdKeyLitExpr_cost ℓ (Pt := Pt) C K Dh encPt encT decT lam idA
      have hcb := sessIdKeyLitExpr_cost ℓ (Pt := Pt) C K Dh encPt encT decT lam idB
      simp only [Comp.cost, Expr.cost, Expr.v0, Comp.renameM_cost, hca, hcb] at hIdInit ⊢
      omega
  | dummyRet hdl fin _ _ =>
      let c_dyn : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          [dynInTy .unit] (.prod .unit .unit) :=
        .bind (.ret (.snd .v0)) (.ret (.pair .unit .unit))
      let c_id : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [.unit] (.prod .unit .unit) :=
        .ret (.pair .unit .unit)
      have hHF := reSampR_fig8_hdl_fin_eq hw0 C K Dh encPt encT decT lam I
        (G := G) (Cd := Cd) c_dyn c_id hdl fin
      have hHdlCost : R_dyn_re.handle.cost ≤ cap := by
        change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT ⟨.unit, c_dyn, hdl, fin⟩))).handle.cost ≤ cap
        rw [hHF.1]; exact hCost.2.1
      have hFinCost : R_dyn_re.finish.cost ≤ cap := by
        change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT ⟨.unit, c_dyn, hdl, fin⟩))).finish.cost ≤ cap
        rw [hHF.2]; exact hCost.2.2
      refine ⟨?_, hHdlCost, hFinCost⟩
      let c_dyn_re : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
          [dynInTy .unit] (.prod .unit .unit) :=
        .bind (.ret (.snd .v0)) (.ret (.pair .unit .unit))
      change c_dyn_re.cost ≤ cap
      dsimp only [c_dyn_re, Comp.cost, Expr.cost, Expr.v0]
      omega

private theorem compNodes_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O I [.unit] t) : compNodes (dynPureAuxInit c) ≤ compNodes c + 9 := by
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

private theorem compXB_inv_bind {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {X : Env Γ → ℕ} (h : CompXB A E EC (.bind c k) X) :
    ∃ (X₁ : Env Γ → ℕ) (X₂ : Env (a :: Γ) → ℕ), CompXB A E EC k X₂ ∧
      ∀ ρ, X₁ ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), X₁ ρ + X₂ (.cons x ρ) ≤ X ρ := by
  cases h with
  | bind _ _ X₁ X₂ _ _ hk hle => exact ⟨X₁, X₂, hk, hle⟩

private def auxPull {S : Sig} {a b c : Ty S} (ρ : Env [b, a, c]) : Env [a, b] :=
  .cons (ρ.get (.succ .zero)) (.cons (ρ.get .zero) .nil)

private theorem auxPull_get {ℓ : ℕ} {Pt : Type} {a b c : Ty (atomicSig ℓ Pt)} (ρ : Env [b, a, c])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [a, b] u) :
    ρ.get (auxTailRen (c := c) v) = (auxPull ρ).get v := by
  cases v with
  | zero => rfl
  | succ v => cases v with | zero => rfl | succ w => nomatch w

private def auxInnerX {S : Sig} {a c : Ty S} (X₂ : Env [a, .unit] → ℕ)
    (ρ : Env [a, c]) : ℕ :=
  X₂ (.cons (ρ.get .zero) (.cons () .nil))

private theorem auxInnerX_le {S : Sig} {a c : Ty S} (X₂ : Env [a, .unit] → ℕ)
    (ρ : Env [a, c]) (y : Ty.unit.denote) : 0 + X₂ (auxPull (b := .unit) (.cons y ρ)) ≤ auxInnerX X₂ ρ := by
  cases y
  exact Nat.zero_add _ ▸ le_rfl

private def auxOuterX {S : Sig} {ids : Ty S} (X₂ : Env [.prod .unit ids, .unit] → ℕ)
    (ρ : Env [.prod ids .unit]) : ℕ :=
  X₂ (.cons ((), (ρ.get .zero).1) (.cons () .nil))


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lRC" => liftReC C K Dh encPt encT decT lam
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem auxOuterX_le {S : Sig} {ids : Ty S} (X₂ : Env [.prod .unit ids, .unit] → ℕ)
    (ρ : Env [.prod ids .unit]) : 0 + auxInnerX (c := .prod ids .unit) X₂ (.cons ((), (ρ.get .zero).1) ρ) ≤
      auxOuterX X₂ ρ :=
  Nat.zero_add _ ▸ le_rfl

private theorem dynSplitTail_init_transfer
 (hw0 : 0 < w) (hw64 : 64 ≤ w)
 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (sSig) G}
 {Ans : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {qc : QueryCode (sBaseI)}
 {idA idB : IdentityKey}
 (σ : Ty (sSig))
 (tail : Comp (aFig8Ops) (withAtomicSmp I) [.prod .unit (IdsT ℓ Pt), .unit] (.prod .unit σ))
 (hdl : Comp (aFig8Ops) (withAtomicSmp I) [σ, Cd.Q] (.prod Cd.R σ))
 (fin : Comp (aFig8Ops) (withAtomicSmp I) [σ, .bool] .bool)
 {xI : ℕ}
 (hFitsId :
 let f := sReFn hw0
 let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT
 (⟨σ, .bind (.ret (.pair .unit (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
 (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail, hdl, fin⟩ :
 CostedReduction (aFig8Ops) (withAtomicSmp I)
 G Cd .unit .unit .bool .bool)))
 compFitsW w (sEnc) Ans R_id_re.init (.cons () .nil))
 (hXId :
 let f := sReFn hw0
 let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
 let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
 let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT
 (⟨σ, .bind (.ret (.pair .unit (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
 (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail, hdl, fin⟩ :
 CostedReduction (aFig8Ops) (withAtomicSmp I)
 G Cd .unit .unit .bool .bool)))
 ∃ X, CompXB Ans E_sess EC_re R_id_re.init X ∧ X (.cons () .nil) ≤ xI) :
    let f := sReFn hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_def : CostedReduction (aFig8Ops) (withAtomicSmp I) G Cd .unit .unit .bool .bool :=
      ⟨σ, .bind (.ret (.pair .unit (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)
          (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)))) tail, hdl, fin⟩
    let R_id : CostedReduction (aFig8Ops) (withAtomicSmp I) G Cd .unit .unit .bool .bool :=
      ⟨σ, .bind (.ret (.pair .unit (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
          (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail, hdl, fin⟩
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_id))
    ∃ hσ : (dynFig8SingleRed R_def).σ = R_id.σ,
      (dynFig8SingleRed R_def).handle = hσ ▸ R_id.handle ∧
      (dynFig8SingleRed R_def).finish = hσ ▸ R_id.finish ∧
      HEq (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil)) (wireEval R_id_re.init (.cons () .nil)) ∧
      compFitsW w (sEnc) Ans R_dyn_re.init (.cons ((idA, idB), ()) .nil) ∧
      (∃ X', CompXB Ans E_sess EC_re R_dyn_re.init X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI) := by
  intro f E_sess EC_re R_def R_id R_dyn_re R_id_re
  let tail_re := lRC I hw0 tail
  have hRenEq : lRC I hw0 (tail.renameM (auxTailRen (c := dynInTy .unit))) =
      tail_re.renameM (auxTailRen (c := dynInTy .unit)) :=
    liftReC_renameM C K Dh encPt encT decT lam I hw0 (auxTailRen (c := dynInTy .unit)) tail
  let c_id_re : Comp (aSessOps) (reSampI (sBaseI) f) [.unit] (.prod .unit σ) :=
    .bind (.ret (.pair .unit (.pair (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idA)
        (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idB)))) tail_re
  let c_dyn_re0 : Comp (aSessOps) (reSampI (sBaseI) f) [dynInTy .unit] (.prod .unit σ) :=
    .bind (.ret (.pair .unit (.fst .v0)))
      (.bind (.ret .unit) (lRC I hw0 (tail.renameM (auxTailRen (c := dynInTy .unit)))))
  let c_dyn_re : Comp (aSessOps) (reSampI (sBaseI) f) [dynInTy .unit] (.prod .unit σ) :=
    .bind (.ret (.pair .unit (.fst .v0))) (.bind (.ret .unit) (tail_re.renameM (auxTailRen (c := dynInTy .unit))))
  have hcDynEq : c_dyn_re0 = c_dyn_re :=
    congrArg (fun k => Comp.bind (.ret (.pair .unit (.fst .v0))) (.bind (.ret .unit) k)) hRenEq
  have heA := sessIdKeyLitExpr_eval ℓ (Pt := Pt) C K Dh encPt encT decT lam idA (.cons () .nil)
  have heB := sessIdKeyLitExpr_eval ℓ (Pt := Pt) C K Dh encPt encT decT lam idB (.cons () .nil)
  have hMem : (((), (idA, idB)) : (Ty.prod .unit (IdsT ℓ Pt)).denote) ∈ gsupp _ Ans (wireEval (.ret (.pair .unit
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
    exact wireEval_renameM (auxTailRen (c := dynInTy .unit)) tail_re (.cons ((), (idA, idB)) (.cons () .nil))
      (.cons () (.cons ((), (idA, idB)) (.cons ((idA, idB), ()) .nil)))
      (auxPull_get _)
  · have hFitsId' : compFitsW w (sEnc) Ans c_id_re (.cons () .nil) := hFitsId
    change compFitsW w (sEnc) Ans c_dyn_re0 (.cons ((idA, idB), ()) .nil)
    rw [hcDynEq]
    have hTailFits : compFitsW w (sEnc) Ans tail_re (.cons ((), (idA, idB)) (.cons () .nil)) :=
      (hFitsId'.2 _ hMem).2
    have hValIds : ValFitsW w (sEnc) (.prod .unit (IdsT ℓ Pt)) ((), (idA, idB)) :=
      ⟨trivial, valFitsW_idsT (by omega) idA idB⟩
    refine ⟨⟨trivial, trivial⟩, fun x hx => ?_⟩
    have hxEq : x = ((), (idA, idB)) := by simpa [wireEval, Expr.eval, Expr.v0, gsupp] using hx
    subst hxEq
    refine ⟨hValIds, trivial, fun y _ => ?_⟩
    cases y
    exact ⟨trivial, compFitsW_renameM w (sEnc) Ans (auxTailRen (c := dynInTy .unit))
      tail_re (.cons ((), (idA, idB)) (.cons () .nil))
      (.cons () (.cons ((), (idA, idB)) (.cons ((idA, idB), ()) .nil)))
      (auxPull_get _) hTailFits⟩
  · obtain ⟨X, hX0, hb⟩ := hXId
    have hX : CompXB Ans E_sess EC_re (.bind (.ret (.pair .unit
          (.pair (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idA)
            (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idB)))) tail_re) X := hX0
    obtain ⟨X₁, X₂, hk, hle⟩ := compXB_inv_bind hX
    have hSumLe : X₁ (.cons () .nil) + X₂ (.cons ((), (idA, idB)) (.cons () .nil)) ≤ xI :=
      ((hle (.cons () .nil)).2 _ hMem).trans hb
    have hkRen : CompXB Ans E_sess EC_re (tail_re.renameM (auxTailRen (c := dynInTy .unit)))
        (fun ρ₂ => X₂ (auxPull ρ₂)) :=
      compXB_renameM Ans E_sess EC_re hk (auxTailRen (c := dynInTy .unit)) auxPull auxPull_get
    have hcInner : CompXB Ans E_sess EC_re (.bind (.ret .unit) (tail_re.renameM (auxTailRen (c := dynInTy .unit))))
        (auxInnerX X₂) :=
      .bind _ _ (fun _ => 0) (fun ρ₂ => X₂ (auxPull ρ₂)) _ (.ret .unit _ fun _ => le_rfl) hkRen
        (fun ρ => ⟨Nat.zero_le _, fun y _ => auxInnerX_le X₂ ρ y⟩)
    change ∃ X', CompXB Ans E_sess EC_re c_dyn_re0 X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI
    rw [hcDynEq]
    refine ⟨auxOuterX X₂, .bind _ _ (fun _ => 0) _ _ (.ret (.pair .unit (.fst .v0)) _ fun _ => le_rfl) hcInner
        (fun ρ => ⟨Nat.zero_le _, fun x hx => by
          have hxEq : x = ((), (ρ.get .zero).1) := by simpa [wireEval, Expr.eval, Expr.v0, gsupp] using hx
          subst hxEq
          exact auxOuterX_le X₂ ρ⟩),
      by
        change X₂ (.cons ((), (idA, idB)) (.cons () .nil)) ≤ xI
        omega⟩

private theorem dynDummyRet_init_transfer
 (hw0 : 0 < w)
 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (sSig) G}
 {Ans : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {qc : QueryCode (sBaseI)}
 (idA idB : IdentityKey)
 (hdl : Comp (aFig8Ops) (withAtomicSmp I) [.unit, Cd.Q] (.prod Cd.R .unit))
 (fin : Comp (aFig8Ops) (withAtomicSmp I) [.unit, .bool] .bool)
 (xI : ℕ) :
    let f := sReFn hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R₀ : CostedReduction (aFig8Ops) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool := ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R₀)))
    let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    ∃ hσ : (dynFig8SingleRed R₀).σ = R₀.σ,
      (dynFig8SingleRed R₀).handle = hσ ▸ R₀.handle ∧
      (dynFig8SingleRed R₀).finish = hσ ▸ R₀.finish ∧
      HEq (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil)) (wireEval R_id_re.init (.cons () .nil)) ∧
      compFitsW w (sEnc) Ans R_dyn_re.init (.cons ((idA, idB), ()) .nil) ∧
      (∃ X', CompXB Ans E_sess EC_re R_dyn_re.init X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI) := by
  intro f E_sess EC_re R₀ R_dyn_re R_id_re
  let c_dyn_re : Comp (aSessOps) (reSampI (sBaseI) f) [dynInTy .unit] (.prod .unit .unit) :=
    .bind (.ret (.snd .v0)) (.ret (.pair .unit .unit))
  let c_id_re : Comp (aSessOps) (reSampI (sBaseI) f) [.unit] (.prod .unit .unit) := .ret (.pair .unit .unit)
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · apply heq_of_eq
    change wireEval c_dyn_re (.cons ((idA, idB), ()) .nil) = wireEval c_id_re (.cons () .nil)
    dsimp only [c_dyn_re, c_id_re, wireEval, Expr.eval, Expr.v0]
    rw [pure_bind]
  · change compFitsW w (sEnc) Ans c_dyn_re (.cons ((idA, idB), ()) .nil)
    refine ⟨trivial, fun x _ => ?_⟩
    cases x
    exact ⟨trivial, trivial, trivial⟩
  · change ∃ X', CompXB Ans E_sess EC_re c_dyn_re X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI
    refine ⟨fun _ => 0, .bind _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0) (.ret (.snd .v0) _ fun _ => le_rfl)
      (.ret (.pair .unit .unit) _ fun _ => le_rfl)
      (fun _ => ⟨le_rfl, fun _ _ => le_rfl⟩), Nat.zero_le xI⟩

private theorem dynSinglePair_init_transfer
 (hw0 : 0 < w) (hw64 : 64 ≤ w)
 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (sSig) G}
 {Ans : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {qc : QueryCode (sBaseI)}
 {idA idB : IdentityKey}
 {R_def R_id : CostedReduction (aFig8Ops) (withAtomicSmp I)
 G Cd .unit .unit .bool .bool}
 (hp : DynSinglePair idA idB R_def R_id)
 {xI : ℕ}
 (hFitsId :
 let f := sReFn hw0
 let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_id))
 compFitsW w (sEnc) Ans R_id_re.init (.cons () .nil))
 (hXId :
 let f := sReFn hw0
 let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
 let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
 let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_id))
 ∃ X, CompXB Ans E_sess EC_re R_id_re.init X ∧ X (.cons () .nil) ≤ xI) :
    let f := sReFn hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_id))
    ∃ hσ : (dynFig8SingleRed R_def).σ = R_id.σ,
      (dynFig8SingleRed R_def).handle = hσ ▸ R_id.handle ∧
      (dynFig8SingleRed R_def).finish = hσ ▸ R_id.finish ∧
      HEq (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil)) (wireEval R_id_re.init (.cons () .nil)) ∧
      compFitsW w (sEnc) Ans R_dyn_re.init (.cons ((idA, idB), ()) .nil) ∧
      (∃ X', CompXB Ans E_sess EC_re R_dyn_re.init X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI) := by
  cases hp with
  | splitTail σ tail hdl fin =>
      exact dynSplitTail_init_transfer hw0 hw64 σ tail hdl fin hFitsId hXId
  | dummyRet hdl fin _ _ =>
      exact dynDummyRet_init_transfer hw0 idA idB hdl fin xI

end AutoVars

end DynInitTransferHelpers

/-- `Fig8DFROutBound` and `Fig8ROutBound` coincide identically on the shared `R` carrier
`(fig8SmCodecDF ℓ Pt).R.denote = (fig8SmCodec ℓ Pt).R.denote`. -/
theorem fig8DFROutBound_iff_fig8ROutBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w n q : ℕ}
    (r : (fig8SmCodecDF ℓ Pt).R.denote) : Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r ↔
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r := by
  rcases r with ct? | (rr? | st?) <;> exact Iff.rfl

/-- **Zero-walk `DFSimPkg → NatCodecHolesRB + outMatch + InvN-free step/fin` assembly for
`dynFig8SingleRed R_def`** on `dynFig8SmDFCodecCode` and runtime input `((idA, idB), ())`. -/
theorem dynDFSimPkg_to_natCodecHolesRB_with_outMatch {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)} {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (idA idB : IdentityKey)
    (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hpPair : DynSinglePair idA idB R_def R_id)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R_id) (_hxI3 : 3 ≤ xI)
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
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : dfStepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS) (hLay :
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
    (hWidth : Fits w (Hmax HB Δ qFuel + tS)) (hΔ :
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
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_sess EC_re R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge
          (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) qFuel ∧
      (∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))),
          Fig8DFRMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧ ∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ qFuel → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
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
  have hHdlRe : R_re.handle = (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).handle := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_dyn))).handle = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps, inlOpsRed]
    rw [hHdl]
  have hFinRe : R_re.finish = (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).finish := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_dyn))).finish = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps, inlOpsRed]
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
  have hOutDF : ∀ k t s, k < qFuel → Q_in t → pkg.Reach (k + 1) s → ∀ v ∈ gsupp J_re Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))),
        Fig8DFRMatch t v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 :=
    fun k t s hk ht hR v hv => by
      rw [hHdlRe] at hv
      have h0 := pkg.outMatch k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht) v hv
      exact ⟨h0.1, h0.2.1⟩
  have hOutFree : ∀ k t s, k < qFuel → Q_in t → pkg.Reach (k + 1) s → ∀ v ∈ gsupp J_re Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))),
        Fig8DFRMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 :=
    fun k t s hk ht hR v hv => by
      obtain ⟨h1, h2⟩ := hOutDF k t s hk ht hR v hv
      exact ⟨h1, (fig8DFROutBound_iff_fig8ROutBound v.1).mp h2⟩
  have hFitsStepFree : ∀ k t s, k < qFuel → Q_in t → pkg.Reach (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle
        (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil)) := fun k t s hk ht hR => by
    rw [hHdlRe]
    exact pkg.fitsStep k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)
  have hFitsFinFree : ∀ k s b, k ≤ qFuel → pkg.Reach k s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)) := fun k s b hk hR => by
    rw [hFinRe]
    exact pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)
  refine ⟨pkg.Reach, ?_, hOutFree,
    ⟨XS, hXS, fun k t s hk ht hR =>
      hbS k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)⟩,
    ⟨XF, hXF, fun k s b hk hR =>
      hbF k s b hk hR (pkg.reachVal k s hk hR)⟩,
    hFitsStepFree, hFitsFinFree⟩
  refine
    { hw0 := hw0, extOK := sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide), gen := fun _ _ => hGen,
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
      fitsStep := fun k t _ s hk ht _ hR => hFitsStepFree k t s hk ht hR
      fitsFin := fun k _ s b hk _ hR => hFitsFinFree k s b hk hR
      reachInit := fun v hv => by
        rw [hWireInit'] at hv
        exact pkg.reachInit v hv
      reachStep := fun k s hk hR t ht v hv => by
        rw [hHdlRe] at hv
        exact pkg.reachStep k s hk hR t ht v hv }
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, rfl, ?_⟩
    · exact phaseDesCode_dynInUnit_desOK (spec := wireSpec J_re) hw0 hw64 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).init
          R_re.init) 1 HB tD htD_ge
        (blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
        rw [encode_prod_len, encode_prod_len, encode_idKey_length, encode_idKey_length, encode_unit_length]
      have hpk := packBits_length_le hw0 (BitCodec.encode ((idA, idB), ()))
      rw [hlen] at hpk
      have hdiv : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by omega)
      have hHB20 : 2 ^ 20 ≤ HB := by dsimp only [sessQueryMaxF8] at hHBq; omega
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, TransducerWireSpec.withBridge, hlen]
        exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      · simp only [advWire, nativeWire, TransducerWireSpec.withBridge]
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
        simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec, TransducerWireSpec.withBridge]
        exact lt_of_le_of_lt hlen hQMaxFit
      · simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec, TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun b => ⟨rfl, ?_⟩⟩
    · exact phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).fin
          R_re.finish) 0 HB tD (by omega)
        (blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hpk := packBits_length_le hw0 (BitCodec.encode b)
      rw [encode_bool_length] at hpk
      have h2w : 2 ≤ 2 ^ w := Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, TransducerWireSpec.withBridge, encode_bool_length]
        omega
      · simp only [advWire, nativeWire, TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun _ r _ => by cases r; rfl⟩
    exact fig8SmSer_unit_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 (by omega)
      (blockAt_initN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
        ((hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5)))
  · intro k t s hk ht hR
    refine ⟨fun r => Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
      fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => hOutDF k t s hk ht hR v hv,
      ?_, ?_⟩
    · exact fig8SmRSerCode_serNatOKP_outBound (spec := wireSpec J_re) hw0
        (fun _ h => h.2) (htS (by omega))
        (blockAt_stepN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodecDF ℓ Pt).Q + 5)))
    · intro bs v hv hbs
      subst hbs
      exact fig8SmDFR_decR_eq_rdec hLawfulPt w t v.1 (hOutDF k t s hk ht hR v hv).1
  · intro _ _ _ _ _
    refine ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial, ?_, fun bs v _ hbs => ?_⟩
    · exact fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 htS_min
        (blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)))
    · subst hbs
      exact nativeWire_decodeOut_eq lawfulBitCodec_bool false v

private theorem dynFig8SrcNodes_fits32 : 32 * (32 * (fig8SrcNodes + 9)) + 4 ≤ 2 ^ 36 := by
  simp only [fig8SrcNodes]; norm_num

private theorem dynOuterHLay_of_srcNodes {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (hqc : QueryR 32
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hSrc : compNodes R₀.init ≤ fig8SrcNodes ∧ compNodes R₀.handle ≤ fig8SrcNodes ∧
      compNodes R₀.finish ≤ fig8SrcNodes) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R₀)))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n :=
  outerHLay_of_nodes (n := n) (C_R := 32) (N := 32 * (fig8SrcNodes + 9)) hWin (by decide)
    dynFig8SrcNodes_fits32 qc hqc (dynFig8SingleRed R₀)
    (by
      obtain ⟨hI, hH, hF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT)
        (W := W) (pos_of_ramWordWindow hWin) (dynFig8SingleRed R₀)
      have hDI : compNodes (dynFig8SingleRed R₀).init ≤ fig8SrcNodes + 9 :=
        (compNodes_dynPureAuxInit_le R₀.init).trans (Nat.add_le_add_right hSrc.1 9)
      exact ⟨hI.trans (Nat.mul_le_mul_left 32 hDI),
        hH.trans (Nat.mul_le_mul_left 32 (hSrc.2.1.trans (Nat.le_add_right _ 9))),
        hF.trans (Nat.mul_le_mul_left 32 (hSrc.2.2.trans (Nat.le_add_right _ 9)))⟩)

private theorem dfOpCap_queryR32 {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} : QueryR 32
      (reSampQC (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
        (dfSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 (by decide) (fig8SmDFWireBij ℓ Pt) _ fun g₀ => by
    have h0 := dfChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := fig8CapNat) hw0 (fig8DFAnsCap ℓ q n) g₀
    have heq : (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat).rQ g₀ =
        (dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat).rQ g₀ := by
      cases g₀ <;> rfl
    omega

private theorem outerDF_hDelta_of_caps {ℓ n q cI cS cF : ℕ}
    (hI0 : outerDFTD ℓ n + (35 * outerPhaseCostCap q + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q)
    (hS0 : outerDFTD ℓ n + (35 * outerPhaseCostCap q + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q)
    (hF0 : outerDFTD ℓ n + (35 * outerPhaseCostCap q + outerDFXF) ≤ outerDFDelta ℓ n q)
    (hI : cI ≤ outerPhaseCostCap q) (hS : cS ≤ outerPhaseCostCap q) (hF : cF ≤ outerPhaseCostCap q) :
    outerDFTD ℓ n + (35 * cI + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * cS + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * cF + outerDFXF) ≤ outerDFDelta ℓ n q :=
  ⟨(Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hI) _) _).trans hI0,
   (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hS) _) _).trans hS0,
   (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hF) _) _).trans hF0⟩

/-! ### Standalone `LayoutOK` × 3 + `sessQueryMaxF8 + 4 ≤ outerHB` Lemmas (`#53–#55, #57–#58`) -/


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {qep : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt]

local notation "sEnc" => aEnc ℓ Pt

/-- Standalone `LayoutOK` bounds for `#53` `dynChallSimDF`. -/
theorem dynChallSimDF_hLay [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    let qc := dfSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R_dyn))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
  intro hw0 R_dyn qc f E_sess EC_re R_re
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, hChallDF, _, _, _, _, _, _⟩
  exact dynOuterHLay_of_srcNodes (K := K) (decT := decT) (n := n) hWin qc (dfOpCap_queryR32 hw0) _
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW hChallDF)

/-! ### Standalone `Δ := outerDFDelta ℓ n q` Phase-Budget Lemmas (`#53–#55, #57–#58`) -/

/-- Standalone `outerDFDelta ℓ n q` bounds for `#53` `dynChallSimDF`. -/
theorem dynChallSimDF_hDelta
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R_dyn))
    outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * R_re.handle.cost + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q := by
  intro hw0 R_dyn f R_re
  let _ : Inhabited Pt := ⟨0⟩
  obtain ⟨_, _, _, _, hΔI0, hΔS0, hΔF0⟩ := outerDFBudgetOK_ruled hWin hℓ hW (q := q)
  have hPair := dynSinglePair_challSimDF (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  have hCost0 := outerDFHCost_challSimDF hWin hW C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam (q := q) (qep := qep)
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    (by unfold outerPhaseCostCap; omega) hCost0
  exact outerDF_hDelta_of_caps hΔI0 hΔS0 hΔF0 hC1 hC2 hC3

/-! ### Closed 6-Tuple `NatCodecHolesRB` + `outMatch` + `InvN`-Free Step/Finish Closers (`#53–#55, #57–#58`) -/

private theorem dynSingle_natCodecHolesRB_of_pkg
 [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
 [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
 {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
 (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
 (hPair : DynSinglePair idA idB R_def R_id)
 (hPairDef : DynSinglePair defaultIdKey defaultIdKey R_def R_def)
 (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
 (hQR : QueryR 32 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
 (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
 (hPkg : DFSimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc
 (outerDFQinOf Pt ℓ w n) q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF R_id)
 (hGen :
 let hw0 := pos_of_ramWordWindow hWin
 let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
 let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
 let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
 @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
 BR.domCodec BR.pairCodec 35 w RAMMacros.none (sEnc) Ans
 (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
 (reSampEC f (sessBaseExtCodeC w hw0 qc))
 (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (dynFig8SingleRed R_def)))))
 (hSrc : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧
 compNodes R_def.finish ≤ fig8SrcNodes)
 (hCost0 : OuterDFHCost hWin q W C K Dh encPt encT decT lam I R_def) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8SingleRed R_def
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (sEnc) Ans (outerDFQinOf Pt ℓ w n)
        E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
        ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (sEnc) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (sEnc) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn f J_re BR E_sess EC_re R_re cc
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  obtain ⟨htD, htS_min, htS, hWidth, hΔI0, hΔS0, hΔF0⟩ := outerDFBudgetOK_ruled hWin hℓ hW (q := q)
  have hxI3 : 3 ≤ outerDFXI ℓ q := by unfold outerDFXI; omega
  have hLay := dynOuterHLay_of_srcNodes (K := K) (decT := decT) (n := n) hWin qc hQR _ hSrc
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPairDef
    (by unfold outerPhaseCostCap; omega) hCost0
  exact dynDFSimPkg_to_natCodecHolesRB_with_outMatch (Δ := outerDFDelta ℓ n q)
    hWin.1 hWin.2 hLaw hPt hI idA idB _ _ hPair hPkg hxI3 hGen
    outerDFQinOf_hQin (fig8_hQMaxFit hWin hℓ hW) htD htS_min htS hLay hWidth
    (outerDF_hDelta_of_caps hΔI0 hΔS0 hΔF0 hC1 hC2 hC3)

theorem dynBCka2_natCodecHolesRB
 [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t
    let qc := ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let Ans : AnsPred J_re := ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (sEnc) Ans (outerDFQinOf Pt ℓ w n)
        E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
        ((advWire ℓ Pt (CkaG Pt) (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (sEnc) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (sEnc) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn qc f J_re BR E_sess EC_re R_re cc Ans
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, hC2, _, _, _, _, _⟩
  exact dynSingle_natCodecHolesRB_of_pkg (ckaWireBij ℓ Pt) hWin hℓ hW hLaw hPtF
    C K idA idB Dh encPt encT decT lam _ _
    (dynSinglePair_B_cka (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q (some (t - 2)) t)
    (dynSinglePair_B_cka (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 2)) t)
    qc (ckaOpCap_queryR hw0 (by decide)) Ans
    (dfPkg_B_cka2 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht)
    (dynBCka_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t)
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW (hC2 t ht).1) (outerDFHCost_B_cka2 hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam t ht)
theorem dynBCka3_natCodecHolesRB
 [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t
    let qc := ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let Ans : AnsPred J_re := ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (sEnc) Ans (outerDFQinOf Pt ℓ w n)
        E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
        ((advWire ℓ Pt (CkaG Pt) (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (sEnc) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (sEnc) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn qc f J_re BR E_sess EC_re R_re cc Ans
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, _, hC3, _, _, _, _⟩
  exact dynSingle_natCodecHolesRB_of_pkg (ckaWireBij ℓ Pt) hWin hℓ hW hLaw hPtF
    C K idA idB Dh encPt encT decT lam _ _
    (dynSinglePair_B_cka (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q (some (t - 3)) t)
    (dynSinglePair_B_cka (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 3)) t)
    qc (ckaOpCap_queryR hw0 (by decide)) Ans
    (dfPkg_B_cka3 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht)
    (dynBCka_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t)
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW (hC3 t ht).1) (outerDFHCost_B_cka3 hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam t ht)
theorem dynBPrng2_natCodecHolesRB
 [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t
    let qc := prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let Ans : AnsPred J_re := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (sEnc) Ans (outerDFQinOf Pt ℓ w n)
        E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
        ((advWire ℓ Pt (PrngG Pt) (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (sEnc) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (sEnc) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn qc f J_re BR E_sess EC_re R_re cc Ans
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, hC2, _, _, _, _, _⟩
  exact dynSingle_natCodecHolesRB_of_pkg (prngWireBij ℓ Pt) hWin hℓ hW hLaw hPtF
    C K idA idB Dh encPt encT decT lam _ _
    (dynSinglePair_B_prng (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q (some (t - 2)) t)
    (dynSinglePair_B_prng (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 2)) t)
    qc (prngOpCap_queryR hw0 (by decide)) Ans
    (dfPkg_B_prng2 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht)
    (dynBPrng_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t)
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW (hC2 t ht).2.1) (outerDFHCost_B_prng2 hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam t ht)
theorem dynBPrng3_natCodecHolesRB
 [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t
    let qc := prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let Ans : AnsPred J_re := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (sEnc) Ans (outerDFQinOf Pt ℓ w n)
        E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
        ((advWire ℓ Pt (PrngG Pt) (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (sEnc) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (sEnc) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn qc f J_re BR E_sess EC_re R_re cc Ans
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, _, hC3, _, _, _, _⟩
  exact dynSingle_natCodecHolesRB_of_pkg (prngWireBij ℓ Pt) hWin hℓ hW hLaw hPtF
    C K idA idB Dh encPt encT decT lam _ _
    (dynSinglePair_B_prng (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q (some (t - 3)) t)
    (dynSinglePair_B_prng (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 3)) t)
    qc (prngOpCap_queryR hw0 (by decide)) Ans
    (dfPkg_B_prng3 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht)
    (dynBPrng_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t)
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW (hC3 t ht).2.1) (outerDFHCost_B_prng3 hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam t ht)
theorem dynBCkaU_natCodecHolesRB
 [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par
    let qc := ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let Ans : AnsPred J_re := ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (sEnc) Ans (outerDFQinOf Pt ℓ w n)
        E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
        ((advWire ℓ Pt (CkaG Pt) (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (sEnc) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (sEnc) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn qc f J_re BR E_sess EC_re R_re cc Ans
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, _, _, hCU, _, _, _⟩
  exact dynSingle_natCodecHolesRB_of_pkg (ckaWireBij ℓ Pt) hWin hℓ hW hLaw hPtF
    C K idA idB Dh encPt encT decT lam _ _
    (dynSinglePair_B_cka_u (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q tL par)
    (dynSinglePair_B_cka_u (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par)
    qc (ckaOpCap_queryR hw0 (by decide)) Ans
    (B_cka_u_pkg_ruled hWin hℓ hq32 hW hLaw hPtLe C K idA idB Dh encPt encT decT lam tL htL par)
    (dynBCkaU_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q tL par)
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW (hCU tL htL par).1) (outerDFHCost_B_cka_u hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam tL htL par)
theorem dynBPrngU_natCodecHolesRB
 [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
 (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t
    let qc := prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let Ans : AnsPred J_re := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (sEnc) Ans (outerDFQinOf Pt ℓ w n)
        E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
        ((advWire ℓ Pt (PrngG Pt) (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (sEnc) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (sEnc) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn qc f J_re BR E_sess EC_re R_re cc Ans
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, _, _, _, hCU, _, _, _⟩
  exact dynSingle_natCodecHolesRB_of_pkg (prngWireBij ℓ Pt) hWin hℓ hW hLaw hPtF
    C K idA idB Dh encPt encT decT lam _ _
    (dynSinglePair_B_prng_u (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q tL par t)
    (dynSinglePair_B_prng_u (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par t)
    qc (prngOpCap_queryR hw0 (by decide)) Ans
    (dfPkg_B_prng_u hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL par t ht)
    (dynBPrngU_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q tL par t)
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW ((hCU tL htL par).2 t ht).1) (outerDFHCost_B_prng_u hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam tL htL par t ht)
end AutoVars

section SimHolesAndMapsCongr

private theorem sessAnsPred_opCap_prim {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (capOp : SessOp → ℕ)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g' : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (x' : _) (y : _) (o : SessOp)
    (ho : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := I) g' = some o)
    (hy : sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI (capOp o) g' x' y) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI capOp A_chal g' x' y := by
  rcases g' with g₁ | (g₂ | _)
  · dsimp only [sessAnsPred_opCap]; rw [ho]; exact hy
  · rcases g₂ with ⟨s, h⟩
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · injection ho with hEq; subst hEq; exact hy
  · cases ho

/-! ### Closed End-to-End `AdvEq` RAM Congruence & `dslMaps` Agreement on `dynSessionMapsAt` -/


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {qep : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt]

local notation "sEnc" => aEnc ℓ Pt

private theorem dynSingle_congr_and_agree_of_nat [Inhabited Pt]
 {qOut : ℕ}
 {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
 [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t : ιW, Inhabited (W t)]
 {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
 (hFwd : ∀ u : ℕ, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
 (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
 (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT 0 I))
 (R_def R_cl : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0) (withAtomicSmp I)
 (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
 {chalA : ∀ g : I.Tag, (I.dom g).denote → (I.cod g).denote → Prop}
 (hChal : ∀ (_ : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512) (g₀ : I.Tag)
 (x : (I.dom g₀).denote) (y : W.Range (hI.toQ g₀ x)),
 sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
 (decT := decT) (lam := 0)
 hI (sessOpAnsCap ℓ) chalA (.inr (.inr g₀)) x (hI.ansBack g₀ x y))
 (hNatEx : let hw0 := pos_of_ramWordWindow hWin
 let rDyn := dynFig8SingleRed R_def
 let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT 0 I w hw0
 let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT 0 I) f
 let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT 0 I w hw0 hI
 let Ans : AnsPred J_re := sessAnsPred_opCap hI (sessOpAnsCap ℓ) chalA
 ∃ Reach_dyn : ℕ → rDyn.σ.denote → Prop,
 @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
 BR.domCodec BR.pairCodec
 35 w RAMMacros.none (sEnc) Ans (outerDFQinOf Pt ℓ w n)
 (sessPureExtCode ℓ Pt C K Dh encPt encT decT 0 w)
 (reSampEC f (sessBaseExtCodeC w hw0 qc))
 (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT 0 I (fig8ToSessOps K decT rDyn)))
 (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
 (outerFB ℓ n) (outerHB ℓ n) outerDst
 (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
 ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
 Reach_dyn ((idA, idB), ()) q)
 (hPair : DynSinglePair idA idB R_def R_cl)
 (hEval : ∀ Z : Fig8AdvDF Pt ℓ,
 (dynFig8SingleRed R_def).eval (fun _ => Z) ((idA, idB), ()) = R_cl.eval (fun _ => Z) ())
 (hWOp : (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
 (sessTblL ℓ Pt W C K Dh encPt encT decT 0) (ptStbl ℓ Pt W I)
 (fig8ToSessOps K decT (dynFig8SingleRed R_def))).totalQueries
 (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
 (sessTblL ℓ Pt W C K Dh encPt encT decT 0) (ptStbl ℓ Pt W I))
 (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1))
 (hQOut : ∀ Z : Fig8AdvDF Pt ℓ, IsQueryBoundP Z (fun qy => qy.isRight = true) q →
 IsQueryBoundP (R_cl.eval (fun _ => Z) ()) (fun qy => qy.isRight = true) qOut)
 (hFit : DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q R_cl) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let rDyn := dynFig8SingleRed R_def
    let pRed := mkDynOuterDFRedParams C K Dh encPt encT decT 0 I w hw0 n q qc rDyn
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfDF := sharedWF_df Pt ℓ w n q
    let runM := fun A => runAdv P_args W (gameOf (Fig8DFG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
      w q qOut (ratchetCostBudgetN q (qep + 1)) (compileFig8Adv w pRed rDyn) (fun _ => A) ((idA, idB), ())
    (∀ {X X'}, Kc.df X' → AdvEqW wfDF X X' → AdvEq (runM X) (runM X')) ∧
    (∀ X, Kc.df X → AdvEq (runM X) (R_cl.eval (fun _ => X) ())) := by
  intro hw0 P_args rDyn pRed Kc wfDF runM
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT 0 I w hw0 hI
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  obtain ⟨Reach_dyn, hNat⟩ := hNatEx
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  have hprc : pRed.rc = nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT 0 w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT 0 I w hw0) (sessBaseExtCodeC w hw0 qc))
      (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT 0 I w hw0)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT 0 I (fig8ToSessOps K decT rDyn)))
      (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF := by
    dsimp only [pRed, mkDynOuterDFRedParams, mkSessRedParams]
    exact (nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm
  have hSim : DynSessAdvSimHolesAt (fun _ _ => True) hI (gameOf (Fig8DFG Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q Kc.df pRed (fig8ToSessOps K decT rDyn) :=
    dynSessAdvSimHolesAt_of_redHolesRB_opCap hI (gameOf (Fig8DFG Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2
      Kc.df pRed rfl (fig8ToSessOps K decT rDyn)
      (sessAnsPred_opCap hI (sessOpAnsCap ℓ) chalA) (outerDFQinOf Pt ℓ w n)
      (fun k snap s => InvN w (sEnc) (outerHB ℓ n) (outerDFDelta ℓ n q) q rDyn.σ k snap s)
      Reach_dyn
      (by dsimp only [pRed, mkDynOuterDFRedParams, mkSessRedParams] at hprc ⊢; rw [hprc]; exact hRB)
      (sessAnsPred_opCap_prim hI (sessOpAnsCap ℓ) _) hPtLe
      (fun g₀ x' => hChal hPtLe g₀ x' default) (fun g₀ x' y _ => hChal hPtLe g₀ x' y) outerDFClass_hAdv
  have hAGDF : ∀ Z, Kc.df Z → AllGameQueries (dfQueryFit Pt ℓ n) Z :=
    fun _ hZ => allGameQueries_dfQueryFit_of_sessionClassesAbs hZ
  refine ⟨fun {X X'} hX' hXX' => advEqW_true_iff.mp
      (compileDynFig8Adv_congrW_at (rIn := dynInTy .unit) hI hFwd (gameOf (Fig8DFG Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut
        (ratchetCostBudgetN q (qep + 1)) Kc.df pRed rDyn R_cl hEval
        hPair.echoEval hWOp hSim hQOut (dfQueryFit Pt ℓ n) hAGDF hFit hX' hXX'),
    fun X hX => advEqW_true_iff.mp
      (compileDynFig8Adv_runAdv_wOpSamp (rIn := dynInTy .unit) hI hFwd (gameOf (Fig8DFG Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut
        (ratchetCostBudgetN q (qep + 1)) Kc.df pRed rDyn R_cl hEval
        hWOp hSim X hX (hQOut X (outerDFClass_hAdv X hX).1))⟩

theorem dynSessionMapsAt_outerDF_single_congr_and_agree [Inhabited Pt]
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) :
    let wf := dynCanonicalWFits Pt ℓ w n C qep q
    let Kc := sessionClassesAbs Pt ℓ w n q
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
        AdvEq (M.B_cka (some (t - 2)) t X) (M.B_cka (some (t - 2)) t X')) ∧
      (∀ X, Kc.df X → AdvEq (M.B_cka (some (t - 2)) t X) (M_cl.B_cka (some (t - 2)) t X))) ∧
    (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
        AdvEq (M.B_prng (some (t - 2)) t X) (M.B_prng (some (t - 2)) t X')) ∧
      (∀ X, Kc.df X → AdvEq (M.B_prng (some (t - 2)) t X) (M_cl.B_prng (some (t - 2)) t X))) ∧
    (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
        AdvEq (M.B_cka (some (t - 3)) t X) (M.B_cka (some (t - 3)) t X')) ∧
      (∀ X, Kc.df X → AdvEq (M.B_cka (some (t - 3)) t X) (M_cl.B_cka (some (t - 3)) t X))) ∧
    (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
        AdvEq (M.B_prng (some (t - 3)) t X) (M.B_prng (some (t - 3)) t X')) ∧
      (∀ X, Kc.df X → AdvEq (M.B_prng (some (t - 3)) t X) (M_cl.B_prng (some (t - 3)) t X))) ∧
    (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
        AdvEq (M.B_cka_u tL par X) (M.B_cka_u tL par X')) ∧
      (∀ X, Kc.df X → AdvEq (M.B_cka_u tL par X) (M_cl.B_cka_u tL par X))) ∧
    (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' → AdvEq (M.B_prng_u tL par t X) (M.B_prng_u tL par t X')) ∧
        (∀ X, Kc.df X → AdvEq (M.B_prng_u tL par t X) (M_cl.B_prng_u tL par t X))) :=
by
  have hBId := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
  have hQOut := outerDFQOutBounds_of_bounded 0 qep q hBId
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun tL htL par => ?_, fun tL htL par t ht => ?_⟩
  · obtain ⟨Rd, hNat, _, _, _, _, _⟩ := dynBCka2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht
    exact dynSingle_congr_and_agree_of_nat (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) hWin hPtF C K idA idB Dh encPt encT decT _ _ _
      (fun hPtLe g₀ x y => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x y) ⟨Rd, hNat⟩
      (dynSinglePair_B_cka C K idA idB Dh encPt encT decT 0 qep q (some (t - 2)) t)
      (fun Z => dynBCka_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (some (t - 2)) t (fun _ => Z))
      (dynBCka2_wOpSamp_le C K Dh encPt encT decT 0 t ht)
      (fun Z hZ => by have h0 := hQOut.B_cka2 t ht Z (df0_of_isQueryBoundP hZ); rwa [fig8ToSessOps_eval] at h0)
      (v1SessionRedsHaltedClamped_B_cka_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 (some (t - 2)) t)
  · obtain ⟨Rd, hNat, _, _, _, _, _⟩ := dynBPrng2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht
    exact dynSingle_congr_and_agree_of_nat (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) hWin hPtF C K idA idB Dh encPt encT decT _ _ _
      (fun _ g₀ x y => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x y) ⟨Rd, hNat⟩
      (dynSinglePair_B_prng C K idA idB Dh encPt encT decT 0 qep q (some (t - 2)) t)
      (fun Z => dynBPrng_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (some (t - 2)) t (fun _ => Z))
      (dynBPrng2_wOpSamp_le C K Dh encPt encT decT 0 t ht)
      (fun Z hZ => by have h0 := hQOut.B_prng2 t ht Z (df0_of_isQueryBoundP hZ); rwa [fig8ToSessOps_eval] at h0)
      (v1SessionRedsHaltedClamped_B_prng_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 (some (t - 2)) t)
  · obtain ⟨Rd, hNat, _, _, _, _, _⟩ := dynBCka3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht
    exact dynSingle_congr_and_agree_of_nat (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) hWin hPtF C K idA idB Dh encPt encT decT _ _ _
      (fun hPtLe g₀ x y => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x y) ⟨Rd, hNat⟩
      (dynSinglePair_B_cka C K idA idB Dh encPt encT decT 0 qep q (some (t - 3)) t)
      (fun Z => dynBCka_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (some (t - 3)) t (fun _ => Z))
      (dynBCka3_wOpSamp_le C K Dh encPt encT decT 0 t ht)
      (fun Z hZ => by have h0 := hQOut.B_cka3 t ht Z (df0_of_isQueryBoundP hZ); rwa [fig8ToSessOps_eval] at h0)
      (v1SessionRedsHaltedClamped_B_cka_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 (some (t - 3)) t)
  · obtain ⟨Rd, hNat, _, _, _, _, _⟩ := dynBPrng3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht
    exact dynSingle_congr_and_agree_of_nat (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) hWin hPtF C K idA idB Dh encPt encT decT _ _ _
      (fun _ g₀ x y => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x y) ⟨Rd, hNat⟩
      (dynSinglePair_B_prng C K idA idB Dh encPt encT decT 0 qep q (some (t - 3)) t)
      (fun Z => dynBPrng_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (some (t - 3)) t (fun _ => Z))
      (dynBPrng3_wOpSamp_le C K Dh encPt encT decT 0 t ht)
      (fun Z hZ => by have h0 := hQOut.B_prng3 t ht Z (df0_of_isQueryBoundP hZ); rwa [fig8ToSessOps_eval] at h0)
      (v1SessionRedsHaltedClamped_B_prng_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 (some (t - 3)) t)
  · obtain ⟨Rd, hNat, _, _, _, _, _⟩ := dynBCkaU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 tL htL par
    exact dynSingle_congr_and_agree_of_nat (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) hWin hPtF C K idA idB Dh encPt encT decT _ _ _
      (fun hPtLe g₀ x y => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x y) ⟨Rd, hNat⟩
      (dynSinglePair_B_cka_u C K idA idB Dh encPt encT decT 0 qep q tL par)
      (fun Z => dynBCkaU_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL par (fun _ => Z))
      (dynBCkaU_wOpSamp_le C K Dh encPt encT decT 0 tL htL par)
      (fun Z hZ => by have h0 := hQOut.B_cka_u tL htL par Z (df0_of_isQueryBoundP hZ); rwa [fig8ToSessOps_eval] at h0)
      (v1SessionRedsHaltedClamped_B_cka_u_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 tL par)
  · obtain ⟨Rd, hNat, _, _, _, _, _⟩ := dynBPrngU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 tL htL par t ht
    exact dynSingle_congr_and_agree_of_nat (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) hWin hPtF C K idA idB Dh encPt encT decT _ _ _
      (fun _ g₀ x y => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x y) ⟨Rd, hNat⟩
      (dynSinglePair_B_prng_u C K idA idB Dh encPt encT decT 0 qep q tL par t)
      (fun Z => dynBPrngU_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL par t (fun _ => Z))
      (dynBPrngU_wOpSamp_le C K Dh encPt encT decT 0 tL htL par t ht)
      (fun Z hZ => by have h0 := hQOut.B_prng_u tL htL par t ht Z (df0_of_isQueryBoundP hZ); rwa [fig8ToSessOps_eval] at h0)
      (v1SessionRedsHaltedClamped_B_prng_u_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 tL par t)

end AutoVars

end SimHolesAndMapsCongr

end Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles
