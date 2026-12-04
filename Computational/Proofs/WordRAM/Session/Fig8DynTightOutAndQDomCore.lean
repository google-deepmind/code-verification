/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs  -- proof-setup: allow-public-import DynFig8TightExtra, sessFig8QPred, and dynFig8* reductions appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import fig8CertAns, ckaCertAns, prngCertAns, admissibleLastLeakGuesses, and healEpoch appear in exported signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.SM.RedCKA
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase
import Computational.Proofs.WordRAM.Session.ChallSimAdapters
import Computational.Proofs.WordRAM.Session.ChallSimHandlers
import Computational.Proofs.WordRAM.Session.ChallSimPosts
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka
import Computational.Proofs.WordRAM.Session.Fig8SimPrngHooks
import Computational.Proofs.WordRAM.Session.Fig8SimPrngOps
import Computational.Proofs.WordRAM.Session.Fig8SimPrngPriv
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.KitLiftRe
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.RedFSAuthInst
import Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# Dynamic `Fig8` Tight Output & Query-Domain Proofs for `#40–#46` (`Session/Fig8DynTightOutAndQDomCore`)

Proves `DynFig8TightExtra` for the 7 non-FS Figure 8 dynamic reductions:
- `#40` `dynChallSim_tightExtra`
- `#41` `dynPrivRedB_tightExtra`
- `#42` `dynRedCKAAuth_tightExtra_uncond` & `dynRedCKAAuth_tightExtra`
- `#43` `dynRedCKAPriv_tightExtra_uncond` & `dynRedCKAPriv_tightExtra`
- `#44` `dynRedCKAPrivU_tightExtra_uncond` & `dynRedCKAPrivU_tightExtra`
- `#45` `dynRedPRNGAuth_tightExtra_uncond` & `dynRedPRNGAuth_tightExtra`
- `#46` `dynRedPRNGPriv_tightExtra_uncond` & `dynRedPRNGPriv_tightExtra`

Also exports named Regime A (`w = 64, ℓ = 64, n = 2 ^ 20, q = 100, qep = 105`),
Regime A max-`ℓ` (`w = 64, ℓ = 999999, n = 2 ^ 20, q = 100, qep = 105`), and
Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 5`)
simultaneous hypothesis satisfiability witnesses.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaHdrCtTy ckaIface ckaOps ckaSMCodec ckaSMQ ckaSMR
  ckaSchemeOps ckaSig)
open CryptoGames.CKA.DDH (State)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.PRFPRNG (prngIface prngSMCodec)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (SMSamp SMOp admissibleLastLeakGuesses boolEq challSimProg isSomeE leN mAcceptE
  mAfterCorrE mB mChallContainsE mEpMgmtE mEpoch mIdx mInTransitE mMk mRecordE mSafeChE maxN
  mirrorTy orE otherE pGet pSet partyEnc posEpoch posIdx posTy privRedBProg recPos sendsInE smCodec
  smIface validGuessE)
open CryptoGames.SM.Construction (Header Mode abortedPartiesE bucketAuthCfgEC ckaBucketEsTy
  ckaCommitC ckaEsTy ckaFsRecvC ckaFsSendC ckaHsTy ckaRevealC ckaStartRecvAnsE
  ckaStartRecvBucketAnsE ckaStartRecvC ckaStartRecvUAnsE ckaUEsTy ckaUHsTy ckaVpTy healEpoch
  hooksCKABucketC hooksCKAC hooksCKAUC hooksPRNGC initCKAEStateC redCKAAuthBucketProg redCKAPrivProg
  redCKAPrivUProg redPRNGPrivProg)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cAcceptE cAfterCorrE cAuthOKE cChallContainsE
  cCompDeleteE cCompInsertE cCorrAllowedE cDeleteE cEpMgmtE cGsB cGsChall cGsComp cGsCorrs cGsEpoch
  cGsIdx cGsInitE cGsLeaks cGsMaxAcc cGsMk cGsSetStP cGsSetWin cGsSt cGsTL cGsTrans cGsTy cGsWin
  cInTransitE cLeakE cMustBeCorrectE cRecMsg cRecPos cRecTy cRecordE cSafeChE cSafeInjE cTrivialE
  challEC commitEC corrDoomE corrEC deliverEC esAbort esG esH esMk esSetAbort esSetG esSetH esTy
  implEC injectEC leakDoomE mkPartiesE modeCfgEC optNatLit privOutC realPartyE transmitEC vRecvC
  vRecvStep1C vSendC vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpSetΓ vpTblTy vpTcur vpTcurNat
  vpTy vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (CkaG Fig8G PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp AtomicSymOp B BV128 BV256 CKATag Comp CostedReduction Env Expr
  GameCodec IdKey Iface Ops PRNGTag PlainT PtT SMTag Sig Ty U32 Var anyML atomicFig8Ops
  atomicPureOps atomicSessionOps atomicSig boolToParty ckaStOfV ckaStT ckaTargetIface
  consumeFirstML fig8CtOfV fig8CtT fig8CtV fig8HdrT fig8SmCodec fig8SmIface fig8StOfV fig8StT
  findML foldML fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT iterM lctOfV lctT lctV liftRen lpubOfV
  lpubT lpubV mapML partyToBool prngTargetIface smRrDec smRrT wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomCore

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (
  hooksPRNGBucketAuthC hooksPRNGBucketAuthForgedHdrC hooksPRNGBucketAuthMainC
  initPRNGBucketAuthEStateC isHonestHdrPRNGBucketE lookupPRNGBucketAuthFC pbaHsCache
  pbaHsCorrRoot pbaHsEmptyE pbaHsSetCache pbaHsSetCorrRoot
  postLeakBucketE prngBucketAuthCommitC prngBucketAuthEsTy prngBucketAuthForgedHdrRevealC
  prngBucketAuthFsRecvC prngBucketAuthFsSendC prngBucketAuthHsTy prngBucketAuthMainStartRecvC
  prngBucketAuthRevealC prngBucketAuthStage2RedEsTy
  prngBucketAuthStartRecvC prngBucketAuthStartSendC redPRNGAuthBucketHybridProg resolveCorrRootE
  rootPRNGBucketAuthHybridC)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux
  boolToParty_partyToBool chainGenExpr ckaInitAExpr ckaInitBExpr ckaRecvExpr ckaSendExpr
  defaultEExpr eqEExpr eqMExpr eqPtExpr fig8CtOfV_fig8CtV fsInitRecvExpr fsInitSendExpr fsRecvExpr
  fsSendExpr lPubOfExpr lPubOfExpr_eval lamIExpr lctOfV_lctV lpubOfV_lpubV opPtEncPk opPure
  opPure_eval opSym partyToBool_eq_partyEnc pkLitExpr prngInitExpr prngUpExpr smBlankExpr
  unitsPowExpr)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux dummyRed guardRed mapCtx
  mapTy mapVarAux toVal)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle callAdaptR
  callAdaptR_eval callPureMacroAux compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro ckaPureAuxBundle ckaToFig8Adapters
  compileCkaAtomic compilePrngAtomic compileSmAtomic fSortCKA fSortSM fig8AdaptQ fig8AdaptR
  fig8CkaOpsShallow fig8RedsInst fig8SmOpsShallow fig8SplitIn fig8SrcQT fig8SrcRT prngPureAuxBundle
  smOpMacro smPureAuxBundle smSampMacro smToFig8Adapters toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8AdaptQ_eval_sm)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_option_none_len
  encode_option_some_len encode_plain_len encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff wireQDom_mono
  wireQDom_true)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_liftE)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le encode_fsRecvStOfV_len_le encode_fsSendStOfV_len_eq encode_lctOfV_len_eq encode_nat_len_le_of_lt_pow encode_optRecv_list_len_eq encode_opt_pt_len_le fig8SmRTSer_bits_arm2_some_eq)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase (GPost GPostFlip
  envGet_succ envGet_succ_eq_tl envGet_zero envGet_zero_eq_hd envHd_cons envTl_cons
  expr_eval_ite expr_eval_letE ptLen_of_hPtF sub_succ_add_one_eq_sub sub_succ_lt_self)
open Computational.Proofs.WordRAM.Session.ChallSimAdapters (smSrcRed)
open Computational.Proofs.WordRAM.Session.ChallSimHandlers (SmSQ SmSR SmSrcIface)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8ChallSim dynFig8PrivRedB
  dynFig8RedCKAAuth dynFig8RedCKAPriv dynFig8RedCKAPrivU dynFig8RedPRNGAuth dynFig8RedPRNGPriv)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (dynSinglePair_challSim
  dynSinglePair_privRedB)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal adaptRVal ckaCompilePureAuxRed_handle_sessOK ckaCompilePureAuxRed_init_sessOK fig8AdaptQ_eval_eq fig8AdaptR_eval_eq)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (CPS CRR CSMR EsInv vrCostSum
  vrCostSum_step_none vrCostSum_tset_le vrCostSum_tset_succ_zero vrCostSum_zero_none
  vrCostSum_zero_tset0)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (Fig8CkaSig compilePureAuxExpr_hasNoOps
  exprHasNoOps fits_small_of_hw64 liftQFree_of_hasNoOps)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs (DynFig8TightExtra GsuppQDom
  IdFig8TightExtra dynSinglePair_redCKAAuth dynSinglePair_redCKAPriv dynSinglePair_redCKAPrivU
  dynSinglePair_redPRNGAuth dynSinglePair_redPRNGPriv fig8AnsCap_of_match_arm2
  fig8SmRTSer_inl_none_le_ansCap fig8SmRTSer_inr_inl_none_le_ansCap
  fig8SmRTSer_inr_inr_none_le_ansCap fig8TightArm0_of_valFitsW fig8TightArm1_of_valFitsW
  fig8TightArm2_of_valFitsW sessChalQDomWhere sessFig8QPred sessFig8QPred_cr
  wireQDom_anyML wireQDom_cka_uncond wireQDom_consumeFirstML wireQDom_findML wireQDom_mapML
  wireQDom_prng_uncond wireQDom_query wireQDom_sample)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_caseOpt_of_qFree
  liftReC_caseSum_of_qFree liftReC_ite_of_qFree liftReC_query_of_qFree liftReC_ret_of_qFree
  liftReC_sample_bool_of_qFree liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmRTSer
  fig8SmRTSer_bits_arm0 fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (clamped_fig8_cases)
open Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK (liftReC_eq_kitLiftC liftReE_eq_kitLiftE)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (ckaCertAns prngCertAns)
open Computational.Proofs.WordRAM.Session.Fig8SimPrngHooks (healEpoch_le_of_admissible
  opt_tL_le_of_admissible prngCtOK prngHsOK prngMB prngPsOK)
open Computational.Proofs.WordRAM.Session.Fig8SimPrngOps (fig8QinOf_valFitsW
  fig8SplitIn_sessOK_prngQC fits_prngBmax_head prngBmax prngBmax_eq prngMCap prngMOutCap prngRawCap
  prngRrMsgOK prngRsvCost prngRsvOK prngSsvOK q_le_prngBmax sessOK_withValFitsW)
open Computational.Proofs.WordRAM.Session.Fig8SimPrngPriv (prngHandleOutOK
  prng_adaptR_match_and_outBound redPRNGPriv_coreHandle_sessOK redPRNGPriv_coreInit_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8SimResidualInst (fig8CertAns)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8OfQ fig8SmWireBij fig8ToQ
  prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReC_renameM liftReE
  liftReE_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8EqualPubChall fig8QueryFit
  sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (PrimAnsOk)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primAnsOk_cka_opCap
  primAnsOk_prng_opCap sessOpByteCap sessOpByteCap_eq)
open Computational.Proofs.WordRAM.Session.RedFSAuthInst (redFSAuth_regimeA_maxℓ_hW)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst (redFSAuth_regimeA_hW
  redFSAuth_regimeB_hW)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap sessOpAnsCap)

attribute [local irreducible] sessReSampFn

local macro "GPostRe " a:term:arg p:term:arg cm:term:arg post:term:arg : term =>
  `(GPostFlip $cm $a $p $post)

/-! ## §1. Core-Specific `GPost` / `Csmr` Bridges & Tight Arm Helpers -/

section Helpers

private abbrev QBase_ite :=
  @Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase.IdFig8TightExtra.ite

private abbrev ckaGenBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {O₁ : Ops (Fig8CkaSig ℓ Pt)} {ιW : Type} {W : OracleSpec ιW}
    {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (opMacro : (o : O₁.Op) →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey]
        (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.cod g))) :
    PureAuxBundle (Fig8CkaSig ℓ Pt) (atomicSig ℓ Pt) O₁
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) (.prod IdKey IdKey) :=
  ⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩

section CompilePureAuxRedCka

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {O₁ : Ops (Fig8CkaSig ℓ Pt)} {ιW : Type} {W : OracleSpec ιW}
  {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

private theorem GPost.compilePureAuxRed_init_cka
    (idOf : Party → IdentityKey)
    (opMacro : (o : O₁.Op) →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey]
        (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.cod g)))
    (R : CostedReduction O₁ I₁ (Fig8G Pt ℓ)
      (ckaSMCodec (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    {Qc : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote → Prop}
    (hcore : GPostRe A (fun _ => True)
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp
          (ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) (I := I)
            opMacro sampMacro queryMacro)
          R.init))
      (fun _ (y : Unit × (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote) => Qc y.2)) :
    GPostRe A (fun _ => True)
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxRed
          (ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) (I := I)
            opMacro sampMacro queryMacro)
          (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).init)
      (fun _ (v : (Ty.unit.prod ((compilePureAuxRed
          (ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) (I := I)
            opMacro sampMacro queryMacro)
          (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)).denote) =>
        Qc v.2.1) := by
  let MB := ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) (I := I) opMacro sampMacro queryMacro
  dsimp only [compilePureAuxRed, ckaGenBundle, ckaToFig8Adapters, Comp.wkTop2]
  refine GPost.liftReC_bind GPost.trivial (GPost.liftReC_bind GPost.trivial
    (GPost.liftReC_bind GPost.trivial (GPost.liftReC_bind
      (Qa := fun _ (y : (Ty.unit.prod (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ)).denote) => Qc y.2)
      ?_ (GPost.liftReC_ret_qFree rfl fun ρ' h => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h.2))))
  rw [liftReC_renameM C K Dh encPt encT decT lam I hw0 _ (compilePureAuxComp MB R.init)]
  exact GPost.renameM _ (fun ρ' => .cons (envHd ρ') (.cons (envHd (envTl ρ')) .nil))
    (fun ρ' _ v => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; rcases v with _ | (_ | v) <;> first | rfl | nomatch v)
    hcore (fun _ _ => True.intro) (fun _ _ _ h => h)

private theorem GPost.compilePureAuxRed_handle_cka
    (idOf : Party → IdentityKey)
    (opMacro : (o : O₁.Op) →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey]
        (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.cod g)))
    (R : CostedReduction O₁ I₁ (Fig8G Pt ℓ)
      (ckaSMCodec (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    {Pst : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote → Prop}
    (qenc : ((fig8SmCodec ℓ Pt).Q).denote)
    {Qc : (fig8SrcRT ℓ Pt).denote → (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote → Prop}
    {Qout : (((fig8SmCodec ℓ Pt).R).prod
      ((compilePureAuxRed
        (ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) (I := I)
          opMacro sampMacro queryMacro)
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)).denote → Prop}
    (hcore : GPostRe A
      (fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQVal qenc)
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp
          (ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) (I := I)
            opMacro sampMacro queryMacro)
          R.handle))
      (fun _ (y : ((fig8SrcRT ℓ Pt).prod
          (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ)).denote) => Qc y.1 y.2))
    (hpost : ∀ r s' aux, Qc r s' → Qout (adaptRVal r qenc, (s', aux))) :
    GPostRe A
      (fun ρ : Env
          [(compilePureAuxRed
              (ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (C := C) (Dh := Dh)
                (encPt := encPt) (encT := encT) (lam := lam) (I := I)
                opMacro sampMacro queryMacro)
              (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ,
            (fig8SmCodec ℓ Pt).Q] =>
        Pst (envHd ρ).1 ∧ envHd (envTl ρ) = qenc)
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxRed
          (ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) (I := I)
            opMacro sampMacro queryMacro)
          (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).handle)
      (fun _ v => Qout v) := by
  let MB := ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) (I := I) opMacro sampMacro queryMacro
  dsimp only [compilePureAuxRed, ckaGenBundle, ckaToFig8Adapters, Comp.wkTop3] at Qout hpost ⊢
  refine GPost.liftReC_bind GPost.trivial
    (GPost.liftReC_bind (Qa := fun _ q1 => q1 = adaptQVal qenc)
      (GPost.liftReC_ret_qFree rfl fun ρ' hp' => by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨qv, _⟩⟩⟩
        have hqv : qv = qenc := hp'.1.2
        change (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons qv .nil) = adaptQVal qenc
        rw [hqv]; exact fig8AdaptQ_eval_eq C Dh encPt encT lam qenc)
      (GPost.liftReC_bind
        (GPost.liftReC_ret_qFree (e := .fst (.var (.succ (.succ .zero)))) rfl
          (Post := fun (ρ'' : Env [_, _, .prod (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ)
            (.prod IdKey IdKey), _]) s0 => s0 = (envHd (envTl (envTl ρ''))).1)
          fun ρ'' _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rfl)
        (GPost.liftReC_bind
          (Qa := fun _ (y : ((fig8SrcRT ℓ Pt).prod (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ)).denote) => Qc y.1 y.2)
          ?_ (GPost.liftReC_ret_qFree rfl fun ρ4 h => ?_))))
  · rw [liftReC_renameM C K Dh encPt encT decT lam I hw0 _ (compilePureAuxComp MB R.handle)]
    exact GPost.renameM _ (fun ρ3 => .cons (envHd ρ3) (.cons (envHd (envTl ρ3)) (.cons (envHd (envTl (envTl ρ3))) .nil)))
      (fun ρ3 _ v => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; rcases v with _ | (_ | (_ | v)) <;> first | rfl | nomatch v)
      hcore (fun ρ3 h => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; rcases h with ⟨⟨⟨⟨hpst, _⟩, _⟩, hq1⟩, hs0⟩; exact ⟨hs0 ▸ hpst, hq1⟩)
      (fun _ _ _ h => h)
  · rcases ρ4 with _ | ⟨⟨r, s'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨aux, _ | ⟨_, _ | ⟨qv, _ | _⟩⟩⟩⟩⟩⟩
    rcases h with ⟨⟨⟨⟨⟨_, hqv⟩, _⟩, _⟩, _⟩, hqc⟩
    have hqv' : qv = qenc := hqv
    dsimp only [Expr.eval, envGet_zero, envGet_succ]; rw [callAdaptR_eval, hqv', fig8AdaptR_eval_eq]
    exact hpost r s' aux hqc

end CompilePureAuxRedCka

/-! ### Tight Arm-1 Rejected / Masking & Arm-2 `50k` Bridges -/

private theorem fig8SmRTSer_arm1_rejected_le_ansCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] (w q n : ℕ) (t : (Fig8G Pt ℓ).Domain) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inl ()))))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8SmRTSer_bits_arm1]
  have hrej : (BitCodec.encode (Option.map (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
      fun (pv, m) => (lpubOfV pv, m)) (some (.inl ())))).length = 2 := rfl
  have := Fig8DynTightOutAndQDomDefs.fig8AnsCap_ge_pow25 ℓ q n (fig8OfQ ℓ Pt t).1; rw [hrej]; omega

private theorem fig8SmRTSer_arm1_mask_le_opt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w t' i' : ℕ) (c : Bool)
    (m : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × (PlainT (ℓ := ℓ) (Pt := Pt)).denote)) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr (t', i', if c then none else m)))))).length ≤
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr (t', i', m)))))).length := by
  cases c; · exact le_rfl
  · simp only [↓reduceIte]; cases m with
    | none => exact le_rfl
    | some mp =>
        rw [fig8SmRTSer_bits_arm1, fig8SmRTSer_bits_arm1]
        change (true :: true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ [false]))).length ≤
          (true :: true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ (true :: BitCodec.encode (lpubOfV mp.1, mp.2))))).length
        simp only [List.length_cons, List.length_append, List.length_nil]; omega

private theorem fig8TightArm2_of_vrCostSum_50k {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {t : (Fig8G Pt ℓ).Domain} {st : CPS ℓ Pt}
    (hm : Fig8RMatch t (.inr (.inr (some st))))
    (hvf : ValFitsW w (aEnc ℓ Pt)
      (.prod .bool (.prod (.base .bv256) (.prod (.opt (fsSendStT (ℓ := ℓ) (Pt := Pt)))
        (.prod (.tbl (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))))
          (.prod (ckaStT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt (.base .pt)) .nat)))))) st)
    (htc : st.2.2.2.2.2.2 ≤ q)
    (hsk : vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
      st.2.2.2.2.2.2 st.2.2.2.1 ≤ (q + 2) * 50000) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some st)))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8AnsCap_of_match_arm2 hm]
  change Bool × BitVec 256 × Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
    (ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) × (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ at st
  rcases st with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
  dsimp only [ValFitsW] at hvf
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have htcFit : Fits w tc := hvf.2.2.2.2.2.2
  have htcBits := encode_nat_len_le_of_lt_pow (lt_of_lt_of_le htcFit hpow)
  have hvsLen : (BitCodec.encode (vs?.map fsSendStOfV)).length ≤ 645 := by
    cases vs? with
    | none => rw [Option.map_none, encode_option_none_len]; omega
    | some ss =>
        rcases ss with ⟨ck, idx⟩
        have : (BitCodec.encode idx).length ≤ 2 * 192 + 4 :=
          encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hvf.2.2.1.2 hpow)
        rw [Option.map_some, encode_option_some_len, encode_fsSendStOfV_len_eq]; omega
  have hvrLen : (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map (Option.map fsRecvStOfV))).length ≤
      1 + 647 * (tc + 1) + 645 * vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) tc vrTbl := by
    rw [encode_optRecv_list_len_eq]
    have haux : ∀ ks : List ℕ, (∀ j ∈ ks, j ≤ tc) →
        (((ks.map vrTbl).map (Option.map fsRecvStOfV)).map fun o => 1 + (BitCodec.encode o).length).sum ≤
          647 * ks.length + 645 * (ks.map fun e => match vrTbl e with | none => 0 | some r => r.2.2.length).sum := by
      intro ks hks; induction ks with
      | nil => simp
      | cons j tl ih =>
          have htl := ih fun x hx => hks x (List.mem_cons_of_mem _ hx)
          have hjVf : ValFitsW w (aEnc ℓ Pt) (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) (vrTbl j) :=
            hvf.2.2.2.1 j (lt_of_le_of_lt (hks j List.mem_cons_self) htcFit)
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          cases hget : vrTbl j with
          | none => simp only [Option.map_none]; rw [encode_option_none_len]; omega
          | some rs =>
              rcases rs with ⟨rck, ri, sk⟩; rw [hget] at hjVf
              have := encode_fsRecvStOfV_len_le (ℓ := ℓ) (Pt := Pt) rck ri sk
                (lt_of_lt_of_le hjVf.2.1 hpow) (fun e he => lt_of_lt_of_le (hjVf.2.2.2 e he).1 hpow)
              simp only [Option.map_some]; rw [encode_option_some_len]; omega
    have h := haux (List.range (tc + 1)) fun j hj => by rw [List.mem_range] at hj; omega
    have hvceq : ((List.range (tc + 1)).map fun e => match vrTbl e with | none => 0 | some r => r.2.2.length).sum =
        vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) tc vrTbl := by
      unfold vrCostSum; congr 1; refine List.map_congr_left fun e _ => ?_; cases vrTbl e <;> rfl
    rw [List.length_range, hvceq] at h; omega
  have hcka : (BitCodec.encode (ckaStOfV γv)).length ≤ 513 :=
    (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by norm_num)
  have hcur := encode_opt_pt_len_le hPt cur?
  rw [fig8SmRTSer_bits_arm2_some_eq]
  dsimp only at htc hsk
  have h1 := Nat.mul_le_mul_left 647 (Nat.add_le_add_right htc 1)
  have h2 := Nat.mul_le_mul_left 645 hsk
  have h28 : (2 ^ 28 : ℕ) = 268435456 := rfl
  omega

private theorem fig8Tight_of_csmr_gen {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8G Pt ℓ).Domain) (r : CSMR ℓ Pt)
    (hTr : ∀ hc, r = .inl (.inl (.inl (.inl (some hc)))) → hc.2.2.1.1.length ≤ sessOpByteCap ℓ)
    (hCh : ∀ hc, r = .inl (.inl (.inl (.inr (some hc)))) → hc.2.2.1.1.length ≤ sessOpByteCap ℓ)
    (hDl : ∀ rr ep idx mo m', r = .inl (.inl (.inr (some rr))) → rr = .inr (ep, idx, mo) →
      mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8)
    (hIj : ∀ rr ep idx mo m', r = .inl (.inr (some rr)) → rr = .inr (ep, idx, mo) →
      mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8)
    (hCr : ∀ st, r = .inr (some st) → st.2.2.2.2.2.2 ≤ q ∧
      vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
        st.2.2.2.2.2.2 st.2.2.2.1 ≤ (q + 2) * 50000)
    (hm : Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)))
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rcases t with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;>
    dsimp only [fig8SmCodec, adaptRVal] at hm hvf ⊢
  · rcases r with (((((_ | hc) | _) | _) | _) | _)
    · exact fig8SmRTSer_inl_none_le_ansCap w q n _
    · exact fig8TightArm0_of_valFitsW hw192 hPt hm hvf (hTr hc rfl)
    all_goals exact fig8SmRTSer_inl_none_le_ansCap w q n _
  · rcases r with ((((_ | (_ | hc)) | _) | _) | _)
    · exact fig8SmRTSer_inl_none_le_ansCap w q n _
    · exact fig8SmRTSer_inl_none_le_ansCap w q n _
    · exact fig8TightArm0_of_valFitsW hw192 hPt hm hvf (hCh hc rfl)
    all_goals exact fig8SmRTSer_inl_none_le_ansCap w q n _
  · rcases r with (((_ | (_ | rr)) | _) | _)
    · exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
    · exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
    · exact fig8TightArm1_of_valFitsW hw192 hm hvf fun ep idx mo m' hrr hmo => hDl rr ep idx mo m' rfl hrr hmo
    all_goals exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
  · rcases r with ((_ | (_ | rr)) | _)
    · exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
    · exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
    · exact fig8TightArm1_of_valFitsW hw192 hm hvf fun ep idx mo m' hrr hmo => hIj rr ep idx mo m' rfl hrr hmo
    · exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
  · rcases r with (_ | (_ | st))
    · exact fig8SmRTSer_inr_inr_none_le_ansCap w q n _
    · exact fig8SmRTSer_inr_inr_none_le_ansCap w q n _
    · have hst := hCr st rfl; exact fig8TightArm2_of_vrCostSum_50k hw192 hPt hm hvf hst.1 hst.2

private theorem fig8Tight_of_prngHandleOutOK {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8G Pt ℓ).Domain) (r : CSMR ℓ Pt) (hOut : prngHandleOutOK q n r)
    (hm : Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)))
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 :=
  fig8Tight_of_csmr_gen hw192 hPt t r (fun hc h => (hOut.1 hc h).2.2)
    (fun hc h => (hOut.2.1 hc h).2.2)
    (fun rr ep idx mo m' h hrr hmo => ((hOut.2.2.1 rr ep idx mo h hrr).2.2 m' hmo).2)
    (fun rr ep idx mo m' h hrr hmo => ((hOut.2.2.2.1 rr ep idx mo h hrr).2.2 m' hmo).2)
    (fun st h => let hps := hOut.2.2.2.2 st h; ⟨hps.1, hps.2.2⟩) hm hvf

end Helpers
attribute [local irreducible] GsuppQDom WireQDom gsupp

/-! ## §2. Leaf `#46`: `dynRedPRNGPriv_tightExtra_uncond` & `dynRedPRNGPriv_tightExtra` -/

private abbrev CkaShallowRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
    (ckaIface (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    (Fig8G Pt ℓ)
    (ckaSMCodec (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    .unit .unit .bool .bool

private abbrev PrngShallowRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
    (prngIface (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    (Fig8G Pt ℓ)
    (prngSMCodec (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    .unit .unit .bool .bool

section Leaf46PrngPriv

private theorem active_redPRNGPriv_idTightExtra {ℓ w n qep q qep' i : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {tL : Option ℕ} (hqep' : qep' ≤ q + 5) (hi : i < qep' + 1)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam)
      (fun _ => True) 1024 (fun _ => True)
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redPRNGPriv tL i) := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  let mo : Mode := ⟨false, tL, i⟩
  let R : PrngShallowRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q) :=
    redPRNGPrivProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL i
  let M := prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)
  let R₀ := compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
  have hB := fits_prngBmax_head hWin hW
  have hB_eq := prngBmax_eq q
  have hq_le_B : q ≤ prngBmax q := q_le_prngBmax q
  have hmfj : maxForwardJumps = 25000 := rfl
  have hi_le : i ≤ qep' + 2 := by omega
  have htL_lt := opt_tL_le_of_admissible (by decide) htL
  have htL_le : ∀ l, tL = some l → l ≤ qep' + 2 := fun l hl => by have := htL_lt l hl; omega
  have htH_le : healEpoch tL ≤ i + 3 := healEpoch_le_of_admissible htL
  have htStarFit : Fits w mo.tStar :=
    lt_of_le_of_lt (show i ≤ prngBmax q + 2 * maxForwardJumps + 100 by omega) hB
  have htHFit : Fits w mo.tH :=
    lt_of_le_of_lt (show healEpoch tL ≤ prngBmax q + 2 * maxForwardJumps + 100 by omega) hB
  have hRedEq : (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redPRNGPriv tL i =
      guardRed (ℓ < 10 ^ 6) R₀ .unit (.inl .none) (.bool false) := rfl
  rw [hRedEq]
  refine IdFig8TightExtra.guardRed (ℓ < 10 ^ 6) false fun _ => ?_
  let Reach : ℕ → R₀.σ.denote → Prop := fun m s =>
    EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK
      0 maxForwardJumps qep' (q - m) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) s.1 ∧
    s.2 = (idOf .A, idOf .B)
  refine ⟨⟨Reach, wireQDom_prng_uncond hw0 hPt _ _, ?_, ?_,
    fun _ _ _ _ _ _ => wireQDom_prng_uncond hw0 hPt _ _⟩⟩
  · intro v hv
    rw [liftReC_eq_kitLiftC] at hv
    have hInit := ckaCompilePureAuxRed_init_sessOK (W := PrngG Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := hw0) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pin := fun _ => True)
      (Qc := fun y => EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
        prngHsOK 0 maxForwardJumps qep' 0 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2)
      (Qout := fun y => EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
        prngHsOK 0 maxForwardJumps qep' 0 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2.1 ∧
        y.2.2 = (idOf .A, idOf .B))
      (by rw [← liftReE_eq_kitLiftE]
          exact fig8SplitIn_sessOK_prngQC hWin hLaw C K Dh encPt encT decT idOf lam)
      (redPRNGPriv_coreInit_sessOK hWin hLaw hPt C K idOf Dh encPt encT decT lam htStarFit htHFit)
      (fun _ hs => ⟨hs, rfl⟩)
    have hpost := hInit.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv
    dsimp only [Reach]
    rw [Nat.sub_self]
    exact hpost
  · intro k hk t ht_qin _ s hs_vf hsR
    refine ⟨wireQDom_prng_uncond hw0 hPt _ _, fun v hv hv_vf _ _ => ?_⟩
    rw [liftReC_eq_kitLiftC] at hv
    have hq_vf := fig8QinOf_valFitsW hWin hℓ hW t ht_qin
    have hAd := ckaCompilePureAuxRed_handle_sessOK (W := PrngG Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := hw0) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun es => EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
        prngHsOK 0 maxForwardJumps qep' (q - (k + 1)) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) es)
      (q := (fig8SmCodec ℓ Pt).qenc t)
      (Qc := fun _ y =>
        EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK
          0 maxForwardJumps qep' (q - k) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2 ∧
        prngHandleOutOK q n y.1 ∧
        ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) y.1)
      (Qout := fun v =>
        (EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK
          0 maxForwardJumps qep' (q - k) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) v.2.1 ∧
        v.2.2 = (idOf .A, idOf .B)) ∧
        (∃ r : CSMR ℓ Pt, v.1 = adaptRVal r ((fig8SmCodec ℓ Pt).qenc t) ∧
          prngHandleOutOK q n r ∧ Fig8RMatch t v.1))
      (redPRNGPriv_coreHandle_sessOK hWin hℓ hW hLaw hPt C K idOf Dh encPt encT decT lam
        hqep' hi_le htL_le htStarFit htHFit hk t ht_qin)
      (fun _ r _ _ ⟨hes', hOut, hValR⟩ =>
        let ⟨hmR, _⟩ := prng_adaptR_match_and_outBound hWin.2 hPt t r hOut hValR
        ⟨⟨hes', rfl⟩, ⟨r, rfl, hOut, hmR⟩⟩)
    have hp := hAd.post (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
      ⟨hsR.1, hsR.2, rfl⟩ ⟨hs_vf, hq_vf, trivial⟩ v hv
    obtain ⟨hReach', r, hrEq, hOut, hmR⟩ := hp
    refine ⟨hReach', ?_⟩
    have hv1_vf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R v.1 := hv_vf.1
    rw [hrEq] at hv1_vf hmR ⊢
    exact fig8Tight_of_prngHandleOutOK hWin.2 hPt t r hOut hmR hv1_vf

theorem dynRedPRNGPriv_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam)
      (sessFig8QPred ℓ n) 1024 (fun _ => True)
      (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) := by
  have hPt := ptLen_of_hPtF hPtF
  refine (Fig8DynTightOutAndQDomDefs.DynSinglePair.to_dynFig8TightExtra
    (dynSinglePair_redPRNGPriv C K idA idB Dh encPt encT decT lam qep q tL i) ?_).mono_in
    fun _ _ => trivial
  exact clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun F => IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam)
      (fun _ => True) 1024 (fun _ => True) (F.redPRNGPriv tL i))
    (fun hlo => active_redPRNGPriv_idTightExtra hWin hℓ hW hLaw hPt
      C K (idsOf idA idB) Dh encPt encT decT lam (by omega) hi htL)
    (fun _ => by
      dsimp only [clampFig8CostedReds]
      exact QBase_ite (i < q + 4 + 1 + 1)
        (fun hc => active_redPRNGPriv_idTightExtra hWin hℓ hW hLaw hPt
          C K (idsOf idA idB) Dh encPt encT decT lam (by omega) hc htL)
        (fun _ => IdFig8TightExtra.of_dummyFig8SmRed hWin C K Dh encPt encT decT lam
          (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam)
          (fun _ => True) 1024 (fun _ => True)))

end Leaf46PrngPriv

/-! ## §3. Leaves `#40` (`dynChallSim_tightExtra`) & `#41` (`dynPrivRedB_tightExtra`) -/

section Leaves40And41ChallSim

private theorem encode_msg_eq_of_eq_pub {ℓ : ℕ} {m₁ m₂ : LibsignalMsgPublicPart × Plain ℓ}
    (hpub : m₁.1 = m₂.1) :
    (BitCodec.encode m₁).length = (BitCodec.encode m₂).length := by
  rcases m₁ with ⟨p₁, pl₁⟩
  rcases m₂ with ⟨p₂, pl₂⟩
  dsimp only at hpub
  subst hpub
  rw [encode_prod_len, encode_prod_len, encode_plain_len, encode_plain_len]

private theorem encode_fig8_tr_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (p : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256)) :
    (BitCodec.encode (α := (Fig8G Pt ℓ).Domain) (.inl (.inl (.inl (.inl (p, m, r)))))).length =
      4 + (BitCodec.encode p).length + (BitCodec.encode m).length + (BitCodec.encode r).length := by
  change (false :: false :: false :: false ::
    (BitCodec.encode p ++ (BitCodec.encode m ++ BitCodec.encode r))).length = _
  simp only [List.length_cons, List.length_append]
  omega

private theorem encode_fig8_ch_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (p : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256)) :
    (BitCodec.encode (α := (Fig8G Pt ℓ).Domain) (.inl (.inl (.inl (.inr (p, m₀, m₁, r)))))).length =
      4 + (BitCodec.encode p).length + (BitCodec.encode m₀).length +
        (BitCodec.encode m₁).length + (BitCodec.encode r).length := by
  change (false :: false :: false :: true ::
    (BitCodec.encode p ++ (BitCodec.encode m₀ ++ (BitCodec.encode m₁ ++ BitCodec.encode r)))).length = _
  simp only [List.length_cons, List.length_append]
  omega

private theorem bool_and_true {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl

private theorem liftQFree_pair {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ea : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a}
    {eb : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ b}
    (ha : LiftQFree (W := W) C K Dh encPt encT decT lam ea)
    (hb : LiftQFree (W := W) C K Dh encPt encT decT lam eb) :
    LiftQFree (W := W) C K Dh encPt encT decT lam (.pair ea eb) := by
  dsimp only [LiftQFree, liftReX, inlOpsE, qFree] at ha hb ⊢
  exact bool_and_true ha hb

private theorem liftQFree_letE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ea : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a}
    {eb : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) b}
    (ha : LiftQFree (W := W) C K Dh encPt encT decT lam ea)
    (hb : LiftQFree (W := W) C K Dh encPt encT decT lam eb) :
    LiftQFree (W := W) C K Dh encPt encT decT lam (.letE ea eb) := by
  dsimp only [LiftQFree, liftReX, inlOpsE, qFree] at ha hb ⊢
  exact bool_and_true ha hb

private theorem liftQFree_sm_of_hasNoOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty _)} {t : Ty _}
    (e : Expr (fig8SmOpsShallow ℓ Pt) Γ t) (h : exprHasNoOps e = true) :
    LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) e) :=
  liftQFree_of_hasNoOps C K Dh encPt encT decT lam _
    (compilePureAuxExpr_hasNoOps (smPureAuxBundle ℓ Pt C Dh encPt encT lam) e h)

private abbrev smQTagToSMTag {ℓ : ℕ} {Pt : Type} : (SmSrcIface ℓ Pt).Tag → SMTag
  | .tr => .tr | .ch => .ch | .dl => .dl | .ij => .ij | .cr => .cr

private abbrev smDomToFig8 {ℓ : ℕ} {Pt : Type} [SampleableType Pt] :
    (g : (SmSrcIface ℓ Pt).Tag) →
    (mapTy (fSortSM ℓ Pt) ((SmSrcIface ℓ Pt).dom g)).denote →
    ((fig8SmIface ℓ Pt).dom (smQTagToSMTag g)).denote
  | .tr, x | .ch, x | .dl, x | .ij, x | .cr, x => x

private abbrev fig8CodToSm {ℓ : ℕ} {Pt : Type} [SampleableType Pt] :
    (g : (SmSrcIface ℓ Pt).Tag) →
    ((fig8SmIface ℓ Pt).cod (smQTagToSMTag g)).denote →
    (mapTy (fSortSM ℓ Pt) ((SmSrcIface ℓ Pt).cod g)).denote
  | .tr, y | .ch, y | .dl, y | .ij, y | .cr, y => y

private theorem smQueryMacro_gsuppQDom {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (g : (SmSrcIface ℓ Pt).Tag) {Γ : List (Ty _)}
    (e : Expr (fig8SmOpsShallow ℓ Pt) Γ ((SmSrcIface ℓ Pt).dom g))
    (hqFree : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) e))
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Post : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) →
      (mapTy (fSortSM ℓ Pt) ((SmSrcIface ℓ Pt).cod g)).denote → Prop}
    (hq : ∀ ρ, P ρ →
      let x := smDomToFig8 g ((compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) e).eval ρ)
      (BitCodec.encode (fig8ToQ ℓ Pt (smQTagToSMTag g) x)).length ≤ sessQueryMaxF8 ℓ n ∧
        sessFig8QPred ℓ n (fig8ToQ ℓ Pt (smQTagToSMTag g) x))
    (ha : ∀ ρ y, P ρ →
      let x := smDomToFig8 g ((compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) e).eval ρ)
      fig8CertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q
        (Sum.inr (Sum.inr (smQTagToSMTag g)) :
          (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)).Tag)
        x y →
      Post ρ (fig8CodToSm g y)) :
    GsuppQDom
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q)
      (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      P
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam) (.query g e)))
      Post := by
  let _ := idOf
  let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
  dsimp only [compilePureAuxComp]
  refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
    (Qa := fun ρ xv => xv = (compilePureAuxExpr M e).eval ρ)
    (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) hqFree fun _ _ => rfl) ?_
  cases g with
  | tr =>
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_query_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Ans := fig8CertAns C K Dh encPt encT decT lam w n q) (P := fun ρ' => P (envTl ρ') ∧ envHd ρ' = (compilePureAuxExpr M e).eval (envTl ρ')) (fig8SmWireBij ℓ Pt) .tr (.var .zero) rfl
      (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' ⊢; rcases hp' with ⟨hp, rfl⟩; exact hq ρ hp)
      (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' hy ⊢; rcases hp' with ⟨hp, rfl⟩; exact ha ρ y hp hy)
  | ch =>
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_query_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Ans := fig8CertAns C K Dh encPt encT decT lam w n q) (P := fun ρ' => P (envTl ρ') ∧ envHd ρ' = (compilePureAuxExpr M e).eval (envTl ρ')) (fig8SmWireBij ℓ Pt) .ch (.var .zero) rfl
      (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' ⊢; rcases hp' with ⟨hp, rfl⟩; exact hq ρ hp)
      (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' hy ⊢; rcases hp' with ⟨hp, rfl⟩; exact ha ρ y hp hy)
  | dl =>
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_query_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Ans := fig8CertAns C K Dh encPt encT decT lam w n q) (P := fun ρ' => P (envTl ρ') ∧ envHd ρ' = (compilePureAuxExpr M e).eval (envTl ρ')) (fig8SmWireBij ℓ Pt) .dl (.var .zero) rfl
      (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' ⊢; rcases hp' with ⟨hp, rfl⟩; exact hq ρ hp)
      (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' hy ⊢; rcases hp' with ⟨hp, rfl⟩; exact ha ρ y hp hy)
  | ij =>
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_query_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Ans := fig8CertAns C K Dh encPt encT decT lam w n q) (P := fun ρ' => P (envTl ρ') ∧ envHd ρ' = (compilePureAuxExpr M e).eval (envTl ρ')) (fig8SmWireBij ℓ Pt) .ij (.var .zero) rfl
      (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' ⊢; rcases hp' with ⟨hp, rfl⟩; exact hq ρ hp)
      (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' hy ⊢; rcases hp' with ⟨hp, rfl⟩; exact ha ρ y hp hy)
  | cr =>
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_query_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Ans := fig8CertAns C K Dh encPt encT decT lam w n q) (P := fun ρ' => P (envTl ρ') ∧ envHd ρ' = (compilePureAuxExpr M e).eval (envTl ρ')) (fig8SmWireBij ℓ Pt) .cr (.var .zero) rfl
      (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' ⊢; rcases hp' with ⟨hp, rfl⟩; exact hq ρ hp)
      (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' hy ⊢; rcases hp' with ⟨hp, rfl⟩; exact ha ρ y hp hy)

private theorem smSendC_gsuppQDom {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (realEpoch : Option ℕ) {Γ : List (Ty _)}
    {pE : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool}
    {epE : Expr (fig8SmOpsShallow ℓ Pt) Γ .nat}
    {mbE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.base .msg)}
    {rE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.opt (.base .coins))}
    (hpF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) pE))
    (hepF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) epE))
    (hmbF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) mbE))
    (hrF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) rE))
    (p₀ : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256))
    (hPubEq : m₀.1 = m₁.1)
    (hChFit : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
      (.inl (.inl (.inl (.inr (p₀, m₀, m₁, r₀)))))).length ≤ sessSendMaxF8 ℓ)
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hVals : ∀ ρ, P ρ →
      let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
      (compilePureAuxExpr M pE).eval ρ = partyEnc p₀ ∧
      lpubOfV ((compilePureAuxExpr M mbE).eval ρ).1 = m₀.1 ∧
      (compilePureAuxExpr M rE).eval ρ = r₀) :
    GsuppQDom
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q)
      (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      P
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
          (CryptoGames.SM.simSendC realEpoch pE epE mbE rE)))
      (fun _ cOpt => (BitCodec.encode (Option.map fig8CtOfV cOpt)).length ≤
        48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
  let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
  let blankMbE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.base .msg) :=
    Expr.op (O := fig8SmOpsShallow ℓ Pt) SMOp.blank mbE
  have hBlankQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr M blankMbE) :=
    bool_and_true hmbF rfl
  have hBlankPub : ∀ ρ,
      lpubOfV ((compilePureAuxExpr M blankMbE).eval ρ).1 =
        lpubOfV ((compilePureAuxExpr M mbE).eval ρ).1 := fun _ => rfl
  have hSendLeQ : sessSendMaxF8 ℓ ≤ sessQueryMaxF8 ℓ n := by
    dsimp only [sessSendMaxF8, sessQueryMaxF8]; omega
  have hTrOk : ∀ (mx : LibsignalMsgPublicPart × Plain ℓ), mx.1 = m₀.1 →
      (BitCodec.encode (α := (Fig8G Pt ℓ).Domain) (.inl (.inl (.inl (.inl (p₀, mx, r₀)))))).length ≤
        sessQueryMaxF8 ℓ n ∧
      sessFig8QPred (Pt := Pt) ℓ n (.inl (.inl (.inl (.inl (p₀, mx, r₀))))) := by
    intro mx hmx
    have hlen : (BitCodec.encode mx).length = (BitCodec.encode m₀).length :=
      encode_msg_eq_of_eq_pub hmx
    have h1 : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
        (.inl (.inl (.inl (.inl (p₀, mx, r₀)))))).length ≤ sessSendMaxF8 ℓ := by
      rw [encode_fig8_tr_len]
      rw [encode_fig8_ch_len] at hChFit
      omega
    exact ⟨h1.trans hSendLeQ, h1, trivial, trivial⟩
  have hChOk : ∀ (mx₀ mx₁ : LibsignalMsgPublicPart × Plain ℓ), mx₀.1 = m₀.1 → mx₁.1 = m₀.1 →
      (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
        (.inl (.inl (.inl (.inr (p₀, mx₀, mx₁, r₀)))))).length ≤ sessQueryMaxF8 ℓ n ∧
      sessFig8QPred (Pt := Pt) ℓ n (.inl (.inl (.inl (.inr (p₀, mx₀, mx₁, r₀))))) := by
    intro mx₀ mx₁ h0 h1
    have hl0 : (BitCodec.encode mx₀).length = (BitCodec.encode m₀).length :=
      encode_msg_eq_of_eq_pub h0
    have hl1 : (BitCodec.encode mx₁).length = (BitCodec.encode m₁).length :=
      encode_msg_eq_of_eq_pub (h1.trans hPubEq)
    have hfit : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
        (.inl (.inl (.inl (.inr (p₀, mx₀, mx₁, r₀)))))).length ≤ sessSendMaxF8 ℓ := by
      rw [encode_fig8_ch_len]
      rw [encode_fig8_ch_len] at hChFit
      omega
    exact ⟨hfit.trans hSendLeQ, hfit, h0.trans h1.symm, trivial⟩
  cases realEpoch with
  | none =>
      dsimp only [CryptoGames.SM.simSendC]
      refine smQueryMacro_gsuppQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idOf .tr (.pair pE (.pair mbE rE))
        (liftQFree_pair hpF (liftQFree_pair hmbF hrF))
        (fun ρ hp => ?_) (fun _ y _ hy => hy.1)
      obtain ⟨hpv, hmbv, hrv⟩ := hVals ρ hp
      have htoQ : fig8ToQ ℓ Pt .tr
          ((compilePureAuxExpr M (.pair pE (.pair mbE rE))).eval ρ) =
          .inl (.inl (.inl (.inl (p₀, (lpubOfV ((compilePureAuxExpr M mbE).eval ρ).1,
            ((compilePureAuxExpr M mbE).eval ρ).2), r₀)))) := by
        dsimp only [compilePureAuxExpr, Expr.eval]
        rw [hpv, hrv]
        rcases (compilePureAuxExpr M mbE).eval ρ with ⟨pv, m⟩
        simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool]
      dsimp only [smDomToFig8, smQTagToSMTag]
      rw [htoQ]
      exact hTrOk _ hmbv
  | some i =>
      dsimp only [CryptoGames.SM.simSendC]
      have hcondQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (compilePureAuxExpr M (.eqN epE (.nat i))) :=
        bool_and_true hepF rfl
      refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ite_qFree (fig8SmWireBij ℓ Pt) hcondQF ?_ ?_
      · refine smQueryMacro_gsuppQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) idOf .ch
          (.pair pE (.pair blankMbE (.pair mbE rE)))
          (liftQFree_pair hpF (liftQFree_pair hBlankQF (liftQFree_pair hmbF hrF)))
          (fun ρ ⟨hp, _⟩ => ?_) (fun _ y _ hy => hy.1)
        obtain ⟨hpv, hmbv, hrv⟩ := hVals ρ hp
        have htoQ : fig8ToQ ℓ Pt .ch
            ((compilePureAuxExpr M (.pair pE (.pair blankMbE (.pair mbE rE)))).eval ρ) =
            .inl (.inl (.inl (.inr (p₀,
              (lpubOfV ((compilePureAuxExpr M blankMbE).eval ρ).1,
                ((compilePureAuxExpr M blankMbE).eval ρ).2),
              (lpubOfV ((compilePureAuxExpr M mbE).eval ρ).1,
                ((compilePureAuxExpr M mbE).eval ρ).2), r₀)))) := by
          dsimp only [compilePureAuxExpr, Expr.eval]
          rw [hpv, hrv]
          rcases (compilePureAuxExpr M blankMbE).eval ρ with ⟨pv0, m0⟩
          rcases (compilePureAuxExpr M mbE).eval ρ with ⟨pv1, m1⟩
          simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool]
        dsimp only [smDomToFig8, smQTagToSMTag]
        rw [htoQ]
        exact hChOk _ _ ((hBlankPub ρ).trans hmbv) hmbv
      · let mb'E : Expr (fig8SmOpsShallow ℓ Pt) Γ (.base .msg) :=
          .ite (.lt epE (.nat i)) blankMbE mbE
        have hmb'QF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
            (compilePureAuxExpr M mb'E) := by
          dsimp only [M, mb'E, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]
            at hepF hBlankQF hmbF ⊢
          rw [hepF, hBlankQF, hmbF]; rfl
        refine smQueryMacro_gsuppQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) idOf .tr (.pair pE (.pair mb'E rE))
          (liftQFree_pair hpF (liftQFree_pair hmb'QF hrF))
          (fun ρ ⟨hp, _⟩ => ?_) (fun _ y _ hy => hy.1)
        obtain ⟨hpv, hmbv, hrv⟩ := hVals ρ hp
        have hpub' : lpubOfV ((compilePureAuxExpr M mb'E).eval ρ).1 = m₀.1 := by
          change lpubOfV (if decide ((compilePureAuxExpr M epE).eval ρ < i) = true
            then (compilePureAuxExpr M blankMbE).eval ρ
            else (compilePureAuxExpr M mbE).eval ρ).1 = m₀.1
          split_ifs
          · exact (hBlankPub ρ).trans hmbv
          · exact hmbv
        have htoQ : fig8ToQ ℓ Pt .tr
            ((compilePureAuxExpr M (.pair pE (.pair mb'E rE))).eval ρ) =
            .inl (.inl (.inl (.inl (p₀, (lpubOfV ((compilePureAuxExpr M mb'E).eval ρ).1,
              ((compilePureAuxExpr M mb'E).eval ρ).2), r₀)))) := by
          dsimp only [compilePureAuxExpr, Expr.eval]
          rw [hpv, hrv]
          rcases (compilePureAuxExpr M mb'E).eval ρ with ⟨pv, m⟩
          simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool]
        dsimp only [smDomToFig8, smQTagToSMTag]
        rw [htoQ]
        exact hTrOk _ hpub'

private theorem liftQFree_mLeakE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty _)}
    (sE : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (lE : Expr (fig8SmOpsShallow ℓ Pt) Γ .nat)
    (hs : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) sE))
    (hl : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) lE)) :
    LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
        (CryptoGames.SM.mLeakE sE lE)) := by
  dsimp only [CryptoGames.SM.mLeakE, CryptoGames.SM.maxOptE, maxN, leN, mMk, CryptoGames.SM.mSt, mB,
    CryptoGames.SM.mWin, mEpoch, mIdx, CryptoGames.SM.mTL, CryptoGames.SM.mTrans,
    CryptoGames.SM.mChall, CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc, CryptoGames.SM.mLeaks,
    CryptoGames.SM.mCorrs, Expr.v0, Expr.v1, Expr.v2,
    compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hs hl ⊢
  rw [hs, hl]; rfl

private theorem liftQFree_mAfterCorrE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty _)} (Kc : ℕ)
    (sE : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (pE : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool)
    (hs : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) sE))
    (hp : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) pE)) :
    LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
        (mAfterCorrE Kc sE pE)) := by
  dsimp only [mAfterCorrE]
  let Γ1 : List (Ty _) := .prod mirrorTy .bool :: Γ
  let compE : Expr (fig8SmOpsShallow ℓ Pt) Γ1 (.list posTy) :=
    .foldrB Kc (CryptoGames.SM.mTrans (.fst Expr.v0)) (CryptoGames.SM.mComp (.fst Expr.v0))
      (.ite (boolEq (CryptoGames.SM.posSender (recPos Expr.v0)) (otherE (.snd Expr.v2)))
        (.cons (recPos Expr.v0) Expr.v1) Expr.v1)
  let s1E : Expr (fig8SmOpsShallow ℓ Pt) Γ1 mirrorTy :=
    mMk (CryptoGames.SM.mSt (.fst Expr.v0)) (mB (.fst Expr.v0)) (CryptoGames.SM.mWin (.fst Expr.v0))
      (mEpoch (.fst Expr.v0)) (mIdx (.fst Expr.v0)) (CryptoGames.SM.mTL (.fst Expr.v0))
      (CryptoGames.SM.mTrans (.fst Expr.v0)) (CryptoGames.SM.mChall (.fst Expr.v0)) compE
      (CryptoGames.SM.mMaxAcc (.fst Expr.v0)) (CryptoGames.SM.mLeaks (.fst Expr.v0))
      (CryptoGames.SM.mCorrs (.fst Expr.v0))
  let s2E : Expr (fig8SmOpsShallow ℓ Pt) Γ1 mirrorTy :=
    CryptoGames.SM.mLeakE s1E (maxN (.fst (mEpoch (.fst Expr.v0))) (.snd (mEpoch (.fst Expr.v0))))
  have hs1QF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) s1E) := by
    dsimp only [s1E, compE, mMk, CryptoGames.SM.mSt, mB, CryptoGames.SM.mWin, mEpoch, mIdx,
      CryptoGames.SM.mTL, CryptoGames.SM.mTrans, CryptoGames.SM.mChall, CryptoGames.SM.mComp,
      CryptoGames.SM.mMaxAcc, CryptoGames.SM.mLeaks, CryptoGames.SM.mCorrs, recPos,
      CryptoGames.SM.posSender, otherE, boolEq, Expr.v0, Expr.v1, Expr.v2,
      compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]
    rfl
  have hs2QF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) s2E) :=
    liftQFree_mLeakE s1E _ hs1QF
      (by dsimp only [maxN, leN, mEpoch, Expr.v0, Expr.v1, Expr.v2,
            compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
  change LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
    (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (.letE (.pair sE pE)
        (mMk (CryptoGames.SM.mSt s2E) (mB s2E) (CryptoGames.SM.mWin s2E) (mEpoch s2E) (mIdx s2E)
          (CryptoGames.SM.mTL s2E) (CryptoGames.SM.mTrans s2E) (CryptoGames.SM.mChall s2E)
          (CryptoGames.SM.mComp s2E) (CryptoGames.SM.mMaxAcc s2E) (CryptoGames.SM.mLeaks s2E)
          (.cons (.pair (.snd Expr.v0) (pGet (mEpoch (.fst Expr.v0)) (.snd Expr.v0)))
            (CryptoGames.SM.mCorrs s2E)))))
  dsimp only [LiftQFree] at hs hp hs2QF ⊢
  dsimp only [mMk, CryptoGames.SM.mSt, mB, CryptoGames.SM.mWin, mEpoch, mIdx, CryptoGames.SM.mTL,
    CryptoGames.SM.mTrans, CryptoGames.SM.mChall, CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc,
    CryptoGames.SM.mLeaks, CryptoGames.SM.mCorrs, pGet, Expr.v0,
    compilePureAuxExpr, liftReX, inlOpsE, qFree] at hs hp hs2QF ⊢
  simp only [hs, hp, hs2QF, Bool.and_self]

private theorem simDeliverC_gsuppQDom {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t)
    {Γ : List (Ty _)}
    (sE : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (argE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.prod .bool (.base .ct)))
    (hsQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) sE))
    (hargQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) argE))
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hArg : ∀ ρ, P ρ → ∃ x0,
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
        ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
          (BitVec 256) Unit (Fig8C Pt)).qenc t) = .inl (.inl (.inr x0)) ∧
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) argE).eval ρ = x0) :
    let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
    GsuppQDom
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      P
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (compilePureAuxComp M
          (CryptoGames.SM.simDeliverC q sE argE : Comp _ (SmSrcIface ℓ Pt) _ _)))
      (fun _ (res : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt))
          (PlainT (ℓ := ℓ) (Pt := Pt)))).denote × (mapTy M.fSort mirrorTy).denote) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl res.1))).length ≤
          fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  intro M
  let sqVal : (mapTy M.fSort (SmSQ ℓ Pt)).denote :=
    toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc t)
  rcases t with (((_ | _) | ⟨p₀, c₀⟩) | _) | _
  · refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [smCodec, toVal] at hsq; nomatch hsq
  · refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [smCodec, toVal] at hsq; nomatch hsq
  · dsimp only [CryptoGames.SM.simDeliverC, compilePureAuxComp]
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
      (Qa := fun _ (pair : (mapTy M.fSort mirrorTy).denote × _) =>
        ∃ x0, sqVal = .inl (.inl (.inr x0)) ∧ pair.2 = x0)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) (liftQFree_pair hsQF hargQF)
        fun ρ hp => hArg ρ hp)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
        (Qa := fun _ y =>
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y))).length ≤
            fig8AnsCap ℓ q n .dl)
        (smQueryMacro_gsuppQDom idOf .dl (.snd (.var .zero)) rfl
          (fun ρ'' hp'' => by
            obtain ⟨_, hsq, hpair⟩ := hp''.2
            dsimp only [sqVal, smCodec, toVal, toDenSM] at hsq
            injection hsq with hsq; injection hsq with hsq; injection hsq with hsq
            have hqEq : ((compilePureAuxExpr M (.snd (.var .zero))).eval ρ'') =
                (partyEnc p₀, fig8CtV c₀) := by
              rcases ρ'' with _ | ⟨pqv, _⟩
              exact hpair.trans hsq.symm
            have htoQ : fig8ToQ ℓ Pt .dl ((compilePureAuxExpr M (.snd (.var .zero))).eval ρ'') =
                .inl (.inl (.inr (p₀, c₀))) := by
              rw [hqEq]
              simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool,
                fig8CtOfV_fig8CtV]
            dsimp only [smDomToFig8, smQTagToSMTag]
            rw [htoQ]
            exact ⟨htPred.1, htPred⟩)
          (fun _ y _ hy => by
            dsimp only [sessBaseIface, sessPtIface, fig8SmIface, smQTagToSMTag] at y hy
            let y' : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt))
              (PlainT (ℓ := ℓ) (Pt := Pt)))).denote := y
            change ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y'))).length ≤
              fig8AnsCap ℓ q n .dl
            rw [fig8SmRTSer_bits_arm1]
            exact hy.1))
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseOpt_qFree (fig8SmWireBij ℓ Pt) rfl
          (Qa := fun _ rr =>
            ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤
              fig8AnsCap ℓ q n .dl)
          (fun ρ3 rr hp3 hrr => by
            rcases ρ3 with _ | ⟨res, _⟩
            change res = some rr at hrr
            subst hrr; exact hp3.2)
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ =>
            fig8SmRTSer_inr_inl_none_le_ansCap w q n _)
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseSum_qFree (fig8SmWireBij ℓ Pt) rfl
            (Qa := fun _ _ => True)
            (Qb := fun _ tim =>
              ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
                (.inr (.inl (some (.inr tim))))).length ≤ fig8AnsCap ℓ q n .dl)
            (fun _ _ _ _ => trivial)
            (fun ρ4 tim hp4 htim => by
              rcases ρ4 with _ | ⟨rr, _⟩
              change rr = .inr tim at htim
              subst htim; exact hp4.2)
            (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ =>
              fig8SmRTSer_arm1_rejected_le_ansCap w q n _)
            (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseOpt_any_triv (fig8SmWireBij ℓ Pt) _
              (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun ρ5 hp5 => by
                rcases ρ5 with _ | ⟨tim0, _⟩
                dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux,
                  Expr.eval, envGet_zero, envHd_cons, fig8OfQ] at hp5 ⊢
                exact hp5.2)
              (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
                (by dsimp only [mChallContainsE, CryptoGames.SM.mChall, CryptoGames.SM.posEq,
                      CryptoGames.SM.posSender, posEpoch, posIdx, boolEq, recPos,
                      mAcceptE, CryptoGames.SM.mDeleteE, mMk, CryptoGames.SM.mSt, mB,
                      CryptoGames.SM.mWin, mEpoch, mIdx, CryptoGames.SM.mTL,
                      CryptoGames.SM.mTrans, CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc,
                      CryptoGames.SM.mLeaks, CryptoGames.SM.mCorrs,
                      CryptoGames.SM.maxAccGet, CryptoGames.SM.maxAccSet, maxN, leN, pGet,
                      pSet, Expr.v0, Expr.v1, Expr.v2,
                      compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
                fun ρ6 hp6 => by
                  rcases ρ6 with _ | ⟨r1, _ | ⟨tim0, _⟩⟩
                  dsimp only [M, smPureAuxBundle, Expr.v0, Expr.v1, compilePureAuxExpr,
                    mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons,
                    fig8OfQ] at hp6 ⊢
                  rcases tim0 with ⟨t', i', m⟩
                  exact (fig8SmRTSer_arm1_mask_le_opt w t' i' _ m).trans hp6.2)))))
  all_goals
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [smCodec, toVal] at hsq; nomatch hsq

private theorem simInjectC_gsuppQDom {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t)
    {Γ : List (Ty _)}
    (sE : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (argE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.prod .bool (.base .ct)))
    (hsQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) sE))
    (hargQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) argE))
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hArg : ∀ ρ, P ρ → ∃ x0,
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
        ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
          (BitVec 256) Unit (Fig8C Pt)).qenc t) = .inl (.inr x0) ∧
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) argE).eval ρ = x0) :
    let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
    GsuppQDom
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      P
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (compilePureAuxComp M
          (CryptoGames.SM.simInjectC q sE argE : Comp _ (SmSrcIface ℓ Pt) _ _)))
      (fun _ (res : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt))
          (PlainT (ℓ := ℓ) (Pt := Pt)))).denote × (mapTy M.fSort mirrorTy).denote) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl res.1))).length ≤
          fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  intro M
  let sqVal : (mapTy M.fSort (SmSQ ℓ Pt)).denote :=
    toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc t)
  rcases t with (((_ | _) | _) | ⟨p₀, c₀⟩) | _
  · refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [smCodec, toVal] at hsq; nomatch hsq
  · refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [smCodec, toVal] at hsq; nomatch hsq
  · refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [smCodec, toVal] at hsq; nomatch hsq
  · dsimp only [CryptoGames.SM.simInjectC, compilePureAuxComp]
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
      (Qa := fun _ (pair : (mapTy M.fSort mirrorTy).denote × _) =>
        ∃ x0, sqVal = .inl (.inr x0) ∧ pair.2 = x0)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) (liftQFree_pair hsQF hargQF)
        fun ρ hp => hArg ρ hp)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
        (Qa := fun _ y =>
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y))).length ≤
            fig8AnsCap ℓ q n .ij)
        (smQueryMacro_gsuppQDom idOf .ij (.snd (.var .zero)) rfl
          (fun ρ'' hp'' => by
            obtain ⟨_, hsq, hpair⟩ := hp''.2
            dsimp only [sqVal, smCodec, toVal, toDenSM] at hsq
            injection hsq with hsq; injection hsq with hsq
            have hqEq : ((compilePureAuxExpr M (.snd (.var .zero))).eval ρ'') =
                (partyEnc p₀, fig8CtV c₀) := by
              rcases ρ'' with _ | ⟨pqv, _⟩
              exact hpair.trans hsq.symm
            have htoQ : fig8ToQ ℓ Pt .ij ((compilePureAuxExpr M (.snd (.var .zero))).eval ρ'') =
                .inl (.inr (p₀, c₀)) := by
              rw [hqEq]
              simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool,
                fig8CtOfV_fig8CtV]
            dsimp only [smDomToFig8, smQTagToSMTag]
            rw [htoQ]
            exact ⟨htPred.1, htPred⟩)
          (fun _ y _ hy => by
            dsimp only [sessBaseIface, sessPtIface, fig8SmIface, smQTagToSMTag] at y hy
            let y' : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt))
              (PlainT (ℓ := ℓ) (Pt := Pt)))).denote := y
            change ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y'))).length ≤
              fig8AnsCap ℓ q n .ij
            rw [fig8SmRTSer_bits_arm1]
            exact hy.1))
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseOpt_qFree (fig8SmWireBij ℓ Pt) rfl
          (Qa := fun _ rr =>
            ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤
              fig8AnsCap ℓ q n .ij)
          (fun ρ3 rr hp3 hrr => by
            rcases ρ3 with _ | ⟨res, _⟩
            change res = some rr at hrr
            subst hrr; exact hp3.2)
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ =>
            fig8SmRTSer_inr_inl_none_le_ansCap w q n _)
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseSum_qFree (fig8SmWireBij ℓ Pt) rfl
            (Qa := fun _ _ => True)
            (Qb := fun _ tim =>
              ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
                (.inr (.inl (some (.inr tim))))).length ≤ fig8AnsCap ℓ q n .ij)
            (fun _ _ _ _ => trivial)
            (fun ρ4 tim hp4 htim => by
              rcases ρ4 with _ | ⟨rr, _⟩
              change rr = .inr tim at htim
              subst htim; exact hp4.2)
            (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ =>
              fig8SmRTSer_arm1_rejected_le_ansCap w q n _)
            (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
              (by dsimp only [otherE, mAcceptE, CryptoGames.SM.mDeleteE, mMk,
                    CryptoGames.SM.mSt, mB, CryptoGames.SM.mWin, mEpoch, mIdx,
                    CryptoGames.SM.mTL, CryptoGames.SM.mTrans, CryptoGames.SM.mChall,
                    CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc, CryptoGames.SM.mLeaks,
                    CryptoGames.SM.mCorrs, CryptoGames.SM.maxAccGet,
                    CryptoGames.SM.maxAccSet, maxN, leN, recPos, CryptoGames.SM.posEq,
                    CryptoGames.SM.posSender, posEpoch, posIdx, boolEq, pGet, pSet,
                    Expr.v0, Expr.v1, Expr.v2,
                    compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
              fun ρ5 hp5 => by
                rcases ρ5 with _ | ⟨tim0, _⟩
                dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux,
                  Expr.eval, envGet_zero, envHd_cons, fig8OfQ] at hp5 ⊢
                exact hp5.2))))
  · refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [smCodec, toVal] at hsq; nomatch hsq

private theorem simCorrC_gsuppQDom {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t)
    {Γ : List (Ty _)}
    (sE : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (pE : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool)
    (hsQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) sE))
    (hpQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) pE))
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hArg : ∀ ρ, P ρ → ∃ p1,
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
        ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
          (BitVec 256) Unit (Fig8C Pt)).qenc t) = .inr p1 ∧
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) pE).eval ρ = p1) :
    let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
    GsuppQDom
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      P
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (compilePureAuxComp M
          (CryptoGames.SM.simCorrC q sE pE : Comp _ (SmSrcIface ℓ Pt) _ _)))
      (fun _ (res : Option (fig8StT (ℓ := ℓ) (Pt := Pt)).denote × (mapTy M.fSort mirrorTy).denote) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr res.1))).length ≤
          fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  intro M
  let sqVal : (mapTy M.fSort (SmSQ ℓ Pt)).denote :=
    toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc t)
  rcases t with (((_ | _) | _) | _) | p₀
  · refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [smCodec, toVal] at hsq; nomatch hsq
  · refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [smCodec, toVal] at hsq; nomatch hsq
  · refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [smCodec, toVal] at hsq; nomatch hsq
  · refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [smCodec, toVal] at hsq; nomatch hsq
  · dsimp only [CryptoGames.SM.simCorrC, compilePureAuxComp]
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
      (Qa := fun _ (pair : (mapTy M.fSort mirrorTy).denote × _) =>
        ∃ p1, sqVal = .inr p1 ∧ pair.2 = p1)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) (liftQFree_pair hsQF hpQF)
        fun ρ hp => hArg ρ hp)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
        (Qa := fun _ y =>
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr y))).length ≤
            fig8AnsCap ℓ q n .cr)
        (smQueryMacro_gsuppQDom idOf .cr (.snd (.var .zero)) rfl
          (fun ρ'' hp'' => by
            obtain ⟨_, hsq, hpair⟩ := hp''.2
            dsimp only [sqVal, smCodec, toVal, toDenSM] at hsq
            injection hsq with hsq
            have hqEq : ((compilePureAuxExpr M (.snd (.var .zero))).eval ρ'') = partyEnc p₀ := by
              rcases ρ'' with _ | ⟨pqv, _⟩
              exact hpair.trans hsq.symm
            have htoQ : fig8ToQ ℓ Pt .cr ((compilePureAuxExpr M (.snd (.var .zero))).eval ρ'') =
                .inr p₀ := by
              rw [hqEq]
              simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool]
            dsimp only [smDomToFig8, smQTagToSMTag]
            rw [htoQ]
            exact ⟨htPred.1, htPred⟩)
          (fun _ y _ hy => by
            dsimp only [sessBaseIface, sessPtIface, fig8SmIface, smQTagToSMTag] at y hy
            let y' : Option (fig8StT (ℓ := ℓ) (Pt := Pt)).denote := y
            change ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr y'))).length ≤
              fig8AnsCap ℓ q n .cr
            rw [fig8SmRTSer_bits_arm2]
            exact hy.1))
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ite_qFree (fig8SmWireBij ℓ Pt)
          (by dsimp only [isSomeE, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
            (liftQFree_pair rfl (liftQFree_mAfterCorrE q _ _ rfl rfl))
            fun ρ3 hp3 => by
              rcases ρ3 with _ | ⟨stOpt, _⟩
              dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux,
                Expr.eval, envGet_zero, envHd_cons, fig8OfQ] at hp3 ⊢
              exact hp3.1.2)
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun ρ3 hp3 => by
            rcases ρ3 with _ | ⟨stOpt, _⟩
            dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux,
              Expr.eval, envGet_zero, envHd_cons, fig8OfQ] at hp3 ⊢
            exact hp3.1.2)))

private theorem smCodec_toVal_tr {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    (p₀ : Party) (m₀ : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256)) :
    toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc (.inl (.inl (.inl (.inl (p₀, m₀, r₀)))))) =
      .inl (.inl (.inl (.inl (partyEnc p₀, (ReductionDsl.lpubV m₀.1, m₀.2), r₀)))) := by
  cases r₀ <;> rfl

private theorem smCodec_toVal_ch {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    (p₀ : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256)) :
    toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc (.inl (.inl (.inl (.inr (p₀, m₀, m₁, r₀)))))) =
      .inl (.inl (.inl (.inr (partyEnc p₀, (ReductionDsl.lpubV m₀.1, m₀.2),
        (ReductionDsl.lpubV m₁.1, m₁.2), r₀)))) := by
  cases r₀ <;> rfl

private theorem sum_inl4_inj {α β γ δ ε : Type} {x y : α}
    (h : (Sum.inl (Sum.inl (Sum.inl (Sum.inl x))) : (((α ⊕ β) ⊕ γ) ⊕ δ) ⊕ ε) =
      .inl (.inl (.inl (.inl y)))) : x = y := by
  cases h; rfl

private theorem sum_inl3_inr_inj {α β γ δ ε : Type} {x y : β}
    (h : (Sum.inl (Sum.inl (Sum.inl (Sum.inr x))) : (((α ⊕ β) ⊕ γ) ⊕ δ) ⊕ ε) =
      .inl (.inl (.inl (.inr y)))) : x = y := by
  cases h; rfl

private theorem simTransmitC_gsuppQDom {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t)
    {Γ : List (Ty _)}
    (sE : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (qE : Expr (fig8SmOpsShallow ℓ Pt) Γ
      (.prod .bool (.prod (.base .msg) (.opt (.base .coins)))))
    (hsQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) sE))
    (hqQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) qE))
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hArg : ∀ ρ, P ρ → ∃ x0,
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
        ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
          (BitVec 256) Unit (Fig8C Pt)).qenc t) = .inl (.inl (.inl (.inl x0))) ∧
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) qE).eval ρ = x0) :
    let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
    GsuppQDom
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      P
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (compilePureAuxComp M
          (CryptoGames.SM.simTransmitC (2 + 1) qep' sE qE : Comp _ (SmSrcIface ℓ Pt) _ _)))
      (fun _ (res : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote × (mapTy M.fSort mirrorTy).denote) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl res.1)).length ≤
          fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  intro M
  let sqVal : (mapTy M.fSort (SmSQ ℓ Pt)).denote :=
    toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc t)
  rcases t with (((⟨p₀, m₀, r₀⟩ | _) | _) | _) | _
  · dsimp only [CryptoGames.SM.simTransmitC, compilePureAuxComp]
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
      (Qa := fun _ (pair : (mapTy M.fSort mirrorTy).denote × _) =>
        ∃ x0, sqVal = .inl (.inl (.inl (.inl x0))) ∧ pair.2 = x0)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) (liftQFree_pair hsQF hqQF)
        fun ρ hp => hArg ρ hp)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
        (Qa := fun _ y =>
          (BitCodec.encode (Option.map fig8CtOfV y)).length ≤ fig8AnsCap ℓ q n .tr)
        (by
          change GsuppQDom _ _ _
            (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
              (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
                (.query (I := SmSrcIface ℓ Pt) .tr (.snd (.var .zero))))) _
          apply smQueryMacro_gsuppQDom idOf .tr (.snd (.var .zero)) rfl
          · intro ρ'' hp''
            obtain ⟨_, hsq, hpair⟩ := hp''.2
            change toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
              ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
                (BitVec 256) Unit (Fig8C Pt)).qenc
                (.inl (.inl (.inl (.inl (p₀, m₀, r₀)))))) = _ at hsq
            rw [smCodec_toVal_tr] at hsq
            have hsq' := sum_inl4_inj hsq
            have hqEq : ((compilePureAuxExpr M (.snd (.var .zero))).eval ρ'') =
                (partyEnc p₀, (ReductionDsl.lpubV m₀.1, m₀.2), r₀) := by
              rcases ρ'' with _ | ⟨pqv, _⟩
              exact hpair.trans hsq'.symm
            have hp0 : boolToParty (partyEnc p₀) = p₀ := by cases p₀ <;> rfl
            have hm0 : (lpubOfV (ReductionDsl.lpubV (ℓ := ℓ) (Pt := Pt) m₀.1), m₀.2) = m₀ :=
              Prod.ext (lpubOfV_lpubV (ℓ := ℓ) (Pt := Pt) m₀.1) rfl
            have htoQ : fig8ToQ ℓ Pt .tr ((compilePureAuxExpr M (.snd (.var .zero))).eval ρ'') =
                .inl (.inl (.inl (.inl (p₀, m₀, r₀)))) := by
              rw [hqEq]
              dsimp only [fig8ToQ]
              rw [hp0, hm0]
            dsimp only [smDomToFig8, smQTagToSMTag]
            change (BitCodec.encode (fig8ToQ ℓ Pt .tr
                ((compilePureAuxExpr M (.snd (.var .zero))).eval ρ''))).length ≤
                sessQueryMaxF8 ℓ n ∧
              sessFig8QPred ℓ n (fig8ToQ ℓ Pt .tr
                ((compilePureAuxExpr M (.snd (.var .zero))).eval ρ''))
            rw [htoQ]
            have hFit : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
                (.inl (.inl (.inl (.inl (p₀, m₀, r₀)))))).length ≤ sessSendMaxF8 ℓ := htPred.1
            have hLe : sessSendMaxF8 ℓ ≤ sessQueryMaxF8 ℓ n := by
              dsimp only [sessSendMaxF8, sessQueryMaxF8]; omega
            exact ⟨hFit.trans hLe, htPred⟩
          · intro _ y _; dsimp only; intro hy
            exact hy.1)
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseOpt_qFree (fig8SmWireBij ℓ Pt) rfl
          (Qa := fun _ c => (BitCodec.encode (some (fig8CtOfV c))).length ≤ fig8AnsCap ℓ q n .tr)
          (fun ρ'' c hp'' hc => by
            rcases ρ'' with _ | ⟨res, _⟩
            change res = some c at hc
            subst hc; exact hp''.2)
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => by
            dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
              envGet_zero, fig8OfQ]
            rw [fig8SmRTSer_bits_arm0, Option.map_none, encode_option_none_len]
            have := Fig8DynTightOutAndQDomDefs.fig8AnsCap_ge_pow25 ℓ q n .tr; omega)
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseOpt_qFree (fig8SmWireBij ℓ Pt)
            (by exact liftQFree_sm_of_hasNoOps _ rfl)
            (fun _ _ _ _ => trivial)
            (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun ρ3 hp3 => by
              rcases ρ3 with _ | ⟨c, _⟩
              dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
                envGet_zero, envHd_cons, fig8OfQ] at hp3 ⊢
              rw [fig8SmRTSer_bits_arm0]
              exact hp3.1.2)
            (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
              (by exact liftQFree_sm_of_hasNoOps _ rfl)
              fun ρ4 hp4 => by
                rcases ρ4 with _ | ⟨s1, _ | ⟨c, _⟩⟩
                dsimp only [M, smPureAuxBundle, Expr.v0, Expr.v1, compilePureAuxExpr, mapVarAux,
                  Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons, fig8OfQ] at hp4 ⊢
                rw [fig8SmRTSer_bits_arm0]
                exact hp4.1.2))))
  all_goals
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp
    dsimp only [smCodec, toVal] at hsq
    nomatch hsq

private theorem simChallC_gsuppQDom {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) (realEpoch : Option ℕ) {hw0 : 0 < w}
    (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t)
    {Γ : List (Ty _)}
    (sE : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (qE : Expr (fig8SmOpsShallow ℓ Pt) Γ
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins))))))
    (hsQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) sE))
    (hqQF : LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) qE))
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hArg : ∀ ρ, P ρ → ∃ x0,
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
        ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
          (BitVec 256) Unit (Fig8C Pt)).qenc t) = .inl (.inl (.inl (.inr x0))) ∧
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) qE).eval ρ = x0) :
    let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
    GsuppQDom
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      P
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (compilePureAuxComp M
          (CryptoGames.SM.simChallC (2 + 1) qep' realEpoch sE qE : Comp _ (SmSrcIface ℓ Pt) _ _)))
      (fun _ (res : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote × (mapTy M.fSort mirrorTy).denote) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl res.1)).length ≤
          fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  intro M
  let sqVal : (mapTy M.fSort (SmSQ ℓ Pt)).denote :=
    toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc t)
  rcases t with (((_ | ⟨p₀, m₀, m₁, r₀⟩) | _) | _) | _
  · refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp
    dsimp only [smCodec, toVal] at hsq
    nomatch hsq
  · dsimp only [CryptoGames.SM.simChallC, compilePureAuxComp]
    have hPubEq : m₀.1 = m₁.1 := htPred.2.1
    have hChFit : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
        (.inl (.inl (.inl (.inr (p₀, m₀, m₁, r₀)))))).length ≤ sessSendMaxF8 ℓ := htPred.1
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
      (Qa := fun _ (pair : (mapTy M.fSort mirrorTy).denote × _) =>
        ∃ x0, sqVal = .inl (.inl (.inl (.inr x0))) ∧ pair.2 = x0)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) (liftQFree_pair hsQF hqQF)
        fun ρ hp => hArg ρ hp)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseOpt_qFree (fig8SmWireBij ℓ Pt)
        (by exact liftQFree_sm_of_hasNoOps _ rfl)
        (fun _ _ _ _ => trivial)
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => by
          dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
            envGet_zero, fig8OfQ, fig8AnsCap]
          rw [fig8SmRTSer_bits_arm0, Option.map_none, encode_option_none_len]; omega)
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ite_qFree (fig8SmWireBij ℓ Pt)
          (by exact liftQFree_sm_of_hasNoOps _ rfl)
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => by
            dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
              envGet_zero, fig8OfQ, fig8AnsCap]
            rw [fig8SmRTSer_bits_arm0, Option.map_none, encode_option_none_len]; omega)
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
            (Qa := fun _ cOpt =>
              (BitCodec.encode (Option.map fig8CtOfV cOpt)).length ≤
                48 * ℓ + 2 ^ 25 + 2 ^ 16)
            (by
              refine smSendC_gsuppQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                (decT := decT) (lam := lam) (hw0 := hw0) (n := n) (q := q)
                (pE := Expr.v1.snd.fst)
                (epE := pGet (mEpoch Expr.v0) Expr.v1.snd.fst)
                (mbE := (mB Expr.v1.fst).ite Expr.v1.snd.snd.snd.fst Expr.v1.snd.snd.fst)
                (rE := Expr.v1.snd.snd.snd.snd)
                idOf realEpoch rfl
                (liftQFree_sm_of_hasNoOps _ rfl)
                (liftQFree_sm_of_hasNoOps _ rfl)
                rfl p₀ m₀ m₁ r₀ hPubEq hChFit ?_
              intro ρ''' hp'''
              rcases ρ''' with _ | ⟨s₁, _ | ⟨sq0, _⟩⟩
              rcases sq0 with ⟨s0, qv⟩
              obtain ⟨_, hsq, hpair⟩ := hp'''.1.1.2
              change toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
                ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
                  (BitVec 256) Unit (Fig8C Pt)).qenc
                  (.inl (.inl (.inl (.inr (p₀, m₀, m₁, r₀)))))) = _ at hsq
              rw [smCodec_toVal_ch] at hsq
              have hsq' := sum_inl3_inr_inj hsq
              have hqv : qv = (partyEnc p₀, (ReductionDsl.lpubV m₀.1, m₀.2),
                  (ReductionDsl.lpubV m₁.1, m₁.2), r₀) :=
                hpair.trans hsq'.symm
              subst hqv
              refine ⟨rfl, ?_, rfl⟩
              dsimp only [M, smPureAuxBundle, Expr.v0, Expr.v1, compilePureAuxExpr, mapVarAux,
                Expr.eval, envGet_zero, envGet_succ]
              split_ifs
              · rw [lpubOfV_lpubV]; exact hPubEq.symm
              · rw [lpubOfV_lpubV])
            (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseOpt_qFree (fig8SmWireBij ℓ Pt) rfl
              (Qa := fun _ c =>
                (BitCodec.encode (some (fig8CtOfV c))).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
              (fun ρ4 c hp4 hc => by
                rcases ρ4 with _ | ⟨cOpt, _⟩
                change cOpt = some c at hc
                subst hc; exact hp4.2)
              (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => by
                dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
                  envGet_zero, fig8OfQ, fig8AnsCap]
                rw [fig8SmRTSer_bits_arm0, Option.map_none, encode_option_none_len]; omega)
              (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
                (by exact liftQFree_sm_of_hasNoOps _ rfl)
                fun ρ5 hp5 => by
                  rcases ρ5 with _ | ⟨c, _⟩
                  dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
                    envGet_zero, envHd_cons, fig8OfQ, fig8AnsCap] at hp5 ⊢
                  rw [fig8SmRTSer_bits_arm0]
                  exact hp5.2)))))
  all_goals
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_
    obtain ⟨_, hsq, _⟩ := hArg ρ hp
    dsimp only [smCodec, toVal] at hsq
    nomatch hsq

private theorem compilePureAuxComp_caseSum {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {aux : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ aux) {Γ : List (Ty S₁)} {a b t : Ty S₁}
    (e : Expr O₁ Γ (.sum a b)) (l : Comp O₁ I₁ (a :: Γ) t) (r : Comp O₁ I₁ (b :: Γ) t) :
    compilePureAuxComp M (.caseSum e l r) =
      .caseSum (compilePureAuxExpr M e) (compilePureAuxComp M l) (compilePureAuxComp M r) :=
  rfl

private theorem compilePureAuxComp_bind {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {aux : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ aux) {Γ : List (Ty S₁)} {a b : Ty S₁}
    (c : Comp O₁ I₁ Γ a) (k : Comp O₁ I₁ (a :: Γ) b) :
    compilePureAuxComp M (.bind c k) =
      .bind (compilePureAuxComp M c) (compilePureAuxComp M k) :=
  rfl

private theorem compilePureAuxComp_ret {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {aux : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ aux) {Γ : List (Ty S₁)} {t : Ty S₁}
    (e : Expr O₁ Γ t) :
    compilePureAuxComp M (.ret e) = .ret (compilePureAuxExpr M e) :=
  rfl

private theorem adaptRVal_sm_tr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (t : (Fig8G Pt ℓ).Domain) {x0 : _}
    (h : toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt) ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)).qenc t) = .inl (.inl (.inl (.inl x0))))
    (ct? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) :
    adaptRVal (ℓ := ℓ) (Pt := Pt) (.inl (.inl (.inl (.inl ct?)))) ((fig8SmCodec ℓ Pt).qenc t) = .inl ct? := by
  rcases t with (((_ | _) | _) | _) | _ <;> first | rfl | (dsimp only [smCodec, toVal] at h; nomatch h)

private theorem adaptRVal_sm_ch {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (t : (Fig8G Pt ℓ).Domain) {x0 : _}
    (h : toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt) ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)).qenc t) = .inl (.inl (.inl (.inr x0))))
    (ct? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) :
    adaptRVal (ℓ := ℓ) (Pt := Pt) (.inl (.inl (.inl (.inr ct?)))) ((fig8SmCodec ℓ Pt).qenc t) = .inl ct? := by
  rcases t with (((_ | _) | _) | _) | _ <;> first | rfl | (dsimp only [smCodec, toVal] at h; nomatch h)

private theorem adaptRVal_sm_dl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (t : (Fig8G Pt ℓ).Domain) {x0 : _}
    (h : toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt) ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)).qenc t) = .inl (.inl (.inr x0)))
    (rr? : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) :
    adaptRVal (ℓ := ℓ) (Pt := Pt) (.inl (.inl (.inr rr?))) ((fig8SmCodec ℓ Pt).qenc t) = .inr (.inl rr?) := by
  rcases t with (((_ | _) | _) | _) | _ <;> first | rfl | (dsimp only [smCodec, toVal] at h; nomatch h)

private theorem adaptRVal_sm_ij {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (t : (Fig8G Pt ℓ).Domain) {x0 : _}
    (h : toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt) ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)).qenc t) = .inl (.inr x0))
    (rr? : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) :
    adaptRVal (ℓ := ℓ) (Pt := Pt) (.inl (.inr rr?)) ((fig8SmCodec ℓ Pt).qenc t) = .inr (.inl rr?) := by
  rcases t with (((_ | _) | _) | _) | _ <;> first | rfl | (dsimp only [smCodec, toVal] at h; nomatch h)

private theorem adaptRVal_sm_cr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (t : (Fig8G Pt ℓ).Domain) {x0 : _}
    (h : toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt) ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)).qenc t) = .inr x0)
    (st? : Option (fig8StT (ℓ := ℓ) (Pt := Pt)).denote) :
    adaptRVal (ℓ := ℓ) (Pt := Pt) (.inr st?) ((fig8SmCodec ℓ Pt).qenc t) = .inr (.inr st?) := by
  rcases t with (((_ | _) | _) | _) | _ <;> first | rfl | (dsimp only [smCodec, toVal] at h; nomatch h)

private theorem simHandleC_gsuppQDom {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} (idOf : Party → IdentityKey) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (realEpoch : Option ℕ) {hw0 : 0 < w}
    (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t) :
    let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
    let sqVal : (mapTy M.fSort (SmSQ ℓ Pt)).denote :=
      toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
        ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
          (BitVec 256) Unit (Fig8C Pt)).qenc t)
    GsuppQDom
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      (fun ρc : Env (mapCtx M.fSort (.prod IdKey IdKey) [mirrorTy, SmSQ ℓ Pt]) =>
        envHd (envTl ρc) = sqVal)
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (compilePureAuxComp M (CryptoGames.SM.simHandleC q (2 + 1) qep' realEpoch)))
      (fun _ (y : (mapTy M.fSort (SmSR ℓ Pt)).denote × (mapTy M.fSort mirrorTy).denote) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
          ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
            (.cons y.1 (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))).length ≤
          fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  intro M sqVal
  let SmS := CryptoGames.SM.smSig Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
    (BitVec 256) Unit (Fig8C Pt)
  let qTrT : Ty SmS := .prod .bool (.prod (.base .msg) (.opt (.base .coins)))
  let qChT : Ty SmS :=
    .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins))))
  let qCtT : Ty SmS := .prod .bool (.base .ct)
  let s1T : Ty SmS := .sum qTrT qChT
  let s2T : Ty SmS := .sum s1T qCtT
  let s3T : Ty SmS := .sum s2T qCtT
  dsimp only [CryptoGames.SM.simHandleC]
  rw [compilePureAuxComp_caseSum]
  refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseSum_qFree (fig8SmWireBij ℓ Pt) rfl
    (Qa := fun _ x => sqVal = .inl x)
    (Qb := fun _ p => sqVal = .inr p)
    (fun ρc x hp hx => by
      rcases ρc with _ | ⟨_, _ | ⟨_, _⟩⟩
      exact hp.symm.trans hx)
    (fun ρc p hp hx => by
      rcases ρc with _ | ⟨_, _ | ⟨_, _⟩⟩
      exact hp.symm.trans hx) ?_ ?_
  · rw [compilePureAuxComp_caseSum]
    refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseSum_qFree (fig8SmWireBij ℓ Pt) rfl
      (Qa := fun _ x => sqVal = .inl (.inl x))
      (Qb := fun _ qIj => sqVal = .inl (.inr qIj))
      (fun ρ' x hp hx => by
        rcases ρ' with _ | ⟨_, _⟩
        exact hp.2.trans (congrArg Sum.inl hx))
      (fun ρ' x hp hx => by
        rcases ρ' with _ | ⟨_, _⟩
        exact hp.2.trans (congrArg Sum.inl hx))
      ?_ ?_
    · rw [compilePureAuxComp_caseSum]
      refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseSum_qFree (fig8SmWireBij ℓ Pt) rfl
        (Qa := fun _ x => sqVal = .inl (.inl (.inl x)))
        (Qb := fun _ qDl => sqVal = .inl (.inl (.inr qDl)))
        (fun ρ' x hp hx => by
          rcases ρ' with _ | ⟨_, _⟩
          exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl z)) hx))
        (fun ρ' x hp hx => by
          rcases ρ' with _ | ⟨_, _⟩
          exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl z)) hx))
        ?_ ?_
      · rw [compilePureAuxComp_caseSum]
        refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseSum_qFree (fig8SmWireBij ℓ Pt) rfl
          (Qa := fun _ qTr => sqVal = .inl (.inl (.inl (.inl qTr))))
          (Qb := fun _ qCh => sqVal = .inl (.inl (.inl (.inr qCh))))
          (fun ρ' x hp hx => by
            rcases ρ' with _ | ⟨_, _⟩
            exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl (Sum.inl z))) hx))
          (fun ρ' x hp hx => by
            rcases ρ' with _ | ⟨_, _⟩
            exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl (Sum.inl z))) hx))
          ?_ ?_
        · -- `.transmit` arm
          rw [compilePureAuxComp_bind, compilePureAuxComp_ret]
          apply AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
          · refine simTransmitC_gsuppQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (n := n) (q := q)
              (qep' := qep') (Γ := [qTrT, s1T, s2T, s3T, mirrorTy, SmSQ ℓ Pt])
              idOf t htPred Expr.v4 Expr.v0 rfl rfl fun ρ hp => ?_
            rcases ρ with _ | ⟨x, _⟩
            exact ⟨x, hp.2, rfl⟩
          · refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
              (liftQFree_sm_of_hasNoOps _ rfl) fun ρ'' hp'' => ?_
            rcases ρ'' with _ | ⟨cs, _⟩
            dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
              envGet_zero]
            rw [fig8AdaptR_eval_eq, adaptRVal_sm_tr t hp''.1.2]
            exact hp''.2
        · -- `.challenge` arm
          rw [compilePureAuxComp_bind, compilePureAuxComp_ret]
          apply AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
          · refine simChallC_gsuppQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (n := n) (q := q)
              (qep' := qep') (Γ := [qChT, s1T, s2T, s3T, mirrorTy, SmSQ ℓ Pt])
              idOf realEpoch t htPred Expr.v4 Expr.v0 rfl rfl fun ρ hp => ?_
            rcases ρ with _ | ⟨x, _⟩
            exact ⟨x, hp.2, rfl⟩
          · refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
              (liftQFree_sm_of_hasNoOps _ rfl) fun ρ'' hp'' => ?_
            rcases ρ'' with _ | ⟨cs, _⟩
            dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
              envGet_zero]
            rw [fig8AdaptR_eval_eq, adaptRVal_sm_ch t hp''.1.2]
            exact hp''.2
      · -- `.deliver` arm
        rw [compilePureAuxComp_bind, compilePureAuxComp_ret]
        apply AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
        · refine simDeliverC_gsuppQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (n := n) (q := q)
            (Γ := [qCtT, s2T, s3T, mirrorTy, SmSQ ℓ Pt])
            idOf t htPred Expr.v3 Expr.v0 rfl rfl fun ρ hp => ?_
          rcases ρ with _ | ⟨x, _⟩
          exact ⟨x, hp.2, rfl⟩
        · refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
            (liftQFree_sm_of_hasNoOps _ rfl) fun ρ'' hp'' => ?_
          rcases ρ'' with _ | ⟨rs, _⟩
          dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
            envGet_zero]
          rw [fig8AdaptR_eval_eq, adaptRVal_sm_dl t hp''.1.2]
          exact hp''.2
    · -- `.inject` arm
      rw [compilePureAuxComp_bind, compilePureAuxComp_ret]
      apply AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
      · refine simInjectC_gsuppQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (n := n) (q := q)
          (Γ := [qCtT, s3T, mirrorTy, SmSQ ℓ Pt])
          idOf t htPred Expr.v2 Expr.v0 rfl rfl fun ρ hp => ?_
        rcases ρ with _ | ⟨x, _⟩
        exact ⟨x, hp.2, rfl⟩
      · refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
          (liftQFree_sm_of_hasNoOps _ rfl) fun ρ'' hp'' => ?_
        rcases ρ'' with _ | ⟨rs, _⟩
        dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
          envGet_zero]
        rw [fig8AdaptR_eval_eq, adaptRVal_sm_ij t hp''.1.2]
        exact hp''.2
  · -- `.corrupt` arm
    rw [compilePureAuxComp_bind, compilePureAuxComp_ret]
    apply AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
    · refine simCorrC_gsuppQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (n := n) (q := q)
        (Γ := [.bool, mirrorTy, SmSQ ℓ Pt])
        idOf t htPred Expr.v1 Expr.v0 rfl rfl fun ρ hp => ?_
      rcases ρ with _ | ⟨x, _⟩
      exact ⟨x, hp.2, rfl⟩
    · refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
        (liftQFree_sm_of_hasNoOps _ rfl) fun ρ'' hp'' => ?_
      rcases ρ'' with _ | ⟨rs, _⟩
      dsimp only [M, smPureAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
        envGet_zero]
      rw [fig8AdaptR_eval_eq, adaptRVal_sm_cr t hp''.1.2]
      exact hp''.2

private def smCoreSrcRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (q qep' : ℕ) (realEpoch : Option ℕ) :
    CostedReduction (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt)
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool where
  σ := mirrorTy
  init := CryptoGames.SM.simInitC
  handle := CryptoGames.SM.simHandleC q (2 + 1) qep' realEpoch
  finish := match realEpoch with
    | none => .ret (.var (.succ .zero))
    | some _ => .ret (boolEq (mB (.var .zero)) (.var (.succ .zero)))

private theorem smSrcRed_init_gsuppQDom {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} (idOf : Party → IdentityKey) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (realEpoch : Option ℕ) {hw0 : 0 < w} :
    GsuppQDom
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
          (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
          (smCoreSrcRed ℓ Pt q qep' realEpoch)).init)
      (fun _ _ => True) := by
  let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
  let R := smCoreSrcRed ℓ Pt q qep' realEpoch
  dsimp only [compilePureAuxRed, smToFig8Adapters, Comp.wkTop2]
  refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True)
    (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => trivial)
    (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => trivial)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True)
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => trivial)
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True) ?_
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => trivial))))
  rw [liftReC_renameM C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _
    (compilePureAuxComp M R.init)]
  refine GsuppQDom.renameM (P := fun _ => True) (Post := fun _ _ => True) _
    (fun ρ' => .cons (envHd ρ') (.cons (envHd (envTl ρ')) .nil))
    (fun ρ' _ v => by
      rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩
      rcases v with _ | (_ | v)
      · rfl
      · rfl
      · nomatch v)
    ?_ (fun _ _ => trivial) (fun _ _ _ _ => trivial)
  dsimp only [R, smCoreSrcRed, CryptoGames.SM.simInitC]
  rw [compilePureAuxComp_bind, compilePureAuxComp_ret]
  refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True)
    (by
      dsimp only [compilePureAuxComp]
      refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True)
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => trivial) ?_
      rw [show callMacroAux M.fSort (.prod IdKey IdKey) [.unit] (M.sampMacro .bit) =
        Comp.sample (I := withAtomicSmp (fig8SmIface ℓ Pt)) ReductionDsl.UniformSamplerTag.bool .unit
        from rfl]
      rw [liftReC_sample_bool_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 .unit rfl]
      exact GsuppQDom.sample
        (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
        ReductionDsl.UniformSamplerTag.bool _ fun _ _ _ _ => trivial)
    (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
      (liftQFree_sm_of_hasNoOps _ rfl) fun _ _ => trivial)

private theorem smSrcRed_finish_gsuppQDom {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} (idOf : Party → IdentityKey) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (realEpoch : Option ℕ) {hw0 : 0 < w} :
    GsuppQDom
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
          (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
          (smCoreSrcRed ℓ Pt q qep' realEpoch)).finish)
      (fun _ _ => True) := by
  let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
  let R := smCoreSrcRed ℓ Pt q qep' realEpoch
  dsimp only [compilePureAuxRed, smToFig8Adapters, Comp.wkTop3]
  refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True)
    (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => trivial)
    (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => trivial)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True)
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => trivial)
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True) ?_
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => trivial))))
  rw [liftReC_renameM C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _
    (compilePureAuxComp M R.finish)]
  refine GsuppQDom.renameM (P := fun _ => True) (Post := fun _ _ => True) _
    (fun ρ' => .cons (envHd ρ') (.cons (envHd (envTl ρ')) (.cons (envHd (envTl (envTl ρ'))) .nil)))
    (fun ρ' _ v => by
      rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      rcases v with _ | (_ | (_ | v))
      · rfl
      · rfl
      · rfl
      · nomatch v)
    ?_ (fun _ _ => trivial) (fun _ _ _ _ => trivial)
  dsimp only [R, smCoreSrcRed]
  cases realEpoch with
  | none =>
    rw [compilePureAuxComp_ret]
    exact AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
      (liftQFree_sm_of_hasNoOps _ rfl) fun _ _ => trivial
  | some i =>
    rw [compilePureAuxComp_ret]
    exact AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt)
      (liftQFree_sm_of_hasNoOps _ rfl) fun _ _ => trivial

private theorem smSrcRed_handle_gsuppQDom {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} (idOf : Party → IdentityKey) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (realEpoch : Option ℕ) {hw0 : 0 < w}
    (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t) :
    let R₀ := compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
      (smCoreSrcRed ℓ Pt q qep' realEpoch)
    GsuppQDom
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      (fun ρ : Env [R₀.σ, (fig8SmCodec ℓ Pt).Q] => envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc t)
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R₀.handle)
      (fun _ v => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤
        fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  intro R₀
  let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
  let R := smCoreSrcRed ℓ Pt q qep' realEpoch
  dsimp only [R₀, compilePureAuxRed, smToFig8Adapters, Comp.wkTop3]
  let sqVal : (mapTy M.fSort (SmSQ ℓ Pt)).denote :=
    toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt)
      ((smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)).qenc t)
  refine AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True)
    (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => trivial)
    (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ q1 => q1 = sqVal)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun ρ' hp' => by
        rcases ρ' with _ | ⟨aux, _ | ⟨st, _ | ⟨qv, _⟩⟩⟩
        have hqv : qv = (fig8SmCodec ℓ Pt).qenc t := hp'.1
        change (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons qv .nil) = sqVal
        rw [hqv]
        exact fig8AdaptQ_eval_sm ℓ Pt C Dh encPt encT lam t)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt) (Qa := fun _ _ => True)
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun _ _ => trivial)
        (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_bind (fig8SmWireBij ℓ Pt)
          (Qa := fun _ (y : (mapTy M.fSort (SmSR ℓ Pt)).denote × (mapTy M.fSort R.σ).denote) =>
            ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
              ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
                (.cons y.1 (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))).length ≤
              fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1)
          ?_
          (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree (fig8SmWireBij ℓ Pt) rfl fun ρ4 h => by
            rcases ρ4 with _ | ⟨⟨r, s'⟩, _ | ⟨s0, _ | ⟨q1, _ | ⟨aux, _ | ⟨st, _ | ⟨qv, _ | _⟩⟩⟩⟩⟩⟩
            have hqv : qv = (fig8SmCodec ℓ Pt).qenc t := h.1.1.1.1
            have hr := h.2
            dsimp only [Expr.eval, envGet_zero]
            rw [callAdaptR_eval, hqv]
            exact hr))))
  rw [liftReC_renameM C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _
    (compilePureAuxComp M R.handle)]
  exact GsuppQDom.renameM _
    (fun ρ3 => .cons (envHd ρ3) (.cons (envHd (envTl ρ3))
      (.cons (envHd (envTl (envTl ρ3))) .nil)))
    (fun ρ3 _ v => by
      rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      rcases v with _ | (_ | (_ | v))
      · rfl
      · rfl
      · rfl
      · nomatch v)
    (P := fun ρc => envHd (envTl ρc) = sqVal)
    (Post := fun _ (y : (mapTy M.fSort (SmSR ℓ Pt)).denote × (mapTy M.fSort R.σ).denote) =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
        ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
          (.cons y.1 (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))).length ≤
        fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1)
    (simHandleC_gsuppQDom idOf realEpoch t htPred)
    (fun _ h => h.1.2)
    (fun _ _ _ h => h)

private theorem smSrcRed_idTightExtra {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (realEpoch : Option ℕ) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fig8SmWireBij ℓ Pt) (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n)
      (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam (smSrcRed ℓ Pt q qep' realEpoch)) := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hREq : smSrcRed ℓ Pt q qep' realEpoch = smCoreSrcRed ℓ Pt q qep' realEpoch := by
    cases realEpoch <;> rfl
  rw [hREq]
  let R₀ := compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
    (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (smCoreSrcRed ℓ Pt q qep' realEpoch)
  have hRedEq : compileSmAtomic ℓ Pt C Dh encPt encT idOf lam (smCoreSrcRed ℓ Pt q qep' realEpoch) =
      guardRed (ℓ < 10 ^ 6) R₀ .unit (.inl .none) (.bool false) := rfl
  rw [hRedEq]
  refine IdFig8TightExtra.guardRed (ℓ < 10 ^ 6) false fun _ => ?_
  have hInitGQ := smSrcRed_init_gsuppQDom (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (n := n) (q := q)
    (qep' := qep') idOf realEpoch
  have hFinGQ := smSrcRed_finish_gsuppQDom (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (n := n) (q := q)
    (qep' := qep') idOf realEpoch
  refine ⟨⟨fun _ _ => True, (AutoSessFig8FsDynQDomBase.GsuppQDom.run hInitGQ (.cons () .nil) trivial).1, fun _ _ => trivial,
    ?_, fun _ _ s _ _ b => (AutoSessFig8FsDynQDomBase.GsuppQDom.run hFinGQ (.cons s (.cons b .nil)) trivial).1⟩⟩
  intro _ _ t _ htPred s _ _
  have hHdl := smSrcRed_handle_gsuppQDom (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (n := n) (q := q)
    (qep' := qep') idOf realEpoch t htPred
  obtain ⟨hwq, hpost⟩ := AutoSessFig8FsDynQDomBase.GsuppQDom.run hHdl (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) rfl
  exact ⟨hwq, fun v hv _ _ _ => ⟨trivial, hpost v hv⟩⟩

theorem dynChallSim_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (fig8SmWireBij ℓ Pt) (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n)
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up hPtF)
  refine Fig8DynTightOutAndQDomDefs.DynSinglePair.to_dynFig8TightExtra
    (dynSinglePair_challSim C K idA idB Dh encPt encT decT lam qep q) ?_
  exact clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun F => IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fig8SmWireBij ℓ Pt) (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n) F.challSim)
    (fun _ => smSrcRed_idTightExtra hWin C K (idsOf idA idB) Dh encPt encT decT lam none)
    (fun _ => smSrcRed_idTightExtra hWin C K (idsOf idA idB) Dh encPt encT decT lam none)

theorem dynPrivRedB_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (fig8SmWireBij ℓ Pt) (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n)
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up hPtF, PLift.up hi)
  refine Fig8DynTightOutAndQDomDefs.DynSinglePair.to_dynFig8TightExtra
    (dynSinglePair_privRedB C K idA idB Dh encPt encT decT lam qep q i) ?_
  exact clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun F => IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fig8SmWireBij ℓ Pt) (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n) (F.privRedB i))
    (fun _ => smSrcRed_idTightExtra hWin C K (idsOf idA idB) Dh encPt encT decT lam (some i))
    (fun _ => by
      dsimp only [clampFig8CostedReds]
      exact QBase_ite (i < q + 4 + 1 + 1)
        (fun _ => smSrcRed_idTightExtra hWin C K (idsOf idA idB) Dh encPt encT decT lam (some i))
        (fun _ => IdFig8TightExtra.of_dummyFig8SmRed hWin C K Dh encPt encT decT lam
          (fig8SmWireBij ℓ Pt) (fig8CertAns C K Dh encPt encT decT lam w n q)
          (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n)))

end Leaves40And41ChallSim

/-! ## §4. Leaves `#42–#45` (`redCKAAuth`, `redCKAPriv`, `redCKAPrivU`, `redPRNGAuth`) via `GPost` -/

section Leaves42To45EngineGPost

/-! ### Primitive `GPost` Lemmas (`fsInitRecvExpr`, `defaultEExpr`, `fsSendExpr`, `fsRecvExpr`) -/

private theorem fsInitRecvExpr_gpost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))} :
    GPostRe A (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsInitRecvExpr ℓ Pt C Dh encPt encT lam))
      (fun _ rs => rs.2.2 = []) :=
  GPost.liftReE_qFree _ rfl fun _ _ => rfl

private theorem defaultEExpr_gpost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))} :
    GPostRe A (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (defaultEExpr ℓ Pt C Dh encPt encT lam))
      (fun _ ct => ct.2.1.1.length ≤ sessOpByteCap ℓ) :=
  GPost.liftReE_qFree _ rfl fun _ _ => Nat.zero_le _

private theorem aeadEncExpr_gpost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ)) :
    GPostRe A (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (aeadEncExpr ℓ Pt C Dh encPt encT lam))
      (fun _ wsc => wsc.1.1.length ≤ sessOpByteCap ℓ) := by
  dsimp only [aeadEncExpr]
  refine GPost.liftReE_letE GPost.trivial ?_
  refine GPost.liftReE_letE
    (GPost.liftReE_op_sym .signalMsgEncode _ fun _ x y _ hy => hans.sigEnc_len x y hy) ?_
  refine GPost.liftReE_qFree _ rfl fun ρ'' hp'' => ?_
  rcases ρ'' with _ | ⟨raw, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
  have hraw : raw.length ≤ sessOpByteCap ℓ := hp''.2
  simp only [Expr.eval, Env.get, opPure_eval, AtomicPureOp.eval]
  exact (List.length_take_le _ _).trans ((Nat.sub_le _ _).trans hraw)

private theorem fsSendExpr_gpost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ)) :
    GPostRe A (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsSendExpr ℓ Pt C Dh encPt encT lam))
      (fun _ out => out.2.2.1.1.length ≤ sessOpByteCap ℓ) := by
  dsimp only [fsSendExpr, appAux]
  refine GPost.liftReE_letE GPost.trivial ?_
  refine (GPost.liftReE_pair
    (Qa := fun _ _ => True)
    (Qb := fun _ (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ct.2.1.1.length ≤ sessOpByteCap ℓ)
    GPost.trivial
    ((GPost.liftReE_pair
      (Qa := fun _ _ => True)
      (Qb := fun _ (wsc : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) =>
        wsc.1.1.length ≤ sessOpByteCap ℓ)
      GPost.trivial ?_).conseq (fun _ h => h) (fun _ _ _ h => h.2))).conseq
    (fun _ h => h) (fun _ _ _ h => h.2)
  refine GPost.liftReE_letE GPost.trivial ?_
  rw [liftReE_renameM C K Dh encPt encT decT lam I hw0 _
    (aeadEncExpr ℓ Pt C Dh encPt encT lam)]
  exact GPost.renameM _
    (fun ρ'' => .cons (envHd ρ'') (.cons (envHd (envTl (envTl (envTl ρ'')))) .nil))
    (fun ρ'' _ v => by
      rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
      rcases v with _ | (_ | v)
      · rfl
      · rfl
      · nomatch v)
    (aeadEncExpr_gpost hans) (fun _ _ => trivial) (fun _ _ _ h => h)

private theorem foldr_filter_len_le {α : Type} (pred : α → Bool) :
    ∀ xs : List α,
      (xs.foldr (fun x acc => if pred x then acc else x :: acc) []).length ≤ xs.length
  | [] => le_rfl
  | x :: xs => by
      have ih := foldr_filter_len_le pred xs
      simp only [List.foldr_cons, List.length_cons]
      split_ifs
      · omega
      · simp only [List.length_cons]; omega

private theorem fsRecvExpr_gpost {ℓ w B0 B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))} :
    GPostRe A (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res =>
        ∀ rs' idx' mOut, res = some (rs', idx', mOut) →
          rs'.2.2.length ≤ (envHd ρ).1.2.2.length + maxForwardJumps ∧
          mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8) := by
  dsimp only [fsRecvExpr]
  refine GPost.liftReE_caseOpt (a := lpubT (ℓ := ℓ) (Pt := Pt))
    (Qe := fun (ρ : Env [.prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))
        (.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt))), .prod IdKey IdKey])
        (pub? : Option (lpubT (ℓ := ℓ) (Pt := Pt)).denote) =>
      ∀ pub, pub? = some pub →
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
    (Qa := fun (ρ : Env [.prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))
        (.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt))), .prod IdKey IdKey])
        (pub : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) =>
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
    (GPost.liftReE_qFree _ rfl
      fun ρ _ pub hpub => by
        rcases ρ with _ | ⟨⟨rs0, hdr0, idx0, ⟨ser0, tag0⟩, salt0⟩, _ | ⟨aux0, _⟩⟩
        simp only [lPubOfExpr, Expr.eval, Env.get, opPure_eval, envHd] at hpub ⊢
        set rawIn := AtomicPureOp.eval ℓ Pt .bytesAppend8
          (ser0, AtomicPureOp.eval ℓ Pt (.bytesLit 8 (List.replicate 8 0#8)) ()) with hrawIn
        cases hp : AtomicPureOp.eval ℓ Pt .signalMsgParse rawIn with
        | none => simp only [hp] at hpub; cases hpub
        | some parsed =>
            rcases parsed with ⟨shdr, ct, pq, ad?⟩
            simp only [hp] at hpub
            injection hpub with hpub
            subst hpub
            have hp' : (atomicPureOps ℓ Pt).eval .signalMsgParse rawIn =
                some (shdr, ct, pq, ad?) := hp
            have hsum := signalMsgParse_eval_sum_le ℓ Pt rawIn hp'
            have hrawIn' : rawIn = ser0 ++ List.replicate 8 0#8 := rfl
            have htk : rawIn.length ≤ ser0.length + 8 := by
              rw [hrawIn', List.length_append, List.length_replicate]
            dsimp only at hsum ⊢
            omega)
    (fun _ pub _ h => h pub rfl)
    (GPost.liftReE_qFree _ rfl fun _ _ _ _ _ h => by cases h)
    ?_
  refine GPost.liftReE_caseOpt
    (a := .prod (BV256 (ℓ := ℓ) (Pt := Pt)) (fsRecvStT (ℓ := ℓ) (Pt := Pt)))
    (Qe := fun (ρ₁ : Env [lpubT (ℓ := ℓ) (Pt := Pt), .prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))
        (.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt))), .prod IdKey IdKey])
        (kr? : Option ((BV256 (ℓ := ℓ) (Pt := Pt)).prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))).denote) =>
      ∀ kr, kr? = some kr →
        kr.2.2.2.length ≤ (envHd (envTl ρ₁)).1.2.2.length + maxForwardJumps)
    (Qa := fun (ρ₁ : Env [lpubT (ℓ := ℓ) (Pt := Pt), .prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))
        (.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt))), .prod IdKey IdKey])
        (kr : ((BV256 (ℓ := ℓ) (Pt := Pt)).prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))).denote) =>
      kr.2.2.2.length ≤ (envHd (envTl ρ₁)).1.2.2.length + maxForwardJumps)
    ?_
    (fun _ kr _ h => h kr rfl)
    (GPost.liftReE_qFree _ rfl fun _ _ _ _ _ h => by cases h)
    ?_
  · refine GPost.liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
      GPost.trivial (fun _ _ _ _ => trivial) ?_ ?_
    · refine GPost.liftReE_ite GPost.trivial ?_
        (GPost.liftReE_qFree _ rfl fun _ _ _ h => by cases h)
      refine GPost.liftReE_letE (a := fsRecvStT (ℓ := ℓ) (Pt := Pt))
        (Qa := fun (ρ₁ : Env [lpubT (ℓ := ℓ) (Pt := Pt), .prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))
            (.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt))), .prod IdKey IdKey])
            (st : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
          st.2.2.length ≤ (envHd (envTl ρ₁)).1.2.2.length + maxForwardJumps)
        ?_ ?_
      · refine (GPost.liftReE_foldrB (u := fsRecvStT (ℓ := ℓ) (Pt := Pt)) maxForwardJumps
          (fun (ρ₁ : Env [lpubT (ℓ := ℓ) (Pt := Pt), .prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))
              (.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt))), .prod IdKey IdKey])
              j (acc : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
            acc.2.2.length ≤ (envHd (envTl ρ₁)).1.2.2.length + j)
          (GPost.liftReE_qFree _ rfl fun ρ₁ _ => by
            rcases ρ₁ with _ | ⟨pub, _ | ⟨⟨⟨ck0, l0, sk0⟩, _⟩, _⟩⟩
            simp only [Expr.eval, Env.get, envHd, envTl, List.length_take]
            omega)
          (fun j _ => GPost.liftReE_letE GPost.trivial
            (GPost.liftReE_qFree _ rfl fun ρs hps => by
              rcases ρs with _ | ⟨cg, _ | ⟨u0, _ | ⟨acc, _ | ⟨pub, _ | ⟨in0, _⟩⟩⟩⟩⟩
              have hacc := hps.1.2
              simp only [Expr.eval, Env.get, List.length_cons, envHd, envTl] at hacc ⊢
              omega))).conseq (fun _ h => h)
          (fun _ _ _ ⟨m, hm, hinv⟩ => hinv.trans (by omega))
      · refine GPost.liftReE_letE GPost.trivial
          (GPost.liftReE_qFree _ rfl fun ρc hpc kr hkr => by
            rcases ρc with _ | ⟨cg, _ | ⟨st, ρ₁⟩⟩
            simp only [Expr.eval, Env.get] at hkr
            injection hkr with hkr; subst hkr
            exact hpc.1.2)
    · refine GPost.liftReE_qFree _ rfl fun ρf _ kr hkr => ?_
      rcases ρf with _ | ⟨fnd, _ | ⟨pub, _ | ⟨⟨⟨ck0, l0, sk0⟩, ⟨hdr0, idx0, wsc0⟩⟩, _⟩⟩⟩
      simp only [Expr.eval, Env.get, envHd, envTl] at hkr ⊢
      injection hkr with hkr; subst hkr
      dsimp only
      exact (foldr_filter_len_le _ (sk0.take B0)).trans
        (by simp only [List.length_take]; omega)
  · refine GPost.liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
      GPost.trivial (fun _ _ _ _ => trivial)
      (GPost.liftReE_qFree _ rfl fun _ _ _ _ _ h => by cases h)
      (GPost.liftReE_qFree _ rfl fun ρ₃ hp₃ rs' idx' mOut hres => by
        rcases ρ₃ with _ | ⟨pl, _ | ⟨⟨mk, rs1⟩, _ | ⟨pub, _ | ⟨in0, _⟩⟩⟩⟩
        simp only [Expr.eval, Env.get] at hres
        injection hres with hres
        rcases hres with ⟨rfl, rfl, rfl⟩
        exact ⟨hp₃.1.2, hp₃.1.1.2⟩)

/-! ### Universal 2-Conjunct State Invariant (`VpCap`, `GsCap`) & Tight `CSMR` Postcondition -/

private abbrev CkaVpTblTy (ℓ : ℕ) (Pt : Type) (γvT svT : Ty (Fig8CkaSig ℓ Pt)) :
    Ty (Fig8CkaSig ℓ Pt) :=
  @vpTblTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    γvT svT (.base .ss) (.base .rs)

private abbrev PbaHsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @prngBucketAuthHsTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev PbaEsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @prngBucketAuthEsTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev PbaStage2RedEsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @prngBucketAuthStage2RedEsTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev ckaAuxBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {B0 : ℕ} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (sampMacro : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))) :
    PureAuxBundle (Fig8CkaSig ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) (.prod IdKey IdKey) :=
  ⟨fSortCKA ℓ Pt, ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0, sampMacro, queryMacro⟩

private def VpCap {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} (k : ℕ)
    (vp : (mapTy (fSortCKA ℓ Pt) (CkaVpTblTy ℓ Pt γvT svT)).denote) : Prop :=
  vp.2.2.2.2.2.2 ≤ k ∧
  (∀ j, vp.2.2.2.2.2.2 < j → vp.2.2.2.1 j = none) ∧
  vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
    vp.2.2.2.2.2.2 vp.2.2.2.1 ≤ k * maxForwardJumps

private theorem VpCap.mono {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} {k₁ k₂ : ℕ}
    {vp : (mapTy (fSortCKA ℓ Pt) (CkaVpTblTy ℓ Pt γvT svT)).denote}
    (hk : k₁ ≤ k₂) (h : VpCap k₁ vp) : VpCap k₂ vp :=
  ⟨h.1.trans hk, h.2.1, h.2.2.trans (Nat.mul_le_mul_right maxForwardJumps hk)⟩

private def GsCap {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} (k : ℕ)
    (g : (mapTy (fSortCKA ℓ Pt) (cGsTy (CkaVpTblTy ℓ Pt γvT svT))).denote) : Prop :=
  VpCap (γvT := γvT) (svT := svT) k g.1.1 ∧ VpCap (γvT := γvT) (svT := svT) k g.1.2

private theorem GsCap.mono {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} {k₁ k₂ : ℕ}
    {g : (mapTy (fSortCKA ℓ Pt) (cGsTy (CkaVpTblTy ℓ Pt γvT svT))).denote}
    (hk : k₁ ≤ k₂) (h : GsCap k₁ g) : GsCap k₂ g :=
  ⟨h.1.mono hk, h.2.mono hk⟩

private theorem GsCap.pGet_vpCap {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} {k : ℕ}
    {g : (mapTy (fSortCKA ℓ Pt) (cGsTy (CkaVpTblTy ℓ Pt γvT svT))).denote}
    (hg : GsCap k g) (p : Bool) :
    VpCap (γvT := γvT) (svT := svT) k (if p then g.1.2 else g.1.1) := by
  cases p
  · exact hg.1
  · exact hg.2

private theorem vpCap_zero_of_tconst {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)}
    (idB : Bool) (sv : (mapTy (fSortCKA ℓ Pt) svT).denote)
    (vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote)
    (γv : (mapTy (fSortCKA ℓ Pt) γvT).denote) :
    VpCap (ℓ := ℓ) (Pt := Pt) (γvT := γvT) (svT := svT) 0
      (idB, (sv, (vs?, ((fun _ => none), (γv, (none, 0)))))) :=
  ⟨le_rfl, fun _ _ => rfl, by rw [vrCostSum_zero_none]; exact Nat.zero_le _⟩

private theorem vpCap_zero_of_tset0 {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)}
    (idB : Bool) (sv : (mapTy (fSortCKA ℓ Pt) svT).denote)
    (vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote)
    (rs0 : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) (hrs0 : rs0.2.2 = [])
    (γv : (mapTy (fSortCKA ℓ Pt) γvT).denote) :
    VpCap (ℓ := ℓ) (Pt := Pt) (γvT := γvT) (svT := svT) 0
      (idB, (sv, (vs?, ((fun j => if j = 0 then some rs0 else none), (γv, (none, 0)))))) := by
  refine ⟨le_rfl, fun j hj => by simp [Nat.ne_of_gt hj], ?_⟩
  have hsum : vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) 0
      (fun j => if j = 0 then some rs0 else none) = rs0.2.2.length :=
    vrCostSum_zero_tset0 _ rs0
  rw [hsum, hrs0]
  exact Nat.zero_le _

/-- Source `handle` postcondition guaranteeing tight `fig8AnsCap` after `adaptRVal`. -/
private def CsmrTightOK {ℓ : ℕ} {Pt : Type} (q n : ℕ) (r : CSMR ℓ Pt) : Prop :=
  (∀ hc, r = .inl (.inl (.inl (.inl (some hc)))) → hc.2.2.1.1.length ≤ sessOpByteCap ℓ) ∧
  (∀ hc, r = .inl (.inl (.inl (.inr (some hc)))) → hc.2.2.1.1.length ≤ sessOpByteCap ℓ) ∧
  (∀ rr ep idx mo m', r = .inl (.inl (.inr (some rr))) → rr = .inr (ep, idx, mo) → mo = some m' →
    m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8) ∧
  (∀ rr ep idx mo m', r = .inl (.inr (some rr)) → rr = .inr (ep, idx, mo) → mo = some m' →
    m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8) ∧
  (∀ st, r = .inr (some st) →
    st.2.2.2.2.2.2 ≤ q ∧
    vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
      st.2.2.2.2.2.2 st.2.2.2.1 ≤ q * maxForwardJumps)

private theorem fig8Tight_of_csmrTightOK {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8G Pt ℓ).Domain) (r : CSMR ℓ Pt) (hOut : CsmrTightOK q n r)
    (hm : Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)))
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 :=
  fig8Tight_of_csmr_gen hw192 hPt t r hOut.1 hOut.2.1 hOut.2.2.1 hOut.2.2.2.1
    (fun st h => let hst := hOut.2.2.2.2 st h; ⟨hst.1, hst.2.trans (by
      have hm : maxForwardJumps ≤ 50000 := by decide
      calc q * maxForwardJumps ≤ q * 50000 := Nat.mul_le_mul_left q hm
        _ ≤ (q + 2) * 50000 := Nat.mul_le_mul_right 50000 (by omega))⟩) hm hvf

private theorem qenc_dl_ij_ct_bytes_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    (∀ x, adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inr x)) →
      x.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) ∧
    (∀ x, adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inr x) →
      x.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) := by
  have hfit := (fig8QinOf_hQin t ht).2
  have hctBound : ∀ (c : Fig8C Pt), (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n →
      (fig8CtV (ℓ := ℓ) c).2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9 := by
    rintro ⟨hdr, lc⟩ hc
    rcases hlc : lctV (ℓ := ℓ) (Pt := Pt) lc with ⟨idx, ⟨ser, tag⟩, saltV⟩
    have hlen : (BitCodec.encode lc).length = (BitCodec.encode idx).length + (9 * ser.length + 1) + 320 := by
      conv_lhs => rw [← lctOfV_lctV (ℓ := ℓ) (Pt := Pt) lc, hlc]
      exact encode_lctOfV_len_eq (ℓ := ℓ) (Pt := Pt) idx ser tag saltV
    rw [encode_prod_len, hlen] at hc; dsimp only [fig8CtV]; rw [hlc]; dsimp only; omega
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases t with (((_ | _) | ⟨p, c⟩) | _) | _ <;> dsimp only [fig8SmCodec, adaptQVal] at hx
    · nomatch hx
    · nomatch hx
    · injection hx with hx; injection hx with hx; injection hx with hx; subst hx
      exact hctBound c (by change (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ _ at hfit; simp only [List.length_cons, List.length_append] at hfit; omega)
    · nomatch hx
    · nomatch hx
  · rcases t with (((_ | _) | _) | ⟨p, c⟩) | _ <;> dsimp only [fig8SmCodec, adaptQVal] at hx
    · nomatch hx
    · nomatch hx
    · nomatch hx
    · injection hx with hx; injection hx with hx; subst hx
      exact hctBound c (by change (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ _ at hfit; simp only [List.length_cons, List.length_append] at hfit; omega)
    · nomatch hx

private abbrev CkaHdrCtTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @ckaHdrCtTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev CkaRecTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @cRecTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev CkaPosTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @posTy (Fig8CkaSig ℓ Pt)

private abbrev CkaPsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  CryptoGames.CKA.ckaPsTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private theorem liftQFree_cka_of_hasNoOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    {C : Crypto} {K : MlKem} {idOf : Party → IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {B0 : ℕ} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {sampMacro : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryMacro : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    {Γ' : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' t)
    (h : exprHasNoOps e = true) :
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) e) :=
  liftQFree_of_hasNoOps C K Dh encPt encT decT lam _
    (compilePureAuxExpr_hasNoOps
      (ckaAuxBundle (W := W) (idOf := idOf) (B0 := B0) (I := I) sampMacro queryMacro) e h)

private theorem liftQFree_cka_pair {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    {C : Crypto} {K : MlKem} {idOf : Party → IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {B0 : ℕ} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {sampMacro : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryMacro : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    {Γ' : List (Ty (Fig8CkaSig ℓ Pt))} {a b : Ty (Fig8CkaSig ℓ Pt)}
    {ea : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' a}
    {eb : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' b}
    (ha : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) ea))
    (hb : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) eb)) :
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair ea eb)) :=
  liftQFree_pair ha hb

private theorem liftQFree_cka_letE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    {C : Crypto} {K : MlKem} {idOf : Party → IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {B0 : ℕ} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {sampMacro : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryMacro : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    {Γ' : List (Ty (Fig8CkaSig ℓ Pt))} {a b : Ty (Fig8CkaSig ℓ Pt)}
    {ea : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' a}
    {eb : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (a :: Γ') b}
    (ha : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) ea))
    (hb : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) eb)) :
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.letE ea eb)) :=
  liftQFree_letE ha hb

private theorem gsCap_ite_of_both {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} {k : ℕ}
    (b : Bool)
    {x y : (mapTy (fSortCKA ℓ Pt) (cGsTy (CkaVpTblTy ℓ Pt γvT svT))).denote}
    (hx : GsCap (γvT := γvT) (svT := svT) k x)
    (hy : GsCap (γvT := γvT) (svT := svT) k y) :
    GsCap (γvT := γvT) (svT := svT) k (if b = true then x else y) := by
  cases b
  · exact hy
  · exact hx

/-! ### Parametric Engine `GPost` Lemmas (`ckaAuxBundle` over `fSortCKA ℓ Pt`) -/

section EngineParametric

variable {ℓ w B0 : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {C : Crypto} {K : MlKem} {idOf : Party → IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  (sampMacro : (s : I₁.smp.Samp) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
  (queryMacro : (g : I₁.Tag) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
  {γvT svT hsT : Ty (Fig8CkaSig ℓ Pt)}
  (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
    I₁ γvT svT (.base .ss) (.base .rs) hsT)

private def HooksTightOK (wCap : ℕ) : Prop :=
  (∀ {Γ'} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
    (γvE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' γvT)
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' svT)
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .t))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (hk.startRecv hE ctxE pE tE γvE σE tnE)))
      (fun _ y => ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) → rs.2.2 = [])) ∧
  (∀ {Γ'} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
    (ssE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .ss))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (.prod .nat (.opt (.base .t))))
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (hk.fsSend hE ctxE pE tE ssE hdrE mE pairE)))
      (fun _ y => ∀ ss' ct, y.1 = some (ss', ct) → ct.2.1.1.length ≤ sessOpByteCap ℓ)) ∧
  (∀ {Γ'} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
    (rsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .rs))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (.prod .nat (.opt (.base .t))))
    (eE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .ct))
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.opt (CkaRecTy ℓ Pt)))
    (_hrsQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) rsE))
    (_heQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) eE))
    (P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop),
    (∀ ρ, P ρ →
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) eE).eval
        ρ).2.1.1.length ≤ wCap) →
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (hk.fsRecv hE ctxE pE tE rsE hdrE eE recE)))
      (fun ρ y => ∀ rs' idx mOut, y.1 = some (some (rs', idx, mOut)) →
        rs'.2.2.length ≤
          ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
            rsE).eval ρ).2.2.length + maxForwardJumps ∧
        mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)) ∧
  (∀ (k : ℕ) {Γ'} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (oldE newE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (CkaVpTblTy ℓ Pt γvT svT))
    (_hnewQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) newE))
    (P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop),
    (∀ ρ, P ρ → VpCap (γvT := γvT) (svT := svT) k
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        newE).eval ρ)) →
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (hk.commit hE ctxE pE oldE newE)))
      (fun _ y => ∀ new', y.1 = some new' → VpCap (γvT := γvT) (svT := svT) k new')) ∧
  (∀ (k : ℕ) {Γ'} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (CkaVpTblTy ℓ Pt γvT svT))
    (_hvpQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) vpE))
    (P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop),
    (∀ ρ, P ρ → VpCap (γvT := γvT) (svT := svT) k
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        vpE).eval ρ)) →
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (hk.reveal hE ctxE pE vpE)))
      (fun _ y => ∀ st, y.1 = some st →
        st.2.2.2.2.2.2 ≤ k ∧
        vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
          st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps))

private theorem vSendStep1C_gpost {wCap k : ℕ}
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    {Γ'} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (CkaVpTblTy ℓ Pt γvT svT))
    (rE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.opt (.base .ccoins)))
    (hsQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) sE))
    (hhQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) hE))
    (hctxQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) ctxE))
    (hpQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) pE))
    (hrQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) rE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hsCap : ∀ ρ, P ρ → VpCap (γvT := γvT) (svT := svT) k
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        sE).eval ρ)) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (vSendStep1C hk hE ctxE pE sE rE)))
      (fun _ y => ∀ s1, y.1 = some s1 → VpCap (γvT := γvT) (svT := svT) (k + 1) s1) := by
  let _ := hHk
  dsimp only [vSendStep1C, compilePureAuxComp]
  have htupQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair hE (.pair ctxE (.pair pE (.pair sE rE))))) := by
    dsimp only [compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]
      at hhQF hctxQF hpQF hsQF hrQF ⊢
    simp only [hhQF, hctxQF, hpQF, hsQF, hrQF, Bool.and_self]
  refine GPost.liftReC_bind
    (GPost.liftReC_ret_qFree htupQF
      (Post := fun _ tup => VpCap (γvT := γvT) (svT := svT) k tup.2.2.2.1)
      fun ρ hp => hsCap ρ hp) ?_
  refine GPost.liftReC_ite GPost.trivial
    (GPost.liftReC_bind GPost.trivial
      (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial
        (fun _ _ _ _ => trivial)
        (GPost.liftReC_ret_qFree rfl fun _ _ _ h => by cases h)
        (GPost.liftReC_ret_qFree rfl fun ρ3 hp3 s1 hs1 => by
          rcases ρ3 with _ | ⟨gtss, _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩
          dsimp only [ckaAuxBundle, vpMk, vpId, vpVR, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
            envHd_cons, envTl_cons] at hs1 hp3
          injection hs1 with hs1; subst hs1
          rcases gtss with ⟨γ', T', σ', ss⟩
          rcases tup0 with ⟨h0, ctx0, p0, s0, r0⟩
          have h0cap : VpCap (γvT := γvT) (svT := svT) k s0 := hp3.1.1.1.2
          refine ⟨Nat.add_le_add_right h0cap.1 1,
            fun j hj => h0cap.2.1 j (Nat.lt_of_succ_lt hj), ?_⟩
          dsimp only
          rw [vrCostSum_step_none _ s0.2.2.2.2.2.2 s0.2.2.2.1 (h0cap.2.1 _ (Nat.lt_succ_self _))]
          exact h0cap.2.2.trans (Nat.mul_le_mul_right maxForwardJumps (Nat.le_succ k)))))
    (GPost.liftReC_ret_qFree rfl fun ρ1 hp1 s1 hs1 => by
      rcases ρ1 with _ | ⟨tup0, _⟩
      dsimp only [ckaAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
        envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hs1 hp1
      injection hs1 with hs1; subst hs1
      exact hp1.1.2.mono (Nat.le_succ k))

private theorem vSendC_gpost {wCap k : ℕ}
    (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    {Γ'} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (CkaVpTblTy ℓ Pt γvT svT))
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.opt (.base .ccoins)))
    (hhQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) hE))
    (hctxQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) ctxE))
    (hpQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) pE))
    (hsQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) sE))
    (hmQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) mE))
    (hpairQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) pairE))
    (hrQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) rE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hsCap : ∀ ρ, P ρ → VpCap (γvT := γvT) (svT := svT) k
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        sE).eval ρ)) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (vSendC hk hE ctxE pE sE mE pairE rE)))
      (fun _ y => ∀ st' ct, y.1 = some (st', ct) →
        VpCap (γvT := γvT) (svT := svT) (k + 1) st' ∧ ct.2.2.1.1.length ≤ sessOpByteCap ℓ) := by
  let _ := hans
  dsimp only [vSendC, compilePureAuxComp]
  have htupQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE (.pair pairE rE))))))) := by
    dsimp only [compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]
      at hhQF hctxQF hpQF hsQF hmQF hpairQF hrQF ⊢
    simp only [hhQF, hctxQF, hpQF, hsQF, hmQF, hpairQF, hrQF, Bool.and_self]
  refine GPost.liftReC_bind
    (GPost.liftReC_ret_qFree htupQF
      (Post := fun _ tup => VpCap (γvT := γvT) (svT := svT) k tup.2.2.2.1)
      fun ρ hp => hsCap ρ hp) ?_
  refine GPost.liftReC_bind
    (vSendStep1C_gpost sampMacro queryMacro hk hHk _ _ _ _ _ rfl rfl rfl rfl rfl
      fun ρ1 hp1 => by rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2) ?_
  refine GPost.liftReC_caseOpt
    (Qa := fun _ s1 => VpCap (γvT := γvT) (svT := svT) (k + 1) s1)
    (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
    (fun ρ2 s1 hp2 hs1 => by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2 s1 hs1)
    (GPost.liftReC_ret_qFree rfl fun _ _ _ _ h => by cases h)
    ?_
  refine GPost.liftReC_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
    (GPost.liftReE_qFree _ rfl fun _ _ => trivial)
    (fun _ _ _ _ => trivial)
    ?_ ?_
  · refine GPost.conseq
      (GPost.liftReE_pair
        (GPost.liftReE_some
          (GPost.liftReE_pair
            (GPost.liftReE_qFree _ rfl
              (Post := fun _ s1 => VpCap (γvT := γvT) (svT := svT) (k + 1) s1)
              fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp3.1.2)
            (GPost.liftReE_pair GPost.trivial
              (GPost.liftReE_compilePureAuxExpr_op
                (Qa := fun _ _ => True)
                (OpPre := fun _ _ => True)
                (OpPost := fun _ _ (e : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
                  e.2.1.1.length ≤ sessOpByteCap ℓ)
                (Post := fun _ e => e.2.1.1.length ≤ sessOpByteCap ℓ)
                (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
                CKAOp.defaultE .unit GPost.trivial defaultEExpr_gpost
                (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)))))
        GPost.trivial)
      (fun _ h => h)
      (fun _ _ _ ⟨⟨x, hx, hs1, _, hct⟩, _⟩ st' ct heq => by
        rw [hx] at heq; injection heq with heq; subst heq; exact ⟨hs1, hct⟩)
  · refine GPost.liftReC_bind (hHk.2.1 _ _ _ _ _ _ _ _)
      (GPost.liftReC_caseOpt
        (a := .prod (fsSendStT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt)))
        (Qa := fun _ vc => vc.2.2.1.1.length ≤ sessOpByteCap ℓ)
        (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
        (fun ρ5 vc hp5 hvc => by rcases ρ5 with _ | ⟨_, _⟩; exact hp5.2 vc.1 vc.2 hvc)
        (GPost.liftReC_ret_qFree rfl fun _ _ _ _ h => by cases h)
        (GPost.liftReC_ret_qFree
          (by dsimp only [vpSetVS, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur, vpTcurNat,
                Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
          fun ρ6 hp6 st' ct heq => by
            rcases ρ6 with _ | ⟨vc0, _ | ⟨_, _ | ⟨v0, _ | ⟨s1, _⟩⟩⟩⟩
            dsimp only [ckaAuxBundle, vpSetVS, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur, vpTcurNat,
              Expr.v0, Expr.v1, Expr.v2, Expr.v3,
              compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
              envHd_cons, envTl_cons] at heq hp6
            injection heq with heq
            rcases heq with ⟨rfl, rfl⟩
            exact ⟨hp6.1.1.1.2, hp6.2⟩))

private theorem vRecvStep1C_gpost {wCap k : ℕ}
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    {Γ'} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (CkaVpTblTy ℓ Pt γvT svT))
    (cE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (CkaHdrCtTy ℓ Pt))
    (hhQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) hE))
    (hctxQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) ctxE))
    (hpQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) pE))
    (hsQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) sE))
    (hcQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) cE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hsCap : ∀ ρ, P ρ →
      let s0 := (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        sE).eval ρ
      let t0 := ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        cE).eval ρ).1.1
      VpCap (γvT := γvT) (svT := svT) k s0 ∧ t0 ≤ s0.2.2.2.2.2.2 + 1) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (vRecvStep1C hk hE ctxE pE sE cE)))
      (fun ρ y => ∀ s1, y.1 = some (some s1) →
        VpCap (γvT := γvT) (svT := svT) (k + 1) s1 ∧
        ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          cE).eval ρ).1.1 ≤ s1.2.2.2.2.2.2 ∧
        vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
          s1.2.2.2.2.2.2 s1.2.2.2.1 ≤ k * maxForwardJumps) := by
  dsimp only [vRecvStep1C, compilePureAuxComp]
  have htupQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair hE (.pair ctxE (.pair pE (.pair sE cE))))) := by
    dsimp only [compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]
      at hhQF hctxQF hpQF hsQF hcQF ⊢
    simp only [hhQF, hctxQF, hpQF, hsQF, hcQF, Bool.and_self]
  refine GPost.liftReC_bind
    (GPost.liftReC_ret_qFree htupQF
      (Post := fun ρ tup =>
        tup.2.2.2.2 =
          (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
            cE).eval ρ ∧
        VpCap (γvT := γvT) (svT := svT) k tup.2.2.2.1 ∧
        tup.2.2.2.2.1.1 ≤ tup.2.2.2.1.2.2.2.2.2.2 + 1)
      fun ρ hp => ⟨rfl, hsCap ρ hp⟩) ?_
  refine GPost.liftReC_ite_qFree rfl ?_ ?_
  · refine GPost.liftReC_caseOpt
      (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.base .t))
      (Qe := fun _ _ => True) (Qa := fun _ _ => True)
      (GPost.liftReE_qFree _ rfl fun _ _ => trivial) (fun _ _ _ _ => trivial)
      (GPost.liftReC_ret_qFree rfl fun _ _ _ h => by cases h)
      (GPost.liftReC_bind (hHk.1 _ _ _ _ _ _ _)
        (GPost.liftReC_caseOpt
          (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
            (.opt (.prod γvT (.prod svT (.base .rs)))))
          (Qa := fun _ inner => ∀ γ' σ' rs, inner = some (γ', σ', rs) → rs.2.2 = [])
          (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
          (fun ρ4 inner hp4 hinner γ' σ' rs hsome => by
            rcases ρ4 with _ | ⟨_, _⟩
            exact hp4.2 γ' σ' rs (hinner.trans (congrArg some hsome)))
          (GPost.liftReC_ret_qFree rfl fun _ _ _ h => by cases h)
          (GPost.liftReC_caseOpt
            (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
              (.prod γvT (.prod svT (.base .rs))))
            (Qa := fun _ triple => triple.2.2.2.2 = [])
            (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
            (fun ρ5 triple hp5 htr => by
              rcases ρ5 with _ | ⟨_, _⟩
              exact hp5.2 triple.1 triple.2.1 triple.2.2 htr)
            (GPost.liftReC_ret_qFree rfl fun _ _ _ h => by cases h)
            (GPost.liftReC_ret_qFree
              (by dsimp only [vpMk, vpId, vpVS, vpVR, vpTcur, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                    compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
              fun ρ6 hp6 s1 hs1 => by
                rcases ρ6 with _ | ⟨gsr, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨tup0, ρ⟩⟩⟩⟩⟩
                dsimp only [ckaAuxBundle, vpMk, vpId, vpVS, vpVR, vpTcur, vpTcurNat,
                  Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
                  compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                  envHd_cons, envTl_cons] at hs1 hp6 ⊢
                injection hs1 with hs1; injection hs1 with hs1; subst hs1
                rcases gsr with ⟨γ', σ', rs⟩
                rcases tup0 with ⟨h0, ctx0, p0, s0, c0⟩
                obtain ⟨hcEq, hs0Cap, _⟩ := hp6.1.1.1.1.1.2
                have ht0 : c0.1.1 = s0.2.2.2.2.2.2 + 1 := Nat.eq_of_beq_eq_true hp6.1.1.1.1.2
                have hrsNil : rs.2.2 = [] := hp6.2
                have hcost0 : rs.2.2.length = 0 := by rw [hrsNil]; rfl
                have hsumEq : vrCostSum (fun r : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => r.2.2.length)
                    c0.1.1 (fun j => if j = c0.1.1 then some rs else s0.2.2.2.1 j) =
                    vrCostSum (fun r : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => r.2.2.length)
                      s0.2.2.2.2.2.2 s0.2.2.2.1 := by
                  rw [ht0]
                  exact vrCostSum_tset_succ_zero _ s0.2.2.2.2.2.2 s0.2.2.2.1 rs hcost0
                have hsumLe : vrCostSum (fun r : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => r.2.2.length)
                    c0.1.1 (fun j => if j = c0.1.1 then some rs else s0.2.2.2.1 j) ≤
                    k * maxForwardJumps := by
                  rw [hsumEq]; exact hs0Cap.2.2
                refine ⟨⟨ht0.le.trans (Nat.add_le_add_right hs0Cap.1 1), ?_,
                  hsumLe.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩, ?_, hsumLe⟩
                · intro j hj
                  dsimp only at hj ⊢
                  have hne : j ≠ c0.1.1 := Nat.ne_of_gt hj
                  simp only [hne, ↓reduceIte]
                  exact hs0Cap.2.1 j (lt_of_le_of_lt (Nat.le_of_lt (by rw [ht0]; exact Nat.lt_succ_self _)) hj)
                · dsimp only; rw [← hcEq]))))
  · refine GPost.liftReC_ret_qFree rfl fun ρ1 hp1 s1 hs1 => ?_
    rcases ρ1 with _ | ⟨tup0, ρ⟩
    dsimp only [ckaAuxBundle, vpTcurNat, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
      envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hs1 hp1 ⊢
    injection hs1 with hs1; injection hs1 with hs1; subst hs1
    rcases tup0 with ⟨h0, ctx0, p0, s0, c0⟩
    obtain ⟨⟨_, hcEq, hs0Cap, ht0Le⟩, ht0Ne⟩ := hp1
    have hne : c0.1.1 ≠ s0.2.2.2.2.2.2 + 1 := Nat.ne_of_beq_eq_false ht0Ne
    have ht0LeS : c0.1.1 ≤ s0.2.2.2.2.2.2 :=
      Nat.le_of_lt_succ (lt_of_le_of_ne ht0Le hne)
    exact ⟨hs0Cap.mono (Nat.le_succ k), by rw [← hcEq]; exact ht0LeS, hs0Cap.2.2⟩

private theorem vRecvC_gpost {wCap k : ℕ}
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    {Γ'} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (CkaVpTblTy ℓ Pt γvT svT))
    (cE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (CkaHdrCtTy ℓ Pt))
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.opt (CkaRecTy ℓ Pt)))
    (hhQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) hE))
    (hctxQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) ctxE))
    (hpQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) pE))
    (hsQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) sE))
    (hcQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) cE))
    (hrecQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) recE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hsCap : ∀ ρ, P ρ →
      VpCap (γvT := γvT) (svT := svT) k
        ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          sE).eval ρ) ∧
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        cE).eval ρ).2.2.1.1.length ≤ wCap) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (vRecvC hk hE ctxE pE sE cE recE)))
      (fun _ y => ∀ s2 t0 idx mOut, y.1 = some (some (s2, t0, idx, mOut)) →
        VpCap (γvT := γvT) (svT := svT) (k + 1) s2 ∧
        mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8) := by
  dsimp only [vRecvC, compilePureAuxComp]
  have htupQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE)))))) := by
    dsimp only [compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]
      at hhQF hctxQF hpQF hsQF hcQF hrecQF ⊢
    simp only [hhQF, hctxQF, hpQF, hsQF, hcQF, hrecQF, Bool.and_self]
  refine GPost.liftReC_bind
    (GPost.liftReC_ret_qFree htupQF
      (Post := fun _ tup =>
        VpCap (γvT := γvT) (svT := svT) k tup.2.2.2.1 ∧
        tup.2.2.2.2.1.2.2.1.1.length ≤ wCap)
      fun ρ hp => hsCap ρ hp) ?_
  have hCondQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (orE (sendsInE (vpId (.fst (.snd (.snd (.snd (.var .zero))))))
            (.fst (.fst (.fst (.snd (.snd (.snd (.snd (.var .zero)))))))))
          (.lt (.add (vpTcurNat (.fst (.snd (.snd (.snd (.var .zero)))))) (.nat 1))
            (.fst (.fst (.fst (.snd (.snd (.snd (.snd (.var .zero))))))))) :
          Expr _ (.prod hsT (.prod (cGsTy (CkaVpTblTy ℓ Pt γvT svT))
            (.prod .bool (.prod (CkaVpTblTy ℓ Pt γvT svT)
              (.prod (CkaHdrCtTy ℓ Pt) (.opt (CkaRecTy ℓ Pt)))))) :: Γ') .bool)) := by
    dsimp only [orE, sendsInE, boolEq, vpId, vpTcurNat, Expr.v0, Expr.v1, compilePureAuxExpr,
      LiftQFree, liftReX, inlOpsE, qFree]
    rfl
  refine GPost.liftReC_ite
    (GPost.liftReE_qFree _ hCondQF
      (Post := fun ρ1 b =>
        b = false → (envHd ρ1).2.2.2.2.1.1.1 ≤ (envHd ρ1).2.2.2.1.2.2.2.2.2.2 + 1)
      fun ρ1 _ hb => by
        rcases ρ1 with _ | ⟨tup0, _⟩
        dsimp only [ckaAuxBundle, orE, vpTcurNat, Expr.v0,
          compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envHd_cons] at hb ⊢
        split at hb
        · cases hb
        · exact Nat.le_of_not_lt (of_decide_eq_false hb))
    (GPost.liftReC_ret_qFree rfl fun _ _ _ _ _ _ h => by cases h)
    ?_
  let tup0Ty : Ty (Fig8CkaSig ℓ Pt) :=
    .prod hsT (.prod (cGsTy (CkaVpTblTy ℓ Pt γvT svT))
      (.prod .bool (.prod (CkaVpTblTy ℓ Pt γvT svT)
        (.prod (CkaHdrCtTy ℓ Pt) (.opt (CkaRecTy ℓ Pt))))))
  let tup0ATy := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) tup0Ty
  let step1ResATy := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
    (.prod (.opt (.opt (CkaVpTblTy ℓ Pt γvT svT))) hsT)
  let optVpATy := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.opt (CkaVpTblTy ℓ Pt γvT svT))
  let vpATy := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (CkaVpTblTy ℓ Pt γvT svT)
  let rsATy := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
    (.base CryptoGames.CKA.CKASort.rs)
  let fsResATy := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
    (.prod (.opt (.opt (.prod (.base CryptoGames.CKA.CKASort.rs)
      (.prod .nat (.base CryptoGames.CKA.CKASort.msg))))) hsT)
  let optVimATy := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
    (.opt (.prod (.base CryptoGames.CKA.CKASort.rs)
      (.prod .nat (.base CryptoGames.CKA.CKASort.msg))))
  let Γ0a := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'
  refine GPost.liftReC_bind
    (vRecvStep1C_gpost
      (Γ' := tup0Ty :: Γ')
      sampMacro queryMacro hk hHk _ _ _ _ _ rfl rfl rfl rfl rfl
      fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨_, _⟩
        exact ⟨hp1.1.2.1, hp1.2 rfl⟩)
    (GPost.liftReC_caseOpt
      (a := optVpATy)
      (Qa := fun (ρ2 : Env (step1ResATy :: tup0ATy :: Γ0a)) inner =>
        ∀ s1, inner = some s1 →
          VpCap (γvT := γvT) (svT := svT) (k + 1) s1 ∧
          (envHd (envTl ρ2)).2.2.2.2.1.1.1 ≤ s1.2.2.2.2.2.2 ∧
          vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
            s1.2.2.2.2.2.2 s1.2.2.2.1 ≤ k * maxForwardJumps)
      (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
      (fun ρ2 inner hp2 hinner s1 hs1 => by
        rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
        exact hp2.2 s1 (hinner.trans (congrArg some hs1)))
      (GPost.liftReC_ret_qFree rfl fun _ _ _ _ _ _ h => by cases h)
      (GPost.liftReC_caseOpt
        (a := vpATy)
        (Qa := fun (ρ3 : Env (optVpATy :: step1ResATy :: tup0ATy :: Γ0a)) s1 =>
          VpCap (γvT := γvT) (svT := svT) (k + 1) s1 ∧
          (envHd (envTl (envTl ρ3))).2.2.2.2.1.1.1 ≤ s1.2.2.2.2.2.2 ∧
          vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
            s1.2.2.2.2.2.2 s1.2.2.2.1 ≤ k * maxForwardJumps)
        (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
        (fun ρ3 s1 hp3 hs1 => by
          rcases ρ3 with _ | ⟨_, _⟩
          exact hp3.2 s1 hs1)
        (GPost.liftReC_ret_qFree rfl fun _ _ _ _ _ _ h => by cases h)
        (GPost.liftReC_caseOpt
          (a := rsATy)
          (Qa := fun (ρ4 : Env (vpATy :: optVpATy :: step1ResATy :: tup0ATy :: Γ0a)) v =>
            (envHd ρ4).2.2.2.1 (envHd (envTl (envTl (envTl ρ4)))).2.2.2.2.1.1.1 = some v)
          (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
          (fun ρ4 _ _ hv => by
            rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
            dsimp only [ckaAuxBundle, vpVR, compilePureAuxExpr, mapVarAux, Expr.eval,
              envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hv ⊢
            exact hv)
          (GPost.liftReC_ret_qFree rfl fun _ _ _ _ _ _ h => by cases h)
          (GPost.liftReC_bind
            (hHk.2.2.1 _ _ _ _ _ _ _ _ rfl rfl _ fun ρ5 hp5 => by
              rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
              exact hp5.1.1.1.1.1.2.2)
            (GPost.liftReC_caseOpt
              (a := optVimATy)
              (Qa := fun
                (ρ6 : Env (fsResATy :: rsATy :: vpATy :: optVpATy :: step1ResATy :: tup0ATy :: Γ0a))
                resInner =>
                ∀ v' idx mOut, resInner = some (v', idx, mOut) →
                  v'.2.2.length ≤ (envHd (envTl ρ6)).2.2.length + maxForwardJumps ∧
                  mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)
              (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
              (fun ρ6 inner hp6 hinner v' idx mOut hs => by
                rcases ρ6 with _ | ⟨_, _ | ⟨_, _⟩⟩
                exact hp6.2 v' idx mOut (hinner.trans (congrArg some hs)))
              (GPost.liftReC_ret_qFree rfl fun _ _ _ _ _ _ h => by cases h)
              (GPost.liftReC_caseOpt
                (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
                  (.prod (.base CryptoGames.CKA.CKASort.rs)
                    (.prod .nat (.base CryptoGames.CKA.CKASort.msg))))
                (Qa := fun
                  (ρ7 : Env
                    (optVimATy :: fsResATy :: rsATy :: vpATy :: optVpATy :: step1ResATy :: tup0ATy :: Γ0a))
                  vim =>
                  vim.1.2.2.length ≤ (envHd (envTl (envTl ρ7))).2.2.length + maxForwardJumps ∧
                  vim.2.2.1.2.1.length + optBytesLen vim.2.2.1.2.2.2 ≤ wCap + 8)
                (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
                (fun ρ7 vim hp7 hvim => by
                  rcases ρ7 with _ | ⟨_, _⟩
                  exact hp7.2 vim.1 vim.2.1 vim.2.2 hvim)
                (GPost.liftReC_ret_qFree rfl fun _ _ _ _ _ _ h => by cases h)
                (GPost.liftReC_ret_qFree
                  (by dsimp only [vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat,
                        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v7,
                        compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
                  fun ρ8 hp8 s2 t0' idx' mOut' heq => by
                    rcases ρ8 with _ | ⟨vim0, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _ | ⟨s1, _ | ⟨_, _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩⟩⟩⟩⟩⟩
                    dsimp only [ckaAuxBundle, vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur,
                      vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v7,
                      compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                      envHd_cons, envTl_cons] at heq hp8 ⊢
                    rcases vim0 with ⟨v', idx0, mOut0⟩
                    injection heq with heq; injection heq with heq
                    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
                    rcases tup0 with ⟨h0, ctx0, p0, s0, c0, rec0⟩
                    obtain ⟨hs1Cap, ht0Le, hvrSum⟩ := hp8.1.1.1.1.2
                    have hv0Eq : s1.2.2.2.1 c0.1.1 = some v0 := hp8.1.1.1.2
                    obtain ⟨hv'Len, hmLen⟩ := hp8.2
                    refine ⟨⟨hs1Cap.1, ?_, ?_⟩, hmLen⟩
                    · intro j hj
                      dsimp only at hj ⊢
                      have hne : j ≠ c0.1.1 := Nat.ne_of_gt (lt_of_le_of_lt ht0Le hj)
                      simp only [hne, ↓reduceIte]
                      exact hs1Cap.2.1 j hj
                    · dsimp only
                      have hupd := vrCostSum_tset_le
                        (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
                        s1.2.2.2.2.2.2 c0.1.1 s1.2.2.2.1 v0 v' maxForwardJumps hv0Eq hv'Len
                      have hmul : k * maxForwardJumps + maxForwardJumps =
                          (k + 1) * maxForwardJumps := by ring
                      exact hupd.trans (Nat.le_trans (Nat.add_le_add_right hvrSum _) (Nat.le_of_eq hmul)))))))))

private theorem commitEC_gpost {wCap k : ℕ}
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap) (L : ℕ)
    {Γ'} (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT))
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (oldE newE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (CkaVpTblTy ℓ Pt γvT svT))
    (posE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (CkaPosTy ℓ Pt))
    (hesQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) esE))
    (hsQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) sE))
    (hpQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) pE))
    (holdQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) oldE))
    (hnewQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) newE))
    (hposQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) posE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      GsCap (γvT := γvT) (svT := svT) k
        ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (esG esE)).eval ρ) ∧
      GsCap (γvT := γvT) (svT := svT) k
        ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          sE).eval ρ) ∧
      VpCap (γvT := γvT) (svT := svT) (k + 1)
        ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          newE).eval ρ)) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (commitEC hk L esE sE pE oldE newE posE)))
      (fun _ y =>
        GsCap (γvT := γvT) (svT := svT) (k + 1) y.2.1 ∧
        ∀ s_acc, y.1 = some s_acc → GsCap (γvT := γvT) (svT := svT) (k + 1) s_acc) := by
  dsimp only [commitEC, compilePureAuxComp]
  have haccQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (cAcceptE L sE pE newE posE)) := by
    dsimp only [cAcceptE, cDeleteE, cCompDeleteE, CryptoGames.SM.Engine.cCompSetE, cGsMk, cGsSt,
      cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks,
      cGsCorrs, CryptoGames.SM.maxAccGet, CryptoGames.SM.maxAccSet, maxN, leN, cRecPos,
      CryptoGames.SM.posEq, CryptoGames.SM.posSender, posEpoch, posIdx, boolEq, pGet, pSet,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hsQF hpQF hnewQF hposQF ⊢
    simp only [hsQF, hpQF, hnewQF, hposQF, Bool.and_self]
  have htupQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair esE (.pair (cAcceptE L sE pE newE posE) (.pair pE (.pair oldE newE))))) := by
    dsimp only [compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]
      at hesQF haccQF hpQF holdQF hnewQF ⊢
    simp only [hesQF, haccQF, hpQF, holdQF, hnewQF, Bool.and_self]
  refine GPost.liftReC_bind
    (GPost.liftReC_ret_qFree htupQF
      (Post := fun _ tup =>
        GsCap (γvT := γvT) (svT := svT) k tup.1.1 ∧
        GsCap (γvT := γvT) (svT := svT) (k + 1) tup.2.1 ∧
        VpCap (γvT := γvT) (svT := svT) (k + 1) tup.2.2.2.2)
      fun ρ hp => by
        obtain ⟨hesC, hsC, hnewC⟩ := hPre ρ hp
        refine ⟨hesC, ?_, hnewC⟩
        have hsC' := hsC.mono (Nat.le_succ k)
        dsimp only [cAcceptE, cDeleteE, cGsMk, cGsSt, pSet, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
          compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ]
        cases (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          pE).eval ρ
        · exact ⟨hnewC, hsC'.2⟩
        · exact ⟨hsC'.1, hnewC⟩)
    (GPost.liftReC_bind
      (hHk.2.2.2.1 (k + 1) _ _ _ _ _ rfl _ fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2.2.2)
      (GPost.liftReC_caseOpt
        (Qa := fun _ new' => VpCap (γvT := γvT) (svT := svT) (k + 1) new')
        (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
        (fun ρ2 new' hp2 hnew' => by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2 new' hnew')
        (GPost.liftReC_ret_qFree rfl fun ρ2 hp2 => by
          rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
          exact ⟨hp2.1.1.2.1.mono (Nat.le_succ k), fun _ h => by cases h⟩)
        (GPost.liftReC_ret_qFree
          (by dsimp only [cGsSetStP, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL,
                cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, pSet, esMk, esG,
                esAbort, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
          fun ρ3 hp3 => by
            rcases ρ3 with _ | ⟨new', _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩
            dsimp only [ckaAuxBundle, cGsSetStP, cGsMk, cGsSt, pSet, esMk, esG, esAbort,
              Expr.v0, Expr.v1, Expr.v2, Expr.v3,
              compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
              envHd_cons, envTl_cons] at hp3 ⊢
            rcases tup0 with ⟨es0, s1, p0, old0, new0⟩
            have hs1Cap := hp3.1.1.2.2.1
            refine ⟨hp3.1.1.2.1.mono (Nat.le_succ k), fun s_acc hs => ?_⟩
            injection hs with hs; subst hs
            cases p0
            · exact ⟨hp3.2, hs1Cap.2⟩
            · exact ⟨hs1Cap.1, hp3.2⟩)))

omit [BitCodec Pt] in
private theorem cLeakE_eval_fst {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ'}
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy vpT))
    (lE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')) :
    ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
      (cLeakE sE lE)).eval ρ).1 =
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        sE).eval ρ).1 := by
  dsimp only [ckaAuxBundle, cLeakE, cGsMk, cGsSt, Expr.v0,
    compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero]

omit [BitCodec Pt] in
private theorem expr_eval_ite {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (c : Expr O Γ .bool) (a b : Expr O Γ t) (ρ : Env Γ) :
    (Expr.ite c a b).eval ρ = if c.eval ρ = true then a.eval ρ else b.eval ρ := rfl

omit [BitCodec Pt] in
private theorem expr_eval_letE {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ a) (body : Expr O (a :: Γ) b) (ρ : Env Γ) :
    (Expr.letE e body).eval ρ = body.eval (.cons (e.eval ρ) ρ) := rfl

omit [BitCodec Pt] in
private theorem cEpMgmtE_eval_fst_of_eq_some {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ'} (Δ qep : ℕ)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy vpT))
    (pE badE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'))
    {s1 : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (cGsTy vpT)).denote}
    (hs1 : (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
      (cEpMgmtE Δ qep sE pE badE)).eval ρ = some s1) :
    s1.1 = ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
      sE).eval ρ).1 := by
  unfold cEpMgmtE at hs1
  dsimp only [compilePureAuxExpr] at hs1
  rw [expr_eval_letE, expr_eval_ite] at hs1
  split_ifs at hs1
  · rw [expr_eval_ite] at hs1
    split_ifs at hs1
    · cases hs1
    · rw [expr_eval_letE, expr_eval_ite] at hs1
      split_ifs at hs1
      · injection hs1 with hs1; subst hs1
        dsimp only [ckaAuxBundle, cGsMk, cGsSt, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
          envGet_zero]
        exact cLeakE_eval_fst sampMacro queryMacro (.fst .v0) _ _
      · injection hs1 with hs1; subst hs1; rfl
  · rw [expr_eval_ite] at hs1
    split_ifs at hs1
    · cases hs1
    · injection hs1 with hs1; subst hs1; rfl

omit [BitCodec Pt] in
private theorem gsCap_of_cEpMgmtE_eq_some {k' : ℕ} {Γ'} (Δ qep : ℕ)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (pE badE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'))
    {s1 : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (cGsTy (CkaVpTblTy ℓ Pt γvT svT))).denote}
    (hs1 : (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
      (cEpMgmtE Δ qep sE pE badE)).eval ρ = some s1)
    (hCap : GsCap (γvT := γvT) (svT := svT) k'
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        sE).eval ρ)) :
    GsCap (γvT := γvT) (svT := svT) k' s1 := by
  have hfst := cEpMgmtE_eval_fst_of_eq_some (W := W) (I := I) sampMacro queryMacro
    Δ qep sE pE badE ρ hs1
  dsimp only [GsCap] at hCap ⊢
  rwa [hfst]

omit [BitCodec Pt] in
private theorem liftQFree_cEpMgmtE {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ'} (Δ qep : ℕ)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy vpT))
    (pE badE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (hs : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) sE))
    (hp : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) pE))
    (hbad : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) badE)) :
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (cEpMgmtE Δ qep sE pE badE)) := by
  dsimp only [LiftQFree] at hs hp hbad ⊢
  dsimp only [cEpMgmtE, sendsInE, boolEq, cSafeChE, CryptoGames.SM.healedByE, leN,
    cLeakE, CryptoGames.SM.maxOptE, maxN, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx,
    cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, pGet, pSet,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    compilePureAuxExpr, liftReX, inlOpsE, qFree] at hs hp hbad ⊢
  simp only [hs, hp, hbad, Bool.and_self]

omit [BitCodec Pt] in
private theorem liftQFree_leakDoomE {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ'} (L : ℕ) (π : Policy)
    (gE g'E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy vpT))
    (hg : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) gE))
    (hg' : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) g'E)) :
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (leakDoomE L π gE g'E)) := by
  dsimp only [LiftQFree] at hg hg' ⊢
  rcases π with ⟨_, _ | _, _⟩ <;> (
    dsimp only [Fig8CkaSig, leakDoomE, cGsLeaks, cGsEpoch, cGsTL, pGet, optNatLit,
      CryptoGames.SM.ltOptE, CryptoGames.SM.healedByE, leN, maxN, boolEq, orE,
      Expr.v0, Expr.v1, Expr.v2,
      compilePureAuxExpr, liftReX, inlOpsE, qFree] at hg hg' ⊢
    simp only [hg, hg', Bool.and_self])

private theorem transmitEC_gpost {wCap k : ℕ}
    (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    (L Δ qep : ℕ) (π : Policy)
    {Γ'} (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (hesQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) esE))
    (hargQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) argE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      GsCap (γvT := γvT) (svT := svT) k
        ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (esG esE)).eval ρ)) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (transmitEC hk L Δ qep π esE argE)))
      (fun _ y =>
        GsCap (γvT := γvT) (svT := svT) (k + 1) y.2.1 ∧
        ∀ hc, y.1 = some hc → hc.2.2.1.1.length ≤ sessOpByteCap ℓ) := by
  dsimp only [transmitEC, compilePureAuxComp]
  have htupQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair esE argE)) := by
    dsimp only [compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hesQF hargQF ⊢
    simp only [hesQF, hargQF, Bool.and_self]
  refine GPost.liftReC_bind
    (GPost.liftReC_ret_qFree htupQF
      (Post := fun _ tup => GsCap (γvT := γvT) (svT := svT) k tup.1.1)
      fun ρ hp => hPre ρ hp)
    (GPost.liftReC_ite_qFree rfl
      (GPost.liftReC_ret_qFree rfl fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨_, _⟩
        exact ⟨hp1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
      (GPost.liftReC_caseOpt
        (Qe := fun _ opt => ∀ s1, opt = some s1 → GsCap (γvT := γvT) (svT := svT) k s1)
        (Qa := fun _ s1 => GsCap (γvT := γvT) (svT := svT) k s1)
        (GPost.liftReE_qFree _
          (liftQFree_cEpMgmtE (W := W) (K := K) (decT := decT) (I := I)
            (vpT := CkaVpTblTy ℓ Pt γvT svT) sampMacro queryMacro
            Δ qep (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
            (isSomeE (.snd (.snd (.snd (.var .zero))))) rfl rfl
            (by dsimp only [isSomeE, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl))
          fun ρ1 hp1 s1 hs1 => by
            refine gsCap_of_cEpMgmtE_eq_some (W := W) (I := I) sampMacro queryMacro
              Δ qep (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
              (isSomeE (.snd (.snd (.snd (.var .zero))))) ρ1 hs1 ?_
            rcases ρ1 with _ | ⟨tup0, _⟩
            exact hp1.1.2)
        (fun _ s1 _ h => h s1 rfl)
        (GPost.liftReC_ret_qFree rfl fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨_, _⟩
          exact ⟨hp1.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
        (GPost.liftReC_ite_qFree
          (liftQFree_leakDoomE (W := W) (K := K) (decT := decT) (I := I)
            (vpT := CkaVpTblTy ℓ Pt γvT svT) sampMacro queryMacro
            L π (esG (.fst (.var (.succ .zero)))) (.var .zero) rfl rfl)
          (GPost.liftReC_ret_qFree rfl
            fun ρ2 hp2 => by
              rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
              dsimp only [ckaAuxBundle, esSetAbort, esMk, esG, Expr.v0, Expr.v1,
                compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                envHd_cons, envTl_cons] at hp2 ⊢
              exact ⟨hp2.1.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
          (GPost.liftReC_bind
            (vSendC_gpost sampMacro queryMacro hk hans hHk _ _ _ _ _ _ _
              rfl rfl rfl
              (by dsimp only [pGet, cGsSt, Expr.v0, Expr.v1, compilePureAuxExpr, LiftQFree,
                    liftReX, inlOpsE, qFree]; rfl)
              rfl rfl rfl
              fun ρ2 hp2 => by
                rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
                dsimp only [ckaAuxBundle, pGet, cGsSt, Expr.v0, Expr.v1,
                  compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons]
                exact hp2.1.2.pGet_vpCap _)
            (GPost.liftReC_caseOpt
              (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
                (.prod (CkaVpTblTy ℓ Pt γvT svT) (CkaHdrCtTy ℓ Pt)))
              (Qa := fun _ sc =>
                VpCap (γvT := γvT) (svT := svT) (k + 1) sc.1 ∧ sc.2.2.2.1.1.length ≤ sessOpByteCap ℓ)
              (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
              (fun ρ3 sc hp3 hsc => by rcases ρ3 with _ | ⟨_, _⟩; exact hp3.2 sc.1 sc.2 hsc)
              (GPost.liftReC_ret_qFree rfl
                fun ρ3 hp3 => by
                  rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
                  dsimp only [ckaAuxBundle, esMk, esG, Expr.v0, Expr.v1, Expr.v2,
                    compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                    envHd_cons, envTl_cons] at hp3 ⊢
                  exact ⟨hp3.1.1.1.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
              (GPost.liftReC_ret_qFree
                (by exact liftQFree_cka_of_hasNoOps _ rfl)
                fun ρ4 hp4 => by
                  rcases ρ4 with _ | ⟨sc0, _ | ⟨_, _ | ⟨s1, _ | ⟨tup0, _⟩⟩⟩⟩
                  have hsCap : GsCap (γvT := γvT) (svT := svT) (k + 1) s1 :=
                    hp4.1.1.1.2.mono (Nat.le_succ k)
                  have hstCap : VpCap (γvT := γvT) (svT := svT) (k + 1) sc0.1 := hp4.2.1
                  refine ⟨?_, fun hc hhc => ?_⟩
                  · dsimp only [ckaAuxBundle, esMk, cRecordE, cGsMk, cGsSt, pSet,
                      Expr.v0, Expr.v2, Expr.v3,
                      compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, GsCap]
                    cases tup0.2.1
                    · exact ⟨hstCap, hsCap.2⟩
                    · exact ⟨hsCap.1, hstCap⟩
                  · dsimp only [ckaAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
                      envGet_zero] at hhc
                    injection hhc with hhc; subst hhc; exact hp4.2.2))))))

private theorem challEC_gpost {wCap k : ℕ}
    (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    (L Δ qep : ℕ)
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)) (π : Policy)
    (hcfgOK : ∀ {Γ'} (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) tE) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (cfg.challOKE tE)))
    (hcfgMsg : ∀ {Γ'} (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
      (m0E m1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .msg)),
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) tE) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) bE) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) m0E) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) m1E) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (cfg.challMsgE tE bE m0E m1E)))
    {Γ'} (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (hesQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) esE))
    (hargQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) argE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      GsCap (γvT := γvT) (svT := svT) k
        ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (esG esE)).eval ρ)) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (challEC hk L Δ qep cfg π esE argE)))
      (fun _ y =>
        GsCap (γvT := γvT) (svT := svT) (k + 1) y.2.1 ∧
        ∀ hc, y.1 = some hc → hc.2.2.1.1.length ≤ sessOpByteCap ℓ) := by
  dsimp only [challEC, compilePureAuxComp]
  have htupQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair esE argE)) := by
    dsimp only [compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hesQF hargQF ⊢
    simp only [hesQF, hargQF, Bool.and_self]
  refine GPost.liftReC_bind
    (GPost.liftReC_ret_qFree htupQF
      (Post := fun _ tup => GsCap (γvT := γvT) (svT := svT) k tup.1.1)
      fun ρ hp => hPre ρ hp)
    (GPost.liftReC_ite_qFree rfl
      (GPost.liftReC_ret_qFree rfl fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨_, _⟩
        exact ⟨hp1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
      (GPost.liftReC_caseOpt
        (Qe := fun _ opt => ∀ s1, opt = some s1 → GsCap (γvT := γvT) (svT := svT) k s1)
        (Qa := fun _ s1 => GsCap (γvT := γvT) (svT := svT) k s1)
        (GPost.liftReE_qFree _
          (liftQFree_cEpMgmtE (W := W) (K := K) (decT := decT) (I := I)
            (vpT := CkaVpTblTy ℓ Pt γvT svT) sampMacro queryMacro
            Δ qep (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
            (isSomeE (.snd (.snd (.snd (.snd (.var .zero)))))) rfl rfl
            (by dsimp only [isSomeE, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl))
          fun ρ1 hp1 s1 hs1 => by
            refine gsCap_of_cEpMgmtE_eq_some (W := W) (I := I) sampMacro queryMacro
              Δ qep (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
              (isSomeE (.snd (.snd (.snd (.snd (.var .zero)))))) ρ1 hs1 ?_
            rcases ρ1 with _ | ⟨tup0, _⟩
            exact hp1.1.2)
        (fun _ s1 _ h => h s1 rfl)
        (GPost.liftReC_ret_qFree rfl fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨_, _⟩
          exact ⟨hp1.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
        (GPost.liftReC_ite GPost.trivial
          (GPost.liftReC_ret_qFree rfl fun ρ2 hp2 => by
            rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
            exact ⟨hp2.1.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
          (GPost.liftReC_ite_qFree
            (liftQFree_leakDoomE (W := W) (K := K) (decT := decT) (I := I)
              (vpT := CkaVpTblTy ℓ Pt γvT svT) sampMacro queryMacro
              L π (esG (.fst (.var (.succ .zero)))) (.var .zero) rfl rfl)
            (GPost.liftReC_ret_qFree rfl
              fun ρ3 hp3 => by
                rcases ρ3 with _ | ⟨_, _ | ⟨_, _⟩⟩
                dsimp only [ckaAuxBundle, esSetAbort, esMk, esG, Expr.v0, Expr.v1,
                  compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                  envHd_cons, envTl_cons] at hp3 ⊢
                exact ⟨hp3.1.1.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
            (GPost.liftReC_bind
              (vSendC_gpost sampMacro queryMacro hk hans hHk _ _ _ _ _ _ _
                rfl rfl rfl
                (by dsimp only [pGet, cGsSt, Expr.v0, Expr.v1, compilePureAuxExpr, LiftQFree,
                      liftReX, inlOpsE, qFree]; rfl)
                (hcfgMsg _ _ _ _
                  (by dsimp only [pGet, cGsEpoch, Expr.v0, Expr.v1, compilePureAuxExpr, LiftQFree,
                        liftReX, inlOpsE, qFree]; rfl)
                  rfl rfl rfl)
                rfl rfl
                fun ρ3 hp3 => by
                  rcases ρ3 with _ | ⟨_, _ | ⟨_, _⟩⟩
                  dsimp only [ckaAuxBundle, pGet, cGsSt, Expr.v0, Expr.v1,
                    compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons]
                  exact hp3.1.1.2.pGet_vpCap _)
              (GPost.liftReC_caseOpt
                (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
                  (.prod (CkaVpTblTy ℓ Pt γvT svT) (CkaHdrCtTy ℓ Pt)))
                (Qa := fun _ sc =>
                  VpCap (γvT := γvT) (svT := svT) (k + 1) sc.1 ∧ sc.2.2.2.1.1.length ≤ sessOpByteCap ℓ)
                (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
                (fun ρ4 sc hp4 hsc => by rcases ρ4 with _ | ⟨_, _⟩; exact hp4.2 sc.1 sc.2 hsc)
                (GPost.liftReC_ret_qFree rfl
                  fun ρ4 hp4 => by
                    rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
                    dsimp only [ckaAuxBundle, esMk, esG, Expr.v0, Expr.v1, Expr.v2,
                      compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                      envHd_cons, envTl_cons] at hp4 ⊢
                    exact ⟨hp4.1.1.1.1.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
                (GPost.liftReC_ret_qFree
                  (by
                    unfold esMk cRecordE
                    exact liftQFree_cka_pair rfl
                      (liftQFree_cka_pair
                        (liftQFree_cka_letE
                          (liftQFree_cka_pair rfl
                            (liftQFree_cka_pair rfl
                              (liftQFree_cka_pair rfl
                                (liftQFree_cka_pair
                                  (liftQFree_cka_pair
                                    (liftQFree_cka_of_hasNoOps _ rfl)
                                    (liftQFree_cka_pair
                                      (hcfgMsg _ _ _ _
                                        (liftQFree_cka_of_hasNoOps _ rfl)
                                        rfl rfl rfl)
                                      rfl))
                                  rfl))))
                          (liftQFree_cka_of_hasNoOps _ rfl))
                        rfl))
                  fun ρ5 hp5 => by
                    let _ := @hcfgOK
                    rcases ρ5 with _ | ⟨sc0, _ | ⟨_, _ | ⟨s1, _ | ⟨tup0, _⟩⟩⟩⟩
                    have hsCap : GsCap (γvT := γvT) (svT := svT) (k + 1) s1 :=
                      hp5.1.1.1.1.2.mono (Nat.le_succ k)
                    have hstCap : VpCap (γvT := γvT) (svT := svT) (k + 1) sc0.1 := hp5.2.1
                    refine ⟨?_, fun hc hhc => ?_⟩
                    · dsimp only [ckaAuxBundle, esMk, cRecordE, cGsMk, cGsSt, pSet,
                        Expr.v0, Expr.v2, Expr.v3,
                        compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, GsCap]
                      cases tup0.2.1
                      · exact ⟨hstCap, hsCap.2⟩
                      · exact ⟨hsCap.1, hstCap⟩
                    · dsimp only [ckaAuxBundle, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval,
                        envGet_zero] at hhc
                      injection hhc with hhc; subst hhc; exact hp5.2.2)))))))

private theorem deliverEC_gpost {wCap k : ℕ}
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    (L maxSkip : ℕ) (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {Γ'} (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (.prod .bool (CkaHdrCtTy ℓ Pt)))
    (hesQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) esE))
    (hargQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) argE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      GsCap (γvT := γvT) (svT := svT) k
        ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (esG esE)).eval ρ) ∧
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        argE).eval ρ).2.2.2.1.1.length ≤ wCap) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (deliverEC hk L maxSkip cfg esE argE)))
      (fun _ y =>
        GsCap (γvT := γvT) (svT := svT) (k + 1) y.2.1 ∧
        ∀ rr ep idx mo m', y.1 = some rr → rr = .inr (ep, idx, mo) → mo = some m' →
          m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ wCap + 8) := by
  dsimp only [deliverEC, compilePureAuxComp]
  have htupQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair esE argE)) := by
    dsimp only [compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hesQF hargQF ⊢
    simp only [hesQF, hargQF, Bool.and_self]
  refine GPost.liftReC_bind
    (GPost.liftReC_ret_qFree htupQF
      (Post := fun _ tup =>
        GsCap (γvT := γvT) (svT := svT) k tup.1.1 ∧
        tup.2.2.2.2.1.1.length ≤ wCap)
      fun ρ hp => hPre ρ hp)
    (GPost.liftReC_ite GPost.trivial
      (GPost.liftReC_ret_qFree rfl fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨_, _⟩
        exact ⟨hp1.1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h => by cases h⟩)
      (GPost.liftReC_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
        GPost.trivial (fun _ _ _ _ => trivial)
        (GPost.liftReC_ret_qFree rfl fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨_, _⟩
          exact ⟨hp1.1.1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h => by cases h⟩)
        (GPost.liftReC_bind
          (vRecvC_gpost sampMacro queryMacro hk hHk _ _ _ _ _ _ rfl rfl rfl
            (by dsimp only [pGet, cGsSt, esG, Expr.v0, Expr.v1, compilePureAuxExpr, LiftQFree,
                  liftReX, inlOpsE, qFree]; rfl)
            rfl rfl fun ρ2 hp2 => by
              rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
              dsimp only [ckaAuxBundle, pGet, cGsSt, esG, Expr.v0, Expr.v1,
                compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                envHd_cons, envTl_cons] at hp2 ⊢
              exact ⟨hp2.1.1.2.1.pGet_vpCap _, hp2.1.1.2.2⟩)
          (GPost.liftReC_caseOpt
            (Qa := fun _ resInner => ∀ s2 t0 idx mOut, resInner = some (s2, t0, idx, mOut) →
              VpCap (γvT := γvT) (svT := svT) (k + 1) s2 ∧
              mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)
            (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
            (fun ρ3 inner hp3 hinner s2 t0 idx mOut hs => by
              rcases ρ3 with _ | ⟨_, _⟩
              exact hp3.2 s2 t0 idx mOut (hinner.trans (congrArg some hs)))
            (GPost.liftReC_ret_qFree rfl fun ρ3 hp3 => by
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
              dsimp only [ckaAuxBundle, esMk, esG, Expr.v0, Expr.v1, Expr.v2,
                compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                envHd_cons, envTl_cons] at hp3 ⊢
              exact ⟨hp3.1.1.1.1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h => by cases h⟩)
            (GPost.liftReC_caseOpt
              (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
                (.prod (CkaVpTblTy ℓ Pt γvT svT) (.prod .nat (.prod .nat (.base .msg)))))
              (Qa := fun _ stim =>
                VpCap (γvT := γvT) (svT := svT) (k + 1) stim.1 ∧
                stim.2.2.2.1.2.1.length + optBytesLen stim.2.2.2.1.2.2.2 ≤ wCap + 8)
              (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
              (fun ρ4 stim hp4 hstim => by
                rcases ρ4 with _ | ⟨_, _⟩
                exact hp4.2 stim.1 stim.2.1 stim.2.2.1 stim.2.2.2 hstim)
              (GPost.liftReC_ret_qFree rfl
                fun ρ4 hp4 => by
                  rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩⟩
                  refine ⟨?_, fun _ _ _ _ _ h hr => by
                    dsimp only [ckaAuxBundle, compilePureAuxExpr, mapVarAux, Expr.eval] at h
                    injection h with h; subst h; cases hr⟩
                  have hs0 : GsCap (γvT := γvT) (svT := svT) (k + 1) tup0.1.1 :=
                    hp4.1.1.1.1.1.2.1.mono (Nat.le_succ k)
                  dsimp only [ckaAuxBundle, esMk, esG, cGsSetWin, cGsMk, cGsSt,
                    Expr.v0, Expr.v3, Expr.v4, compilePureAuxExpr, mapVarAux, expr_eval_ite,
                    Expr.eval, envGet_zero, envGet_succ]
                  exact gsCap_ite_of_both _ hs0 hs0)
              (GPost.liftReC_bind
                (commitEC_gpost sampMacro queryMacro hk hHk L _ _ _ _ _ _
                  rfl rfl rfl
                  (by exact liftQFree_cka_of_hasNoOps _ rfl)
                  rfl rfl
                  fun ρ5 hp5 => by
                    rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
                    dsimp only [ckaAuxBundle, esSetH, esMk, esG,
                      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
                      compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                      envHd_cons, envTl_cons] at hp5 ⊢
                    exact ⟨hp5.1.1.1.1.1.2.1, hp5.1.1.1.1.1.2.1, hp5.2.1⟩)
                (GPost.liftReC_caseOpt
                  (Qa := fun _ s_acc => GsCap (γvT := γvT) (svT := svT) (k + 1) s_acc)
                  (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
                  (fun ρ6 s_acc hp6 hs => by rcases ρ6 with _ | ⟨_, _⟩; exact hp6.2.2 s_acc hs)
                  (GPost.liftReC_ret_qFree rfl fun ρ6 hp6 => by
                    rcases ρ6 with _ | ⟨_, _⟩
                    exact ⟨hp6.1.2.1, fun _ _ _ _ _ h => by cases h⟩)
                  (GPost.conseq
                    (GPost.liftReE_pair
                      (Qa := fun _ (opt : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt))
                          (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) =>
                        ∃ x, opt = some x ∧ ∀ ep idx mo mOut, x = .inr (ep, idx, mo) →
                          mo = some mOut → mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)
                      (Qb := fun _ (esOut : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
                          (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)).denote) =>
                        GsCap (γvT := γvT) (svT := svT) (k + 1) esOut.1)
                      (GPost.liftReE_some
                        (GPost.liftReE_qFree _
                          (by exact liftQFree_cka_of_hasNoOps _ rfl)
                          (Post := fun _ (rr : (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) =>
                            ∀ ep idx mo mOut, rr = .inr (ep, idx, mo) → mo = some mOut →
                              mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)
                          fun ρ7 hp7 => by
                            have hmCap : (envHd (envTl (envTl ρ7))).2.2.2.1.2.1.length +
                                optBytesLen (envHd (envTl (envTl ρ7))).2.2.2.1.2.2.2 ≤ wCap + 8 :=
                              hp7.1.1.2.2
                            refine fun ep idx mo mOut hrr hmo => ?_
                            dsimp only [ckaAuxBundle, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                              Expr.v5, Expr.v6, compilePureAuxExpr, mapVarAux, expr_eval_ite,
                              Expr.eval] at hrr
                            simp only [envGet_succ_eq_tl, envGet_zero_eq_hd] at hrr
                            injection hrr with hrr
                            have hmoEq := (Prod.mk.inj (Prod.mk.inj hrr).2).2
                            rw [← hmoEq] at hmo
                            revert hmo
                            split
                            · intro hmo; nomatch hmo
                            · intro hmo; injection hmo with hmo; subst hmo; exact hmCap))
                      (GPost.liftReE_letE
                        (Qa := fun _ (eg : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
                            (.prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)
                              (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))).denote) =>
                          True ∧ GsCap (γvT := γvT) (svT := svT) (k + 1) eg.2)
                        (GPost.liftReE_pair
                          (Qa := fun _ _ => True)
                          (Qb := fun _ g0 => GsCap (γvT := γvT) (svT := svT) (k + 1) g0)
                          GPost.trivial
                          (GPost.liftReE_ite GPost.trivial
                            (GPost.liftReE_qFree _
                              (by exact liftQFree_cka_of_hasNoOps _ rfl)
                              fun ρ7 hp7 => by
                                rcases ρ7 with _ | ⟨s_acc, _⟩
                                have hsAcc : GsCap (γvT := γvT) (svT := svT) (k + 1) s_acc :=
                                  hp7.1.2
                                dsimp only [ckaAuxBundle, cGsSetWin, cGsMk, cGsSt, Expr.v0,
                                  compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, GsCap]
                                  at hsAcc ⊢
                                exact hsAcc)
                            (GPost.liftReE_qFree _ rfl
                              fun ρ7 hp7 => by
                                rcases ρ7 with _ | ⟨s_acc, _⟩
                                exact hp7.1.2)))
                        (GPost.liftReE_qFree _ rfl
                          (Post := fun _ (esOut : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
                              (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)).denote) =>
                            GsCap (γvT := γvT) (svT := svT) (k + 1) esOut.1)
                          fun ρ8 hp8 => by
                            rcases ρ8 with _ | ⟨eg0, _⟩
                            exact hp8.2.2)))
                    (fun _ h => h)
                    (fun _ _ _ ⟨⟨x, hx, hmsg⟩, hg⟩ =>
                      ⟨hg, fun rr ep idx mo m' h1 h2 h3 => by
                        rw [hx] at h1; injection h1 with h1; subst h1
                        exact hmsg ep idx mo m' h2 h3⟩)))))))))

private theorem injectEC_gpost {wCap k : ℕ}
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    (L Δ qep : ℕ) (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hcfgInj : ∀ {Γ'} (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) tE) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (cfg.injectFullE tE)))
    {Γ'} (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT))
    (argE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (.prod .bool (CkaHdrCtTy ℓ Pt)))
    (hesQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) esE))
    (hargQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) argE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      GsCap (γvT := γvT) (svT := svT) k
        ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (esG esE)).eval ρ) ∧
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        argE).eval ρ).2.2.2.1.1.length ≤ wCap) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (injectEC hk L Δ qep cfg esE argE)))
      (fun _ y =>
        GsCap (γvT := γvT) (svT := svT) (k + 1) y.2.1 ∧
        ∀ rr ep idx mo m', y.1 = some rr → rr = .inr (ep, idx, mo) → mo = some m' →
          m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ wCap + 8) := by
  dsimp only [injectEC, compilePureAuxComp]
  have htupQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair esE argE)) := by
    dsimp only [compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hesQF hargQF ⊢
    simp only [hesQF, hargQF, Bool.and_self]
  refine GPost.liftReC_bind
    (GPost.liftReC_ret_qFree htupQF
      (Post := fun _ tup =>
        GsCap (γvT := γvT) (svT := svT) k tup.1.1 ∧
        tup.2.2.2.2.1.1.length ≤ wCap)
      fun ρ hp => hPre ρ hp)
    (GPost.liftReC_ite GPost.trivial
      (GPost.liftReC_ret_qFree rfl fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨_, _⟩
        exact ⟨hp1.1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h => by cases h⟩)
      (GPost.liftReC_bind
        (vRecvC_gpost sampMacro queryMacro hk hHk _ _ _ _ _ _
          rfl rfl rfl
          (by dsimp only [pGet, cGsSt, esG, Expr.v0, compilePureAuxExpr, LiftQFree,
                liftReX, inlOpsE, qFree]; rfl)
          rfl rfl
          fun ρ1 hp1 => by
            rcases ρ1 with _ | ⟨_, _⟩
            dsimp only [ckaAuxBundle, pGet, cGsSt, esG, Expr.v0, Expr.v1,
              compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
              envHd_cons] at hp1 ⊢
            exact ⟨hp1.1.2.1.pGet_vpCap _, hp1.1.2.2⟩)
        (GPost.liftReC_caseOpt
          (Qa := fun _ resInner => ∀ s2 t0 idx mOut, resInner = some (s2, t0, idx, mOut) →
            VpCap (γvT := γvT) (svT := svT) (k + 1) s2 ∧
            mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)
          (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
          (fun ρ2 inner hp2 hinner s2 t0 idx mOut hs => by
            rcases ρ2 with _ | ⟨_, _⟩
            exact hp2.2 s2 t0 idx mOut (hinner.trans (congrArg some hs)))
          (GPost.liftReC_ret_qFree rfl
            fun ρ2 hp2 => by
              rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
              dsimp only [ckaAuxBundle, esMk, esG, Expr.v0, Expr.v1,
                compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                envHd_cons, envTl_cons] at hp2 ⊢
              exact ⟨hp2.1.1.1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h => by cases h⟩)
          (GPost.liftReC_caseOpt
            (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
              (.prod (CkaVpTblTy ℓ Pt γvT svT) (.prod .nat (.prod .nat (.base .msg)))))
            (Qa := fun _ stim =>
              VpCap (γvT := γvT) (svT := svT) (k + 1) stim.1 ∧
              stim.2.2.2.1.2.1.length + optBytesLen stim.2.2.2.1.2.2.2 ≤ wCap + 8)
            (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
            (fun ρ3 stim hp3 hstim => by
              rcases ρ3 with _ | ⟨_, _⟩
              exact hp3.2 stim.1 stim.2.1 stim.2.2.1 stim.2.2.2 hstim)
            (GPost.liftReC_ret_qFree rfl
              fun ρ3 hp3 => by
                rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
                dsimp only [ckaAuxBundle, esSetH, esMk, esG, Expr.v0, Expr.v1, Expr.v2,
                  compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                  envHd_cons, envTl_cons] at hp3 ⊢
                exact ⟨hp3.1.1.1.1.2.1.mono (Nat.le_succ k),
                  fun _ _ _ _ _ h hr => by
                    injection h with h; subst h; cases hr⟩)
            (GPost.liftReC_ite GPost.trivial
              (GPost.liftReC_ret_qFree rfl
                fun ρ4 hp4 => by
                  rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
                  dsimp only [ckaAuxBundle, esSetH, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                    compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                    envHd_cons, envTl_cons] at hp4 ⊢
                  exact ⟨hp4.1.1.1.1.1.2.1.mono (Nat.le_succ k),
                    fun _ _ _ _ _ h hr => by
                      injection h with h; subst h; cases hr⟩)
              (GPost.liftReC_ite GPost.trivial
                (GPost.liftReC_bind
                  (commitEC_gpost sampMacro queryMacro hk hHk L _ _ _ _ _ _
                    rfl rfl rfl
                    (by dsimp only [pGet, cGsSt, esG, Expr.v3, compilePureAuxExpr, LiftQFree,
                          liftReX, inlOpsE, qFree]; rfl)
                    rfl
                    (by dsimp only [otherE, Expr.v0, Expr.v3, compilePureAuxExpr, LiftQFree,
                          liftReX, inlOpsE, qFree]; rfl)
                    fun ρ4 hp5 => by
                      rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
                      dsimp only [ckaAuxBundle, esSetH, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                        compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                        envHd_cons, envTl_cons] at hp5 ⊢
                      exact ⟨hp5.1.1.1.1.1.1.2.1, hp5.1.1.1.1.1.1.2.1, hp5.1.1.2.1⟩)
                  (GPost.liftReC_caseOpt
                    (Qa := fun _ s_acc => GsCap (γvT := γvT) (svT := svT) (k + 1) s_acc)
                    (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
                    (fun ρ6 s_acc hp6 hs => by rcases ρ6 with _ | ⟨_, _⟩; exact hp6.2.2 s_acc hs)
                    (GPost.liftReC_ret_qFree rfl fun ρ6 hp6 => by
                      rcases ρ6 with _ | ⟨_, _⟩
                      exact ⟨hp6.1.2.1, fun _ _ _ _ _ h => by cases h⟩)
                    (GPost.liftReC_ret_qFree rfl
                      fun ρ7 hp7 => by
                        rcases ρ7 with _ | ⟨s_acc, _ | ⟨_, _ | ⟨stim0, _⟩⟩⟩
                        dsimp only [ckaAuxBundle, esSetG, esMk, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                          compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                          envHd_cons, envTl_cons] at hp7 ⊢
                        rcases stim0 with ⟨st', t', i', m'⟩
                        refine ⟨hp7.2, fun rr ep idx mo mOut h1 h2 h3 => ?_⟩
                        injection h1 with h1; subst h1
                        injection h2 with h2; rcases h2 with ⟨rfl, rfl, rfl⟩
                        injection h3 with h3; subst h3
                        exact hp7.1.1.1.1.2.2)))
                (GPost.liftReC_ret_qFree
                  (by
                    have hinj := hcfgInj
                      (Γ' := .prod (CkaVpTblTy ℓ Pt γvT svT) (.prod .nat (.prod .nat (.base .msg))) ::
                        .opt (.prod (CkaVpTblTy ℓ Pt γvT svT) (.prod .nat (.prod .nat (.base .msg)))) ::
                        .prod (.opt (.opt (.prod (CkaVpTblTy ℓ Pt γvT svT)
                          (.prod .nat (.prod .nat (.base .msg)))))) hsT ::
                        .prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) (.prod .bool (CkaHdrCtTy ℓ Pt)) :: Γ')
                      (.fst (.snd (.var .zero))) rfl
                    dsimp only [LiftQFree] at hinj ⊢
                    dsimp only [Fig8CkaSig, esSetG, esSetH, esMk, esG, esH, esAbort, cGsSetWin,
                      cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
                      cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                      compilePureAuxExpr, liftReX, inlOpsE, qFree] at hinj ⊢
                    simp only [hinj, Bool.and_self])
                  fun ρ5 hp5 => by
                    rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩⟩
                    refine ⟨?_, fun _ _ _ _ _ h hr => by
                      dsimp only [ckaAuxBundle, compilePureAuxExpr, mapVarAux, Expr.eval] at h
                      injection h with h; subst h; cases hr⟩
                    have hs0 := hp5.1.1.1.1.1.1.2.1.mono (Nat.le_succ k)
                    dsimp only [ckaAuxBundle, esSetG, esMk, esG, cGsSetWin, cGsMk, cGsSt,
                      Expr.v0, Expr.v3, Expr.v4, compilePureAuxExpr, mapVarAux, expr_eval_letE,
                      expr_eval_ite, Expr.eval, envGet_zero, envGet_succ, GsCap]
                    split_ifs <;> exact hs0)))))))

omit [BitCodec Pt] in
private theorem liftQFree_cLeakE {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ'}
    (s : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy vpT))
    (l : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
    (hs : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) s))
    (hl : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) l)) :
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (cLeakE s l)) := by
  dsimp only [cLeakE, CryptoGames.SM.maxOptE, maxN, leN, Expr.v0, Expr.v1, Expr.v2, cGsMk, cGsSt,
    cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks,
    cGsCorrs, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hs hl ⊢
  rw [hs, hl]
  rfl

omit [BitCodec Pt] in
private theorem liftQFree_cAfterCorrE {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ'} (L : ℕ)
    (s : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy vpT))
    (p : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (hs : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) s))
    (hp : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) p)) :
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (cAfterCorrE L s p)) := by
  dsimp only [cAfterCorrE]
  have hs1QF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (cGsMk (cGsSt (.fst (.var .zero))) (cGsB (.fst (.var .zero))) (cGsWin (.fst (.var .zero)))
          (cGsEpoch (.fst (.var .zero))) (cGsIdx (.fst (.var .zero))) (cGsTL (.fst (.var .zero)))
          (cGsTrans (.fst (.var .zero))) (cGsChall (.fst (.var .zero)))
          (.foldrB L (cGsTrans (.fst (.var .zero))) (cGsComp (.fst (.var .zero)))
            (.ite (boolEq (CryptoGames.SM.posSender (cRecPos (.var .zero)))
                (otherE (.snd (.var (.succ (.succ .zero))))))
              (cCompInsertE (.var (.succ .zero)) (cRecPos (.var .zero))) (.var (.succ .zero))))
          (cGsMaxAcc (.fst (.var .zero))) (cGsLeaks (.fst (.var .zero)))
          (cGsCorrs (.fst (.var .zero))) :
          Expr _ (.prod (cGsTy vpT) .bool :: Γ') (cGsTy vpT))) :=
    liftQFree_cka_of_hasNoOps _ rfl
  have hlQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (maxN (.fst (cGsEpoch (.fst (.var .zero)))) (.snd (cGsEpoch (.fst (.var .zero)))) :
          Expr _ (.prod (cGsTy vpT) .bool :: Γ') .nat)) :=
    liftQFree_cka_of_hasNoOps _ rfl
  have hs2QF := liftQFree_cLeakE (W := W) (I := I) sampMacro queryMacro _ _ hs1QF hlQF
  dsimp only [cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp,
    cGsMaxAcc, cGsLeaks, cGsCorrs, pGet, Expr.v0, Expr.v1, Expr.v2,
    compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hs hp hs2QF ⊢
  rw [hs, hp, hs2QF]
  rfl

omit [BitCodec Pt] in
private theorem cAfterCorrE_eval_fst {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ'} (L : ℕ)
    (s : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy vpT))
    (p : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')) :
    ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
      (cAfterCorrE L s p)).eval ρ).1 =
    ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
      s).eval ρ).1 := by
  dsimp only [ckaAuxBundle, cAfterCorrE, cLeakE, cGsMk, cGsSt, Expr.v0,
    compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero]

omit [BitCodec Pt] in
private theorem gsCap_cAfterCorrE {k' : ℕ} {Γ'} (L : ℕ)
    (s : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt γvT svT)))
    (p : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'))
    (h : GsCap (γvT := γvT) (svT := svT) k'
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        s).eval ρ)) :
    GsCap (γvT := γvT) (svT := svT) k'
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (cAfterCorrE L s p)).eval ρ) := by
  have hfst := cAfterCorrE_eval_fst (W := W) (I := I) sampMacro queryMacro L s p ρ
  dsimp only [GsCap] at h ⊢
  rwa [hfst]

private theorem corrEC_gpost {wCap k : ℕ}
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    (L : ℕ) (π : Policy)
    {Γ'} (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (hesQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) esE))
    (hpQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) pE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      GsCap (γvT := γvT) (svT := svT) k
        ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (esG esE)).eval ρ)) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (corrEC hk L π esE pE)))
      (fun _ y =>
        GsCap (γvT := γvT) (svT := svT) (k + 1) y.2.1 ∧
        ∀ st, y.1 = some st →
          st.2.2.2.2.2.2 ≤ k ∧
          vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
            st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps) := by
  dsimp only [corrEC, compilePureAuxComp]
  have htupQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair esE pE)) := by
    dsimp only [compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hesQF hpQF ⊢
    simp only [hesQF, hpQF, Bool.and_self]
  refine GPost.liftReC_bind
    (GPost.liftReC_ret_qFree htupQF
      (Post := fun _ tup => GsCap (γvT := γvT) (svT := svT) k tup.1.1)
      fun ρ hp => hPre ρ hp)
    (GPost.liftReC_ite GPost.trivial
      (GPost.liftReC_ret_qFree rfl fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨_, _⟩
        exact ⟨hp1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
      (GPost.liftReC_ite GPost.trivial
        (GPost.liftReC_ret_qFree rfl
          fun ρ2 hp2 => by
            rcases ρ2 with _ | ⟨_, _⟩
            dsimp only [ckaAuxBundle, esSetAbort, esMk, esG, Expr.v0, Expr.v1,
              compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
              envHd_cons] at hp2 ⊢
            exact ⟨hp2.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
        (GPost.liftReC_bind
          (hHk.2.2.2.2 k _ _ _ _
            (by dsimp only [pGet, cGsSt, esG, Expr.v0, compilePureAuxExpr, LiftQFree,
                  liftReX, inlOpsE, qFree]; rfl)
            _ fun ρ2 hp2 => by
              rcases ρ2 with _ | ⟨_, _⟩
              dsimp only [ckaAuxBundle, pGet, cGsSt, esG, Expr.v0, Expr.v1,
                compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                envHd_cons] at hp2 ⊢
              exact hp2.1.1.2.pGet_vpCap _)
          (GPost.liftReC_caseOpt
            (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (CkaPsTy ℓ Pt))
            (Qa := fun _ st =>
              st.2.2.2.2.2.2 ≤ k ∧
              vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
                st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps)
            (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
            (fun ρ3 st hp3 hst => by rcases ρ3 with _ | ⟨_, _⟩; exact hp3.2 st hst)
            (GPost.liftReC_ret_qFree rfl
              fun ρ3 hp3 => by
                rcases ρ3 with _ | ⟨_, _ | ⟨_, _⟩⟩
                dsimp only [ckaAuxBundle, esMk, esG, Expr.v0, Expr.v1,
                  compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                  envHd_cons, envTl_cons] at hp3 ⊢
                exact ⟨hp3.1.1.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
            (GPost.liftReC_ret_qFree
              (liftQFree_pair rfl
                (liftQFree_pair
                  (liftQFree_cAfterCorrE (W := W) (K := K) (decT := decT) (I := I)
                    (vpT := CkaVpTblTy ℓ Pt γvT svT) sampMacro queryMacro L
                    (esG (.fst (.var (.succ (.succ .zero)))))
                    (.snd (.var (.succ (.succ .zero)))) rfl rfl)
                  rfl))
              fun ρ4 hp4 => by
                dsimp only [esMk, compilePureAuxExpr, Expr.eval]
                refine ⟨gsCap_cAfterCorrE (W := W) (I := I) sampMacro queryMacro L
                  (esG (.fst (.var (.succ (.succ .zero)))))
                  (.snd (.var (.succ (.succ .zero)))) ρ4 ?_,
                  fun st0 hst0 => by
                    rcases ρ4 with _ | ⟨st, _⟩
                    dsimp only [ckaAuxBundle, compilePureAuxExpr, mapVarAux, Expr.eval,
                      envGet_zero] at hst0
                    injection hst0 with hst0; subst hst0; exact hp4.2⟩
                rcases ρ4 with _ | ⟨st, _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩
                dsimp only [ckaAuxBundle, esG, compilePureAuxExpr, mapVarAux, Expr.eval,
                  envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hp4 ⊢
                exact hp4.1.1.1.1.2.mono (Nat.le_succ k))))))

private theorem implEC_gpost {q n k : ℕ} (hkLt : k < q)
    (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk
      (sessQueryMaxF8 ℓ n / 9))
    (L Δ qep maxSkip : ℕ)
    (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)) (π : Policy)
    (hcfgOK : ∀ {Γ'} (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) tE) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (cfg.challOKE tE)))
    (hcfgMsg : ∀ {Γ'} (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
      (m0E m1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .msg)),
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) tE) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) bE) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) m0E) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) m1E) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (cfg.challMsgE tE bE m0E m1E)))
    (hcfgInj : ∀ {Γ'} (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) tE) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (cfg.injectFullE tE)))
    (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    let qTy : Ty (Fig8CkaSig ℓ Pt) :=
      ckaSMQ (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    let esT := esTy (CkaVpTblTy ℓ Pt γvT svT) hsT
    GPostRe A
      (fun ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [esT, qTy]) =>
        GsCap (γvT := γvT) (svT := svT) k (envHd ρ).1 ∧
        envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t))
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (implEC hk L Δ qep maxSkip cfg π (.var .zero) (.var (.succ .zero)))))
      (fun _ y => GsCap (γvT := γvT) (svT := svT) (k + 1) y.2.1 ∧ CsmrTightOK q n y.1) := by
  intro qTy esT
  have hDlIj := qenc_dl_ij_ct_bytes_le t ht
  dsimp only [implEC, compilePureAuxComp]
  have htup0QF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (.pair (.var .zero) (.var (.succ .zero)) : Expr _ [esT, qTy] (.prod esT qTy))) := rfl
  refine GPost.liftReC_bind
    (GPost.liftReC_ret_qFree htup0QF
      (Post := fun _ tup =>
        GsCap (γvT := γvT) (svT := svT) k tup.1.1 ∧
        tup.2 = adaptQVal ((fig8SmCodec ℓ Pt).qenc t))
      fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
        exact hp) ?_
  refine GPost.liftReC_caseSum
    (Qe := fun _ v => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = v)
    (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl x)
    (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inr x)
    (GPost.liftReE_qFree _ rfl fun ρ hp1 => by rcases ρ with _ | ⟨_, _⟩; exact hp1.2.2.symm)
    (fun _ _ _ hx => hx) (fun _ _ _ hx => hx)
    (GPost.liftReC_caseSum
      (Qe := fun _ v => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl v)
      (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl x))
      (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inr x))
      (GPost.liftReE_qFree _ rfl fun ρ hp2 => by rcases ρ with _ | ⟨_, _⟩; exact hp2.2)
      (fun _ _ _ hx => hx) (fun _ _ _ hx => hx)
      (GPost.liftReC_caseSum
        (Qe := fun _ v => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl v))
        (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inl x)))
        (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inr x)))
        (GPost.liftReE_qFree _ rfl fun ρ hp3 => by rcases ρ with _ | ⟨_, _⟩; exact hp3.2)
        (fun _ _ _ hx => hx) (fun _ _ _ hx => hx)
        (GPost.liftReC_caseSum
          (Qa := fun _ _ => True) (Qb := fun _ _ => True)
          GPost.trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
          (GPost.liftReC_bind
            (transmitEC_gpost sampMacro queryMacro hk hans hHk L Δ qep π _ _
              rfl rfl fun ρ5 hp5 => by
                rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
                exact hp5.1.1.1.1.2.1)
            (GPost.liftReC_ret_qFree rfl fun ρ6 hp6 => by
              rcases ρ6 with _ | ⟨_, _⟩
              exact ⟨hp6.2.1,
                (fun hc h => by
                  injection h with h; injection h with h; injection h with h; injection h with h
                  exact hp6.2.2 hc h),
                (fun _ h => by nomatch h), (fun _ _ _ _ _ h => by nomatch h),
                (fun _ _ _ _ _ h => by nomatch h), (fun _ h => by nomatch h)⟩))
          (GPost.liftReC_bind
            (challEC_gpost sampMacro queryMacro hk hans hHk L Δ qep cfg π
              hcfgOK hcfgMsg _ _ rfl rfl fun ρ5 hp5 => by
                rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
                exact hp5.1.1.1.1.2.1)
            (GPost.liftReC_ret_qFree rfl fun ρ6 hp6 => by
              rcases ρ6 with _ | ⟨_, _⟩
              exact ⟨hp6.2.1,
                (fun _ h => by nomatch h),
                (fun hc h => by
                  injection h with h; injection h with h; injection h with h; injection h with h
                  exact hp6.2.2 hc h),
                (fun _ _ _ _ _ h => by nomatch h),
                (fun _ _ _ _ _ h => by nomatch h), (fun _ h => by nomatch h)⟩)))
        (GPost.liftReC_bind
          (deliverEC_gpost sampMacro queryMacro hk hHk L maxSkip cfg _ _ rfl rfl
            fun ρ4 hp4 => by
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
              exact ⟨hp4.1.1.1.2.1, hDlIj.1 _ hp4.2⟩)
          (GPost.liftReC_ret_qFree rfl fun ρ5 hp5 => by
            rcases ρ5 with _ | ⟨_, _⟩
            exact ⟨hp5.2.1,
              (fun _ h => by nomatch h), (fun _ h => by nomatch h),
              (fun rr ep idx mo m' h hr hm => by
                injection h with h; injection h with h; injection h with h
                exact hp5.2.2 rr ep idx mo m' h hr hm),
              (fun _ _ _ _ _ h => by nomatch h), (fun _ h => by nomatch h)⟩)))
      (GPost.liftReC_bind
        (injectEC_gpost sampMacro queryMacro hk hHk L Δ qep cfg hcfgInj _ _ rfl rfl
          fun ρ3 hp3 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
            exact ⟨hp3.1.1.2.1, hDlIj.2 _ hp3.2⟩)
        (GPost.liftReC_ret_qFree rfl fun ρ4 hp4 => by
          rcases ρ4 with _ | ⟨_, _⟩
          exact ⟨hp4.2.1,
            (fun _ h => by nomatch h), (fun _ h => by nomatch h),
            (fun _ _ _ _ _ h => by nomatch h),
            (fun rr ep idx mo m' h hr hm => by
              injection h with h; injection h with h
              exact hp4.2.2 rr ep idx mo m' h hr hm),
            (fun _ h => by nomatch h)⟩)))
    (GPost.liftReC_bind
      (corrEC_gpost sampMacro queryMacro hk hHk L π _ _ rfl rfl fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
        exact hp2.1.2.1)
      (GPost.liftReC_ret_qFree rfl fun ρ3 hp3 => by
        rcases ρ3 with _ | ⟨_, _⟩
        exact ⟨hp3.2.1,
          (fun _ h => by nomatch h), (fun _ h => by nomatch h),
          (fun _ _ _ _ _ h => by nomatch h), (fun _ _ _ _ _ h => by nomatch h),
          (fun st h => by
            injection h with h
            have hst := hp3.2.2 st h
            exact ⟨hst.1.trans (Nat.le_of_lt hkLt),
              hst.2.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hkLt))⟩)⟩))

end EngineParametric

/-! ### Initializers & Shared Hook Helpers for `#42–#45` -/

section SharedInitAndHooks

variable {ℓ w B0 : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {C : Crypto} {K : MlKem} {idOf : Party → IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  (sampMacro : (s : I₁.smp.Samp) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
  (queryMacro : (g : I₁.Tag) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))

private theorem initParties_gsCap
    {γvT svT : Ty (Fig8CkaSig ℓ Pt)} {Γ'}
    (γAE γBE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' γvT)
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' svT)
    (ssBE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .ss))
    (kE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .k))
    (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool) :
    let parties := mkPartiesE γAE γBE σE ssBE
      (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitReceiver kE)
    GPostRe A (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (cGsInitE (.fst parties) (.snd parties) bE)))
      (fun _ g0 => GsCap (γvT := γvT) (svT := svT) 0 g0) := by
  intro parties
  have hparties : GPostRe A (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) parties))
      (fun _ pq => VpCap (γvT := γvT) (svT := svT) 0 pq.1 ∧
        VpCap (γvT := γvT) (svT := svT) 0 pq.2) := by
    dsimp only [parties, mkPartiesE]
    refine GPost.liftReE_letE
      (GPost.liftReE_pair GPost.trivial
        (GPost.liftReE_pair GPost.trivial
          (GPost.liftReE_pair GPost.trivial
            (GPost.liftReE_pair GPost.trivial
              (GPost.liftReE_compilePureAuxExpr_op
                (Qa := fun _ _ => True)
                (OpPre := fun _ _ => True)
                (OpPost := fun _ _ (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rs.2.2 = [])
                (Post := fun _ rs => rs.2.2 = [])
                (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
                CKAOp.fsInitReceiver kE GPost.trivial fsInitRecvExpr_gpost
                (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h))))))
      (GPost.liftReE_qFree _
        (by dsimp only [vpMk, Expr.v0, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
        fun ρ' hp' => by
          rcases ρ' with _ | ⟨⟨γA0, γB0, σ0, ssB0, rsA0⟩, _⟩
          exact ⟨vpCap_zero_of_tset0 _ _ _ _ hp'.2.2.2.2.2 _, vpCap_zero_of_tconst _ _ _ _⟩)
  dsimp only [cGsInitE, cGsMk, compilePureAuxExpr]
  exact GPost.conseq
    (GPost.liftReE_pair
      (GPost.liftReE_pair
        (GPost.liftReE_fst (hparties.conseq (fun _ h => h) (fun _ _ _ h => h.1)))
        (GPost.liftReE_snd (hparties.conseq (fun _ h => h) (fun _ _ _ h => h.2))))
      GPost.trivial)
    (fun _ h => h) (fun _ _ _ h => h.1)

private theorem abortedParties_gsCap {Γ'}
    (γAE γBE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .γ))
    (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool) :
    let parties := abortedPartiesE γAE γBE
    GPostRe A (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (cGsInitE (.fst parties) (.snd parties) bE)))
      (fun _ g0 => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) 0 g0) := by
  intro parties
  have hvp0 : ∀ {Γ''}
      (idE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'' .bool)
      (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'' (.base .γ)),
      GPostRe A (fun _ => True)
        (liftReE C K Dh encPt encT decT lam I hw0
          (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
            (vpMk idE
              (.none : Expr _ Γ'' (.opt (.base .sig)))
              (.none : Expr _ Γ'' (.opt (.base .ss)))
              (.tconst (.none : Expr _ Γ'' (.opt (.base .rs))))
              γE (.none : Expr _ Γ'' (.opt (.base .t))) (.nat 0))))
        (fun _ vp => VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) 0 vp) := by
    intro Γ'' idE γE
    dsimp only [vpMk, compilePureAuxExpr]
    refine GPost.conseq
      (GPost.liftReE_pair GPost.trivial
        (GPost.liftReE_pair GPost.trivial
          (GPost.liftReE_pair GPost.trivial
            (GPost.liftReE_pair (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
              (GPost.liftReE_pair GPost.trivial
                (GPost.liftReE_pair (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
                  (GPost.liftReE_qFree _ rfl fun _ _ => rfl)))))))
      (fun _ h => h)
      (fun _ vp _ ⟨_, _, _, hvr, _, hcur, htc⟩ => by
        rcases vp with ⟨idB, sv, vs?, vr, γv, cur?, tc⟩
        dsimp only at hvr hcur htc
        subst hvr; subst hcur; subst htc
        exact vpCap_zero_of_tconst idB sv vs? γv)
  have hparties : GPostRe A (fun _ => True)
      (liftReE C K Dh encPt encT decT lam I hw0
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) parties))
      (fun _ pq => VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) 0 pq.1 ∧
        VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) 0 pq.2) := by
    dsimp only [parties, abortedPartiesE, compilePureAuxExpr]
    exact GPost.liftReE_pair (hvp0 _ γAE) (hvp0 _ γBE)
  dsimp only [cGsInitE, cGsMk, compilePureAuxExpr]
  exact GPost.conseq
    (GPost.liftReE_pair
      (GPost.liftReE_pair
        (GPost.liftReE_fst (hparties.conseq (fun _ h => h) (fun _ _ _ h => h.1)))
        (GPost.liftReE_snd (hparties.conseq (fun _ h => h) (fun _ _ _ h => h.2))))
      GPost.trivial)
    (fun _ h => h) (fun _ _ _ h => h.1)

private theorem some_some_callFsInitRecv_gpost
    {γT σT : Ty (atomicSig ℓ Pt)} {Γ'' : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') → Prop}
    (γA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') γT)
    (σA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') σT)
    (kArg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') BV256) :
    GPostRe A P
      (liftReE C K Dh encPt encT decT lam I hw0
        (.some (.some (.pair γA (.pair σA
          (.letE kArg
            (callPureMacroAux (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ''
              (fsInitRecvExpr ℓ Pt C Dh encPt encT lam))))))))
      (fun _ ans => ∀ γ' σ' (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote),
        ans = some (some (γ', σ', rs)) → rs.2.2 = []) := by
  have hop : GPostRe A P
      (liftReE C K Dh encPt encT decT lam I hw0
        (.letE kArg
          (callPureMacroAux (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ''
            (fsInitRecvExpr ℓ Pt C Dh encPt encT lam))))
      (fun _ (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rs.2.2 = []) := by
    dsimp only [callPureMacroAux]
    refine GPost.liftReE_letE GPost.trivial ?_
    rw [liftReE_renameM C K Dh encPt encT decT lam I hw0 _
      (fsInitRecvExpr ℓ Pt C Dh encPt encT lam)]
    exact GPost.renameM _
      (fun ρ' => .cons (envHd ρ')
        (.cons ((envTl ρ').get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'')) .nil))
      (fun ρ' _ v => by
        rcases ρ' with _ | ⟨x, ρ⟩
        rcases v with _ | (_ | v)
        · rfl
        · rfl
        · nomatch v)
      fsInitRecvExpr_gpost
      (fun _ _ => trivial)
      (fun _ _ _ h => h)
  refine GPost.conseq
    (GPost.liftReE_some (GPost.liftReE_some
      (GPost.liftReE_pair GPost.trivial
        (GPost.liftReE_pair GPost.trivial hop))))
    (fun _ h => h)
    (fun _ _ _ ⟨_, hx1, _, hx2, _, _, hrs⟩ _ _ _ heq => by
      rw [hx1] at heq; injection heq with heq
      rw [hx2] at heq; injection heq with heq
      rcases heq with ⟨rfl, rfl, rfl⟩; exact hrs)

private theorem ret_some_some_callFsInitRecv_gpost
    {γT σT hT : Ty (atomicSig ℓ Pt)} {Γ'' : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') → Prop}
    (γA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') γT)
    (σA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') σT)
    (kArg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') BV256)
    (hOutA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') hT) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (.ret (.pair
          (.some (.some (.pair γA (.pair σA
            (.letE kArg
              (callPureMacroAux (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ''
                (fsInitRecvExpr ℓ Pt C Dh encPt encT lam)))))))
          hOutA)))
      (fun _ y => ∀ γ' σ' (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote),
        y.1 = some (some (γ', σ', rs)) → rs.2.2 = []) :=
  GPost.conseq
    (GPost.liftReE_pair
      (Qa := fun _ ans => ∀ γ' σ' (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote),
        ans = some (some (γ', σ', rs)) → rs.2.2 = [])
      (Qb := fun _ _ => True)
      (some_some_callFsInitRecv_gpost (I := I) γA σA kArg)
      GPost.trivial)
    (fun _ h => h) (fun _ _ _ h => h.1)

private theorem ret_none_callStartRecv_gpost
    {γT σT hT : Ty (atomicSig ℓ Pt)} {Γ' : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ' → Prop}
    (hOutA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ' hT) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (.ret (.pair
          (.none : Expr _ Γ' (.opt (.opt (.prod γT (.prod σT (fsRecvStT (ℓ := ℓ) (Pt := Pt)))))))
          hOutA)))
      (fun _ y => ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) → rs.2.2 = []) :=
  GPost.conseq
    (GPost.liftReE_pair
      (Qa := fun _ x => x = none)
      (Qb := fun _ _ => True)
      (GPost.liftReE_qFree
        (.none : Expr _ _ (.opt (.opt (.prod γT (.prod σT (fsRecvStT (ℓ := ℓ) (Pt := Pt)))))))
        rfl (Post := fun _ x => x = none) fun _ _ => rfl)
      GPost.trivial)
    (fun _ _ => trivial) (fun _ _ _ ⟨hx, _⟩ _ _ _ h => by rw [hx] at h; cases h)

private theorem ret_some_none_callStartRecv_gpost
    {γT σT hT : Ty (atomicSig ℓ Pt)} {Γ' : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ' → Prop}
    (hOutA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ' hT) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (.ret (.pair
          (.some (.none : Expr _ Γ' (.opt (.prod γT (.prod σT (fsRecvStT (ℓ := ℓ) (Pt := Pt)))))))
          hOutA)))
      (fun _ y => ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) → rs.2.2 = []) :=
  GPost.conseq
    (GPost.liftReE_pair
      (Qa := fun _ x => x = some none)
      (Qb := fun _ _ => True)
      (GPost.liftReE_qFree
        (.some (.none : Expr _ _ (.opt (.prod γT (.prod σT (fsRecvStT (ℓ := ℓ) (Pt := Pt)))))))
        rfl (Post := fun _ x => x = some none) fun _ _ => rfl)
      GPost.trivial)
    (fun _ _ => trivial) (fun _ _ _ ⟨hx, _⟩ _ _ _ h => by rw [hx] at h; cases h)

private theorem shared_fsSend_gpost
    (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    {hsT : Ty (Fig8CkaSig ℓ Pt)} {Γ'}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (ssE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .ss))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (.prod .nat (.opt (.base .t))))
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .msg))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (.ret (.pair
            (.some (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
              CKAOp.fsSend (.pair ssE (.pair hdrE mE)))) hE))))
      (fun _ y => ∀ ss' ct, y.1 = some (ss', ct) → ct.2.1.1.length ≤ sessOpByteCap ℓ) := by
  refine GPost.conseq
    (GPost.liftReE_pair
      (GPost.liftReE_some
        (GPost.liftReE_compilePureAuxExpr_op
          (Qa := fun _ _ => True)
          (OpPre := fun _ _ => True)
          (OpPost := fun _ _ (sc : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
            sc.2.2.1.1.length ≤ sessOpByteCap ℓ)
          (Post := fun _ (sc : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
            sc.2.2.1.1.length ≤ sessOpByteCap ℓ)
          (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          CKAOp.fsSend (.pair ssE (.pair hdrE mE))
          GPost.trivial (fsSendExpr_gpost hans)
          (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)))
      GPost.trivial)
    (fun _ _ => trivial)
    (fun _ _ _ ⟨⟨x, hx, hlen⟩, _⟩ ss' ct heq => by
      rw [hx] at heq; injection heq with heq; subst heq; exact hlen)

private theorem shared_fsRecv_gpost {B wCap : ℕ}
    {hsT : Ty (Fig8CkaSig ℓ Pt)} {Γ'}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (rsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .rs))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (.prod .nat (.opt (.base .t))))
    (eE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .ct))
    (hrsQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) rsE))
    (heQF : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) eE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hP : ∀ ρ, P ρ →
      ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        eE).eval ρ).2.1.1.length ≤ wCap) :
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (.ret (.pair
            (.some (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
              (CKAOp.fsReceive B) (.pair rsE (.pair hdrE eE)))) hE))))
      (fun ρ y => ∀ rs' idx mOut, y.1 = some (some (rs', idx, mOut)) →
        rs'.2.2.length ≤
          ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
            rsE).eval ρ).2.2.length + maxForwardJumps ∧
        mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8) := by
  refine GPost.conseq
    (GPost.liftReE_pair
      (GPost.liftReE_some
        (GPost.liftReE_compilePureAuxExpr_op
          (Post := fun ρ res => ∀ rs' idx' mOut, res = some (rs', idx', mOut) →
            rs'.2.2.length ≤
              ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
                rsE).eval ρ).2.2.length + maxForwardJumps ∧
            mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)
          (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
          (CKAOp.fsReceive B) (.pair rsE (.pair hdrE eE))
          (Qa := fun ρ inp =>
            inp.1 = (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
              rsE).eval ρ ∧
            inp.2.2.2.1.1.length ≤ wCap)
          (OpPre := fun inp _ => inp.2.2.2.1.1.length ≤ wCap)
          (OpPost := fun inp _ res => ∀ rs' idx' mOut, res = some (rs', idx', mOut) →
            rs'.2.2.length ≤ inp.1.2.2.length + maxForwardJumps ∧
            mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)
          (GPost.conseq
            (GPost.liftReE_pair
              (GPost.liftReE_qFree _ hrsQF
                (Post := fun ρ x =>
                  x = (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
                    rsE).eval ρ)
                fun _ _ => rfl)
              (GPost.liftReE_pair GPost.trivial
                (GPost.liftReE_qFree _ heQF
                  (Post := fun _ (x : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => x.2.1.1.length ≤ wCap)
                  fun ρ hp => hP ρ hp)))
            (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩))
          (GPost.conseq fsRecvExpr_gpost (fun _ _ => trivial)
            (fun _ res hpre hres rs' idx' mOut heq =>
              let ⟨h1, h2⟩ := hres rs' idx' mOut heq
              ⟨h1, h2.trans (Nat.add_le_add_right hpre 8)⟩))
          (fun _ _ _ hx => hx.2)
          (fun _ _ _ _ hx hres rs' idx' mOut heq => by
            rw [← hx.1]; exact hres rs' idx' mOut heq)))
      GPost.trivial)
    (fun _ h => h)
    (fun _ _ _ ⟨⟨x, hx, hpost⟩, _⟩ rs' idx mOut heq => by
      rw [hx] at heq; injection heq with heq
      exact hpost rs' idx mOut heq)

end SharedInitAndHooks

/-! ### CKA Initializer & 3 CKA `HooksTightOK` Instances (`#43`, `#42`, `#44`) -/

private theorem initCKAEStateC_gpost {ℓ w B0 : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} (idOf : Party → IdentityKey) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
    (mo : Mode) {Γ'} (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxComp M (initCKAEStateC mo bE)))
      (fun _ es =>
        GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) 0 es.1) := by
  intro M
  change GPostRe A P
    (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
      (compilePureAuxComp
        (ckaAuxBundle (W := CkaG Pt) (idOf := idOf) (B0 := B0) (I := ckaTargetIface ℓ Pt)
          M.sampMacro M.queryMacro)
        (initCKAEStateC mo bE))) _
  dsimp only [initCKAEStateC, compilePureAuxComp]
  refine GPost.liftReC_bind GPost.trivial
    (GPost.liftReC_bind GPost.trivial
      (GPost.liftReC_bind GPost.trivial ?_))
  change GPostRe A _ (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 _) _
  let OO := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
  let outE : Expr OO (.prod (.opt (.base .γ)) (.opt (.base .γ)) :: .base .kr :: .bool :: Γ')
      (.prod (.base .sig) (.base .k)) :=
    Expr.op (O := OO) CKAOp.prngUp
      (.pair (Expr.op (O := OO) CKAOp.prngInit Expr.v1) (Expr.op (O := OO) CKAOp.lamI .unit))
  refine GPost.conseq
    (GPost.liftReE_pair
      (initParties_gsCap (idOf := idOf) (B0 := B0) (I := ckaTargetIface ℓ Pt)
        M.sampMacro M.queryMacro
        (.fst Expr.v0) (.snd Expr.v0) (.fst outE)
        (Expr.op (O := OO) CKAOp.fsInitSender (.snd outE)) (.snd outE) Expr.v2)
      GPost.trivial)
    (fun _ _ => trivial) (fun _ _ _ h => h.1)

private theorem cka_commit_gpost {ℓ w B0 k : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} (idOf : Party → IdentityKey) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
    {hsT : Ty (Fig8CkaSig ℓ Pt)} (Δcka : ℕ) (mo : Mode) {Γ'}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (oldE newE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)))
    (hnewQF : LiftQFree (W := CkaG Pt) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        newE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hP : ∀ ρ, P ρ → VpCap (γvT := .opt (.base .γ)) (svT := .base .sig) k
      ((compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        newE).eval ρ)) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let II := ckaIface (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxComp M
          (Comp.bind (.ret (.pair hE (.pair pE (.pair oldE newE))))
            (.ite (.and (.lt (vpTcurNat (.fst (.snd (.snd (.var .zero)))))
                (vpTcurNat (.snd (.snd (.snd (.var .zero))))))
                (.not (isSomeE (vpΓ (.fst (.snd (.snd (.var .zero))))))))
              (.bind (Comp.query (I := II) .receive (.fst (.snd (.var .zero))))
                (.caseOpt (.var .zero)
                  (.ret (.pair .none (.fst (.var (.succ .zero)))))
                  (.ite (leN (.nat (mo.tH + Δcka))
                      (vpTcurNat (.snd (.snd (.snd (.var (.succ (.succ .zero))))))))
                    (.bind (Comp.query (I := II) .corr
                        (.fst (.snd (.var (.succ (.succ .zero))))))
                      (.caseOpt (.var .zero)
                        (.ret (.pair .none (.fst (.var (.succ (.succ (.succ .zero)))))))
                        (.ret (.pair (.some (vpSetΓ
                            (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))
                            (.some (.var .zero))))
                          (.fst (.var (.succ (.succ (.succ (.succ .zero))))))))))
                    (.ret (.pair (.some (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))
                      (.fst (.var (.succ (.succ .zero)))))))))
              (.ret (.pair (.some (.snd (.snd (.snd (.var .zero)))))
                (.fst (.var .zero))))))))
      (fun _ y => ∀ new', y.1 = some new' →
        VpCap (γvT := .opt (.base .γ)) (svT := .base .sig) k new') := by
  intro M II
  dsimp only [compilePureAuxComp]
  refine GPost.liftReC_bind
    (GPost.liftReE_pair GPost.trivial
      (GPost.liftReE_pair GPost.trivial
        (GPost.liftReE_pair GPost.trivial
          (GPost.liftReE_qFree _ hnewQF
            (Post := fun _ x => VpCap (γvT := .opt (.base .γ)) (svT := .base .sig) k x)
            hP))))
    (GPost.liftReC_ite GPost.trivial
      (GPost.liftReC_bind GPost.trivial
        (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial)
          (GPost.liftReC_ret_qFree rfl fun _ _ _ h => by cases h)
          (GPost.liftReC_ite GPost.trivial
            (GPost.liftReC_bind GPost.trivial
              (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial)
                (GPost.liftReC_ret_qFree rfl fun _ _ _ h => by cases h)
                (GPost.liftReC_ret_qFree
                  (by dsimp only [vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat,
                        Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                        compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
                  fun ρ5 hp5 new' hnew' => by
                    rcases ρ5 with _ | ⟨γ', _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩⟩⟩
                    dsimp only [vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat,
                      Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                      compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ] at hnew'
                    injection hnew' with hnew'; subst hnew'
                    exact hp5.1.1.1.1.1.1.2.2.2.2)))
            (GPost.liftReC_ret_qFree rfl fun ρ3 hp3 new' hnew' => by
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩
              dsimp only [Expr.v0, Expr.v1, Expr.v2, compilePureAuxExpr, mapVarAux,
                Expr.eval, envGet_zero, envGet_succ] at hnew'
              injection hnew' with hnew'; subst hnew'
              exact hp3.1.1.1.1.2.2.2.2))))
      (GPost.liftReC_ret_qFree rfl fun ρ1 hp1 new' hnew' => by
        rcases ρ1 with _ | ⟨tup0, _⟩
        dsimp only [Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero] at hnew'
        injection hnew' with hnew'; subst hnew'
        exact hp1.1.2.2.2.2))

private theorem cka_reveal_gpost {ℓ w B0 k : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} (idOf : Party → IdentityKey) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
    {hsT : Ty (Fig8CkaSig ℓ Pt)} {Γ'}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' hsT)
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)))
    (hvpQF : LiftQFree (W := CkaG Pt) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        vpE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hP : ∀ ρ, P ρ → VpCap (γvT := .opt (.base .γ)) (svT := .base .sig) k
      ((compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        vpE).eval ρ)) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let II := ckaIface (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxComp M
          (Comp.bind (.ret (.pair hE (.pair pE vpE)))
            (.caseOpt (vpΓ (.snd (.snd (.var .zero))))
              (.bind (Comp.query (I := II) .corr (.fst (.snd (.var .zero))))
                (.caseOpt (.var .zero)
                  (.ret (.pair .none (.fst (.var (.succ .zero)))))
                  (.ret (.pair (.some (realPartyE (.snd (.snd (.var (.succ (.succ .zero)))))
                      (.var .zero) (vpRoot (.snd (.snd (.var (.succ (.succ .zero))))))
                      (vpVS (.snd (.snd (.var (.succ (.succ .zero))))))
                      (vpVR (.snd (.snd (.var (.succ (.succ .zero))))))))
                    (.fst (.var (.succ (.succ .zero))))))))
              (.ret (.pair (.some (realPartyE (.snd (.snd (.var (.succ .zero))))
                  (.var .zero) (vpRoot (.snd (.snd (.var (.succ .zero)))))
                  (vpVS (.snd (.snd (.var (.succ .zero)))))
                  (vpVR (.snd (.snd (.var (.succ .zero)))))))
                (.fst (.var (.succ .zero)))))))))
      (fun _ y => ∀ st, y.1 = some st →
        st.2.2.2.2.2.2 ≤ k ∧
        vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
          st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps) := by
  intro M II
  dsimp only [compilePureAuxComp]
  refine GPost.liftReC_bind
    (GPost.liftReE_pair GPost.trivial
      (GPost.liftReE_pair GPost.trivial
        (GPost.liftReE_qFree _ hvpQF
          (Post := fun _ x => VpCap (γvT := .opt (.base .γ)) (svT := .base .sig) k x)
          hP)))
    (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial)
      (GPost.liftReC_bind GPost.trivial
        (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial)
          (GPost.liftReC_ret_qFree rfl fun _ _ _ h => by cases h)
          (GPost.liftReC_ret_qFree
            (by dsimp only [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat,
                  Expr.v0, Expr.v1, Expr.v2,
                  compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
            fun ρ3 hp3 st hst => by
              rcases ρ3 with _ | ⟨γ, _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩
              dsimp only [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat,
                Expr.v0, Expr.v1, Expr.v2,
                compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ] at hst
              injection hst with hst; subst hst
              exact ⟨hp3.1.1.1.2.2.2.1, hp3.1.1.1.2.2.2.2.2⟩)))
      (GPost.liftReC_ret_qFree
        (by dsimp only [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat,
              Expr.v0, Expr.v1,
              compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
        fun ρ2 hp2 st hst => by
          rcases ρ2 with _ | ⟨γ, _ | ⟨tup0, _⟩⟩
          dsimp only [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat,
            Expr.v0, Expr.v1,
            compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ] at hst
          injection hst with hst; subst hst
          exact ⟨hp2.1.2.2.2.1, hp2.1.2.2.2.2.2⟩))

private theorem hooksCKAAll_tightOK {ℓ w B0 n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (mo : Mode) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    HooksTightOK (W := CkaG Pt) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (B0 := B0) (I := ckaTargetIface ℓ Pt) (hw0 := hw0)
      (A := ckaCertAns C K Dh encPt encT decT lam) M.sampMacro M.queryMacro
      (hooksCKAC B0 1 mo) (sessQueryMaxF8 ℓ n / 9) ∧
    HooksTightOK (W := CkaG Pt) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (B0 := B0) (I := ckaTargetIface ℓ Pt) (hw0 := hw0)
      (A := ckaCertAns C K Dh encPt encT decT lam) M.sampMacro M.queryMacro
      (hooksCKABucketC B0 1 mo.tL) (sessQueryMaxF8 ℓ n / 9) ∧
    HooksTightOK (W := CkaG Pt) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (B0 := B0) (I := ckaTargetIface ℓ Pt) (hw0 := hw0)
      (A := ckaCertAns C K Dh encPt encT decT lam) M.sampMacro M.queryMacro
      (hooksCKAUC B0 1 mo) (sessQueryMaxF8 ℓ n / 9) := by
  intro M
  have hans := primAnsOk_cka_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro Γ' hE _ _ tE γvE σE tnE P
      dsimp only [hooksCKAC, hooksCKABucketC, hooksCKAUC, ckaStartRecvC, ckaStartRecvAnsE,
        ckaStartRecvBucketAnsE, ckaStartRecvUAnsE, compilePureAuxComp, compilePureAuxExpr,
        ckaAuxBundle, ckaOpMacro]
      exact GPost.conseq
        (GPost.liftReE_pair
          (Qa := fun _ ans =>
            ∀ (γ' : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.opt (.base CryptoGames.CKA.CKASort.γ))).denote)
              (σ' : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.base CryptoGames.CKA.CKASort.sig)).denote)
              (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote),
              ans = some (some (γ', σ', rs)) → rs.2.2 = [])
          (Qb := fun _ _ => True)
          (GPost.liftReE_letE GPost.trivial
            (GPost.liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
              GPost.trivial (fun _ _ _ _ => trivial)
              (GPost.liftReE_ite GPost.trivial
                (GPost.liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
                  GPost.trivial (fun _ _ _ _ => trivial)
                  (GPost.liftReE_qFree _ rfl fun _ _ _ _ _ h => by nomatch h)
                  (some_some_callFsInitRecv_gpost (I := ckaTargetIface ℓ Pt) _ _ _))
                (GPost.liftReE_qFree _ rfl fun _ _ _ _ _ h => by nomatch h))
              (some_some_callFsInitRecv_gpost (I := ckaTargetIface ℓ Pt) _ _ _)))
          GPost.trivial)
        (fun _ _ => trivial) (fun _ _ _ h => h.1)
    · intro Γ' hE _ _ _ ssE hdrE mE _ P
      dsimp only [hooksCKAC, hooksCKABucketC, hooksCKAUC, ckaFsSendC]
      exact shared_fsSend_gpost (idOf := idOf) (B0 := B0) (I := ckaTargetIface ℓ Pt)
        M.sampMacro M.queryMacro hans hE ssE hdrE mE
    · intro Γ' hE _ _ _ rsE hdrE eE _ hrsQF heQF P hP
      dsimp only [hooksCKAC, hooksCKABucketC, hooksCKAUC, ckaFsRecvC]
      exact shared_fsRecv_gpost (idOf := idOf) (B0 := B0) (I := ckaTargetIface ℓ Pt)
        M.sampMacro M.queryMacro hE rsE hdrE eE hrsQF heQF hP
    · intro k Γ' hE _ pE oldE newE hnewQF P hP
      dsimp only [hooksCKAC, hooksCKABucketC, hooksCKAUC, ckaCommitC]
      exact cka_commit_gpost idOf 1 _ hE pE oldE newE hnewQF hP
    · intro k Γ' hE _ pE vpE hvpQF P hP
      dsimp only [hooksCKAC, hooksCKABucketC, hooksCKAUC, ckaRevealC]
      exact cka_reveal_gpost idOf hE pE vpE hvpQF hP

/-! ### PRNG Bucket-Auth Initializer & 2 `HooksTightOK` Instances (`#45` `Main` & `ForgedHdr`) -/

private theorem initPRNGBucketAuthEStateC_gpost {ℓ w B0 L : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} (idOf : Party → IdentityKey) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0))}
    (tL : Option ℕ) (t : ℕ) {Γ'}
    (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} :
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    GPostRe A P
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        (compilePureAuxComp M (initPRNGBucketAuthEStateC L tL t bE)))
      (fun _ (es : (mapTy (fSortCKA ℓ Pt) (PbaEsTy ℓ Pt)).denote) =>
        GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) 0 es.1) := by
  intro M
  change GPostRe A P
    (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
      (compilePureAuxComp
        (ckaAuxBundle (W := PrngG Pt) (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt)
          M.sampMacro M.queryMacro)
        (initPRNGBucketAuthEStateC L tL t bE))) _
  let OO := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
  dsimp only [initPRNGBucketAuthEStateC, compilePureAuxComp]
  refine GPost.liftReC_bind GPost.trivial
    (GPost.liftReC_bind GPost.trivial
      (GPost.liftReC_bind GPost.trivial
        (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial) ?_ ?_)))
  · change GPostRe A _ (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 _) _
    refine GPost.conseq
      (GPost.liftReE_pair
        (abortedParties_gsCap (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt)
          M.sampMacro M.queryMacro
          (Expr.op (O := OO) CKAOp.ckaInitA Expr.v1)
          (Expr.op (O := OO) CKAOp.ckaInitB Expr.v1) Expr.v2)
        GPost.trivial)
      (fun _ _ => trivial) (fun _ _ _ h => h.1)
  · change GPostRe A _ (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 _) _
    refine GPost.conseq
      (GPost.liftReE_pair
        (initParties_gsCap (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt)
          M.sampMacro M.queryMacro
          (Expr.op (O := OO) CKAOp.ckaInitA Expr.v2)
          (Expr.op (O := OO) CKAOp.ckaInitB Expr.v2)
          (.fst Expr.v0)
          (Expr.op (O := OO) CKAOp.fsInitSender (.snd Expr.v0)) (.snd Expr.v0) Expr.v3)
        GPost.trivial)
      (fun _ _ => trivial) (fun _ _ _ h => h.1)

private theorem prngBucketAuthStartRecvC_gpost {ℓ w B0 L qep : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (PbaHsTy ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      (cGsTy (CkaVpTblTy ℓ Pt (.base .γ) (.opt (.base .sig)))))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .γ))
    (σvE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.opt (.base .sig)))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .t))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} :
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    GPostRe (prngCertAns C K Dh encPt encT decT lam) P
      (liftReC (W := PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        (compilePureAuxComp M
          (prngBucketAuthStartRecvC (Γ' := Γ') L 1 qep tL t hE ctxE pE tE γE σvE tnE)))
      (fun _ (y : Option (Option
          ((mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
              (.base CryptoGames.CKA.CKASort.γ)).denote ×
            (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
              (.opt (.base CryptoGames.CKA.CKASort.sig))).denote ×
            (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)) ×
          (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote) =>
        ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) → rs.2.2 = []) := by
  intro M
  change GPostRe (prngCertAns C K Dh encPt encT decT lam) P
    (liftReC (W := PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
      (compilePureAuxComp
        (ckaAuxBundle (W := PrngG Pt) (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt)
          M.sampMacro M.queryMacro)
        (prngBucketAuthStartRecvC (Γ' := Γ') L 1 qep tL t hE ctxE pE tE γE σvE tnE))) _
  dsimp only [prngBucketAuthStartRecvC, compilePureAuxComp]
  refine GPost.liftReC_bind GPost.trivial
    (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial) ?_
      (by dsimp only [compilePureAuxExpr, ckaAuxBundle, ckaOpMacro]
          exact ret_some_some_callFsInitRecv_gpost (I := prngTargetIface ℓ Pt) _ _ _ _))
  refine GPost.liftReC_ite GPost.trivial ?_
    (by dsimp only [compilePureAuxExpr]
        exact ret_some_none_callStartRecv_gpost (I := prngTargetIface ℓ Pt) _)
  refine GPost.liftReC_ite GPost.trivial
    (by dsimp only [compilePureAuxExpr]
        exact ret_none_callStartRecv_gpost (I := prngTargetIface ℓ Pt) _) ?_
  refine GPost.liftReC_ite GPost.trivial
    (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial)
      (by dsimp only [compilePureAuxExpr]
          exact ret_none_callStartRecv_gpost (I := prngTargetIface ℓ Pt) _)
      (by dsimp only [compilePureAuxExpr, ckaAuxBundle, ckaOpMacro]
          exact ret_some_some_callFsInitRecv_gpost (I := prngTargetIface ℓ Pt) _ _ _ _)) ?_
  refine GPost.liftReC_ite GPost.trivial
    (GPost.liftReC_bind GPost.trivial
      (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial)
        (by dsimp only [compilePureAuxExpr]
            exact ret_none_callStartRecv_gpost (I := prngTargetIface ℓ Pt) _)
        (by dsimp only [compilePureAuxExpr, ckaAuxBundle, ckaOpMacro]
            exact ret_some_some_callFsInitRecv_gpost (I := prngTargetIface ℓ Pt) _ _ _ _))) ?_
  refine GPost.liftReC_ite GPost.trivial
    (GPost.liftReC_bind GPost.trivial
      (by dsimp only [compilePureAuxExpr, ckaAuxBundle, ckaOpMacro]
          exact ret_some_some_callFsInitRecv_gpost (I := prngTargetIface ℓ Pt) _ _ _ _))
    (by dsimp only [compilePureAuxExpr]
        exact ret_some_none_callStartRecv_gpost (I := prngTargetIface ℓ Pt) _)

private theorem hooksPRNGBucketAuthMain_tightOK {ℓ w B0 L qep n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (tL : Option ℕ) (t : ℕ) :
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    HooksTightOK (W := PrngG Pt) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (B0 := B0) (I := prngTargetIface ℓ Pt) (hw0 := hw0)
      (A := prngCertAns C K Dh encPt encT decT lam)
      M.sampMacro M.queryMacro
      (hooksPRNGBucketAuthMainC L B0 1 qep tL t) (sessQueryMaxF8 ℓ n / 9) := by
  intro M
  have hans := primAnsOk_prng_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' hE _ _ tE γE _ tnE P
    dsimp only [hooksPRNGBucketAuthMainC, prngBucketAuthMainStartRecvC, compilePureAuxComp]
    exact GPost.liftReC_bind GPost.trivial
      (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial)
        (GPost.liftReC_ite GPost.trivial
          (by dsimp only [compilePureAuxExpr]
              exact ret_none_callStartRecv_gpost (I := prngTargetIface ℓ Pt) _)
          (by dsimp only [compilePureAuxExpr]
              exact ret_some_none_callStartRecv_gpost (I := prngTargetIface ℓ Pt) _))
        (by dsimp only [compilePureAuxExpr, ckaAuxBundle, ckaOpMacro]
            exact ret_some_some_callFsInitRecv_gpost (I := prngTargetIface ℓ Pt) _ _ _ _))
  · intro Γ' hE _ _ _ ssE hdrE mE _ P
    dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC, prngBucketAuthFsSendC]
    exact shared_fsSend_gpost (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt)
      M.sampMacro M.queryMacro hans hE ssE hdrE mE
  · intro Γ' hE _ _ _ rsE hdrE eE _ hrsQF heQF P hP
    dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC, prngBucketAuthFsRecvC]
    exact shared_fsRecv_gpost (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt)
      M.sampMacro M.queryMacro hE rsE hdrE eE hrsQF heQF hP
  · intro k Γ' hE _ _ _ newE hnewQF P hP
    dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC, prngBucketAuthCommitC]
    exact GPost.conseq
      (GPost.liftReE_pair
        (GPost.liftReE_some
          (GPost.liftReE_qFree _ hnewQF
            (Post := fun _ x => VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) k x)
            hP))
        GPost.trivial)
      (fun _ h => h)
      (fun _ _ _ ⟨⟨x, hx, hcap⟩, _⟩ new' heq => by
        rw [hx] at heq; injection heq with heq; subst heq; exact hcap)
  · intro k Γ' hE ctxE _ vpE hvpQF P hP
    dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC, prngBucketAuthRevealC,
      compilePureAuxComp]
    refine GPost.liftReC_bind
      (GPost.liftReE_pair GPost.trivial
        (GPost.liftReE_pair GPost.trivial
          (GPost.liftReE_qFree _ hvpQF
            (Post := fun _ x => VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) k x)
            hP)))
      (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial)
        (GPost.liftReC_ite GPost.trivial
          (GPost.liftReC_bind GPost.trivial
            (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial)
              (GPost.liftReC_ret_qFree rfl fun _ _ _ h => by cases h)
              (GPost.conseq
                (GPost.liftReE_pair
                  (GPost.liftReE_some
                    (GPost.liftReE_qFree _
                      (by dsimp only [realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat,
                            Expr.v0, Expr.v1, Expr.v2,
                            compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
                      (Post := fun _ (st : (mapTy (fSortCKA ℓ Pt) (CkaPsTy ℓ Pt)).denote) =>
                        st.2.2.2.2.2.2 ≤ k ∧
                        vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
                          st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps)
                      fun ρ3 hp3 => by
                        rcases ρ3 with _ | ⟨σOut, _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩
                        dsimp only [ckaAuxBundle, realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur,
                          vpTcurNat, Expr.v0, Expr.v1, Expr.v2,
                          compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                          envHd_cons, envTl_cons] at hp3 ⊢
                        exact ⟨hp3.1.1.1.1.2.2.2.1, hp3.1.1.1.1.2.2.2.2.2⟩))
                  GPost.trivial)
                (fun _ h => h)
                (fun _ _ _ ⟨⟨x, hx, hcap⟩, _⟩ st heq => by
                  rw [hx] at heq; injection heq with heq; subst heq; exact hcap))))
          (GPost.liftReC_ret_qFree rfl fun _ _ _ h => by cases h))
        (GPost.conseq
          (GPost.liftReE_pair
            (GPost.liftReE_some
              (GPost.liftReE_qFree _
                (by dsimp only [realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat,
                      Expr.v0, Expr.v1,
                      compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
                (Post := fun _ (st : (mapTy (fSortCKA ℓ Pt) (CkaPsTy ℓ Pt)).denote) =>
                  st.2.2.2.2.2.2 ≤ k ∧
                  vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
                    st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps)
                fun ρ2 hp2 => by
                  rcases ρ2 with _ | ⟨σ, _ | ⟨tup0, _⟩⟩
                  dsimp only [ckaAuxBundle, realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur,
                    vpTcurNat, Expr.v0, Expr.v1,
                    compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                    envHd_cons, envTl_cons] at hp2 ⊢
                  exact ⟨hp2.1.2.2.2.1, hp2.1.2.2.2.2.2⟩))
            GPost.trivial)
          (fun _ h => h)
          (fun _ _ _ ⟨⟨x, hx, hcap⟩, _⟩ st heq => by
            rw [hx] at heq; injection heq with heq; subst heq; exact hcap)))

private theorem hooksPRNGBucketAuthForgedHdr_tightOK {ℓ w B0 L qep n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (tL : Option ℕ) (t : ℕ) :
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    HooksTightOK (W := PrngG Pt) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (B0 := B0) (I := prngTargetIface ℓ Pt) (hw0 := hw0)
      (A := prngCertAns C K Dh encPt encT decT lam)
      M.sampMacro M.queryMacro
      (hooksPRNGBucketAuthForgedHdrC L B0 1 qep tL t) (sessQueryMaxF8 ℓ n / 9) := by
  intro M
  have hans := primAnsOk_prng_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' hE ctxE pE tE γE σvE tnE P
    exact prngBucketAuthStartRecvC_gpost C K idOf Dh encPt encT decT lam hw0 tL t
      hE ctxE pE tE γE σvE tnE
  · intro Γ' hE _ _ _ ssE hdrE mE _ P
    dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC, prngBucketAuthFsSendC]
    exact shared_fsSend_gpost (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt)
      M.sampMacro M.queryMacro hans hE ssE hdrE mE
  · intro Γ' hE _ _ _ rsE hdrE eE _ hrsQF heQF P hP
    dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC, prngBucketAuthFsRecvC]
    exact shared_fsRecv_gpost (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt)
      M.sampMacro M.queryMacro hE rsE hdrE eE hrsQF heQF hP
  · intro k Γ' hE _ _ _ newE hnewQF P hP
    dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC, prngBucketAuthCommitC]
    exact GPost.conseq
      (GPost.liftReE_pair
        (GPost.liftReE_some
          (GPost.liftReE_qFree _ hnewQF
            (Post := fun _ x => VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) k x)
            hP))
        GPost.trivial)
      (fun _ h => h)
      (fun _ _ _ ⟨⟨x, hx, hcap⟩, _⟩ new' heq => by
        rw [hx] at heq; injection heq with heq; subst heq; exact hcap)
  · intro k Γ' hE ctxE _ vpE hvpQF P hP
    dsimp only [hooksPRNGBucketAuthForgedHdrC, prngBucketAuthForgedHdrRevealC, compilePureAuxComp]
    refine GPost.liftReC_bind
      (GPost.liftReE_pair GPost.trivial
        (GPost.liftReE_pair GPost.trivial
          (GPost.liftReE_qFree _ hvpQF
            (Post := fun _ x => VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) k x)
            hP)))
      (GPost.liftReC_ite GPost.trivial
        (GPost.liftReC_ret_qFree rfl fun _ _ _ h => by cases h)
        (GPost.liftReC_caseOpt (Qa := fun _ _ => True) GPost.trivial (fun _ _ _ _ => trivial)
          (GPost.liftReC_ret_qFree rfl fun _ _ _ h => by cases h)
          (GPost.liftReC_ret_qFree
            (by dsimp only [realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat,
                  Expr.v0, Expr.v1,
                  compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
            fun ρ2 hp2 st hst => by
              rcases ρ2 with _ | ⟨σ, _ | ⟨tup0, _⟩⟩
              dsimp only [ckaAuxBundle, realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat,
                Expr.v0, Expr.v1,
                compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ,
                envHd_cons, envTl_cons] at hp2 hst
              injection hst with hst; subst hst
              exact ⟨hp2.1.1.2.2.2.1, hp2.1.1.2.2.2.2.2⟩)))

/-! ### Active `IdFig8TightExtra` & Exported `DynFig8TightExtra` Theorems (`#43`, `#44`, `#42`, `#45`) -/

private theorem active_redCKAPrivGen_idTightExtra {ℓ w n q qep' i : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (isU : Bool) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam)
      (fun _ => True) 516 (fun _ => True)
      (if isU then (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redCKAPrivU tL i
       else (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redCKAPriv tL i) := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let mo : Mode := ⟨false, tL, i⟩
  let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hans := primAnsOk_cka_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  have hHkAll := hooksCKAAll_tightOK (ℓ := ℓ) (B0 := B0) (n := n) C K idOf Dh encPt encT decT lam hw0 mo
  have hGen : ∀ (hsT : Ty (Fig8CkaSig ℓ Pt))
      (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaIface (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
          (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
        (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsT)
      (hHk : HooksTightOK (W := CkaG Pt) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (B0 := B0) (I := ckaTargetIface ℓ Pt) (hw0 := hw0)
        (A := ckaCertAns C K Dh encPt encT decT lam) M.sampMacro M.queryMacro hk (sessQueryMaxF8 ℓ n / 9))
      (initC : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ [.unit]
        (.prod .unit (esTy (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)) hsT)))
      (finC : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
        [esTy (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)) hsT, .bool] .bool)
      (hInitC : GPostRe (ckaCertAns C K Dh encPt encT decT lam) (fun _ => True)
        (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M initC))
        (fun _ (y : Unit × (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (esTy (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)) hsT)).denote) =>
          GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) 0 y.2.1)),
      IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
        (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam) (fun _ => True) 516 (fun _ => True)
        (guardRed (ℓ < 10 ^ 6) (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
          (⟨esTy (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)) hsT, initC,
            implEC hk (q + 1) (2 + 1) qep' maxForwardJumps (modeCfgEC _ mo) mo.policy (.var .zero) (.var (.succ .zero)),
            finC⟩ : CkaShallowRed ℓ Pt C Dh encPt encT idOf lam B0)) .unit (.inl .none) (.bool false)) := by
    intro hsT hk hHk initC finC hInitC
    let R : CkaShallowRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      ⟨esTy (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)) hsT, initC,
        implEC hk (q + 1) (2 + 1) qep' maxForwardJumps (modeCfgEC _ mo) mo.policy (.var .zero) (.var (.succ .zero)), finC⟩
    refine IdFig8TightExtra.guardRed (ℓ < 10 ^ 6) false fun _ => ?_
    refine ⟨⟨fun m s => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) (q - m) s.1.1,
      wireQDom_cka_uncond hw0 _ _, ?_, ?_, fun _ _ _ _ _ _ => wireQDom_cka_uncond hw0 _ _⟩⟩
    · intro v hv
      have hInit := GPost.compilePureAuxRed_init_cka (K := K) (decT := decT) (I := ckaTargetIface ℓ Pt)
        (hw0 := hw0) (A := ckaCertAns C K Dh encPt encT decT lam)
        (Qc := fun s => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) 0 s.1)
        idOf M.opMacro M.sampMacro M.queryMacro R hInitC
      rw [Nat.sub_self]; exact hInit.run (.cons () .nil) trivial hv
    · intro k hkLt t ht_qin _ s _ hsR
      refine ⟨wireQDom_cka_uncond hw0 _ _, fun v hv hv_vf hm _ => ?_⟩
      have hStep := GPost.compilePureAuxRed_handle_cka (K := K) (decT := decT) (I := ckaTargetIface ℓ Pt)
        (hw0 := hw0) (A := ckaCertAns C K Dh encPt encT decT lam)
        (Pst := fun s => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) (q - (k + 1)) s.1)
        (Qc := fun r s' => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) (q - (k + 1) + 1) s'.1 ∧ CsmrTightOK q n r)
        (Qout := fun v => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) (q - (k + 1) + 1) v.2.1.1 ∧
          ∃ r : CSMR ℓ Pt, v.1 = adaptRVal r ((fig8SmCodec ℓ Pt).qenc t) ∧ CsmrTightOK q n r)
        idOf M.opMacro M.sampMacro M.queryMacro R ((fig8SmCodec ℓ Pt).qenc t)
        (implEC_gpost _ _ _ (sub_succ_lt_self hkLt) hans hHk (q + 1) (2 + 1) qep' maxForwardJumps
          (modeCfgEC _ mo) mo.policy
          (fun tE htQF => by simp only [mo, modeCfgEC, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree, Bool.false_eq_true, ↓reduceIte] at htQF ⊢; rw [htQF]; rfl)
          (fun _ bE m0E m1E _ hbQF hm0QF hm1QF => by dsimp only [modeCfgEC, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hbQF hm0QF hm1QF ⊢; rw [hbQF, hm1QF, hm0QF]; rfl)
          (fun _ _ => rfl) t ht_qin)
        (fun r s' _ ⟨hg, hOut⟩ => ⟨hg, r, rfl, hOut⟩)
      obtain ⟨hg', r, hrEq, hOut⟩ := hStep.run (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ⟨hsR, rfl⟩ hv
      refine ⟨by change GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) (q - k) v.2.1.1; exact sub_succ_add_one_eq_sub hkLt ▸ hg', ?_⟩
      have hv1_vf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R v.1 := hv_vf.1
      rw [hrEq] at hv1_vf hm ⊢; exact fig8Tight_of_csmrTightOK hWin.2 hPt t r hOut hm hv1_vf
  cases isU
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hGen ckaHsTy (hooksCKAC B0 1 mo) hHkAll.1 _ _ (by
      dsimp only [compilePureAuxComp]
      exact GPost.liftReC_bind GPost.trivial (GPost.liftReC_bind (initCKAEStateC_gpost idOf mo _)
        (GPost.liftReC_ret_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; dsimp only [M, esG, esH, esAbort, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero]; exact hp.2)))
  · simp only [↓reduceIte]
    exact hGen ckaUHsTy (hooksCKAUC B0 1 mo) hHkAll.2.2 _ _ (by
      dsimp only [compilePureAuxComp]
      exact GPost.liftReC_bind GPost.trivial (GPost.liftReC_bind (initCKAEStateC_gpost idOf mo _)
        (GPost.liftReC_ret_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; dsimp only [M, esG, esH, esAbort, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero]; exact hp.2)))

private abbrev CkaAuthHdlTupTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  .prod (esTy (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)) ckaHsTy)
    (.prod (.opt .nat)
      (ckaSMQ (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))

private abbrev PbaHdlTupTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  .prod (PbaEsTy ℓ Pt) (.prod (.opt .nat) (.prod .bool
    (ckaSMQ (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))

section BucketAuthGPost

variable {ℓ w B0 q n kDone : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {C : Crypto} {K : MlKem} {idOf : Party → IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {sampMacro : (s : I₁.smp.Samp) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
  {queryMacro : (g : I₁.Tag) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
  {γvT svT hsT restT stT : Ty (Fig8CkaSig ℓ Pt)}

private theorem bucketAuthTr_gpost {qep' : ℕ}
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      I₁ γvT svT (.base .ss) (.base .rs) hsT)
    (hans : PrimAnsOk (W := W) C K Dh encPt encT decT lam I hw0 A
      (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    (hHk : HooksTightOK (W := W) (C := C) (K := K) (idOf := idOf) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (B0 := B0)
      (I := I) (hw0 := hw0) (A := A) sampMacro queryMacro hk (sessQueryMaxF8 ℓ n / 9))
    (projEs : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) stT).denote →
      (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
        (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)).denote)
    (mkSt : ∀ {Γ'}, Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
        (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) →
      Var Γ' (.prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) restT) →
      Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' stT)
    (hmkSt_qf : ∀ {Γ'} (e : Expr _ Γ' (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)) (v : Var Γ' _),
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) e) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) (mkSt e v)))
    (hmkSt_eval : ∀ {Γ'} (e : Expr _ Γ' (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)) (v : Var Γ' _) ρ,
      projEs ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (mkSt e v)).eval ρ) =
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) e).eval ρ)
    {b c d : Ty (Fig8CkaSig ℓ Pt)} {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (.prod .bool (.prod (.base CryptoGames.CKA.CKASort.msg)
        (.opt (.base CryptoGames.CKA.CKASort.ccoins))) ::
        b :: c :: d :: .prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) restT :: Γ0)) → Prop}
    (hPre : ∀ ρ, P ρ → GsCap (γvT := γvT) (svT := svT) kDone
      (envHd (envTl (envTl (envTl (envTl ρ))))).1.1) :
    let B := ckaAuxBundle (W := W) (idOf := idOf) (B0 := B0) (I := I) sampMacro queryMacro
    let a := Ty.prod .bool (.prod (.base CryptoGames.CKA.CKASort.msg)
      (.opt (.base CryptoGames.CKA.CKASort.ccoins)))
    let tupT := Ty.prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) restT
    let v5 : Var (a :: a :: b :: c :: d :: tupT :: Γ0) tupT := .succ (.succ (.succ (.succ (.succ .zero))))
    let v6 : Var (cGsTy (CkaVpTblTy ℓ Pt γvT svT) :: a :: a :: b :: c :: d :: tupT :: Γ0) tupT := .succ v5
    let v7 : Var (.prod (.opt (.prod (CkaVpTblTy ℓ Pt γvT svT) (CkaHdrCtTy ℓ Pt))) hsT ::
      cGsTy (CkaVpTblTy ℓ Pt γvT svT) :: a :: a :: b :: c :: d :: tupT :: Γ0) tupT := .succ v6
    let v8 : Var (.prod (CkaVpTblTy ℓ Pt γvT svT) (CkaHdrCtTy ℓ Pt) ::
      .prod (.opt (.prod (CkaVpTblTy ℓ Pt γvT svT) (CkaHdrCtTy ℓ Pt))) hsT ::
      cGsTy (CkaVpTblTy ℓ Pt γvT svT) :: a :: a :: b :: c :: d :: tupT :: Γ0) tupT := .succ v7
    GPostRe A P
      (liftReC (W := W) C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp B
          (Comp.bind (.ret (.var .zero))
            (.ite (orE (esAbort (.fst (.var v5))) (cGsWin (esG (.fst (.var v5)))))
              (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (mkSt (.fst (.var v5)) v5)))
              (.caseOpt (cEpMgmtE (2 + 1) qep' (esG (.fst (.var v5))) (.fst (.var .zero))
                  (isSomeE (.snd (.snd (.var .zero)))))
                (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (mkSt (.fst (.var v5)) v5)))
                (.bind (vSendC hk (esH (.fst (.var v6)))
                    (.var .zero) (.fst (.var (.succ .zero)))
                    (pGet (cGsSt (.var .zero)) (.fst (.var (.succ .zero))))
                    (.fst (.snd (.var (.succ .zero)))) .none
                    (.snd (.snd (.var (.succ .zero)))))
                  (.caseOpt (.fst (.var .zero))
                    (.ret (.pair (.inl (.inl (.inl (.inl .none))))
                      (mkSt (esMk (esG (.fst (.var v7))) (.snd (.var .zero)) (.bool true)) v7)))
                    (.ret (.pair (.inl (.inl (.inl (.inl (.some (.snd (.var .zero)))))))
                      (mkSt (esMk (cRecordE (q + 1) (2 + 1) (.var (.succ (.succ .zero)))
                            (.fst (.var (.succ (.succ (.succ .zero))))) (.fst (.var .zero))
                            (.pair (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
                              (.pair (pGet (cGsEpoch (.var (.succ (.succ .zero))))
                                  (.fst (.var (.succ (.succ (.succ .zero))))))
                                (.add (pGet (cGsIdx (.var (.succ (.succ .zero))))
                                    (.fst (.var (.succ (.succ (.succ .zero)))))) (.nat 1))))
                              (.pair (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
                                (.snd (.var .zero)))) (.bool false))
                          (.snd (.var (.succ .zero)))
                          (esAbort (.fst (.var v8)))) v8))))))))))
      (fun _ (y : CSMR ℓ Pt × (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) stT).denote) =>
        GsCap (γvT := γvT) (svT := svT) (kDone + 1) (projEs y.2).1 ∧ CsmrTightOK q n y.1) := by
  intro B a tupT v5 v6 v7 v8
  dsimp only [compilePureAuxComp]
  exact GPost.liftReC_bind GPost.trivial
    (GPost.liftReC_ite GPost.trivial
      (GPost.liftReC_ret_qFree
        (by dsimp only [compilePureAuxExpr]; exact liftQFree_pair rfl (hmkSt_qf _ _ rfl))
        fun ρ6 hp6 => by
          have hes := (hPre (envTl ρ6) hp6.1.1).mono (Nat.le_succ kDone)
          refine ⟨?_, (fun _ h => by nomatch h), (fun _ h => by nomatch h),
            (fun _ _ _ _ _ h => by nomatch h), (fun _ _ _ _ _ h => by nomatch h), (fun _ h => by nomatch h)⟩
          dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
          dsimp only [B, ckaAuxBundle, v5, compilePureAuxExpr, mapVarAux, Expr.eval]
          simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact hes)
      (GPost.liftReC_caseOpt
        (Qe := fun _ opt => ∀ s1, opt = some s1 → GsCap (γvT := γvT) (svT := svT) kDone s1)
        (Qa := fun _ s1 => GsCap (γvT := γvT) (svT := svT) kDone s1)
        (GPost.liftReE_qFree _
          (liftQFree_cEpMgmtE (W := W) (K := K) (decT := decT) (I := I)
            (vpT := CkaVpTblTy ℓ Pt γvT svT) sampMacro queryMacro (2 + 1) qep'
            (esG (.fst (.var v5))) (.fst (.var .zero)) (isSomeE (.snd (.snd (.var .zero))))
            rfl rfl (by dsimp only [isSomeE, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl))
          fun ρ6 hp6 s1 hs1 => by
            refine gsCap_of_cEpMgmtE_eq_some (W := W) (I := I) sampMacro queryMacro (2 + 1) qep'
              (esG (.fst (.var v5))) (.fst (.var .zero)) (isSomeE (.snd (.snd (.var .zero)))) ρ6 hs1 ?_
            dsimp only [B, ckaAuxBundle, esG, v5, compilePureAuxExpr, mapVarAux, Expr.eval]
            simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact hPre (envTl ρ6) hp6.1.1)
        (fun _ s1 _ h => h s1 rfl)
        (GPost.liftReC_ret_qFree
          (by dsimp only [compilePureAuxExpr]; exact liftQFree_pair rfl (hmkSt_qf _ _ rfl))
          fun ρ6 hp6 => by
            have hes := (hPre (envTl ρ6) hp6.1.1.1).mono (Nat.le_succ kDone)
            refine ⟨?_, (fun _ h => by nomatch h), (fun _ h => by nomatch h),
              (fun _ _ _ _ _ h => by nomatch h), (fun _ _ _ _ _ h => by nomatch h), (fun _ h => by nomatch h)⟩
            dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
            dsimp only [B, ckaAuxBundle, v5, compilePureAuxExpr, mapVarAux, Expr.eval]
            simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact hes)
        (GPost.liftReC_bind
          (vSendC_gpost _ _ _ hans hHk _ _ _ _ _ _ _ rfl rfl rfl
            (by dsimp only [pGet, cGsSt, Expr.v0, Expr.v1, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
            rfl rfl rfl
            fun ρ7 hp7 => by
              rcases ρ7 with _ | ⟨_, _ | ⟨_, _⟩⟩
              dsimp only [B, ckaAuxBundle, pGet, cGsSt, Expr.v0, Expr.v1,
                compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons]
              exact hp7.2.pGet_vpCap _)
          (GPost.liftReC_caseOpt
            (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
              (.prod (CkaVpTblTy ℓ Pt γvT svT) (CkaHdrCtTy ℓ Pt)))
            (Qa := fun _ sc => VpCap (γvT := γvT) (svT := svT) (kDone + 1) sc.1 ∧
              sc.2.2.2.1.1.length ≤ sessOpByteCap ℓ)
            (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
            (fun ρ8 sc hp8 hsc => by rcases ρ8 with _ | ⟨_, _⟩; exact hp8.2 sc.1 sc.2 hsc)
            (GPost.liftReC_ret_qFree
              (by dsimp only [compilePureAuxExpr]; exact liftQFree_pair rfl (hmkSt_qf _ _ rfl))
              fun ρ8 hp8 => by
                have hes := (hPre (envTl (envTl (envTl ρ8))) hp8.1.1.1.1.1).mono (Nat.le_succ kDone)
                refine ⟨?_, (fun _ h => by nomatch h), (fun _ h => by nomatch h),
                  (fun _ _ _ _ _ h => by nomatch h), (fun _ _ _ _ _ h => by nomatch h), (fun _ h => by nomatch h)⟩
                dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
                dsimp only [B, ckaAuxBundle, esMk, esG, v7, v6, v5, compilePureAuxExpr, mapVarAux, Expr.eval]
                simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact hes)
            (GPost.liftReC_ret_qFree
              (by dsimp only [compilePureAuxExpr]; exact liftQFree_pair rfl (hmkSt_qf _ _ (liftQFree_cka_of_hasNoOps _ rfl)))
              fun ρ9 hp9 => by
                have hsCap : GsCap (γvT := γvT) (svT := svT) (kDone + 1) (envHd (envTl (envTl ρ9))) :=
                  hp9.1.1.2.mono (Nat.le_succ kDone)
                have hstCap : VpCap (γvT := γvT) (svT := svT) (kDone + 1) (envHd ρ9).1 := hp9.2.1
                refine ⟨?_, (fun hc h => ?_), (fun _ h => by nomatch h),
                  (fun _ _ _ _ _ h => by nomatch h), (fun _ _ _ _ _ h => by nomatch h), (fun _ h => by nomatch h)⟩
                · dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
                  dsimp only [B, ckaAuxBundle, esMk, cRecordE, cGsMk, cGsSt, pSet, Expr.v0,
                    compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, GsCap]
                  simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]
                  cases (envHd (envTl (envTl (envTl ρ9)))).1
                  · exact ⟨hstCap, hsCap.2⟩
                  · exact ⟨hsCap.1, hstCap⟩
                · dsimp only [B, ckaAuxBundle, compilePureAuxExpr, mapVarAux, Expr.eval] at h
                  simp only [envGet_zero_eq_hd] at h
                  injection h with h; injection h with h; injection h with h
                  injection h with h; injection h with h; subst h; exact hp9.2.2)))))

private theorem bucketAuthCr_gpost (hkDone : kDone < q)
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      I₁ γvT svT (.base .ss) (.base .rs) hsT)
    (hHk : HooksTightOK (W := W) (C := C) (K := K) (idOf := idOf) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (B0 := B0)
      (I := I) (hw0 := hw0) (A := A) sampMacro queryMacro hk (sessQueryMaxF8 ℓ n / 9))
    (projEs : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) stT).denote →
      (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
        (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)).denote)
    (mkSt : ∀ {Γ'}, Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
        (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) →
      Var Γ' (.prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) restT) →
      Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' stT)
    (hmkSt_qf : ∀ {Γ'} (e : Expr _ Γ' (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)) (v : Var Γ' _),
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) e) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) (mkSt e v)))
    (hmkSt_eval : ∀ {Γ'} (e : Expr _ Γ' (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)) (v : Var Γ' _) ρ,
      projEs ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (mkSt e v)).eval ρ) =
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) e).eval ρ)
    {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (.bool :: .prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) restT :: Γ0)) → Prop}
    (hPre : ∀ ρ, P ρ → GsCap (γvT := γvT) (svT := svT) kDone (envHd (envTl ρ)).1.1) :
    let B := ckaAuxBundle (W := W) (idOf := idOf) (B0 := B0) (I := I) sampMacro queryMacro
    let tupT := Ty.prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) restT
    let v1 : Var (.bool :: tupT :: Γ0) tupT := .succ .zero
    let v2 : Var (.prod (.opt (CkaPsTy ℓ Pt)) hsT :: .bool :: tupT :: Γ0) tupT := .succ v1
    let v3 : Var (CkaPsTy ℓ Pt :: .prod (.opt (CkaPsTy ℓ Pt)) hsT :: .bool :: tupT :: Γ0) tupT := .succ v2
    GPostRe A P
      (liftReC (W := W) C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp B
          (Comp.ite (orE (esAbort (.fst (.var v1))) (orE (cGsWin (esG (.fst (.var v1))))
              (.not (cCorrAllowedE (q + 1) (esG (.fst (.var v1))) (.var .zero)))))
            (.ret (.pair (.inr .none) (mkSt (.fst (.var v1)) v1)))
            (.bind (hk.reveal (esH (.fst (.var v1))) (esG (.fst (.var v1))) (.var .zero)
                (pGet (cGsSt (esG (.fst (.var v1)))) (.var .zero)))
              (.caseOpt (.fst (.var .zero))
                (.ret (.pair (.inr .none)
                  (mkSt (esMk (esG (.fst (.var v2))) (.snd (.var .zero)) (.bool true)) v2)))
                (.ret (.pair (.inr (.some (.var .zero)))
                  (mkSt (esMk (cAfterCorrE (q + 1) (esG (.fst (.var v3))) (.var (.succ (.succ .zero))))
                      (.snd (.var (.succ .zero))) (esAbort (.fst (.var v3)))) v3))))))))
      (fun _ (y : CSMR ℓ Pt × (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) stT).denote) =>
        GsCap (γvT := γvT) (svT := svT) (kDone + 1) (projEs y.2).1 ∧ CsmrTightOK q n y.1) := by
  intro B tupT v1 v2 v3
  dsimp only [compilePureAuxComp]
  exact GPost.liftReC_ite GPost.trivial
    (GPost.liftReC_ret_qFree
      (by dsimp only [compilePureAuxExpr]; exact liftQFree_pair rfl (hmkSt_qf _ _ rfl))
      fun ρ2 hp2 => by
        have hes := (hPre ρ2 hp2.1).mono (Nat.le_succ kDone)
        refine ⟨?_, (fun _ h => by nomatch h), (fun _ h => by nomatch h),
          (fun _ _ _ _ _ h => by nomatch h), (fun _ _ _ _ _ h => by nomatch h), (fun _ h => by nomatch h)⟩
        dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
        dsimp only [B, ckaAuxBundle, v1, compilePureAuxExpr, mapVarAux, Expr.eval]
        simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact hes)
    (GPost.liftReC_bind
      (hHk.2.2.2.2 kDone _ _ _ _
        (by dsimp only [pGet, cGsSt, esG, v1, Expr.v0, Expr.v1, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
        _ fun ρ2 hp2 => by
          have hes := hPre ρ2 hp2.1
          dsimp only [B, ckaAuxBundle, pGet, cGsSt, esG, v1, Expr.v0, Expr.v1, compilePureAuxExpr, mapVarAux, Expr.eval]
          simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact hes.pGet_vpCap _)
      (GPost.liftReC_caseOpt
        (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (CkaPsTy ℓ Pt))
        (Qa := fun _ st => st.2.2.2.2.2.2 ≤ kDone ∧
          vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length)
            st.2.2.2.2.2.2 st.2.2.2.1 ≤ kDone * maxForwardJumps)
        (GPost.liftReE_qFree _ rfl fun _ _ => rfl)
        (fun ρ3 st hp3 hst => by rcases ρ3 with _ | ⟨_, _⟩; exact hp3.2 st hst)
        (GPost.liftReC_ret_qFree
          (by dsimp only [compilePureAuxExpr]; exact liftQFree_pair rfl (hmkSt_qf _ _ rfl))
          fun ρ3 hp3 => by
            have hes := (hPre (envTl ρ3) hp3.1.1.1).mono (Nat.le_succ kDone)
            refine ⟨?_, (fun _ h => by nomatch h), (fun _ h => by nomatch h),
              (fun _ _ _ _ _ h => by nomatch h), (fun _ _ _ _ _ h => by nomatch h), (fun _ h => by nomatch h)⟩
            dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
            dsimp only [B, ckaAuxBundle, esMk, esG, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval]
            simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact hes)
        (GPost.liftReC_ret_qFree
          (by
            dsimp only [compilePureAuxExpr]
            exact liftQFree_pair rfl (hmkSt_qf _ _ (by
              dsimp only [esMk, compilePureAuxExpr]
              exact liftQFree_pair
                (liftQFree_cAfterCorrE (W := W) (K := K) (decT := decT) (I := I)
                  (vpT := CkaVpTblTy ℓ Pt γvT svT) sampMacro queryMacro (q + 1)
                  (esG (.fst (.var v3))) (.var (.succ (.succ .zero))) rfl rfl) rfl)))
          fun ρ4 hp4 => by
            have hes := (hPre (envTl (envTl ρ4)) hp4.1.1.1).mono (Nat.le_succ kDone)
            dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
            dsimp only [esMk, compilePureAuxExpr, Expr.eval]
            refine ⟨gsCap_cAfterCorrE (W := W) (I := I) sampMacro queryMacro (q + 1)
              (esG (.fst (.var v3))) (.var (.succ (.succ .zero))) ρ4 ?_,
              (fun _ h => by nomatch h), (fun _ h => by nomatch h),
              (fun _ _ _ _ _ h => by nomatch h), (fun _ _ _ _ _ h => by nomatch h),
              (fun st h => by
                dsimp only [B, ckaAuxBundle, compilePureAuxExpr, mapVarAux, Expr.eval] at h
                simp only [envGet_zero_eq_hd] at h
                injection h with h; injection h with h; subst h
                exact ⟨hp4.2.1.trans (Nat.le_of_lt hkDone),
                  hp4.2.2.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hkDone))⟩)⟩
            dsimp only [B, ckaAuxBundle, esG, v3, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval]
            simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact hes)))

/-- Shared 5-arm `match q0` discharge for `#42` (`redCKAAuthBucketProg`) and `#45`
(`redPRNGAuthBucketHybridProg` `Main` & `ForgedHdr`), parametric in `mkSt` and `ijStAtom`. -/
private theorem bucketAuthArmMatch_gpost {qep' : ℕ} (hkDone : kDone < q) (tL : Option ℕ)
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      I₁ γvT svT (.base .ss) (.base .rs) hsT)
    (hans : PrimAnsOk (W := W) C K Dh encPt encT decT lam I hw0 A
      (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    (hHk : HooksTightOK (W := W) (C := C) (K := K) (idOf := idOf) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (B0 := B0)
      (I := I) (hw0 := hw0) (A := A) sampMacro queryMacro hk (sessQueryMaxF8 ℓ n / 9))
    (projEs : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) stT).denote →
      (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
        (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)).denote)
    (mkSt : ∀ {Γ'}, Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
        (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) →
      Var Γ' (.prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) restT) →
      Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' stT)
    (hmkSt_qf : ∀ {Γ'} (e : Expr _ Γ' (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)) (v : Var Γ' _),
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) e) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) (mkSt e v)))
    (hmkSt_eval : ∀ {Γ'} (e : Expr _ Γ' (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT)) (v : Var Γ' _) ρ,
      projEs ((compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro)
        (mkSt e v)).eval ρ) =
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) e).eval ρ)
    (t : (Fig8G Pt ℓ).Domain) (ht_qin : fig8QinOf Pt ℓ w n t)
    {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    (q0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (.prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) restT :: Γ0)
      (ckaSMQ (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (hq0E_qf : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) q0E))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (.prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) restT :: Γ0)) → Prop}
    (hPre : ∀ ρ, P ρ →
      GsCap (γvT := γvT) (svT := svT) kDone (envHd ρ).1.1 ∧
      (compilePureAuxExpr (ckaAuxBundle (idOf := idOf) (B0 := B0) sampMacro queryMacro) q0E).eval ρ =
        adaptQVal ((fig8SmCodec ℓ Pt).qenc t))
    {ijStAtom : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (.prod (.opt (ReductionDsl.Ty.sum .unit
            (.prod .nat (.prod .nat (.opt (.base CryptoGames.CKA.CKASort.msg))))))
            (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) ::
          .prod .bool (CkaHdrCtTy ℓ Pt) ::
          .sum (.sum (.sum
              (.prod .bool (.prod (.base CryptoGames.CKA.CKASort.msg)
                (.opt (.base CryptoGames.CKA.CKASort.ccoins))))
              (.prod .bool (.prod (.base CryptoGames.CKA.CKASort.msg)
                (.prod (.base CryptoGames.CKA.CKASort.msg)
                  (.opt (.base CryptoGames.CKA.CKASort.ccoins))))))
            (.prod .bool (CkaHdrCtTy ℓ Pt))) (.prod .bool (CkaHdrCtTy ℓ Pt)) ::
          .prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) restT :: Γ0))
      (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) stT)}
    (hijSt : GPostRe A
      (fun ρ => GsCap (γvT := γvT) (svT := svT) (kDone + 1) (envHd ρ).2.1)
      (liftReE C K Dh encPt encT decT lam I hw0 ijStAtom)
      (fun _ st => GsCap (γvT := γvT) (svT := svT) (kDone + 1) (projEs st).1)) :
    let B := ckaAuxBundle (W := W) (idOf := idOf) (B0 := B0) (I := I) sampMacro queryMacro
    let tupT := Ty.prod (esTy (CkaVpTblTy ℓ Pt γvT svT) hsT) restT
    let v1 : ∀ {a}, Var (a :: tupT :: Γ0) tupT := .succ .zero
    let v2 : ∀ {a b}, Var (a :: b :: tupT :: Γ0) tupT := .succ v1
    let v3 : ∀ {a b c}, Var (a :: b :: c :: tupT :: Γ0) tupT := .succ v2
    let v4 : ∀ {a b c d}, Var (a :: b :: c :: d :: tupT :: Γ0) tupT := .succ v3
    let v5 : ∀ {a b c d e}, Var (a :: b :: c :: d :: e :: tupT :: Γ0) tupT := .succ v4
    let v6 : ∀ {a b c d e f}, Var (a :: b :: c :: d :: e :: f :: tupT :: Γ0) tupT := .succ v5
    let v7 : ∀ {a b c d e f g}, Var (a :: b :: c :: d :: e :: f :: g :: tupT :: Γ0) tupT := .succ v6
    let v8 : ∀ {a b c d e f g h}, Var (a :: b :: c :: d :: e :: f :: g :: h :: tupT :: Γ0) tupT := .succ v7
    GPostRe A P
      (liftReC (W := W) C K Dh encPt encT decT lam I hw0
        (Comp.caseSum (compilePureAuxExpr B q0E)
          (.caseSum (.var .zero)
            (.caseSum (.var .zero)
              (.caseSum (.var .zero)
                (compilePureAuxComp B
                  (.bind (.ret (.var .zero))
                    (.ite (orE (esAbort (.fst (.var v5))) (cGsWin (esG (.fst (.var v5)))))
                      (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (mkSt (.fst (.var v5)) v5)))
                      (.caseOpt (cEpMgmtE (2 + 1) qep' (esG (.fst (.var v5))) (.fst (.var .zero))
                          (isSomeE (.snd (.snd (.var .zero)))))
                        (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (mkSt (.fst (.var v5)) v5)))
                        (.bind (vSendC hk (esH (.fst (.var v6)))
                            (.var .zero) (.fst (.var (.succ .zero)))
                            (pGet (cGsSt (.var .zero)) (.fst (.var (.succ .zero))))
                            (.fst (.snd (.var (.succ .zero)))) .none
                            (.snd (.snd (.var (.succ .zero)))))
                          (.caseOpt (.fst (.var .zero))
                            (.ret (.pair (.inl (.inl (.inl (.inl .none))))
                              (mkSt (esMk (esG (.fst (.var v7))) (.snd (.var .zero)) (.bool true)) v7)))
                            (.ret (.pair (.inl (.inl (.inl (.inl (.some (.snd (.var .zero)))))))
                              (mkSt (esMk (cRecordE (q + 1) (2 + 1) (.var (.succ (.succ .zero)))
                                    (.fst (.var (.succ (.succ (.succ .zero))))) (.fst (.var .zero))
                                    (.pair (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
                                      (.pair (pGet (cGsEpoch (.var (.succ (.succ .zero))))
                                          (.fst (.var (.succ (.succ (.succ .zero))))))
                                        (.add (pGet (cGsIdx (.var (.succ (.succ .zero))))
                                            (.fst (.var (.succ (.succ (.succ .zero)))))) (.nat 1))))
                                      (.pair (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
                                        (.snd (.var .zero)))) (.bool false))
                                  (.snd (.var (.succ .zero)))
                                  (esAbort (.fst (.var v8)))) v8)))))))))
                (compilePureAuxComp B
                  (.ret (.pair (.inl (.inl (.inl (.inr .none)))) (mkSt (.fst (.var v4)) v4)))))
              (compilePureAuxComp B
                (.bind (deliverEC hk (q + 1) maxForwardJumps (bucketAuthCfgEC 1 tL) (.fst (.var v3)) (.var .zero))
                  (.ret (.pair (.inl (.inl (.inr (.fst (.var .zero))))) (mkSt (.snd (.var .zero)) v4))))))
            (.bind
              (compilePureAuxComp B
                (injectEC hk (q + 1) (2 + 1) qep' (bucketAuthCfgEC 1 tL) (.fst (.var v2)) (.var .zero)))
              (.ret (.pair (.inl (.inr (.fst (.var .zero)))) ijStAtom))))
          (compilePureAuxComp B
            (.ite (orE (esAbort (.fst (.var v1))) (orE (cGsWin (esG (.fst (.var v1))))
                (.not (cCorrAllowedE (q + 1) (esG (.fst (.var v1))) (.var .zero)))))
              (.ret (.pair (.inr .none) (mkSt (.fst (.var v1)) v1)))
              (.bind (hk.reveal (esH (.fst (.var v1))) (esG (.fst (.var v1))) (.var .zero)
                  (pGet (cGsSt (esG (.fst (.var v1)))) (.var .zero)))
                (.caseOpt (.fst (.var .zero))
                  (.ret (.pair (.inr .none)
                    (mkSt (esMk (esG (.fst (.var v2))) (.snd (.var .zero)) (.bool true)) v2)))
                  (.ret (.pair (.inr (.some (.var .zero)))
                    (mkSt (esMk (cAfterCorrE (q + 1) (esG (.fst (.var v3))) (.var (.succ (.succ .zero))))
                        (.snd (.var (.succ .zero))) (esAbort (.fst (.var v3)))) v3)))))))))
      (fun _ (y : CSMR ℓ Pt × (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) stT).denote) =>
        GsCap (γvT := γvT) (svT := svT) (kDone + 1) (projEs y.2).1 ∧ CsmrTightOK q n y.1) := by
  intro B tupT v1 v2 v3 v4 v5 v6 v7 v8
  have hDlIj := qenc_dl_ij_ct_bytes_le t ht_qin
  have hcfgInj : ∀ {Γ'} (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr B tE) →
      LiftQFree (W := W) C K Dh encPt encT decT lam
        (compilePureAuxExpr B ((bucketAuthCfgEC 1 tL).injectFullE tE)) := by
    intro Γ' tE htQF
    cases tL <;> (
      dsimp only [B, bucketAuthCfgEC, validGuessE, CryptoGames.SM.healedByE, optNatLit, leN,
        Expr.v0, Expr.v1, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at htQF ⊢
      rw [htQF]; rfl)
  refine GPost.liftReC_caseSum
    (Qe := fun _ v => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = v)
    (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl x)
    (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inr x)
    (GPost.liftReE_qFree _ hq0E_qf fun ρ hp => (hPre ρ hp).2.symm)
    (fun _ _ _ hx => hx) (fun _ _ _ hx => hx)
    (GPost.liftReC_caseSum
      (Qe := fun _ v => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl v)
      (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl x))
      (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inr x))
      (GPost.liftReE_qFree _ rfl fun ρ hp2 => by dsimp only [Expr.eval]; simp only [envGet_zero_eq_hd]; exact hp2.2)
      (fun _ _ _ hx => hx) (fun _ _ _ hx => hx)
      (GPost.liftReC_caseSum
        (Qe := fun _ v => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl v))
        (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inl x)))
        (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inr x)))
        (GPost.liftReE_qFree _ rfl fun ρ hp3 => by dsimp only [Expr.eval]; simp only [envGet_zero_eq_hd]; exact hp3.2)
        (fun _ _ _ hx => hx) (fun _ _ _ hx => hx)
        (GPost.liftReC_caseSum
          (Qa := fun _ _ => True) (Qb := fun _ _ => True)
          GPost.trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
          (bucketAuthTr_gpost hk hans hHk projEs mkSt hmkSt_qf hmkSt_eval fun _ hp5 => (hPre _ hp5.1.1.1.1).1)
          (by
            dsimp only [compilePureAuxComp]
            exact GPost.liftReC_ret_qFree
              (by dsimp only [compilePureAuxExpr]; exact liftQFree_pair rfl (hmkSt_qf _ _ rfl))
              fun ρ5 hp5 => by
                have hes := (hPre _ hp5.1.1.1.1).1.mono (Nat.le_succ kDone)
                refine ⟨?_, (fun _ h => by nomatch h), (fun _ h => by nomatch h),
                  (fun _ _ _ _ _ h => by nomatch h), (fun _ _ _ _ _ h => by nomatch h), (fun _ h => by nomatch h)⟩
                dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
                dsimp only [B, ckaAuxBundle, v4, v3, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval]
                simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact hes))
        (by
          dsimp only [compilePureAuxComp]
          exact GPost.liftReC_bind
            (deliverEC_gpost _ _ _ hHk (q + 1) maxForwardJumps (bucketAuthCfgEC 1 tL) _ _ rfl rfl
              fun ρ4 hp4 => by
                rcases ρ4 with _ | ⟨x, ρ3⟩
                refine ⟨?_, hDlIj.1 x hp4.2⟩
                dsimp only [B, ckaAuxBundle, esG, v3, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_succ]
                simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp4.1.1.1).1)
            (GPost.liftReC_ret_qFree
              (by dsimp only [compilePureAuxExpr]; exact liftQFree_pair rfl (hmkSt_qf _ _ rfl))
              fun ρ5 hp5 => by
                refine ⟨?_, (fun _ h => by nomatch h), (fun _ h => by nomatch h),
                  (fun rr ep idx mo m' h hr hm => ?_),
                  (fun _ _ _ _ _ h => by nomatch h), (fun _ h => by nomatch h)⟩
                · dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
                  dsimp only [B, ckaAuxBundle, compilePureAuxExpr, mapVarAux, Expr.eval]
                  simp only [envGet_zero_eq_hd]; exact hp5.2.1
                · dsimp only [B, ckaAuxBundle, compilePureAuxExpr, mapVarAux, Expr.eval] at h
                  simp only [envGet_zero_eq_hd] at h
                  injection h with h; injection h with h; injection h with h
                  exact hp5.2.2 rr ep idx mo m' h hr hm)))
      (GPost.liftReC_bind
        (injectEC_gpost _ _ _ hHk (q + 1) (2 + 1) qep' (bucketAuthCfgEC 1 tL) hcfgInj _ _ rfl rfl
          fun ρ3 hp3 => by
            rcases ρ3 with _ | ⟨x, ρ2⟩
            refine ⟨?_, hDlIj.2 x hp3.2⟩
            dsimp only [B, ckaAuxBundle, esG, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_succ]
            simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp3.1.1).1)
        (by
          apply GPost.mapPost
          · apply GPost.liftReE_pair
            · apply GPost.liftReE_inl
              apply GPost.liftReE_inr
              exact GPost.liftReE_qFree _ rfl
                (Post := fun _ out0 => ∀ rr ep idx mo m', out0 = some rr → rr = .inr (ep, idx, mo) →
                  mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8)
                fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _⟩; exact hp4.2.2
            · exact hijSt.conseq (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _⟩; exact hp4.2.1) (fun _ _ _ h => h)
          · rintro _ _ _ ⟨⟨_, hx1, out0, hx2, hrrOut⟩, hg⟩
            exact ⟨hg,
              (fun _ h => by rw [hx1, hx2] at h; nomatch h),
              (fun _ h => by rw [hx1, hx2] at h; nomatch h),
              (fun _ _ _ _ _ h => by rw [hx1, hx2] at h; nomatch h),
              (fun rr ep idx mo m' h hr hm => by
                rw [hx1, hx2] at h; injection h with h; injection h with h
                exact hrrOut rr ep idx mo m' h hr hm),
              (fun _ h => by rw [hx1, hx2] at h; nomatch h)⟩)))
    (bucketAuthCr_gpost hkDone hk hHk projEs mkSt hmkSt_qf hmkSt_eval fun _ hp1 => (hPre _ hp1.1).1)

end BucketAuthGPost

private theorem active_redCKAAuth_idTightExtra {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam)
      (fun _ => True) 516 (fun _ => True)
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redCKAAuth tL) := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let R : CkaShallowRed ℓ Pt C Dh encPt encT idOf lam B0 :=
    redCKAAuthBucketProg (q + 1) B0 1 qep' maxForwardJumps tL
  let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let R₀ := compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
  have hans := primAnsOk_cka_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  have hHk := (hooksCKAAll_tightOK (ℓ := ℓ) (B0 := B0) (n := n) C K idOf Dh encPt encT decT lam hw0 ⟨true, tL, 0⟩).2.1
  have hRedEq : (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redCKAAuth tL =
      guardRed (ℓ < 10 ^ 6) R₀ .unit (.inl .none) (.bool false) := rfl
  rw [hRedEq]
  refine IdFig8TightExtra.guardRed (ℓ < 10 ^ 6) false fun _ => ?_
  let Reach : ℕ → R₀.σ.denote → Prop := fun m s =>
    GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) (q - m) s.1.1.1
  refine ⟨⟨Reach, wireQDom_cka_uncond hw0 _ _, ?_, ?_,
    fun _ _ _ _ _ _ => wireQDom_cka_uncond hw0 _ _⟩⟩
  · intro v hv
    have hInit : GPostRe (ckaCertAns C K Dh encPt encT decT lam) (fun _ => True)
        (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 R₀.init)
        (fun _ v => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) 0 v.2.1.1.1) := by
      refine GPost.compilePureAuxRed_init_cka (K := K) (decT := decT) (I := ckaTargetIface ℓ Pt)
        (hw0 := hw0) (A := ckaCertAns C K Dh encPt encT decT lam)
        (Qc := fun s => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) 0 s.1.1)
        idOf M.opMacro M.sampMacro M.queryMacro R ?_
      change GPostRe _ _ (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.init)) _
      dsimp only [R, redCKAAuthBucketProg, compilePureAuxComp]
      exact GPost.liftReC_bind (initCKAEStateC_gpost idOf ⟨true, tL, 0⟩ _)
        (GPost.liftReC_ret_qFree rfl fun ρ hp => by
          rcases ρ with _ | ⟨_, _⟩
          dsimp only [M, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero]; exact hp.2)
    dsimp only [Reach]; rw [Nat.sub_self]; exact hInit.run (.cons () .nil) trivial hv
  · intro k hk t ht_qin _ s _ hsR
    refine ⟨wireQDom_cka_uncond hw0 _ _, fun v hv hv_vf hm _ => ?_⟩
    let kDone := q - (k + 1)
    have hkDone : kDone < q := sub_succ_lt_self hk
    have hStep : GPostRe (ckaCertAns C K Dh encPt encT decT lam)
        (fun ρ : Env [R₀.σ, (fig8SmCodec ℓ Pt).Q] =>
          GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) kDone (envHd ρ).1.1.1 ∧
          envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc t)
        (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 R₀.handle)
        (fun _ v => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) (kDone + 1) v.2.1.1.1 ∧
          ∃ r : CSMR ℓ Pt, v.1 = adaptRVal r ((fig8SmCodec ℓ Pt).qenc t) ∧ CsmrTightOK q n r) := by
      refine GPost.compilePureAuxRed_handle_cka (K := K) (decT := decT) (I := ckaTargetIface ℓ Pt)
        (hw0 := hw0) (A := ckaCertAns C K Dh encPt encT decT lam)
        (Pst := fun s => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) kDone s.1.1)
        (Qc := fun r s' => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) (kDone + 1) s'.1.1 ∧ CsmrTightOK q n r)
        (Qout := fun v => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) (kDone + 1) v.2.1.1.1 ∧
          ∃ r : CSMR ℓ Pt, v.1 = adaptRVal r ((fig8SmCodec ℓ Pt).qenc t) ∧ CsmrTightOK q n r)
        idOf M.opMacro M.sampMacro M.queryMacro R ((fig8SmCodec ℓ Pt).qenc t) ?_
        (fun r s' _ ⟨hg, hOut⟩ => ⟨hg, r, rfl, hOut⟩)
      change GPostRe _ _ (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxComp (ckaAuxBundle (W := CkaG Pt) (idOf := idOf) (B0 := B0)
          (I := ckaTargetIface ℓ Pt) M.sampMacro M.queryMacro) R.handle)) _
      dsimp only [R, redCKAAuthBucketProg]
      exact GPost.liftReC_bind
        (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (CkaAuthHdlTupTy ℓ Pt))
        (Qa := fun _ tup => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) kDone tup.1.1 ∧
          tup.2.2 = adaptQVal ((fig8SmCodec ℓ Pt).qenc t))
        (GPost.liftReC_ret_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1, hp.2⟩)
        (bucketAuthArmMatch_gpost hkDone tL (hooksCKABucketC B0 1 tL) hans hHk
          (stT := .prod (esTy (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)) ckaHsTy) (.opt .nat))
          Prod.fst (fun e v => .pair e (.fst (.snd (.var v))))
          (fun _ _ h => by dsimp only [compilePureAuxExpr]; exact liftQFree_pair h rfl) (fun _ _ _ => rfl)
          t ht_qin (.snd (.snd (.var .zero))) rfl
          (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.2)
          (GPost.conseq
            (GPost.liftReE_pair
              (GPost.liftReE_qFree _
                (t := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt)
                  (esTy (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)) ckaHsTy))
                (Post := fun _ es => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) (kDone + 1) es.1)
                rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
              GPost.trivial)
            (fun _ h => h) (fun _ _ _ h => h.1)))
    obtain ⟨hg', r, hrEq, hOut⟩ := hStep.run (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ⟨hsR, rfl⟩ hv
    have hsub : kDone + 1 = q - k := sub_succ_add_one_eq_sub hk
    refine ⟨by dsimp only [Reach]; rwa [← hsub], ?_⟩
    have hv1_vf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R v.1 := hv_vf.1
    rw [hrEq] at hv1_vf hm ⊢
    exact fig8Tight_of_csmrTightOK hWin.2 hPt t r hOut hm hv1_vf

private theorem active_redPRNGAuth_idTightExtra {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (t0 : ℕ) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam)
      (fun _ => True) 1024 (fun _ => True)
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redPRNGAuth tL t0) := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let R : PrngShallowRed ℓ Pt C Dh encPt encT idOf lam B0 :=
    redPRNGAuthBucketHybridProg (q + 1) B0 1 qep' maxForwardJumps tL t0
  let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let R₀ := compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
  have hans := primAnsOk_prng_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  have hHkMain := hooksPRNGBucketAuthMain_tightOK (ℓ := ℓ) (B0 := B0) (L := q + 1) (qep := qep')
    (n := n) C K idOf Dh encPt encT decT lam hw0 tL t0
  have hHkForged := hooksPRNGBucketAuthForgedHdr_tightOK (ℓ := ℓ) (B0 := B0) (L := q + 1)
    (qep := qep') (n := n) C K idOf Dh encPt encT decT lam hw0 tL t0
  have hRedEq : (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redPRNGAuth tL t0 =
      guardRed (ℓ < 10 ^ 6) R₀ .unit (.inl .none) (.bool false) := rfl
  rw [hRedEq]
  refine IdFig8TightExtra.guardRed (ℓ < 10 ^ 6) false fun _ => ?_
  let Reach : ℕ → R₀.σ.denote → Prop := fun m s =>
    GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) (q - m) s.1.1.1.1
  refine ⟨⟨Reach, wireQDom_prng_uncond hw0 hPt _ _, ?_, ?_,
    fun _ _ _ _ _ _ => wireQDom_prng_uncond hw0 hPt _ _⟩⟩
  · intro v hv
    have hInit : GPostRe (prngCertAns C K Dh encPt encT decT lam) (fun _ => True)
        (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 R₀.init)
        (fun _ v => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) 0 v.2.1.1.1.1) := by
      refine GPost.compilePureAuxRed_init_cka (K := K) (decT := decT) (I := prngTargetIface ℓ Pt)
        (hw0 := hw0) (A := prngCertAns C K Dh encPt encT decT lam)
        (Qc := fun s => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) 0 s.1.1.1)
        idOf M.opMacro M.sampMacro M.queryMacro R ?_
      change GPostRe _ _ (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.init)) _
      dsimp only [R, redPRNGAuthBucketHybridProg, compilePureAuxComp]
      exact GPost.liftReC_bind GPost.trivial
        (GPost.liftReC_bind (initPRNGBucketAuthEStateC_gpost (L := q + 1) idOf tL t0 _)
          (GPost.liftReC_ret_qFree rfl fun ρ hp => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
            dsimp only [M, Expr.v0, Expr.v1, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ]
            exact hp.2))
    dsimp only [Reach]; rw [Nat.sub_self]; exact hInit.run (.cons () .nil) trivial hv
  · intro k hk t ht_qin _ s _ hsR
    refine ⟨wireQDom_prng_uncond hw0 hPt _ _, fun v hv hv_vf hm _ => ?_⟩
    let kDone := q - (k + 1)
    have hkDone : kDone < q := sub_succ_lt_self hk
    have hStep : GPostRe (prngCertAns C K Dh encPt encT decT lam)
        (fun ρ : Env [R₀.σ, (fig8SmCodec ℓ Pt).Q] =>
          GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) kDone (envHd ρ).1.1.1.1 ∧
          envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc t)
        (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 R₀.handle)
        (fun _ v => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) (kDone + 1) v.2.1.1.1.1 ∧
          ∃ r : CSMR ℓ Pt, v.1 = adaptRVal r ((fig8SmCodec ℓ Pt).qenc t) ∧ CsmrTightOK q n r) := by
      refine GPost.compilePureAuxRed_handle_cka (K := K) (decT := decT) (I := prngTargetIface ℓ Pt)
        (hw0 := hw0) (A := prngCertAns C K Dh encPt encT decT lam)
        (Pst := fun s => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) kDone s.1.1.1)
        (Qc := fun r s' => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) (kDone + 1) s'.1.1.1 ∧ CsmrTightOK q n r)
        (Qout := fun v => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) (kDone + 1) v.2.1.1.1.1 ∧
          ∃ r : CSMR ℓ Pt, v.1 = adaptRVal r ((fig8SmCodec ℓ Pt).qenc t) ∧ CsmrTightOK q n r)
        idOf M.opMacro M.sampMacro M.queryMacro R ((fig8SmCodec ℓ Pt).qenc t) ?_
        (fun r s' _ ⟨hg, hOut⟩ => ⟨hg, r, rfl, hOut⟩)
      change GPostRe _ _ (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        (compilePureAuxComp (ckaAuxBundle (W := PrngG Pt) (idOf := idOf) (B0 := B0)
          (I := prngTargetIface ℓ Pt) M.sampMacro M.queryMacro) R.handle)) _
      dsimp only [R, redPRNGAuthBucketHybridProg]
      exact GPost.liftReC_bind
        (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (PbaHdlTupTy ℓ Pt))
        (Qa := fun _ tup => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) kDone tup.1.1 ∧
          tup.2.2.2 = adaptQVal ((fig8SmCodec ℓ Pt).qenc t))
        (GPost.liftReC_ret_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1, hp.2⟩)
        (GPost.liftReC_ite GPost.trivial
          (bucketAuthArmMatch_gpost hkDone tL (hooksPRNGBucketAuthForgedHdrC (q + 1) B0 1 qep' tL t0) hans hHkForged
            (stT := PbaStage2RedEsTy ℓ Pt) (fun y => y.1.1)
            (fun e v => .pair (.pair e (.fst (.snd (.var v)))) (.fst (.snd (.snd (.var v)))))
            (fun _ _ h => by dsimp only [compilePureAuxExpr]; exact liftQFree_pair (liftQFree_pair h rfl) rfl) (fun _ _ _ => rfl)
            t ht_qin (.snd (.snd (.snd (.var .zero)))) rfl
            (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.1.2)
            (GPost.conseq (GPost.liftReE_pair (GPost.liftReE_pair
              (GPost.liftReE_qFree _ (t := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (PbaEsTy ℓ Pt))
                (Post := fun _ es => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) (kDone + 1) es.1)
                rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
              GPost.trivial) GPost.trivial) (fun _ h => h) (fun _ _ _ h => h.1.1)))
          (bucketAuthArmMatch_gpost hkDone tL (hooksPRNGBucketAuthMainC (q + 1) B0 1 qep' tL t0) hans hHkMain
            (stT := PbaStage2RedEsTy ℓ Pt) (fun y => y.1.1)
            (fun e v => .pair (.pair e (.fst (.snd (.var v)))) (.fst (.snd (.snd (.var v)))))
            (fun _ _ h => by dsimp only [compilePureAuxExpr]; exact liftQFree_pair (liftQFree_pair h rfl) rfl) (fun _ _ _ => rfl)
            t ht_qin (.snd (.snd (.snd (.var .zero)))) rfl
            (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.1.2)
            (GPost.conseq (GPost.liftReE_pair (GPost.liftReE_pair
              (GPost.liftReE_qFree _ (t := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (PbaEsTy ℓ Pt))
                (Post := fun _ es => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) (kDone + 1) es.1)
                rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
              GPost.trivial) GPost.trivial) (fun _ h => h) (fun _ _ _ h => h.1.1))))
    obtain ⟨hg', r, hrEq, hOut⟩ := hStep.run (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ⟨hsR, rfl⟩ hv
    have hsub : kDone + 1 = q - k := sub_succ_add_one_eq_sub hk
    refine ⟨by dsimp only [Reach]; rwa [← hsub], ?_⟩
    have hv1_vf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R v.1 := hv_vf.1
    rw [hrEq] at hv1_vf hm ⊢
    exact fig8Tight_of_csmrTightOK hWin.2 hPt t r hOut hm hv1_vf

private theorem dynTightExtra_of_clamped {ℓ w n qep q n_out : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (proj : CryptoVerification.LibsignalSession.Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam →
      CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    {R_def : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hPair : Computational.Proofs.WordRAM.Session.DynSessionSlices.DynSinglePair idA idB R_def
      (proj (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8))
    (hAct : ∀ qep', IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans
      (fun _ => True) n_out (fun _ => True)
      (proj (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam qep' q)))
    (P : Prop) [Decidable P]
    (hClamp : proj (clampFig8CostedReds (q + 4 + 1)
        (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q)
        (dummyFig8CostedReds Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam)) =
      if P then proj (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q)
      else dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I)) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam hI Ans
      (sessFig8QPred ℓ n) n_out (fun _ => True)
      (Computational.Proofs.WordRAM.Session.DynIdsCompile.dynFig8SingleRed R_def) := by
  refine (Fig8DynTightOutAndQDomDefs.DynSinglePair.to_dynFig8TightExtra hPair ?_).mono_in fun _ _ => trivial
  exact clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun F => IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans
      (fun _ => True) n_out (fun _ => True) (proj F))
    (fun _ => hAct _)
    (fun _ => hClamp ▸ QBase_ite P (fun _ => hAct _)
      (fun _ => IdFig8TightExtra.of_dummyFig8SmRed hWin C K Dh encPt encT decT lam hI Ans _ _ _))

/-- `#42` (`sessFig8QPred` input): `DynFig8TightExtra` for `dynFig8RedCKAAuth`. -/
theorem dynRedCKAAuth_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1)) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam)
      (sessFig8QPred ℓ n) 516 (fun _ => True)
      (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up htL)
  exact dynTightExtra_of_clamped hWin C K idA idB Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    (ckaCertAns C K Dh encPt encT decT lam) (fun F => F.redCKAAuth tL)
    (dynSinglePair_redCKAAuth C K idA idB Dh encPt encT decT lam qep q tL)
    (fun _ => active_redCKAAuth_idTightExtra hWin (ptLen_of_hPtF hPtF) C K (idsOf idA idB) Dh encPt encT decT lam tL)
    _ rfl

/-- `#43` (`sessFig8QPred` input): `DynFig8TightExtra` for `dynRedCKAPriv`. -/
theorem dynRedCKAPriv_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam)
      (sessFig8QPred ℓ n) 516 (fun _ => True)
      (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up hi, PLift.up htL)
  exact dynTightExtra_of_clamped hWin C K idA idB Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    (ckaCertAns C K Dh encPt encT decT lam) (fun F => F.redCKAPriv tL i)
    (dynSinglePair_redCKAPriv C K idA idB Dh encPt encT decT lam qep q tL i)
    (fun _ => active_redCKAPrivGen_idTightExtra hWin (ptLen_of_hPtF hPtF) C K (idsOf idA idB) Dh encPt encT decT lam tL false)
    _ rfl

/-- `#44` (`sessFig8QPred` input): `DynFig8TightExtra` for `dynFig8RedCKAPrivU`. -/
theorem dynRedCKAPrivU_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam)
      (sessFig8QPred ℓ n) 516 (fun _ => True)
      (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up hi, PLift.up htL)
  exact dynTightExtra_of_clamped hWin C K idA idB Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    (ckaCertAns C K Dh encPt encT decT lam) (fun F => F.redCKAPrivU tL i)
    (dynSinglePair_redCKAPrivU C K idA idB Dh encPt encT decT lam qep q tL i)
    (fun _ => active_redCKAPrivGen_idTightExtra hWin (ptLen_of_hPtF hPtF) C K (idsOf idA idB) Dh encPt encT decT lam tL true)
    _ rfl

/-- `#45` (`sessFig8QPred` input): `DynFig8TightExtra` for `dynFig8RedPRNGAuth`. -/
theorem dynRedPRNGAuth_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam)
      (sessFig8QPred ℓ n) 1024 (fun _ => True)
      (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up htL, PLift.up ht)
  exact dynTightExtra_of_clamped hWin C K idA idB Dh encPt encT decT lam (prngWireBij ℓ Pt)
    (prngCertAns C K Dh encPt encT decT lam) (fun F => F.redPRNGAuth tL t)
    (dynSinglePair_redPRNGAuth C K idA idB Dh encPt encT decT lam qep q tL t)
    (fun _ => active_redPRNGAuth_idTightExtra hWin (ptLen_of_hPtF hPtF) C K (idsOf idA idB) Dh encPt encT decT lam tL t)
    _ rfl

end Leaves42To45EngineGPost

end Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomCore
