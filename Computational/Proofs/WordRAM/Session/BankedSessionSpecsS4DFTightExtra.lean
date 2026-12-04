/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import sessFig8DFQPred, sessQueryMaxCka, sessQueryMaxF8, and sessQueryMaxPrng appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore  -- proof-setup: allow-public-import DynOuterDFTightExtra appears in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynBCka, dynBCkaU, dynBPrng, dynBPrngU, and dynChallSimDF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8CapNat appears in exported dynChallSimDF_tightExtra signature
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import ckaWireBij, fig8SmDFWireBij, and prngWireBij appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8DFAnsCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import ckaChalAnsA_opCap, ckaPrngAnsCap, dfChalAnsA_opCap, prngChalAnsA_opCap, and sessOpAnsCap appear in exported signatures
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.DeliverForge
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.AutoSessBankedQDom
import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts
import Computational.Proofs.WordRAM.Session.ChallSimDFReachVal
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynSessionSlices
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.KitLiftRe
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFCkaPkg
import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts
import Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness
import Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket
import Computational.Proofs.WordRAM.Session.OuterDFCkaUPkg
import Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK
import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngBucketPkg
import Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngPkg
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst

/-!
# General `DynOuterDFTightExtra` Closers for `#22` `s4` DF Hops `#53, #54, #55, #57, #58`

**Not trusted.** Discharges `hTight : DynOuterDFTightExtra` generally across all 5 non-`FsG` `s4`
`Fig8DFG` reductions (`#56 B_fs` and `#59 B_fs_u` live in `BankedSessionSpecsS4DFTightExtraFs`),
delegating shared `GsuppQDom`/`IdOuterDFTightExtra`/3-arm cap machinery to `AutoSessBankedQDom`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun ckaPsTy ckaRrTy ckaSMCodecDF)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (RecvResult admissibleLastLeakGuesses challSimDF'PaperProg isSomeE mAcceptE
  mChall mChallContainsE mCorrAllowedPaperE mEpMgmtE mInTransitE mSafeChE mirrorTy otherE posEq
  recPos simChallC'DFPaper simCorrCDFPaper simDeliverCDF simDeliverForgeCDF simHandleC'DFPaper
  simInitCDF simInjectCDF simTransmitC'DFPaper smIfaceDF)
open CryptoGames.SM.Construction (Mode bucketParPaperAuthCfgEC ckaCommitC ckaEsTy ckaFsRecvC
  ckaHsTy ckaRevealC ckaVpTy healEpoch hooksCKABucketParPaperC initCKAEStateC
  redCKAAuthDFPaperBucketProgGen redCKAAuthDFShiftedDir2PaperProg redCKAAuthDFShiftedPaperGenProg
  redCKAAuthDFShiftedPaperProg redPRNGAuthDFPaperBucketSplitProg redPRNGAuthDFShiftedDir2PaperProg
  redPRNGAuthDFShiftedPaperGenProg redPRNGAuthDFShiftedPaperProg)
open CryptoGames.SM.Engine (cGsTy cRecTy deliverEC deliverForgeEC injectEC vpMk)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif Comp CostedReduction Env Expr IdKey Iface Ops PlainT SMTagDF Sig Ty
  UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig boolToParty ckaStT ckaTargetIface
  fig8CtOfV fig8CtT fig8CtV fig8SmCodecDF fig8SmIfaceDF fig8StT fsRecvStT fsSendStT lctOfV lctT lctV
  liftRen lpubOfV lpubT lpubV partyToBool prngTargetIface smRrT)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtra

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux guardRed guardRed_pos mapCtx
  mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callAdaptR callAdaptR_eval
  compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaPureAuxBundle
  compileCkaDFAtomic compilePrngDFAtomic fSortCKA fig8CkaOpsShallow fig8SplitIn fig8SrcQDFT
  fig8SrcRDFT prngPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM fig8AdaptQDF fig8AdaptRDF
  smDFToFig8Adapters)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smDFPureAuxBundle
  smDFSampMacro)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (redCKAAuthDFCasePaperAtomicProg
  redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyPrngDFShallowProg
  dummyPrngStage2AtomicProg redCKAAuthDFPaperBucketAtomicProg
  redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len encode_sum_inl_len
  encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessBankedQDom (DynSinglePair.to_dynOuterDFTightExtra
  GsuppQDom GsuppQDom.bind GsuppQDom.caseOpt GsuppQDom.caseSum GsuppQDom.conseq
  GsuppQDom.liftRe_caseOpt_triv GsuppQDom.liftRe_ite_triv GsuppQDom.liftRe_ret_pair_fst
  GsuppQDom.query GsuppQDom.renameM GsuppQDom.ret IdOuterDFTightExtra IdOuterDFTightExtra.clampDFRed
  IdOuterDFTightExtra.guardRed IdOuterDFTightExtra.of_dummyFig8SmDFRed IdOuterDFTightExtra.of_eq
  IdOuterDFTightExtra.of_sessOK_and_qDom IdOuterDFTightExtra.of_stateless ansCap_arm0_of_ctLen
  ansCap_arm1_accepted_none ansCap_arm1_accepted_some ansCap_arm1_rejected
  ansCap_arm2_of_skippedSum exprOps_compilePureAuxExpr_false exprOps_renameM_false
  fig8AdaptRDF_ansCap liftQFree_of_exprOps_false queriesIn_renameM_iff
  valFitsW_qenc_of_sessFig8DFQPred wireQDom_cka_uncond wireQDom_prng_uncond)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (fig8DFQueryFit sessFig8DFAnsCap
  sessFig8DFQPred sessQueryMaxCka sessQueryMaxF8 sessQueryMaxPrng sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore (DynOuterDFTightExtra
  sessChalQDomWhere sessFig8DFQPred_to_outerDFQinOf)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (smDFSrcIface smDFSrcSig)
open Computational.Proofs.WordRAM.Session.ChallSimDFReachVal (encode_ch_to_tr_strip_le
  encode_tr_strip_le)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynBCka dynBCkaU dynBPrng dynBPrngU
  dynChallSimDF)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (dynSinglePair_challSimDF)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_caseOpt_of_qFree
  liftReC_caseSum_of_qFree liftReC_query_of_qFree liftReC_ret_of_qFree liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmRTSer fig8SmRTSer_bits_arm0
  fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2 fig8SmRTSer_bits_inl_none)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (boolToParty_partyToBool ckaWireBij
  fig8CtOfV_fig8CtV fig8DFToQ fig8SmDFWireBij lpubOfV_lpubV prngWireBij)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReC_renameM liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal adaptRDFVal
  ckaDFCompilePureAuxRed_handle_sessOK ckaDFCompilePureAuxRed_init_sessOK encode_lctOfV_len_eq
  encode_lpubOfV_len_eq fig8SplitIn_sessOK_sessDynKit sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (CkaOpCerts ckaCommitC_sessOK
  ckaFsRecvC_sessOK ckaRevealC_sessOK liftReC_ckaSamp_kc liftReC_ckaSamp_kr liftReE_ckaOp
  psSameShapeAsVp vpSameShape)
open Computational.Proofs.WordRAM.Session.OuterDFCkaPkg (ShiftedRawOutOK ShiftedReach ShiftedRecOK
  ShiftedVp ckaShifted_handle_core_sessOK ckaShifted_kitSessTriple
  outerDFQinOf_imp_shiftedQueryPayloadOK serCap shiftedStepWork_le_outerDFXS vrSkippedSum)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig ckaTagTightXQ)
open Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness (ckaBfsRecvOpCap
  ckaBfsRecvOpCap_le_of_queryMaxF8 ckaBfsSendOpCap ckaBstartSendOpCap ckaBucketVpInv ckaFsRecvPost
  ckaFsRecvPre ckaFsSendPost ckaFsSendPre ckaOpCerts_opCap ckaRsInitPost
  ckaSessQueryCode_opCap_chal_le ckaSendCtOK ckaSendMsgOK ckaSsInitPost fitsBytesHead_of_ramWidthOK
  primQueryBnd_cka_opCap sendHooksSOK_of_certs sessOpByteCap sessOpByteCap_eq sessSendByteCap)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (admissibleLastLeakGuesses_some_add_le
  bucketParPaperAuthCfgEC_injectFullE_sessOK ckaSrcIface fits_small
  hooksCKABucketParPaperC_startRecv_sessOK isNoOpE liftReE_compilePureAuxExpr_noOp
  redCKAAuthDFPaperBucketProgGen_init_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUPkg (ckaUXInit ckaUXInit_le_outerDFXI
  ckaUXStep ckaUXStep_le_outerDFXS)
open Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles (dynSinglePair_B_cka
  dynSinglePair_B_cka_u dynSinglePair_B_prng dynSinglePair_B_prng_u)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK gsOK_init)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvHooksSOK RecvOpSOK
  deliverEC_sessOK deliverForgeEC_sessOK injectEC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (SendHooksSOK ckaDFQueryTy
  redCKAAuthDFPaperBucketProgGen_handle_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngBucketPkg (PrngBucketReach
  prngBucketInitWork_le_outerDFXI prngBucketSplit_handle_core_sessOK prngBucketSplit_kitSessTriple
  prngBucketStepWork_le_outerDFXS)
open Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK (BucketHsOK PrngVpInv
  dummyPrngDFShallowProg_kitSessTriple prngRecOK prngSerB)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_caseSum
  liftReC_ite liftReC_ret_eq liftReE_bool liftReE_fst liftReE_letE liftReE_nat liftReE_nil
  liftReE_none liftReE_of_qFree liftReE_pair liftReE_snd liftReE_some liftReE_tconst liftReE_unit
  liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimQueryBnd eqEExpr_ok
  eqMExpr_ok eqPtExpr_ok fits_const_le fits_mono optBytesLen)
open Computational.Proofs.WordRAM.Session.OuterDFPrngPkg (PrngRawOutOK PrngShiftedReach
  outerDFQinOf_imp_prngQueryPayloadOK prngShiftedInitWork_le_outerDFXI
  prngShiftedStepWork_le_outerDFXS prngShifted_handle_core_sessOK prngShifted_kitSessTriple)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (liftReE_of_noOps pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFQinOf outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXF outerDFXI outerDFXS
  outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap cka_gsuppFiniteAll_opCap dfChalAnsA_opCap prngChalAnsA_opCap
  prngSessQueryCode_opCap prng_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

/-! ## §1. `#54` (`dynBCka_tightExtra`), `#55` (`dynBPrng_tightExtra`), & `#58` (`dynBPrngU_tightExtra`) -/

attribute [local irreducible] sessReSampFn WireQDom gsupp

private theorem shiftedRawOutOK_imp_ansCap {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (hq : q < 2 ^ 40) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (tq : (Fig8DFG Pt ℓ).Domain) (r : (fig8SrcRDFT ℓ Pt).denote)
    (hr : ShiftedRawOutOK ℓ n q Pt r) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
      (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤ sessFig8DFAnsCap ℓ q n tq := by
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  have hrr : ∀ rr : (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote,
      OuterDFCkaPkg.ShiftedRrOK ℓ n rr →
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤
        2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    rintro (⟨⟩ | ⟨ep, i, (_ | ⟨⟨pn, pqmsg, salt, addrs?⟩, pl⟩)⟩) hok
    · exact ansCap_arm1_rejected w n
    · exact ansCap_arm1_accepted_none hok.1 hok.2.1
    · have hm' := hok.2.2 _ rfl
      dsimp only [OuterDFCkaPkg.ShiftedOutMsgOK, optBytesLen, serCap] at hm'
      exact ansCap_arm1_accepted_some hok.1 hok.2.1 (by cases addrs? <;> dsimp only at hm' ⊢ <;> omega)
  refine fig8AdaptRDF_ansCap tq r ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨ep, t?⟩, i, ⟨ct, tag⟩, salt⟩ heq; rw [heq] at hr; obtain ⟨hep, hi, hct⟩ := hr _ rfl
    change ct.length ≤ sessOpByteCap ℓ at hct
    exact ansCap_arm0_of_ctLen t? hep hi hPt (by rw [hbc] at hct; omega)
  · rintro ⟨⟨ep, t?⟩, i, ⟨ct, tag⟩, salt⟩ heq; rw [heq] at hr; obtain ⟨hep, hi, hct⟩ := hr _ rfl
    change ct.length ≤ sessOpByteCap ℓ at hct
    exact ansCap_arm0_of_ctLen t? hep hi hPt (by rw [hbc] at hct; omega)
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)
  · rintro ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩ heq; rw [heq] at hr
    obtain ⟨htc, _, hvs, hnat, hsum⟩ := hr _ rfl
    change tc ≤ 2 * q + 4 at htc; change vrSkippedSum vrTbl (tc + 1) ≤ (q + 2) * 50000 at hsum
    exact ansCap_arm2_of_skippedSum hPt hvs htc
      (Nat.lt_of_le_of_lt htc (show 2 * q + 4 < 2 ^ 60 by omega)) hnat hsum
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)

private theorem ckaShifted_idOuterDFTightExtra {ℓ w n qep_ref q Δcka qep_c l tStarH tStar : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6)
    (htStarH : tStarH ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam B ($ᵗ (BitVec 256))
    let R := redCKAAuthDFShiftedPaperGenProg (q + 1) B Δcka (qep_c + 1) maxForwardJumps l
      tStarH tStar
    IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (ckaWireBij ℓ Pt)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxCka (fun _ => True)
      (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) R) := by
  intro B M R
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtF
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkPt p).le.trans hkPt512
  have hq40 : q < 2 ^ 40 := by omega
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hQMax := outerDF_qMaxFit hWin hℓ hW
  have hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    cka_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
  let qc := ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
  have hKT := ckaShifted_kitSessTriple (Δcka := Δcka) (qep_c := qep_c) (l := l)
    (tStarH := tStarH) (tStar := tStar) hWin.1 hWin.2 hℓ hq40 hΔ hqep hl htStarH htStar
    hSlot hPt hfin (idsOf idA idB)
  refine IdOuterDFTightExtra.of_sessOK_and_qDom hWin C K Dh encPt encT decT lam
    (ckaWireBij ℓ Pt) _ sessQueryMaxCka (fun _ => True) _
    (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
    (ShiftedReach ℓ q Pt (idsOf idA idB)) (xDS := outerDFXS ℓ n q)
    hKT.reachVal (valFitsW_qenc_of_sessFig8DFQPred hWin hQMax) hKT.init
    (fun k tq hk htq => ?_)
    (wireQDom_cka_uncond hw0 _ _) (fun _ _ _ _ _ _ => wireQDom_cka_uncond hw0 _ _)
    (fun _ _ _ _ _ => wireQDom_cka_uncond hw0 _ _)
  let j := q - (k + 1)
  have hj : j < q := by omega
  have hj1 : q - k = j + 1 := by omega
  have hCoreH := ckaShifted_handle_core_sessOK (Δcka := Δcka) (qep_c := qep_c)
    (l := l) (tStarH := tStarH) (tStar := tStar) (j := j)
    hWin.1 hWin.2 hℓ hq40 hΔ hqep hl htStarH htStar hj hSlot hPt hfin (idsOf idA idB)
    (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
    (outerDFQinOf_imp_shiftedQueryPayloadOK tq (sessFig8DFQPred_to_outerDFQinOf hWin htq))
  exact (ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt) (hw0 := hw0) (idsOf idA idB) M.opMacro M.sampMacro M.queryMacro R
    (Pst := fun es =>
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B (2 * j) (ShiftedVp j j j) (ShiftedRecOK ℓ) es.1)
    (q := (fig8SmCodecDF ℓ Pt).qenc tq)
    (Qc := fun _ y =>
      ShiftedRawOutOK ℓ n q Pt y.1 ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B (2 * (j + 1))
        (ShiftedVp (j + 1) (j + 1) (j + 1)) (ShiftedRecOK ℓ) y.2.1)
    (Qout := fun v =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧
      ShiftedReach ℓ q Pt (idsOf idA idB) k v.2)
    hCoreH
    (fun _ r _ _ ⟨hOut, hGs'⟩ =>
      ⟨shiftedRawOutOK_imp_ansCap hq40 hPt tq r hOut,
       ⟨Nat.le_of_lt hk, rfl, by dsimp only; rw [hj1]; exact hGs'⟩⟩)).conseq
    (fun _ ⟨⟨_, haux, hGs⟩, hqenc⟩ => ⟨hGs, haux, hqenc⟩)
    (fun _ _ _ h => h) (shiftedStepWork_le_outerDFXS ℓ n q)

/-- **`#54` (`dynBCka tL t`) general `DynOuterDFTightExtra` closer**. -/
theorem dynBCka_tightExtra {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (hshift : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) :
    DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt encT decT lam
      (ckaWireBij ℓ Pt)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxCka (fun _ => True)
      (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) := by
  refine DynSinglePair.to_dynOuterDFTightExtra hWin C K Dh encPt encT decT lam (ckaWireBij ℓ Pt) _
    sessQueryMaxCka (fun _ => True)
    (fun idA idB => dynSinglePair_B_cka C K idA idB Dh encPt encT decT lam qep q tL t)
    fun idA idB => ?_
  have hPaper : ∀ qep_c : ℕ, qep_c ≤ q + 4 → t < (qep_c + 1) + 2 →
      IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt encT decT lam
        (ckaWireBij ℓ Pt)
        (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
        sessQueryMaxCka (fun _ => True)
        ((v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_cka tL t) :=
    fun qep_c hqep hlt => by
      rcases hshift with ⟨h2, rfl⟩ | ⟨h3, rfl⟩
      · have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨h2, rfl⟩
        have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_cka
            (some (t - 2)) t =
            compilePureAuxRed
              (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam
                ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
              (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
              (redCKAAuthDFShiftedDir2PaperProg
                (q + 1) ((q + 1) * (maxForwardJumps + 1)) (qep_c + 1) maxForwardJumps (t - 1) t) := by
          dsimp only [v1SessionRedsPaper, redCKAAuthDFCasePaperAtomicProg]; split_ifs
          unfold compileCkaDFAtomic; exact guardRed_pos hℓ _ _ _ _
        exact IdOuterDFTightExtra.of_eq heqR
          (ckaShifted_idOuterDFTightExtra hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT
            lam (by decide) hqep (by omega) (by omega) (by omega))
      · have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
        have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨h3, rfl⟩
        have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_cka
            (some (t - 3)) t =
            compilePureAuxRed
              (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam
                ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
              (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
              (redCKAAuthDFShiftedPaperProg
                (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps (t - 2) t) := by
          dsimp only [v1SessionRedsPaper, redCKAAuthDFCasePaperAtomicProg]; split_ifs
          unfold compileCkaDFAtomic; exact guardRed_pos hℓ _ _ _ _
        exact IdOuterDFTightExtra.of_eq heqR
          (ckaShifted_idOuterDFTightExtra hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT
            lam (by decide) hqep (by omega) (by omega) (by omega))
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact hPaper qep hq ht
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam
      (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    exact IdOuterDFTightExtra.clampDFRed hWin C K Dh encPt encT decT lam (ckaWireBij ℓ Pt) _
      sessQueryMaxCka (fun _ => True) (q + 4 + 1) _ tL t fun hlt => by
        rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (q + 4) le_rfl hlt

private theorem prngRawOutOK_imp_ansCap {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (hq : q < 2 ^ 40) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (tq : (Fig8DFG Pt ℓ).Domain) (r : (fig8SrcRDFT ℓ Pt).denote)
    (hr : PrngRawOutOK ℓ n q Pt r) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
      (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤ sessFig8DFAnsCap ℓ q n tq := by
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  have hrr : ∀ rr : (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote,
      OuterDFPrngPkg.PrngRrOK ℓ n rr →
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤
        2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    rintro (⟨⟩ | ⟨ep, i, (_ | ⟨⟨pn, pqmsg, salt, addrs?⟩, pl⟩)⟩) hok
    · exact ansCap_arm1_rejected w n
    · exact ansCap_arm1_accepted_none hok.1 hok.2.1
    · have hm' := hok.2.2 _ rfl
      dsimp only [optBytesLen, prngSerB, LinkSlices.sessQueryMaxF8] at hm'
      exact ansCap_arm1_accepted_some hok.1 hok.2.1 (by cases addrs? <;> dsimp only at hm' ⊢ <;> omega)
  refine fig8AdaptRDF_ansCap tq r ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨ep, t?⟩, i, ⟨ct, tag⟩, salt⟩ heq; rw [heq] at hr; obtain ⟨hep, hi, hct⟩ := hr _ rfl
    change ep ≤ 2 * q + 6 + 1 at hep; change ct.length ≤ sessOpByteCap ℓ at hct
    exact ansCap_arm0_of_ctLen t? (lt_of_le_of_lt hep (by omega)) hi hPt (by rw [hbc] at hct; omega)
  · rintro ⟨⟨ep, t?⟩, i, ⟨ct, tag⟩, salt⟩ heq; rw [heq] at hr; obtain ⟨hep, hi, hct⟩ := hr _ rfl
    change ep ≤ 2 * q + 6 + 1 at hep; change ct.length ≤ sessOpByteCap ℓ at hct
    exact ansCap_arm0_of_ctLen t? (lt_of_le_of_lt hep (by omega)) hi hPt (by rw [hbc] at hct; omega)
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)
  · rintro ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩ heq; rw [heq] at hr
    obtain ⟨htc, _, hvs, hnat, hsum⟩ := hr _ rfl
    change tc ≤ 2 * q + 4 at htc
    exact ansCap_arm2_of_skippedSum hPt hvs htc
      (lt_of_le_of_lt htc (show 2 * q + 4 < 2 ^ 60 by omega)) hnat hsum
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)

private theorem prngShifted_idOuterDFTightExtra {ℓ w n qep_ref q Δcka qep_c l tStar : ℕ}
    {authH : Bool} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 ($ᵗ (BitVec 256))
    let R := redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l
      tStar authH
    IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (prngWireBij ℓ Pt)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxPrng (fun _ => True)
      (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) R) := by
  intro B0 M R
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtF
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkPt p).le.trans hkPt512
  have hq40 : q < 2 ^ 40 := by omega
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hQMax := outerDF_qMaxFit hWin hℓ hW
  have hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    prng_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
  let qc := prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
  have hKT := prngShifted_kitSessTriple (Δcka := Δcka) (qep_c := qep_c) (l := l) (tStar := tStar)
    (authH := authH) hWin.1 hWin.2 hℓ hq40 hΔ hqep hl htStar hSlot hPt hfin (idsOf idA idB)
    (prngShiftedInitWork_le_outerDFXI ℓ q) (prngShiftedStepWork_le_outerDFXS ℓ n q)
    (Nat.zero_le outerDFXF)
  refine IdOuterDFTightExtra.of_sessOK_and_qDom hWin C K Dh encPt encT decT lam
    (prngWireBij ℓ Pt) _ sessQueryMaxPrng (fun _ => True) _
    (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
    (PrngShiftedReach ℓ q Pt (idsOf idA idB)) (xDS := outerDFXS ℓ n q)
    hKT.reachVal (valFitsW_qenc_of_sessFig8DFQPred hWin hQMax) hKT.init
    (fun k tq hk htq => ?_)
    (wireQDom_prng_uncond hw0 hPt _ _) (fun _ _ _ _ _ _ => wireQDom_prng_uncond hw0 hPt _ _)
    (fun _ _ _ _ _ => wireQDom_prng_uncond hw0 hPt _ _)
  let j := q - (k + 1)
  have hj : j < q := by omega
  have hj1 : q - k = j + 1 := by omega
  have hCoreH := prngShifted_handle_core_sessOK (Δcka := Δcka) (qep_c := qep_c)
    (l := l) (tStar := tStar) (j := j) (authH := authH)
    hWin.1 hWin.2 hℓ hq40 hΔ hqep hl htStar hj hSlot hPt hfin (idsOf idA idB)
    (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
    (outerDFQinOf_imp_prngQueryPayloadOK tq (sessFig8DFQPred_to_outerDFQinOf hWin htq))
  exact (ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt) (hw0 := hw0) (idsOf idA idB) M.opMacro M.sampMacro M.queryMacro R
    (Pst := fun es =>
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j)
        (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) es.1)
    (q := (fig8SmCodecDF ℓ Pt).qenc tq)
    (Qc := fun _ y =>
      PrngRawOutOK ℓ n q Pt y.1 ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1))
        (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
        (prngRecOK ℓ (2 * q + 6)) y.2.1)
    (Qout := fun v =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧
      PrngShiftedReach ℓ q Pt (idsOf idA idB) k v.2)
    hCoreH
    (fun _ r _ _ ⟨hOut, hGs'⟩ =>
      ⟨prngRawOutOK_imp_ansCap hq40 hPt tq r hOut,
       ⟨Nat.le_of_lt hk, rfl, by dsimp only; rw [hj1]; exact hGs'⟩⟩)).conseq
    (fun _ ⟨⟨_, haux, hGs⟩, hqenc⟩ => ⟨hGs, haux, hqenc⟩)
    (fun _ _ _ h => h) (prngShiftedStepWork_le_outerDFXS ℓ n q)

/-- **`#55` (`dynBPrng tL t`) general `DynOuterDFTightExtra` closer**. -/
theorem dynBPrng_tightExtra {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (hshift : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) :
    DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt encT decT lam
      (prngWireBij ℓ Pt)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxPrng (fun _ => True)
      (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) := by
  refine DynSinglePair.to_dynOuterDFTightExtra hWin C K Dh encPt encT decT lam (prngWireBij ℓ Pt) _
    sessQueryMaxPrng (fun _ => True)
    (fun idA idB => dynSinglePair_B_prng C K idA idB Dh encPt encT decT lam qep q tL t)
    fun idA idB => ?_
  have hPaper : ∀ qep_c : ℕ, qep_c ≤ q + 4 → t < (qep_c + 1) + 2 →
      IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt encT decT lam
        (prngWireBij ℓ Pt)
        (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
        sessQueryMaxPrng (fun _ => True)
        ((v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng tL t) :=
    fun qep_c hqep hlt => by
      rcases hshift with ⟨h2, rfl⟩ | ⟨h3, rfl⟩
      · have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨h2, rfl⟩
        have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng
            (some (t - 2)) t =
            compilePureAuxRed
              (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam
                ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
              (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
              (redPRNGAuthDFShiftedDir2PaperProg
                (q + 1) ((q + 1) * (maxForwardJumps + 1)) (qep_c + 1) maxForwardJumps (t - 1) t) := by
          dsimp only [v1SessionRedsPaper, redPRNGAuthDFCasePaperAtomicProg]; split_ifs
          unfold compilePrngDFAtomic; exact guardRed_pos hℓ _ _ _ _
        exact IdOuterDFTightExtra.of_eq heqR
          (prngShifted_idOuterDFTightExtra (authH := false) hWin hℓ hq32 hW hLaw hPtF
            C K idA idB Dh encPt encT decT lam (by decide) hqep (by omega) (by omega))
      · have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
        have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨h3, rfl⟩
        have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng
            (some (t - 3)) t =
            compilePureAuxRed
              (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam
                ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
              (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
              (redPRNGAuthDFShiftedPaperProg
                (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps (t - 2) t) := by
          dsimp only [v1SessionRedsPaper, redPRNGAuthDFCasePaperAtomicProg]; split_ifs
          unfold compilePrngDFAtomic; exact guardRed_pos hℓ _ _ _ _
        exact IdOuterDFTightExtra.of_eq heqR
          (prngShifted_idOuterDFTightExtra (authH := true) hWin hℓ hq32 hW hLaw hPtF
            C K idA idB Dh encPt encT decT lam (by decide) hqep (by omega) (by omega))
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact hPaper qep hq ht
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam
      (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    exact IdOuterDFTightExtra.clampDFRed hWin C K Dh encPt encT decT lam (prngWireBij ℓ Pt) _
      sessQueryMaxPrng (fun _ => True) (q + 4 + 1) _ tL t fun hlt => by
        rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (q + 4) le_rfl hlt

private theorem prngBucketSplit_idOuterDFTightExtra {ℓ w n qep_ref q qep_c t0 : ℕ}
    {tL : Option ℕ} {par gMain : Bool}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hqep : qep_c ≤ q + 4) (ht0 : t0 ≤ 2 * q + 8) (htH : healEpoch tL ≤ t0) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 ($ᵗ (BitVec 256))
    let R := redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 (qep_c + 1) maxForwardJumps
      tL par gMain t0
    IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (prngWireBij ℓ Pt)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxPrng (fun _ => True)
      (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) R) := by
  intro B0 M R
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtF
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkPt p).le.trans hkPt512
  have hq40 : q < 2 ^ 40 := by omega
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hQMax := outerDF_qMaxFit hWin hℓ hW
  have hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    prng_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
  let qc := prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
    ckaPrngAnsCap
  have hKT := prngBucketSplit_kitSessTriple (qep_c := qep_c) (t0 := t0) (tL := tL) (par := par)
    (gMain := gMain) hWin.1 hWin.2 hℓ hq40 hqep ht0 htH hSlot hPt hfin (idsOf idA idB)
    (prngBucketInitWork_le_outerDFXI ℓ q) (prngBucketStepWork_le_outerDFXS ℓ n q)
    (Nat.zero_le outerDFXF)
  refine IdOuterDFTightExtra.of_sessOK_and_qDom hWin C K Dh encPt encT decT lam
    (prngWireBij ℓ Pt) _ sessQueryMaxPrng (fun _ => True) _
    (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
    (PrngBucketReach ℓ q Pt (idsOf idA idB)) (xDS := outerDFXS ℓ n q)
    hKT.reachVal
    (valFitsW_qenc_of_sessFig8DFQPred hWin hQMax)
    hKT.init
    (fun k tq hk htq => ?_)
    (wireQDom_prng_uncond hw0 hPt _ _)
    (fun _ _ _ _ _ _ => wireQDom_prng_uncond hw0 hPt _ _)
    (fun _ _ _ _ _ => wireQDom_prng_uncond hw0 hPt _ _)
  let j := q - (k + 1)
  have hj : j < q := by omega
  have hj1 : q - k = j + 1 := by omega
  have hCoreH := prngBucketSplit_handle_core_sessOK (qep_c := qep_c) (t0 := t0) (j := j)
    (tL := tL) (par := par) (gMain := gMain)
    hWin.1 hWin.2 hℓ hq40 hqep ht0 htH hj hSlot hPt hfin (idsOf idA idB)
    (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
    (outerDFQinOf_imp_prngQueryPayloadOK tq (sessFig8DFQPred_to_outerDFQinOf hWin htq))
  have hFullH := ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt) (hw0 := hw0) (idsOf idA idB) M.opMacro M.sampMacro M.queryMacro R
    (Pst := fun st =>
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j)
        (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) st.1.1 ∧
      BucketHsOK (2 * q + 6) (j + 1) st.1.2.1 ∧
      (∀ e, st.2 = some e → e < 2 ^ 60))
    (q := (fig8SmCodecDF ℓ Pt).qenc tq)
    (Qc := fun _ y =>
      PrngRawOutOK ℓ n q Pt y.1 ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1))
        (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
        (prngRecOK ℓ (2 * q + 6)) y.2.1.1 ∧
      BucketHsOK (2 * q + 6) (j + 2) y.2.1.2.1 ∧
      (∀ e, y.2.2 = some e → e < 2 ^ 60))
    (Qout := fun v =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧
      PrngBucketReach ℓ q Pt (idsOf idA idB) k v.2)
    (hCoreH.conseq
      (fun _ ⟨⟨hGs, hHs, hWinOpt⟩, hqenc, haux⟩ => ⟨hGs, hHs, hWinOpt, hqenc, haux⟩)
      (fun _ _ _ h => h) le_rfl)
    (fun _ r _ _ ⟨hOut, hGs', hHs', hWinOpt'⟩ =>
      ⟨prngRawOutOK_imp_ansCap hq40 hPt tq r hOut,
       ⟨Nat.le_of_lt hk, rfl,
         by dsimp only; rw [hj1]; exact hGs',
         by dsimp only; rw [hj1]; exact hHs',
         hWinOpt'⟩⟩)
  exact hFullH.conseq
    (fun _ ⟨⟨_, haux, hGs, hHs, hWinOpt⟩, hqenc⟩ => ⟨⟨hGs, hHs, hWinOpt⟩, haux, hqenc⟩)
    (fun _ _ _ h => h)
    (prngBucketStepWork_le_outerDFXS ℓ n q)

private theorem dummyPrngDFShallowProg_idOuterDFTightExtra {ℓ w n qep_ref q : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (prngWireBij ℓ Pt)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxPrng (fun _ => True)
      (compilePureAuxRed
        (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam 0 ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
        (dummyPrngDFShallowProg Dh encPt C ℓ encT (idsOf idA idB) lam)) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtF
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkPt p).le.trans hkPt512
  have hQMax := outerDF_qMaxFit hWin hℓ hW
  have hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    prng_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
  let qc := prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
    ckaPrngAnsCap
  let idOf := idsOf idA idB
  let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam 0 ($ᵗ (BitVec 256))
  let R := dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam
  let Ans : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      hw0) :=
    prngChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
  let Wk := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
  have hd := dummyPrngDFShallowProg_kitSessTriple (n := n) (q := q) C K idOf Dh encPt encT decT
    lam hWin.1 hWin.2 hfin qc
  let NoneOut : (fig8SrcRDFT ℓ Pt).denote → Prop := fun r =>
    (∀ ct, r ≠ .inl (.inl (.inl (.inl (.inl (some ct)))))) ∧
    (∀ ct, r ≠ .inl (.inl (.inl (.inl (.inr (some ct)))))) ∧
    (∀ rr, r ≠ .inl (.inl (.inl (.inr (some rr))))) ∧
    (∀ rr, r ≠ .inl (.inl (.inr (some rr)))) ∧
    (∀ st, r ≠ .inl (.inr (some st))) ∧
    (∀ rr, r ≠ .inr (some rr))
  refine IdOuterDFTightExtra.of_sessOK_and_qDom hWin C K Dh encPt encT decT lam
    (prngWireBij ℓ Pt) Ans sessQueryMaxPrng (fun _ => True) _ Wk
    (fun _ s => s.2 = (idOf .A, idOf .B)) (xDS := 0)
    hd.reachVal
    (valFitsW_qenc_of_sessFig8DFQPred hWin hQMax)
    hd.init
    (fun _ tq _ _ => ?_)
    (wireQDom_prng_uncond hw0 hPt _ _)
    (fun _ _ _ _ _ _ => wireQDom_prng_uncond hw0 hPt _ _)
    (fun _ _ _ _ _ => wireQDom_prng_uncond hw0 hPt _ _)
  have hcore : SessOK w (aEnc ℓ Pt) Ans Wk
      (fun ρ => True ∧
        envHd (envTl ρ) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧
        envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        (compilePureAuxComp M R.handle))
      (fun _ y => NoneOut y.1) 0 := by
    change SessOK w (aEnc ℓ Pt) Ans Wk _
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        (compilePureAuxComp M (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam).handle)) _ 0
    dsimp only [M, dummyPrngDFShallowProg, compilePureAuxComp, compilePureAuxExpr,
      Expr.v0, Expr.v1, ReductionDsl.MacroLift.mapVarAux, liftRen]
    refine liftReC_caseSum (W := PrngG Pt)
      (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bbody := 0)
      (liftReE_var _ _) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ?_ ?_
    · refine liftReC_caseSum (W := PrngG Pt)
        (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bbody := 0)
        (liftReE_var _ _) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ?_ ?_
      · refine liftReC_caseSum (W := PrngG Pt)
          (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bbody := 0)
          (liftReE_var _ _) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ?_ ?_
        · refine liftReC_caseSum (W := PrngG Pt)
            (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bbody := 0)
            (liftReE_var _ _) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ?_ ?_
          · refine liftReC_caseSum (W := PrngG Pt)
              (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bbody := 0)
              (liftReE_var _ _) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ?_ ?_
            · exact liftReE_of_noOps (W := PrngG Pt) _ (by simp [ExprOps])
                (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => by simp [NoneOut, Expr.eval])
            · exact liftReE_of_noOps (W := PrngG Pt) _ (by simp [ExprOps])
                (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => by simp [NoneOut, Expr.eval])
          · exact liftReE_of_noOps (W := PrngG Pt) _ (by simp [ExprOps])
              (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => by simp [NoneOut, Expr.eval])
        · exact liftReE_of_noOps (W := PrngG Pt) _ (by simp [ExprOps])
            (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => by simp [NoneOut, Expr.eval])
      · exact liftReE_of_noOps (W := PrngG Pt) _ (by simp [ExprOps])
          (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => by simp [NoneOut, Expr.eval])
    · exact liftReE_of_noOps (W := PrngG Pt) _ (by simp [ExprOps])
        (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => by simp [NoneOut, Expr.eval])
  exact (ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
    (A := Ans) idOf M.opMacro M.sampMacro M.queryMacro R
    (Pst := fun _ => True) (q := (fig8SmCodecDF ℓ Pt).qenc tq)
    (Qc := fun _ y => NoneOut y.1)
    (Qout := fun y =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits y.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧
      y.2.2 = (idOf .A, idOf .B))
    hcore
    (fun _ r _ _ hr =>
      ⟨fig8AdaptRDF_ansCap tq r
        (fun ct h => (hr.1 ct h).elim)
        (fun ct h => (hr.2.1 ct h).elim)
        (fun rr h => (hr.2.2.1 rr h).elim)
        (fun rr h => (hr.2.2.2.1 rr h).elim)
        (fun st h => (hr.2.2.2.2.1 st h).elim)
        (fun rr h => (hr.2.2.2.2.2 rr h).elim),
       rfl⟩)).conseq
    (fun _ ⟨haux, hqenc⟩ => ⟨trivial, haux, hqenc⟩) (fun _ _ _ h => h) le_rfl

/-- **`#58` (`dynBPrngU tL par t`) general `DynOuterDFTightExtra` closer** matching
`DynOuterDFPhaseSpecs.hTightPrngU` and `BankedSessionSpecsS4DF2.dynB_prng_u_sessAdv1Spec`. -/
theorem dynBPrngU_tightExtra {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) :
    DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt encT decT lam
      (prngWireBij ℓ Pt)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxPrng (fun _ => True)
      (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t) := by
  refine DynSinglePair.to_dynOuterDFTightExtra hWin C K Dh encPt encT decT lam (prngWireBij ℓ Pt) _
    sessQueryMaxPrng (fun _ => True)
    (fun idA idB => dynSinglePair_B_prng_u C K idA idB Dh encPt encT decT lam qep q tL par t)
    (fun idA idB => ?_)
  have hPaper : ∀ qep_c : ℕ, qep_c ≤ q + 4 →
      tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep_c + 1 + 2) →
      IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt encT decT lam
        (prngWireBij ℓ Pt)
        (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
        sessQueryMaxPrng (fun _ => True)
        ((v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng_u
          tL par t) := fun qep_c hqep _ htc => by
    have htIco := Finset.mem_Ico.1 htc
    by_cases h1 :
        CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par t = true
    · have heqR :
          (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng_u
          tL par t =
          compilePureAuxRed
            (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam
              ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
            (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
            (redPRNGAuthDFPaperBucketSplitProg
              (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps
              tL par false t) := by
        dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]
        simp only [h1, ↓reduceIte]
        unfold compilePrngDFAtomic
        exact guardRed_pos hℓ _ _ _ _
      exact IdOuterDFTightExtra.of_eq heqR
        (prngBucketSplit_idOuterDFTightExtra (tL := tL) (par := par) (gMain := false)
          hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam hqep (by omega) htIco.1)
    · by_cases h2 :
          (decide (healEpoch tL < t) &&
            CryptoGames.SM.Construction.DeliverForge.isActiveBucketEpoch (3 + 1) tL par (t - 1)) =
            true
      · have heqR :
            (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng_u
            tL par t =
            compilePureAuxRed
              (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam
                ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
              (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
              (redPRNGAuthDFPaperBucketSplitProg
                (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps
                tL par true (t - 1)) := by
          dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]
          simp only [h1, h2, ↓reduceIte]
          unfold compilePrngDFAtomic
          exact guardRed_pos hℓ _ _ _ _
        have htHlt : healEpoch tL < t := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          exact h2.1
        exact IdOuterDFTightExtra.of_eq heqR
          (prngBucketSplit_idOuterDFTightExtra (tL := tL) (par := par) (gMain := true)
            hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam hqep (by omega) (by omega))
      · have heqR :
            (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng_u
            tL par t =
            compilePureAuxRed
              (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam 0 ($ᵗ (BitVec 256)))
              (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
              (dummyPrngDFShallowProg Dh encPt C ℓ encT (idsOf idA idB) lam) := by
          dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]
          simp only [h1, h2]
          unfold dummyPrngStage2AtomicProg compilePrngDFAtomic
          exact guardRed_pos hℓ _ _ _ _
        exact IdOuterDFTightExtra.of_eq heqR
          (dummyPrngDFShallowProg_idOuterDFTightExtra hWin hℓ hW hLaw hPtF
            C K idA idB Dh encPt encT decT lam)
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact hPaper qep hq htL ht
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam
      (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact hPaper (q + 4) le_rfl hc.1 hc.2
    · exact IdOuterDFTightExtra.of_dummyFig8SmDFRed hWin C K Dh encPt encT decT lam
        (prngWireBij ℓ Pt) _ sessQueryMaxPrng (fun _ => True)


/-! ## §2. `#57` (`dynBCkaU_tightExtra`) -/

section CkaUTightExtra

private def ckaHdrCtOK {ℓ : ℕ} {Pt : Type} (serB : ℕ)
    (hc : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  hc.1.1 < 2 ^ 60 ∧ hc.2.1 < 2 ^ 60 ∧ hc.2.2.1.1.length ≤ serB

private def ckaRecOK (ℓ : ℕ) {Pt : Type}
    (r : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (cRecTy (KC := BitVec 256) (Γ := CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (CCoins := BitVec 256) (T := Pt) (I := Pt) (KR := BitVec 256) (RSt := BitVec 256)
        (K := BitVec 256) (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (M := LibsignalMsgPublicPart × Plain ℓ)
        (E := ℕ × LibsignalCiphertextWithSalt32))).denote) : Prop :=
  ckaSendMsgOK (sessSendByteCap ℓ) (sessSendByteCap ℓ) r.2.1 ∧
  ckaSendCtOK (sessOpByteCap ℓ) r.2.2

private def ckaOutMsgOK {ℓ : ℕ} {Pt : Type} (serB : ℕ) (_t' _i' : ℕ)
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ serB + 8

private def ckaRrOK {ℓ : ℕ} {Pt : Type} (epCap maxAccCap serB : ℕ) :
    (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (ckaRrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ)
        (ℕ × LibsignalCiphertextWithSalt32))).denote → Prop
  | .inl () => True
  | .inr (t', i', mOut) =>
      t' ≤ epCap ∧ i' ≤ maxAccCap ∧ ∀ m', mOut = some m' → ckaOutMsgOK serB t' i' m'

private def ckaPsOK {ℓ : ℕ} {Pt : Type} (q : ℕ)
    (ps : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ)
        (ℕ × LibsignalCiphertextWithSalt32))).denote) : Prop :=
  ∃ vp, ckaBucketVpInv q q (q * 25000) vp ∧ psSameShapeAsVp ps vp

private def ckaDFQueryOK (ℓ n : ℕ) {Pt : Type} :
    (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (ckaDFQueryTy ℓ Pt)).denote → Prop
  | .inl (.inl (.inl (.inl (.inl x)))) =>
      ckaSendMsgOK (sessSendByteCap ℓ) (sessSendByteCap ℓ) x.2.1
  | .inl (.inl (.inl (.inl (.inr _)))) => True
  | .inl (.inl (.inl (.inr x))) => ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2
  | .inl (.inl (.inr x)) => ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2
  | .inl (.inr _) => True
  | .inr x =>
      ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2.1 ∧
      ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2.2

private theorem ckaHdrCtOK_of_fig8Ct {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {B : ℕ}
    (c : Fig8C Pt)
    (h60 : natFieldsFit 60 (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtV (ℓ := ℓ) (Pt := Pt)) c)
    (hlen : (BitCodec.encode c).length ≤ B) :
    ckaHdrCtOK (ℓ := ℓ) (Pt := Pt) (B / 9) (fig8CtV (ℓ := ℓ) (Pt := Pt) c) := by
  rcases c with ⟨⟨ep, t?⟩, lct⟩
  have hEq : fig8CtOfV (ℓ := ℓ) (Pt := Pt) (fig8CtV ((ep, t?), lct)) = ((ep, t?), lct) :=
    fig8CtOfV_fig8CtV ((ep, t?), lct)
  generalize hv : lctV (ℓ := ℓ) (Pt := Pt) lct = lv
  rcases lv with ⟨(idx : ℕ), ⟨(ct : Bytes), tag⟩, salt⟩
  have hlctEq : lctOfV (ℓ := ℓ) (Pt := Pt) (idx, ((ct, tag), salt)) = lct := by
    have h2 : lctOfV (ℓ := ℓ) (Pt := Pt) (lctV lct) = lct := congrArg Prod.snd hEq
    rw [hv] at h2; exact h2
  have hcLen : (BitCodec.encode ((ep, t?), lct)).length =
      (BitCodec.encode (ep, t?)).length + (BitCodec.encode lct).length :=
    encode_prod_len _
  have hlctLen : (BitCodec.encode lct).length =
      (BitCodec.encode idx).length + (9 * ct.length + 1) + 320 := by
    rw [← hlctEq]; exact encode_lctOfV_len_eq idx ct tag salt
  dsimp only [fig8CtV, natFieldsFit] at h60 ⊢
  rw [hv] at h60 ⊢
  refine ⟨h60.1.1, h60.2.1, ?_⟩
  dsimp only
  omega

private theorem ckaDFQueryOK_of_outerDFQinOf {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (t : (Fig8DFG Pt ℓ).Domain) (ht : outerDFQinOf Pt ℓ w n t) :
    ckaDFQueryOK ℓ n (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc t)) := by
  obtain ⟨_, hfit, h60⟩ := ht
  have hMaxEq : LinkSlices.sessQueryMaxF8 ℓ n = sessQueryMaxF8 ℓ n := rfl
  rcases t with (((((⟨p, ⟨pub, plain⟩, r⟩ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _) | ⟨p, c1, c2⟩)
  · dsimp only [LinkSlices.fig8DFQueryFit] at hfit
    simp only [encode_sum_inl_len, encode_prod_len] at hfit
    have hpubEq : lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pub) = pub := lpubOfV_lpubV pub
    generalize hv : lpubV (ℓ := ℓ) (Pt := Pt) pub = pv
    rcases pv with ⟨pn, (pq : Bytes), salt, (addrs? : Option Bytes)⟩
    have h1 : lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (salt, addrs?))) = pub := by
      rw [← hv]; exact hpubEq
    change ckaSendMsgOK (sessSendByteCap ℓ) (sessSendByteCap ℓ) (lpubV pub, plain)
    rw [hv]
    dsimp only [ckaSendMsgOK, sessSendByteCap, LinkSlices.sessSendMaxF8, sessSendMaxF8] at hfit ⊢
    have hpow : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    rw [hpow, ← h1] at hfit
    cases addrs? with
    | none =>
        have hpLen := encode_lpubOfV_len_eq (ℓ := ℓ) (Pt := Pt) pn pq salt none
        dsimp only [optBytesLen] at hpLen hfit ⊢
        rw [hpLen] at hfit; omega
    | some ad =>
        have hpLen := encode_lpubOfV_len_eq (ℓ := ℓ) (Pt := Pt) pn pq salt (some ad)
        dsimp only [optBytesLen] at hpLen hfit ⊢
        rw [hpLen] at hfit; omega
  · trivial
  · dsimp only [LinkSlices.fig8DFQueryFit] at hfit
    rw [hMaxEq, encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len,
      encode_sum_inr_len, encode_prod_len] at hfit
    dsimp only at hfit
    exact ckaHdrCtOK_of_fig8Ct c h60.2 (by omega)
  · dsimp only [LinkSlices.fig8DFQueryFit] at hfit
    rw [hMaxEq, encode_sum_inl_len, encode_sum_inl_len, encode_sum_inr_len,
      encode_prod_len] at hfit
    dsimp only at hfit
    exact ckaHdrCtOK_of_fig8Ct c h60.2 (by omega)
  · trivial
  · dsimp only [LinkSlices.fig8DFQueryFit] at hfit
    rw [hMaxEq, encode_sum_inr_len, encode_prod_len, encode_prod_len] at hfit
    dsimp only at hfit
    exact ⟨ckaHdrCtOK_of_fig8Ct c1 h60.2.1 (by omega),
      ckaHdrCtOK_of_fig8Ct c2 h60.2.2 (by omega)⟩

private theorem ansCap_of_ckaU_handle_out {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (tq : (Fig8DFG Pt ℓ).Domain)
    (r : (fig8SrcRDFT ℓ Pt).denote)
    (hout :
      let B0 := (q + 1) * (maxForwardJumps + 1)
      let serB := sessQueryMaxF8 ℓ n / 9
      match r with
      | .inl (.inl (.inl (.inl (.inl ct?)))) =>
          ∀ hc, ct? = some hc → ckaSendCtOK (sessOpByteCap ℓ) hc
      | .inl (.inl (.inl (.inl (.inr ct?)))) => ct? = none
      | .inl (.inl (.inl (.inr rr?))) => ∀ rr, rr? = some rr → ckaRrOK (2 * q + 4) B0 serB rr
      | .inl (.inl (.inr rr?)) => ∀ rr, rr? = some rr → ckaRrOK (2 * q + 4) B0 serB rr
      | .inl (.inr ps?) => ∀ ps, ps? = some ps → ckaPsOK q ps
      | .inr rr? => ∀ rr, rr? = some rr → ckaRrOK (2 * q + 4) B0 serB rr) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
      (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤
      sessFig8DFAnsCap ℓ q n tq := by
  have hmf : maxForwardJumps = 25000 := rfl
  have hbc := sessOpByteCap_eq ℓ
  have h32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have h60 : (2 : ℕ) ^ 60 = 1152921504606846976 := by norm_num
  have hq32' : 2 * (q + 1) + 25002 < 4294967296 := by rwa [h32] at hq32
  have hrrBound : ∀ rr, ckaRrOK (2 * q + 4) ((q + 1) * (maxForwardJumps + 1))
      (sessQueryMaxF8 ℓ n / 9) rr →
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤
        2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    intro rr hrr
    rcases rr with ⟨⟩ | ⟨(ep : ℕ), (i : ℕ), mOut⟩
    · exact ansCap_arm1_rejected w n
    · obtain ⟨hep, hi, hm⟩ := hrr
      have hep' : (ep : ℕ) ≤ 2 * q + 4 := hep
      have hi' : (i : ℕ) ≤ (q + 1) * 25001 := by rw [hmf] at hi; exact hi
      have hep60 : ep < 2 ^ 60 := by rw [h60]; omega
      have hi60 : i < 2 ^ 60 := by rw [h60]; nlinarith
      cases mOut with
      | none => exact ansCap_arm1_accepted_none hep60 hi60
      | some pm =>
          rcases pm with ⟨⟨pn, (pq : Bytes), salt, (addrs? : Option Bytes)⟩, m⟩
          have hmOK := hm ((pn, (pq, (salt, addrs?))), m) rfl
          refine ansCap_arm1_accepted_some hep60 hi60 ?_
          dsimp only [ckaOutMsgOK, sessQueryMaxF8] at hmOK
          have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
          have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
          rw [h22] at hmOK; rw [h25]
          cases addrs? with
          | none => dsimp only [optBytesLen] at hmOK ⊢; omega
          | some ad => dsimp only [optBytesLen] at hmOK ⊢; omega
  refine fig8AdaptRDF_ansCap tq r ?_ ?_ ?_ ?_ ?_ ?_
  · intro hc hr
    rw [hr] at hout
    rcases hc with ⟨⟨(ep : ℕ), t?⟩, (i : ℕ), ⟨(ct : Bytes), tag⟩, salt⟩
    have hout0 := hout _ rfl
    dsimp only [ckaSendCtOK] at hout0
    obtain ⟨hep, hi, hct⟩ := hout0
    exact ansCap_arm0_of_ctLen t? hep hi hPt (by
      rw [hbc] at hct
      have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
      rw [h25]; omega)
  · intro _ hr; rw [hr] at hout; cases hout
  · intro rr hr; rw [hr] at hout; exact hrrBound rr (hout rr rfl)
  · intro rr hr; rw [hr] at hout; exact hrrBound rr (hout rr rfl)
  · intro ps hr
    rw [hr] at hout
    obtain ⟨vp, hvp, hsh⟩ := hout ps rfl
    rcases ps with ⟨p, rk, vs?, vrTbl, γv, cur?, (tc : ℕ)⟩
    rcases vp with ⟨vp_p, vp_rk, vp_vs, vp_vr, vp_γ, vp_cur, (vp_tc : ℕ)⟩
    dsimp only [psSameShapeAsVp] at hsh
    obtain ⟨_, _, hvsEq, hvrEq, _, htcEq⟩ := hsh
    subst hvsEq; subst hvrEq; subst htcEq
    dsimp only [ckaBucketVpInv] at hvp
    have htcLe : (tc : ℕ) ≤ q := hvp.1
    refine ansCap_arm2_of_skippedSum hPt ?_ ?_ ?_ hvp.2.2.2.1 ?_
    · intro ss hss
      have hle : (ss.2 : ℕ) ≤ q := hvp.2.1 ss hss
      exact Nat.lt_of_le_of_lt hle (by rw [h60]; omega)
    · exact htcLe.trans (by omega)
    · exact Nat.lt_of_le_of_lt htcLe (by rw [h60]; omega)
    · exact hvp.2.2.2.2.trans (Nat.mul_le_mul (Nat.le_add_right q 2) (by decide))
  · intro rr hr; rw [hr] at hout; exact hrrBound rr (hout rr rfl)

private theorem hQ_of_ansCap {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    {α Y : Type} {P' : α → Prop} {Q : α → Y → Prop} {G : Y → Prop}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (tq : (Fig8DFG Pt ℓ).Domain)
    (fst : Y → (fig8SrcRDFT ℓ Pt).denote)
    (mk : (fig8SrcRDFT ℓ Pt).denote → Y → Y)
    (hmk : ∀ y, mk (fst y) y = y)
    (hg : ∀ ρ y, Q ρ y → G y)
    (h1 : ∀ ρ y ct?, Q ρ (mk (.inl (.inl (.inl (.inl (.inl ct?))))) y) →
      ∀ hc, ct? = some hc → ckaSendCtOK (sessOpByteCap ℓ) hc)
    (h2 : ∀ ρ y ct?, Q ρ (mk (.inl (.inl (.inl (.inl (.inr ct?))))) y) → ct? = none)
    (h3 : ∀ ρ y rr?, Q ρ (mk (.inl (.inl (.inl (.inr rr?)))) y) →
      ∀ rr, rr? = some rr →
        ckaRrOK (2 * q + 4) ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) rr)
    (h4 : ∀ ρ y rr?, Q ρ (mk (.inl (.inl (.inr rr?))) y) →
      ∀ rr, rr? = some rr →
        ckaRrOK (2 * q + 4) ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) rr)
    (h5 : ∀ ρ y ps?, Q ρ (mk (.inl (.inr ps?)) y) → ∀ ps, ps? = some ps → ckaPsOK q ps)
    (h6 : ∀ ρ y rr?, Q ρ (mk (.inr rr?) y) →
      ∀ rr, rr? = some rr →
        ckaRrOK (2 * q + 4) ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) rr) :
    ∀ ρ y, P' ρ → Q ρ y →
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
        (adaptRDFVal (fst y) ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤
        sessFig8DFAnsCap ℓ q n tq ∧
      G y := by
  intro ρ y _ hq
  refine ⟨?_, hg ρ y hq⟩
  have hq' : Q ρ (mk (fst y) y) := Eq.mp (congrArg (Q ρ) (hmk y).symm) hq
  exact ansCap_of_ckaU_handle_out (w := w) (n := n) hq32 hPt tq (fst y) (by
    generalize fst y = r at hq' ⊢
    rcases r with ((((ct? | ct?) | rr?) | rr?) | ps?) | rr?
    · exact h1 ρ y ct? hq'
    · exact h2 ρ y ct? hq'
    · exact h3 ρ y rr? hq'
    · exact h4 ρ y rr? hq'
    · exact h5 ρ y ps? hq'
    · exact h6 ρ y rr? hq')

private theorem ckaU_handle_budget_le_aux {ℓ n q k Bfr : ℕ} (hk : k < q)
    (hBfr : Bfr ≤ 489 * n + 64000 * ℓ + 158100000000) :
    max
      (max
        (max
          (max
            (ckaBstartSendOpCap +
              max 65000 (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ)))
            (2 * k * (3250000 + 44000000) + (25550000 + Bfr) + 1550000 + 310000000))
          (2 * k * (3250000 + 44000000) + (25550000 + Bfr) + max 1550000 0))
        (0 + (0 + 0) + 800000))
      (2 * (2 * k * (3250000 + 44000000)) + 3250000 + (25550000 + Bfr) + max 1550000 0) ≤
    ckaUXStep ℓ n q := by
  have hm0 : max 1550000 0 = 1550000 := by decide
  rw [hm0]
  dsimp only [ckaUXStep, ckaBstartSendOpCap, ckaBfsSendOpCap, sessSendByteCap]
  refine Nat.max_le.2 ⟨Nat.max_le.2 ⟨Nat.max_le.2 ⟨Nat.max_le.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · refine (Nat.add_le_add_left (Nat.max_le.2 ⟨?_, le_rfl⟩) _).trans ?_
    · omega
    · omega
  · omega
  · omega
  · omega
  · omega

private theorem ckaU_handle_budget_le {ℓ w n q k : ℕ} (hw64 : 64 ≤ w) (hk : k < q) :
    let serB := sessQueryMaxF8 ℓ n / 9
    max
      (max
        (max
          (max
            (ckaBstartSendOpCap +
              max 65000 (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ)))
            (2 * k * (3250000 + 44000000) + (25550000 + ckaBfsRecvOpCap ℓ w serB) +
              1550000 + 310000000))
          (2 * k * (3250000 + 44000000) + (25550000 + ckaBfsRecvOpCap ℓ w serB) +
            max 1550000 0))
        (0 + (0 + 0) + 800000))
      (2 * (2 * k * (3250000 + 44000000)) + 3250000 +
        (25550000 + ckaBfsRecvOpCap ℓ w serB) + max 1550000 0) ≤
    ckaUXStep ℓ n q :=
  ckaU_handle_budget_le_aux hk
    (ckaBfsRecvOpCap_le_of_queryMaxF8 (ℓ := ℓ) (w := w) (serB := sessQueryMaxF8 ℓ n / 9) (n := n)
      hw64 (by
        dsimp only [sessQueryMaxF8]
        have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
        omega))

private theorem engineWordFit_cka_u {w q qep_c k : ℕ}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hqep : qep_c ≤ q + 4) (hk : k < q) :
    EngineWordFit w (q + 1) (2 + 1) (qep_c + 1) maxForwardJumps 0 0
      (2 * q + 4) k ((q + 1) * (maxForwardJumps + 1)) (2 * k + 2) := by
  have hmf : maxForwardJumps = 25000 := rfl
  refine
    { fit2 := fits_const_le hw64 (by norm_num)
      fitL1 := fits_const_le hw64 (by omega)
      fitEpDelta := fits_const_le hw64 (by omega)
      fitQep1 := fits_const_le hw64 (by omega)
      fitMaxAccSkip := fits_const_le hw64 (by rw [hmf]; omega)
      fitIdx1 := fits_const_le hw64 (by omega)
      fitUsed1 := fits_const_le hw64 (by omega)
      fitLShift := fits_const_le hw64 (by norm_num)
      fitTStar := fits_const_le hw64 (by norm_num) }

private theorem sendHooksSOK_mono_post {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {B0 : ℕ} {idOf : Party → IdentityKey}
    {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + W)}
    (M : PureAuxBundle (ckaSrcSig ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) (.prod IdKey IdKey))
    (hk : CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I₁
      (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaHsTy)
    {AuxOK HsOK CtxOK VpPre VpMid VpPost VpPost' MsgOK CtOK}
    {epCap BstartSend BfsSend BdefE : ℕ}
    (h : SendHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      AuxOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (hImp : ∀ v, VpPost v → VpPost' v) :
    SendHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      AuxOK HsOK CtxOK VpPre VpMid VpPost' MsgOK CtOK epCap BstartSend BfsSend BdefE where
  vpPre_mid := h.vpPre_mid
  vpMid_post v hv := hImp v (h.vpMid_post v hv)
  vpPre_tcur := h.vpPre_tcur
  vpMid_tcur := h.vpMid_tcur
  startSend_ok := h.startSend_ok
  fsSend_ok {Γ} hE ctxE pE tE ssE hdrE mE pairE s1E {P} hNo hPre :=
    (h.fsSend_ok (Γ := Γ) hE ctxE pE tE ssE hdrE mE pairE s1E (P := P) hNo hPre).conseq
      (fun _ hp => hp)
      (fun _ _ _ ⟨hHs, hPost⟩ =>
        ⟨hHs, fun v' ct hEq => ⟨hImp _ (hPost v' ct hEq).1, (hPost v' ct hEq).2⟩⟩)
      le_rfl
  defaultE_ok := h.defaultE_ok

private theorem sum_map_update_le :
    ∀ (ks : List ℕ) (_ : ks.Nodup) (f : ℕ → ℕ) (t0 newVal d : ℕ),
      newVal ≤ f t0 + d →
      (ks.map fun j => if j = t0 then newVal else f j).sum ≤ (ks.map f).sum + d
  | [], _, _, _, _, _, _ => by simp
  | j :: tl, hnd, f, t0, newVal, d, hle => by
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hj : j = t0
      · subst hj
        have hEq : (tl.map fun x => if x = j then newVal else f x) = tl.map f :=
          List.map_congr_left fun x hx => by
            have hne : x ≠ j := fun h => hnd.1 (h ▸ hx)
            simp [hne]
        simp only [↓reduceIte, hEq]
        omega
      · simp only [hj, ↓reduceIte]
        have ih := sum_map_update_le tl hnd.2 f t0 newVal d hle
        omega

/-- `initCKAEStateC` establishes `GsOK` at `(epCap, 0, maxAccCap, 0)` directly via `gsOK_init`
(discharging the pure 12-field `cGsTy` tail in a single `liftReE_of_qFree` step with default
heartbeats). -/
private theorem initCKAEStateC_gsOK_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (idOf : Party → IdentityKey) (B0 B epCap maxAccCap : ℕ) (hw64 : 64 ≤ w) (mo : Mode)
    {FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI BsBv256 : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      ckaSsInitPost ckaRsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) → Prop}
    (haux : ∀ ρ, P ρ →
      ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) =
        (idOf .A, idOf .B)) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt)
        [.unit] ckaEsTy := initCKAEStateC mo (.bool false)
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun _ es =>
        GsOK (fSortCKA ℓ Pt) epCap 0 maxAccCap 0 (ckaBucketVpInv 0 0 0) (ckaRecOK ℓ) es.1)
      (2 * BsBv256 + (BinitA + BinitB) +
        (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)) := by
  intro M c
  have h0 : Fits w 0 := fits_small hw64 (by norm_num)
  dsimp only [c, initCKAEStateC, compilePureAuxComp]
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt)
    (Qa := fun _ _ => True)
    (Bc := 0)
    (Bk := 2 * BsBv256 + (BinitA + BinitB) +
      (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))
    (by
      rw [liftReC_ret_eq]
      exact (liftReE_bool P false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt)
    (Qa := fun _ _ => True)
    (Bc := BsBv256)
    (Bk := (BsBv256 + (BinitA + BinitB)) +
      (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))
    (liftReC_ckaSamp_kr (idOf := idOf) (B0 := B0) (Γ := [.bool, .unit])
      (P := fun ρ' => P (envTl ρ') ∧ True) (Bs := BsBv256) (A := A) (Wd := Wd) hw64 hBv)
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt)
    (Bc := BsBv256 + (BinitA + BinitB))
    (Bk := 6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)
    ((liftReC_ite (I := ckaTargetIface ℓ Pt)
      (Bb := 0) (Bbody := BsBv256 + (BinitA + BinitB))
      (liftReE_bool _ mo.tL.isNone)
      (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
        (Qb := fun _ _ => True) (Bc := BsBv256) (Bk := BinitA + BinitB)
        (liftReC_ckaSamp_kc (idOf := idOf) (B0 := B0) (Γ := [(.base .kr), .bool, .unit])
          (Bs := BsBv256) (A := A) (Wd := Wd) hw64 hBv)
        (by
          rw [liftReC_ret_eq]
          let Γkc : List (Ty (ckaSrcSig ℓ Pt)) := [(.base .kc), (.base .kr), .bool, .unit]
          have hAuxKC : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
              (.prod IdKey IdKey) Γkc),
              (((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ true = mo.tL.isNone) ∧ True →
              ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γkc) =
                (idOf .A, idOf .B) := by
            intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1.1
          have hA := liftReE_ckaOp .ckaInitA hOps.ckaInitA (Γ := Γkc) (a := .var .zero)
            ((liftReE_var _ _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hAuxKC
          have hB := liftReE_ckaOp .ckaInitB hOps.ckaInitB (Γ := Γkc) (a := .var .zero)
            ((liftReE_var _ _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hAuxKC
          exact (liftReE_pair (liftReE_some hA) (liftReE_some hB)).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)))
      (by
        rw [liftReC_ret_eq]
        exact (liftReE_pair (liftReE_none _) (liftReE_none _)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  rw [liftReC_ret_eq]
  let Γp : List (Ty (ckaSrcSig ℓ Pt)) :=
    [(.prod (.opt (.base .γ)) (.opt (.base .γ))), (.base .kr), .bool, .unit]
  have hAuxP : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp),
      ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True →
      ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp) =
        (idOf .A, idOf .B) := by
    intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1
  let ePrngInit :=
    Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.prngInit
      (.var (.succ .zero))
  let eLam :=
    Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.lamI .unit
  let eOut :=
    Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.prngUp
      (.pair ePrngInit eLam)
  have hPrngInit := (liftReE_ckaOp .prngInit hOps.prngInit (Γ := Γp) (a := .var (.succ .zero))
    ((liftReE_var _ _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hAuxP).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add BprngInit).le
  have hLam := (liftReE_ckaOp .lamI hOps.lamI (Γ := Γp) (a := .unit)
    ((liftReE_unit _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hAuxP).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add BlamI).le
  have hOut := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γp) (a := .pair ePrngInit eLam)
    ((liftReE_pair hPrngInit hLam).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    hAuxP).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have hSS := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γp) (a := .snd eOut)
    ((liftReE_snd hOut).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hAuxP
  have hRS := liftReE_ckaOp .fsInitReceiver hOps.fsInitReceiver (Γ := Γp) (a := .snd eOut)
    ((liftReE_snd hOut).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hAuxP
  have hMk : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True)
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxExpr M
          (CryptoGames.SM.Engine.mkPartiesE
            (.fst (.var .zero)) (.snd (.var .zero)) (.fst eOut)
            (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitSender
              (.snd eOut))
            (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitReceiver
              (.snd eOut)))))
      (fun _ p => ckaBucketVpInv 0 0 0 p.1 ∧ ckaBucketVpInv 0 0 0 p.2)
      (3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) := by
    dsimp only [CryptoGames.SM.Engine.mkPartiesE, compilePureAuxExpr]
    let argMkT : Ty (ckaSrcSig ℓ Pt) :=
      .prod (.opt (.base .γ)) (.prod (.opt (.base .γ)) (.prod (.base .sig)
        (.prod (.base .ss) (.base .rs))))
    refine (liftReE_letE
      (Be := 3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) (Bb := 0)
      (Qa := fun _ (y : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) argMkT).denote) =>
        ckaSsInitPost y.2.2.2.1 ∧ ckaRsInitPost y.2.2.2.2)
      ((liftReE_pair (liftReE_fst (liftReE_var _ _))
        (liftReE_pair (liftReE_snd (liftReE_var _ _))
          (liftReE_pair (liftReE_fst hOut) (liftReE_pair hSS hRS)))).conseq
        (fun _ h => h)
        (fun _ _ _ hy => And.intro hy.2.2.2.1 hy.2.2.2.2) (by omega))
      ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    let eMkBody : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (argMkT :: Γp)
        (.prod ckaVpTy ckaVpTy) :=
      .pair
        (vpMk (.bool false) (.fst (.snd (.snd (.var .zero)))) .none
          (.tset (.tconst .none) (.nat 0) (.some (.snd (.snd (.snd (.snd (.var .zero)))))))
          (.fst (.var .zero)) .none (.nat 0))
        (vpMk (.bool true) (.fst (.snd (.snd (.var .zero))))
          (.some (.fst (.snd (.snd (.snd (.var .zero)))))) (.tconst .none)
          (.fst (.snd (.var .zero))) .none (.nat 0))
    refine SessOK.conseq
      (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M eMkBody
        (by simp [eMkBody, vpMk, isNoOpE])
        (fun _ _ _ => by simp [eMkBody, vpMk, compilePureAuxExpr, exprFitsW, h0]))
      (fun _ h => h)
      (fun ρ y hp hy => by
        rcases ρ with _ | ⟨⟨γA, γB, σ, ssB, rsA⟩, r⟩
        obtain ⟨hss0, hrs0, hrsSk⟩ := hp.2
        change ssB.2 = 0 at hss0
        change rsA.2.1 = 0 at hrs0
        change rsA.2.2 = [] at hrsSk
        dsimp only [eMkBody, vpMk, compilePureAuxExpr, Expr.eval, Env.get, mapVarAux] at hy
        rw [hy]
        refine ⟨?_, ?_⟩
        · show ckaBucketVpInv 0 0 0 _
          dsimp only [ckaBucketVpInv]
          refine ⟨le_rfl, (fun _ h => nomatch h), (fun k hk => ?_),
            (fun k hk rck ri sk hvr => ?_), ?_⟩
          · have hne : (k : ℕ) ≠ 0 := Nat.ne_of_gt hk
            simp only [hne, ↓reduceIte]
          · have hk0 : (k : ℕ) = 0 := Nat.eq_zero_of_le_zero hk
            subst hk0
            simp only [↓reduceIte, Option.some.injEq] at hvr
            rcases rsA with ⟨rck0, ri0, sk0⟩
            dsimp only at hrs0 hrsSk
            cases hvr
            exact ⟨by rw [hrs0]; norm_num, fun e he => by rw [hrsSk] at he; cases he⟩
          · simp [hrsSk]
        · show ckaBucketVpInv 0 0 0 _
          dsimp only [ckaBucketVpInv]
          exact ⟨le_rfl,
            (fun ss' hss' => by cases Option.some.inj hss'; exact Nat.le_of_eq hss0),
            (fun _ _ => rfl),
            (fun _ _ _ _ _ h => nomatch h),
            by simp⟩)
      le_rfl
  refine (liftReE_pair
    (liftReE_pair (liftReE_pair (liftReE_fst hMk) (liftReE_snd hMk))
      (liftReE_pair (liftReE_var _ _)
        (liftReE_pair (liftReE_bool _ false)
          (liftReE_pair (liftReE_pair (liftReE_nat _ 0 h0) (liftReE_nat _ 0 h0))
            (liftReE_pair (liftReE_pair (liftReE_nat _ 0 h0) (liftReE_nat _ 0 h0))
              (liftReE_pair (liftReE_none _)
                (liftReE_pair (liftReE_nil _)
                  (liftReE_pair (liftReE_nil _)
                    (liftReE_pair
                      (liftReE_pair (liftReE_tconst (liftReE_tconst (liftReE_bool _ false)))
                        (liftReE_tconst (liftReE_tconst (liftReE_bool _ false))))
                      (liftReE_pair
                        (liftReE_pair (liftReE_tconst (liftReE_nat _ 0 h0))
                          (liftReE_tconst (liftReE_nat _ 0 h0)))
                        (liftReE_pair (liftReE_nil _) (liftReE_nil _))))))))))))
    (liftReE_pair (liftReE_tconst (liftReE_none _)) (liftReE_bool _ false))).conseq
    (fun _ h => h) ?_ (by omega)
  intro ρ y _ hy
  rcases hy with ⟨⟨⟨⟨p1, hp1, hp1Eq⟩, ⟨p2, hp2, hp2Eq⟩⟩,
    ⟨hb, hwin, ⟨hep1, hep2⟩, ⟨hix1, hix2⟩, htL, htr, hch, ⟨hcA, hcB⟩, ⟨hmaA, hmaB⟩, hlk, hcr⟩⟩,
    _⟩
  have hA : ckaBucketVpInv 0 0 0 y.1.1.1 := by rw [hp1Eq]; exact hp1.1
  have hB : ckaBucketVpInv 0 0 0 y.1.1.2 := by rw [hp2Eq]; exact hp2.2
  rcases y with ⟨⟨⟨vA, vB⟩, b, win, ⟨epA, epB⟩, ⟨ixA, ixB⟩, tLv, tr, ch, ⟨cpA, cpB⟩,
    ⟨maA, maB⟩, lk, cr⟩, hs⟩
  dsimp only at hwin hep1 hep2 hix1 hix2 htL htr hch hcA hcB hmaA hmaB hlk hcr hA hB ⊢
  subst hwin; subst hep1; subst hep2; subst hix1; subst hix2; subst htL
  subst htr; subst hch; subst hlk; subst hcr
  rcases hcA with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
  rcases hcB with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
  rcases hmaA with ⟨_, rfl, rfl⟩
  rcases hmaB with ⟨_, rfl, rfl⟩
  exact gsOK_init vA vB b hA hB

private theorem recvHooksSOK_of_certs {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (B0 : ℕ) (tL : Option ℕ) (par : Bool)
    (epCap idxCap used k pqB addrB serB BfsRecv : ℕ)
    (hOps : CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := A) (Wd := Wd)
      idOf B0 B0 ckaSsInitPost ckaRsInitPost
      (ckaFsSendPre pqB addrB) (ckaFsSendPost (sessOpByteCap ℓ))
      (ckaFsRecvPre serB) (ckaFsRecvPost B0 B0 serB)
      6360000 0 9500000 3200000 0 6350000 0 0
      (ckaBfsSendOpCap ℓ pqB addrB) BfsRecv 3250000 3100000)
    (hQR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ 750000)
    (hQCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ 800000)
    (hTH : Fits w (healEpoch tL + 1))
    (htL4 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 4))
    (htcEp : k + 1 ≤ epCap) :
    RecvHooksSOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd)
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (hooksCKABucketParPaperC B0 1 4 tL par)
      epCap idxCap B0 used
      (fun aux => aux = (idOf .A, idOf .B))
      (ckaBucketVpInv k k (k * 25000))
      (ckaBucketVpInv (k + 1) k (k * 25000))
      (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000))
      (fun _ => True)
      (ckaRecOK ℓ)
      (ckaHdrCtOK serB)
      (ckaOutMsgOK serB)
      25550000 BfsRecv 1550000 := by
  have h4 : Fits w 4 := fits_const_le hw64 (by norm_num)
  refine
    { vp_pre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vp_mid_post := fun _ hv => hv.mono le_rfl (Nat.le_succ _) (by omega)
      tcur_succ_le := fun _ hv => Nat.le_trans (Nat.succ_le_succ hv.1) htcEp
      startRecv_ok := ?_
      fsRecv_ok := ?_
      commit_ok := ?_ }
  · intro Γ' hE ctxE pE tE γE σE tnE P sVal cVal haux hh _ _ ht hγ hσ htn hPre
    have hCore := hooksCKABucketParPaperC_startRecv_sessOK (hw0 := hw0) (Ac := A) (Wdc := Wd)
      idOf B0 B0 1 4 hw64 h4 tL htL4 par hOps.toStartRecv
      hE ctxE pE tE γE σE tnE haux hh
      (ht.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (hγ.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (hσ.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (htn.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    refine hCore.conseq (fun _ h => h) ?_ (by omega)
    intro ρ y hp ⟨hy, _⟩
    obtain ⟨hs0, _, hcEq⟩ := hPre ρ hp
    refine ⟨trivial, fun γ' σ' rs hEq => ?_⟩
    rw [hEq] at hy
    obtain ⟨hrs0, hrsSk⟩ : rs.2.1 = 0 ∧ rs.2.2 = [] := hy
    rcases hsEq : sVal ρ with ⟨s_id, s_rk, s_vs, vrTbl, s_γ, s_cur, tc⟩
    rw [hsEq] at hs0 hcEq
    dsimp only [ckaPureAuxBundle] at vrTbl tc rs hs0 hcEq ⊢
    rw [hcEq]
    dsimp only [ckaBucketVpInv] at hs0 ⊢
    refine ⟨Nat.succ_le_succ hs0.1, hs0.2.1,
      fun j hj => by
        have hne : j ≠ tc + 1 := Nat.ne_of_gt hj
        simp only [hne, ↓reduceIte]
        exact hs0.2.2.1 j (Nat.lt_of_succ_lt hj),
      fun j hj rck ri sk hvr => ?_, ?_⟩
    · split_ifs at hvr with hjEq
      · cases Option.some.inj hvr
        dsimp only at hrs0 hrsSk
        exact ⟨by rw [hrs0]; norm_num, fun e he => by rw [hrsSk] at he; cases he⟩
      · exact hs0.2.2.2.1 j (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj hjEq)) rck ri sk hvr
    · rw [List.range_succ, List.map_append, List.sum_append]
      refine (Nat.add_le_add
        (le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun j hj => by
          rw [List.mem_range] at hj
          have hne : j ≠ tc + 1 := Nat.ne_of_lt hj
          simp only [hne, ↓reduceIte]))) hs0.2.2.2.2)
        (by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eq_self, ↓reduceIte,
            hrsSk, List.length_nil, Nat.add_zero]
          exact le_rfl)).trans (Nat.add_zero _).le
  · intro Γ' hE ctxE pE tE vE hdrE ctE recE P s1Val cVal haux hh _ _ _ hv hhdr hct _ hPre
    have hCore := ckaFsRecvC_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
      idOf B0 B0 hOps hE ctxE pE tE vE hdrE ctE recE haux hh hv hhdr hct
      (fun ρ rs hdr ct hp hrs hhdrEq hctEq => by
        obtain ⟨hs1, hcOK, hcLe⟩ := hPre ρ hp
        rcases rs with ⟨rck, ri, sk⟩
        have hvrNat := hs1.2.2.2.1 (cVal ρ).1.1 hcLe rck ri sk hrs
        rw [hctEq]
        exact ⟨hcOK.2.2, hcOK.2.1, hvrNat.1, hvrNat.2⟩)
    refine hCore.conseq (fun _ h => h) ?_ (by omega)
    intro ρ y hp ⟨⟨rs, hdr, ct, out, hrs, _, _, hPost, hOutEq⟩, _⟩
    obtain ⟨hs1, _, hcLe⟩ := hPre ρ hp
    refine ⟨trivial, fun v' idx mOut hEq => ?_⟩
    cases Option.some.inj (hEq.symm.trans hOutEq)
    rcases mOut with ⟨pub, plain⟩
    dsimp only [ckaFsRecvPost] at hPost
    obtain ⟨hri60, hsk60, hskLen, hidxB, _, hpubLen⟩ := hPost
    refine ⟨hidxB, hpubLen, ?_⟩
    rcases hs1Eq : s1Val ρ with ⟨s_id, s_rk, s_vs, vrTbl, s_γ, s_cur, tc⟩
    rw [hs1Eq] at hs1 hcLe hrs
    dsimp only [ckaPureAuxBundle] at vrTbl tc v' rs cVal hs1 hcLe hrs ⊢
    dsimp only [ckaBucketVpInv] at hs1 ⊢
    refine ⟨hs1.1,
      fun ss hss => Nat.le_trans (hs1.2.1 ss hss) (Nat.le_succ k),
      fun j hj => by
        have hne : j ≠ (cVal ρ).1.1 := Nat.ne_of_gt (Nat.lt_of_le_of_lt hcLe hj)
        simp only [hne, ↓reduceIte]
        exact hs1.2.2.1 j hj,
      fun j hj rck' ri' sk' hvr => ?_, ?_⟩
    · split_ifs at hvr with hjEq
      · cases Option.some.inj hvr
        exact ⟨hri60, hsk60⟩
      · exact hs1.2.2.2.1 j hj rck' ri' sk' hvr
    · have hmf : maxForwardJumps = 25000 := rfl
      rw [hmf] at hskLen
      let t0 : ℕ := (cVal ρ).1.1
      let f : ℕ → ℕ := fun j =>
        match vrTbl j with | none => 0 | some (_, _, sk) => sk.length
      have hft0 : f t0 = rs.2.2.length := by dsimp only [f, t0]; rw [hrs]
      have hupd := sum_map_update_le (List.range (tc + 1)) List.nodup_range f t0
        v'.2.2.length 25000 (by rw [hft0]; have := Nat.min_le_right B0 rs.2.2.length; omega)
      have hsumLe : (List.map f (List.range (tc + 1))).sum ≤ k * 25000 :=
        le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun _ _ => rfl))) hs1.2.2.2.2
      refine le_trans (Nat.le_of_eq (congrArg List.sum
        (List.map_congr_left (g := fun j => if j = t0 then v'.2.2.length else f j)
          fun _ _ => by split_ifs <;> rfl))) ?_
      exact hupd.trans ((Nat.add_le_add_right hsumLe 25000).trans (by omega))
  · intro Γ' hE s1E pE oldE newE P _ hh _ hp hold hnew
    have hCore := ckaCommitC_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
      idOf B0 1 ⟨true, tL, 0⟩ hw64 hPt hTH hQR hQCr hE s1E pE oldE newE hh hp
      (hold.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hnew
    refine hCore.conseq (fun _ h => h) ?_ (by omega)
    intro ρ y _ ⟨h1, _⟩
    refine ⟨trivial, fun new' hEq => ?_⟩
    obtain ⟨v0, hv0, hsh⟩ := h1 new' hEq
    rcases new' with ⟨p1, rk1, vs1, vr1, γ1, cur1, tc1⟩
    rcases v0 with ⟨p0, rk0, vs0, vr0, γ0, cur0, tc0⟩
    dsimp only [vpSameShape] at hsh
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hsh
    exact hv0

private theorem recvOpSOK_of_certs {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hw64 : 64 ≤ w) (_hℓ : ℓ < 10 ^ 6)
    (idOf : Party → IdentityKey) (B0 epCap : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd)
    (hPtEq : qb.qPtEq ≤ 3250000)
    (hHeadE : FitsBytesHead w ℓ (2 * max (sessOpByteCap ℓ) (sessQueryMaxF8 ℓ n / 9)))
    (hHeadM : FitsBytesHead w ℓ (2 * max (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9 + 8))) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let serB := sessQueryMaxF8 ℓ n / 9
    RecvOpSOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd)
      M epCap B0
      (fun aux => aux = (idOf .A, idOf .B))
      (ckaRecOK ℓ)
      (ckaHdrCtOK serB)
      (ckaOutMsgOK serB)
      (fun _ _ aux => aux = (idOf .A, idOf .B))
      (fun e1 e2 aux => aux = (idOf .A, idOf .B) ∧
        e1.2.1.1.length ≤ sessOpByteCap ℓ ∧ e2.2.1.1.length ≤ serB)
      (fun m1 m2 aux => aux = (idOf .A, idOf .B) ∧
        m1.1.2.1.length + optBytesLen m1.1.2.2.2 ≤ serB + 8 ∧
        m2.1.2.1.length ≤ sessSendByteCap ℓ ∧ optBytesLen m2.1.2.2.2 ≤ sessSendByteCap ℓ)
      3250000 44000000 310000000 := by
  intro M serB
  have hbc := sessOpByteCap_eq ℓ
  refine
    { eqT_rec := fun _ _ _ _ _ haux _ _ _ _ => haux
      eqT_hdr := fun _ _ _ _ _ haux _ _ _ _ => haux
      eqE_rec := fun r c _ haux hr hc => ⟨haux, hr.2.2.2, hc.2.2⟩
      eqM_out := fun _ _ _ r _ haux _ _ hm hr => ⟨haux, hm, hr.1.1, hr.1.2⟩
      heqT := (eqPtExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
        qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) hPtEq
      heqE := ?_
      heqM := ?_ }
  · refine (eqEExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
      hw64 qb (mB := sessOpByteCap ℓ) (hB := max (sessOpByteCap ℓ) serB)
      (fun ρ hp => ⟨(Nat.min_le_left _ _).trans hp.2.1,
        hp.2.1.trans (le_max_left _ _), hp.2.2.trans (le_max_right _ _)⟩)
      hHeadE).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
    have hdiv : sessOpByteCap ℓ / w ≤ sessOpByteCap ℓ / 64 :=
      Nat.div_le_div_left hw64 (by decide)
    have hm := Nat.mul_le_mul_left 1377 hdiv
    rw [hbc] at hm ⊢
    omega
  · refine (eqMExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
      hw64 qb (mB := 2 * sessSendByteCap ℓ) (hB := max (sessSendByteCap ℓ) (serB + 8))
      (fun ρ hp => by
        obtain ⟨_, hm1, hm2pq, hm2ad⟩ := hp
        exact ⟨Nat.add_le_add ((Nat.min_le_right _ _).trans hm2pq)
            ((Nat.min_le_right _ _).trans hm2ad) |>.trans (by omega),
          (Nat.le_add_right _ _).trans (hm1.trans (le_max_right _ _)),
          hm2pq.trans (le_max_left _ _),
          (Nat.le_add_left _ _).trans (hm1.trans (le_max_right _ _)),
          hm2ad.trans (le_max_left _ _)⟩)
      hHeadM).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
    have hdiv : 2 * sessSendByteCap ℓ / w ≤ 2 * sessSendByteCap ℓ / 64 :=
      Nat.div_le_div_left hw64 (by decide)
    have hm := Nat.mul_le_mul_left 1377 hdiv
    dsimp only [sessSendByteCap] at hm ⊢
    omega

private theorem sessOK_with_valFitsW {S : Sig} {O : Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W P cm (fun ρ y => Q ρ y ∧ ValFitsW w enc t y) B where
  fits := h.fits
  post ρ hp hρ y hy := ⟨h.post ρ hp hρ y hy, h.valFitsW hp hρ hy⟩
  dyn := h.dyn

private theorem sessOK_of_and_envFitsW {S : Sig} {O : Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W (fun ρ => P ρ ∧ EnvFitsW w enc ρ) cm Q B) :
    SessOK w enc A W P cm Q B where
  fits ρ hp hρ := h.fits ρ ⟨hp, hρ⟩ hρ
  post ρ hp hρ y hy := h.post ρ ⟨hp, hρ⟩ hρ y hy
  dyn ρ hp hρ := h.dyn ρ ⟨hp, hρ⟩ hρ

private theorem sessOK_cast_cm {S : Sig} {O : Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm₁ cm₂ : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hEq : cm₁ = cm₂) (h : SessOK w enc A W P cm₁ Q B) :
    SessOK w enc A W P cm₂ Q B :=
  Eq.mp (congrArg (fun cm => SessOK w enc A W P cm Q B) hEq) h

private theorem kitLiftC_ckaPureAux_comp_eq {ℓ w B0 : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (idOf : Party → IdentityKey)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)}
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) Γ t) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c) =
      kitLiftC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxComp ⟨fSortCKA ℓ Pt, M.opMacro, M.sampMacro, M.queryMacro⟩ c) :=
  rfl

private theorem kitLiftC_ckaPureAuxRed_handle_eq {ℓ w B0 : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (idOf : Party → IdentityKey)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    kitLiftC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
      (compilePureAuxRed ⟨fSortCKA ℓ Pt, M.opMacro, M.sampMacro, M.queryMacro⟩
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).handle =
    liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
      (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).handle :=
  rfl

private theorem ckaDFHandle_liftReC {ℓ w B0 Bc : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (idOf : Party → IdentityKey)
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ)
      (ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    {Pst : (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop}
    {q : ((fig8SmCodecDF ℓ Pt).Q).denote}
    {Qc : (mapTy (fSortCKA ℓ Pt) R.σ).denote →
      (fig8SrcRDFT ℓ Pt).denote × (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop}
    {Qout : ((fig8SmCodecDF ℓ Pt).R).denote ×
      ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) → Prop}
    (hcore :
      let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      SessOK w (aEnc ℓ Pt) A Wd
        (fun ρ => Pst (envHd ρ) ∧
          envHd (envTl ρ) = adaptQDFVal q ∧
          envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
        (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
          (compilePureAuxComp M R.handle))
        (fun ρ y => Qc (envHd ρ) y) Bc)
    (hpost : ∀ s r s', Pst s → Qc s (r, s') →
      Qout (adaptRDFVal r q, (s', (idOf .A, idOf .B)))) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).1 ∧
        (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).2 = (idOf .A, idOf .B) ∧ envHd (envTl ρ) = q)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 R'.handle)
      (fun _ y => Qout (show ((fig8SmCodecDF ℓ Pt).R).denote ×
          ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) from y)) Bc := by
  intro M R'
  exact sessOK_cast_cm
    (kitLiftC_ckaPureAuxRed_handle_eq C K Dh encPt encT decT lam hw0 idOf R)
    (ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (w := w) (hw0 := hw0) (A := A) (Wd := Wd) idOf M.opMacro M.sampMacro M.queryMacro R
      (sessOK_cast_cm (kitLiftC_ckaPureAux_comp_eq C K Dh encPt encT decT lam hw0 idOf R.handle)
        hcore)
      hpost)

private theorem B_cka_u_clamped_le_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ qep q : ℕ}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hq : qep ≤ q + 4) (tL : Option ℕ) (par : Bool) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u
      tL par =
    redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q tL par :=
  (congrArg (fun F : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ =>
      (F C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par)
    (v1SessionRedsHaltedClamped_eq (Pt := Pt) ℓ)).trans
    ((congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
        S.B_cka_u tL par)
      (clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq)).trans
      (congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
          S.B_cka_u tL par)
        (v1SessionRedsHaltedRaw_eq (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)))

private theorem B_cka_u_clamped_gt_active_eq {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ qep q : ℕ}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hq : q + 4 < qep) (tL : Option ℕ)
    (hc : tL ∈ admissibleLastLeakGuesses 4 (((q + 4) + 1) + 1)) (par : Bool) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u
      tL par =
    redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam ((q + 4) + 1) q
      tL par := by
  have h1 := congrArg (fun F : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ =>
      (F C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par)
    (v1SessionRedsHaltedClamped_eq (Pt := Pt) ℓ)
  have h2 := congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
      S.B_cka_u tL par)
    (clampSessionCostedReductionFamily_of_gt ℓ
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ) C K idA idB Dh encPt encT decT lam hq)
  have h3 : (clampSessionCostedReductions (q + 4)
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (q + 4) q)).B_cka_u tL par =
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (q + 4) q).B_cka_u tL par := by
    dsimp only [clampSessionCostedReductions]
    simp only [hc, ↓reduceIte]
  exact h1.trans (h2.trans (h3.trans (congrArg
    (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
      S.B_cka_u tL par)
    (v1SessionRedsHaltedRaw_eq (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q))))

private theorem B_cka_u_clamped_gt_dummy_eq {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ qep q : ℕ}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hq : q + 4 < qep) (tL : Option ℕ)
    (hc : tL ∉ admissibleLastLeakGuesses 4 (((q + 4) + 1) + 1)) (par : Bool) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u
      tL par =
    dummyFig8SmDFRed ℓ C Dh encPt encT lam (ckaTargetIface ℓ Pt) := by
  have h1 := congrArg (fun F : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ =>
      (F C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par)
    (v1SessionRedsHaltedClamped_eq (Pt := Pt) ℓ)
  have h2 := congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
      S.B_cka_u tL par)
    (clampSessionCostedReductionFamily_of_gt ℓ
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ) C K idA idB Dh encPt encT decT lam hq)
  have h3 : (clampSessionCostedReductions (q + 4)
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (q + 4) q)).B_cka_u tL par =
      dummyFig8SmDFRed ℓ C Dh encPt encT lam (ckaTargetIface ℓ Pt) := by
    dsimp only [clampSessionCostedReductions]
    simp only [hc, ↓reduceIte]
  exact h1.trans (h2.trans h3)

/-- Per-step `handle` `SessOK` over opaque `{A} {Wd}` with exact `sessFig8DFAnsCap ℓ q n tq`. -/
private theorem raw_B_cka_u_handle_sessOK {ℓ w n q qep_c xDS : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (hqep_c : qep_c ≤ q + 4)
    (tL : Option ℕ) (htL4 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 4))
    (hTH : Fits w (healEpoch tL + 1)) (par : Bool)
    (hxDS : ckaUXStep ℓ n q ≤ xDS)
    (hHeadEqE : FitsBytesHead w ℓ (2 * max (sessOpByteCap ℓ) (sessQueryMaxF8 ℓ n / 9)))
    (hHeadEqM : FitsBytesHead w ℓ (2 * max (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9 + 8)))
    (hCkaOps : CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := A) (Wd := Wd)
      idOf ((q + 1) * (maxForwardJumps + 1)) ((q + 1) * (maxForwardJumps + 1))
      ckaSsInitPost ckaRsInitPost
      (ckaFsSendPre (sessSendByteCap ℓ) (sessSendByteCap ℓ)) (ckaFsSendPost (sessOpByteCap ℓ))
      (ckaFsRecvPre (sessQueryMaxF8 ℓ n / 9))
      (ckaFsRecvPost ((q + 1) * (maxForwardJumps + 1)) ((q + 1) * (maxForwardJumps + 1))
        (sessQueryMaxF8 ℓ n / 9))
      6360000 0 9500000 3200000 0 6350000 0 0
      (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ))
      (ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9)) 3250000 3100000)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd)
    (hBv : Wd.s (.base .bv256) () ≤ 6)
    (hPtEq : qb.qPtEq ≤ 3250000)
    (hQCh : ∀ x, Wd.q (.inr (.inr .chall)) x ≤ 750000)
    (hQS : ∀ x, Wd.q (.inr (.inr .send)) x ≤ 750000)
    (hQSB : ∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ 750000)
    (hQR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ 750000)
    (hQCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ 800000)
    (m : ℕ) (hm : m < q) (tq : (Fig8DFG Pt ℓ).Domain) (htq : outerDFQinOf Pt ℓ w n tq) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps tL par
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    let Reach : ℕ → R'.σ.denote → Prop := fun m st =>
      ValFitsW w (aEnc ℓ Pt) R'.σ st ∧
      st.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) B0 (2 * (q - m))
        (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st.1.1.1
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => Reach (m + 1) (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc tq)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 R'.handle)
      (fun _ v =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧
        Reach m v.2)
      xDS := by
  intro B0 R M R' Reach
  let serB := sessQueryMaxF8 ℓ n / 9
  have hmf : maxForwardJumps = 25000 := rfl
  let k := q - (m + 1)
  have hk : k < q := by omega
  have hqm : q - m = k + 1 := by omega
  have hFit := engineWordFit_cka_u hw64 hq32 hqep_c hk
  have hSendHk := sendHooksSOK_mono_post (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt)
    (A := A) (Wd := Wd) (VpPost' := ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000))
    M (hooksCKABucketParPaperC B0 1 4 tL par)
    (sendHooksSOK_of_certs (RecOK := ckaRecOK ℓ) hw64 hPt idOf B0 B0 1 4 tL par
      (2 * q + 4) k B0 (2 * k + 1) k k (k * 25000)
      (sessSendByteCap ℓ) (sessSendByteCap ℓ) serB
      hCkaOps qb hBv hQCh hQS hQSB hQCr hTH (by omega) (by omega) (by omega))
    (fun _ hv => ckaBucketVpInv.mono le_rfl le_rfl (Nat.mul_le_mul_right 25000 (Nat.le_succ k)) hv)
  have hRecvHk := recvHooksSOK_of_certs hw64 hPt idOf B0 tL par
    (2 * q + 4) k (2 * k) k (sessSendByteCap ℓ) (sessSendByteCap ℓ) serB
    (ckaBfsRecvOpCap ℓ w serB) hCkaOps hQR hQCr hTH htL4 (by omega)
  have hRecvOps := recvOpSOK_of_certs (A := A) (n := n) hw64 hℓ idOf B0 (2 * q + 4) qb hPtEq
    hHeadEqE hHeadEqM
  have hInjFull : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      {P' : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
      (∀ ρ, P' ρ → (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ (qep_c + 1) + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ 2 * q + 4) →
      SessOK w (aEnc ℓ Pt) A Wd P'
        (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
          (compilePureAuxExpr M ((bucketParPaperAuthCfgEC 4 tL par).injectFullE tE)))
        (fun _ _ => True) 0 := by
    intro Γ' tE P' _ htNo htFit
    exact (bucketParPaperAuthCfgEC_injectFullE_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0)
      (A := A) (Wd := Wd) idOf B0 M hw64 4
      (fits_const_le hw64 (by norm_num)) tL htL4 par
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt)
        (A := A) (Wd := Wd) M tE (P := P') (Q := fun _ _ => True)
        htNo (fun ρ hp hρ => (htFit ρ hp hρ).1) (fun _ _ _ => trivial))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have hvpPostMono : ∀ v, ckaBucketVpInv (ℓ := ℓ) (Pt := Pt) k k (k * 25000) v →
      ckaBucketVpInv (ℓ := ℓ) (Pt := Pt) (k + 1) (k + 1) ((k + 1) * 25000) v :=
    fun _ hv => ckaBucketVpInv.mono (Nat.le_succ _) (Nat.le_succ _) (by omega) hv
  have hCoreH := redCKAAuthDFPaperBucketProgGen_handle_sessOK
    (A := A) (Wd := Wd) (hw0 := hw0)
    idOf (B0 := B0) (L := q + 1) (B := B0) (Δcka := 1) (Δbucket := 4)
    (qep := qep_c + 1) (maxSkip := maxForwardJumps)
    (epCap := 2 * q + 4) (idxCap := k) (maxAccCap := B0) (used := 2 * k)
    tL par (Qquery := ckaDFQueryOK ℓ n) (HsOK := fun _ => True)
    (RrOK := ckaRrOK (2 * q + 4) B0 serB) (PsOK := ckaPsOK q)
    hFit (by omega) (by dsimp only [B0]; rw [hmf]; omega) hvpPostMono
    (fun _ _ _ m ct _ _ hm hct => ⟨hm, hct⟩)
    (fun x hx _ => hx)
    hSendHk
    (fun {Γ'} hE ctxE pE vpE {P0} hNo hPr => by
      let P' := fun ρ => P0 ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ
      have hh := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt)
        (A := A) (Wd := Wd) M hE (P := P') (Q := fun _ _ => True)
        hNo.1 (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1) (fun _ _ _ => trivial)
      have hp := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt)
        (A := A) (Wd := Wd) M pE (P := P') (Q := fun _ _ => True)
        hNo.2.2.1 (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2.2.1) (fun _ _ _ => trivial)
      have hvp := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt)
        (A := A) (Wd := Wd) M vpE (P := P')
        (Q := fun _ vp => ckaBucketVpInv k k (k * 25000) vp)
        hNo.2.2.2 (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2.2.2)
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.1)
      have hRev := ckaRevealC_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
        idOf B0 hw64 hPt hQCr hE ctxE pE vpE hh hp hvp
      exact sessOK_of_and_envFitsW (hRev.conseq (fun _ h => h)
        (fun _ _ _ ho => ⟨trivial, fun ps hps =>
          let ⟨vp, hvp0, hsh⟩ := ho.1 ps hps
          ⟨vp, ckaBucketVpInv.mono (by omega) (by omega) (Nat.mul_le_mul_right _ (by omega)) hvp0,
            hsh⟩⟩)
        le_rfl))
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => by
      let P' := fun ρ => P0 ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ
      have hD := deliverEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt)
        (A := A) (Wd := Wd)
        M (hooksCKABucketParPaperC B0 1 4 tL par) (q + 1) maxForwardJumps
        (bucketParPaperAuthCfgEC 4 tL par) hFit.fit2 hFit.fitL1
        (fits_mono (by omega) hFit.fitEpDelta)
        (fits_mono (by omega) hFit.fitMaxAccSkip)
        hRecvHk hRecvOps (P := P')
        (fun ρ hp => (hPr ρ hp.1 hp.2).1)
        esE xE (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ)
        hesNo hxNo
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1)
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
        (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial, (hPr ρ hp.1 hp.2).2.2.2.1⟩)
      exact sessOK_of_and_envFitsW (hD.conseq (fun _ h => h)
        (fun _ _ _ ho =>
          ⟨fun rr hrr => by
            rcases rr with ⟨⟩ | ⟨t', i', mOut⟩
            · trivial
            · exact ho.2.2.2.2.2 t' i' mOut hrr,
           ho.1.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ hv => hv), trivial⟩)
        le_rfl))
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => by
      let P' := fun ρ => P0 ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ
      have hI := injectEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt)
        (A := A) (Wd := Wd)
        M (hooksCKABucketParPaperC B0 1 4 tL par) (q + 1) (2 + 1) (qep_c + 1)
        (bucketParPaperAuthCfgEC 4 tL par) hFit.fit2 hFit.fitL1
        (fits_mono (by omega) hFit.fitEpDelta)
        (fits_mono (by omega) hFit.fitEpDelta)
        (fits_mono (by omega) hFit.fitQep1)
        hRecvHk hRecvOps hInjFull (P := P')
        (fun ρ hp => (hPr ρ hp.1 hp.2).1)
        esE xE (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ)
        hesNo hxNo
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1)
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
        (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial, (hPr ρ hp.1 hp.2).2.2.2.1⟩)
      exact sessOK_of_and_envFitsW (hI.conseq (fun _ h => h)
        (fun _ _ _ ho =>
          ⟨fun rr hrr => by
            rcases rr with ⟨⟩ | ⟨t', i', mOut⟩
            · trivial
            · exact ho.2.2.2.2.2 t' i' mOut hrr,
           ho.1.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ hv => hv), trivial⟩)
        le_rfl))
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => by
      let P' := fun ρ => P0 ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ
      have hDF := deliverForgeEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0)
        (enc := aEnc ℓ Pt) (A := A) (Wd := Wd)
        M (hooksCKABucketParPaperC B0 1 4 tL par) (q + 1) (2 + 1) (qep_c + 1)
        (bucketParPaperAuthCfgEC 4 tL par) hFit.fit2 hFit.fitL1
        (fits_mono (by omega) hFit.fitEpDelta)
        (fits_mono (by omega) hFit.fitEpDelta)
        (fits_mono (by omega) hFit.fitQep1)
        hRecvHk hRecvOps hInjFull (P := P')
        (fun ρ hp => (hPr ρ hp.1 hp.2).1)
        esE xE (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ)
        hesNo hxNo
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1)
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
        (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial,
          (hPr ρ hp.1 hp.2).2.2.2.1.1, (hPr ρ hp.1 hp.2).2.2.2.1.2⟩)
      exact sessOK_of_and_envFitsW (hDF.conseq (fun _ h => h)
        (fun _ _ _ ho =>
          ⟨fun rr hrr => by
            rcases rr with ⟨⟩ | ⟨t', i', mOut⟩
            · trivial
            · exact ho.2.2.2.2.2 t' i' mOut hrr,
           ho.1.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ hv => hv), trivial⟩)
        le_rfl))
    (P := fun ρ =>
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) k B0 (2 * k)
        (ckaBucketVpInv k k (k * 25000)) (ckaRecOK ℓ) (envHd ρ).1.1 ∧
      envHd (envTl ρ) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧
      envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (fun ρ ⟨hGs, hqEq, haux⟩ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩
      exact ⟨haux, hGs, trivial,
        Eq.mp (congrArg (ckaDFQueryOK ℓ n) hqEq.symm) (ckaDFQueryOK_of_outerDFQinOf tq htq)⟩)
  have hCoreH0 := hCoreH.conseq (fun _ h => h)
    (hQ_of_ansCap (w := w) (n := n)
      (G := fun y => GsOK (fSortCKA ℓ Pt) (2 * q + 4) (k + 1) B0 (2 * k + 2)
        (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000)) (ckaRecOK ℓ) y.2.1.1)
      hq32 hPt tq Prod.fst (fun r y => (r, y.2)) (fun _ => rfl)
      (fun _ _ hp => hp.2.1)
      (fun _ _ _ hp => hp.1) (fun _ _ _ hp => hp.1) (fun _ _ _ hp => hp.1)
      (fun _ _ _ hp => hp.1) (fun _ _ _ hp => hp.1) (fun _ _ _ hp => hp.1))
    le_rfl
  have hHandleLift := ckaDFHandle_liftReC C K Dh encPt encT decT lam hw0 idOf R
    (Pst := fun st1 => GsOK (fSortCKA ℓ Pt) (2 * q + 4) k B0 (2 * k)
      (ckaBucketVpInv k k (k * 25000)) (ckaRecOK ℓ) st1.1.1)
    (q := (fig8SmCodecDF ℓ Pt).qenc tq)
    (Qc := fun _ y =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
        (adaptRDFVal y.1 ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤
        sessFig8DFAnsCap ℓ q n tq ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (k + 1) B0 (2 * k + 2)
        (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000)) (ckaRecOK ℓ) y.2.1.1)
    (Qout := fun y =>
      y.2.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (k + 1) B0 (2 * k + 2)
        (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000)) (ckaRecOK ℓ) y.2.1.1.1 ∧
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits y.1).length ≤ sessFig8DFAnsCap ℓ q n tq)
    hCoreH0
    (fun _ _ _ _ ⟨hcap, hGs'⟩ => ⟨rfl, hGs', hcap⟩)
  refine (sessOK_with_valFitsW hHandleLift).conseq
    (fun _ ⟨hR, hqEq⟩ => ⟨hR.2.2, hR.2.1, hqEq⟩)
    (fun _ v _ ⟨⟨haux, hGs', hcapOut⟩, hvFit⟩ => by
      refine ⟨hcapOut, ⟨hvFit.2, haux, ?_⟩⟩
      rw [hqm, Nat.mul_add]
      exact hGs')
    ((ckaU_handle_budget_le hw64 hk).trans hxDS)

private theorem raw_B_cka_u_init_sessOK {ℓ w n q qep_c xDI : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (tL : Option ℕ) (par : Bool)
    (hxDI : ckaUXInit ≤ xDI)
    (hCkaOps : CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := A) (Wd := Wd)
      idOf ((q + 1) * (maxForwardJumps + 1)) ((q + 1) * (maxForwardJumps + 1))
      ckaSsInitPost ckaRsInitPost
      (ckaFsSendPre (sessSendByteCap ℓ) (sessSendByteCap ℓ)) (ckaFsSendPost (sessOpByteCap ℓ))
      (ckaFsRecvPre (sessQueryMaxF8 ℓ n / 9))
      (ckaFsRecvPost ((q + 1) * (maxForwardJumps + 1)) ((q + 1) * (maxForwardJumps + 1))
        (sessQueryMaxF8 ℓ n / 9))
      6360000 0 9500000 3200000 0 6350000 0 0
      (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ))
      (ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9)) 3250000 3100000)
    (hBv : Wd.s (.base .bv256) () ≤ 6)
    (hSplit : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam))
      (fun _ y => y = ((), (idOf .A, idOf .B))) 560000) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps tL par
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    let Reach : ℕ → R'.σ.denote → Prop := fun m st =>
      ValFitsW w (aEnc ℓ Pt) R'.σ st ∧
      st.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) B0 (2 * (q - m))
        (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st.1.1.1
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 R'.init)
      (fun _ v => Reach q v.2) xDI := by
  intro B0 R M R' Reach
  have hInitCore := redCKAAuthDFPaperBucketProgGen_init_sessOK (hw0 := hw0) (A := A) (Wd := Wd)
    (B0 := B0) (L := q + 1) (B := B0) (Δcka := 1) (Δbucket := 4)
    (qep := qep_c + 1) (maxSkip := maxForwardJumps) idOf tL par
    (initCKAEStateC_gsOK_sessOK (BsBv256 := 6) idOf B0 B0 (2 * q + 4) B0 hw64 ⟨true, tL, 0⟩
      hCkaOps hBv (fun _ h => h))
  have hInitLift := ckaDFCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt) idOf M.opMacro M.sampMacro M.queryMacro R
    (Pin := fun _ => True)
    (Qout := fun y => y.2.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) 0 B0 0 (ckaBucketVpInv 0 0 0) (ckaRecOK ℓ) y.2.1.1.1)
    hSplit
    (hInitCore.conseq (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h)
      (fun _ _ _ h => h) le_rfl)
    (fun _ h => ⟨rfl, h.1⟩)
  refine (sessOK_with_valFitsW hInitLift).conseq (fun _ h => h) ?_ ?_
  · intro _ y _ ⟨⟨haux, hgs⟩, hv⟩
    refine ⟨hv.2, haux, ?_⟩
    rw [Nat.sub_self]
    exact hgs
  · exact (show 560000 + (2 * 6 + (6360000 + 0) + (6 * (0 + 3100000 + 6350000) + 2 * 0 + 2 * 0)) ≤
      ckaUXInit by dsimp only [ckaUXInit]; norm_num).trans hxDI

private theorem primQueryBnd_cka_opCap_qPtEq_le {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w : ℕ}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0) A)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    (primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hw64 hw192 hfin hPt768).qPtEq ≤ 3250000 := by
  dsimp only [primQueryBnd_cka_opCap,
    OuterDFCkaSendWitness.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
  omega

private theorem raw_B_cka_u_idOuterDFTightExtra {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep_ref q qep_c : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hqep_c : qep_c ≤ q + 4)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1)) (par : Bool) :
    IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (ckaWireBij ℓ Pt)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxCka (fun _ => True)
      (redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam
        (qep_c + 1) q tL par) := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  let idOf := idsOf idA idB
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hmf : maxForwardJumps = 25000 := rfl
  have hbc := sessOpByteCap_eq ℓ
  have hQMax := outerDF_qMaxFit hWin hℓ hW
  have hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    cka_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
  let qc := ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
    ckaPrngAnsCap
  have hB0Fit : Fits w (B0 + maxForwardJumps) :=
    fits_const_le hw64 (by dsimp only [B0]; rw [hmf]; omega)
  have hBFit : Fits w B0 :=
    fits_const_le hw64 (by dsimp only [B0]; rw [hmf]; omega)
  have hHeadSend : FitsBytesHead w ℓ
      (max (sessOpByteCap ℓ + sessSendByteCap ℓ + sessSendByteCap ℓ) (sessOpByteCap ℓ)) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by
      dsimp only [sessSendByteCap]; rw [hbc]
      have : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      omega)
  have hHeadRecv : FitsBytesHead w ℓ (2 * (sessQueryMaxF8 ℓ n / 9) + 80) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by
      dsimp only [sessQueryMaxF8]
      have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
      have : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      omega)
  have hHeadEqE : FitsBytesHead w ℓ (2 * max (sessOpByteCap ℓ) (sessQueryMaxF8 ℓ n / 9)) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by
      dsimp only [sessQueryMaxF8]; rw [hbc]
      have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
      have : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      omega)
  have hHeadEqM : FitsBytesHead w ℓ (2 * max (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9 + 8)) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by
      dsimp only [sessQueryMaxF8, sessSendByteCap]
      have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
      have : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      omega)
  have hCkaOps := ckaOpCerts_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 hw64 hw192 hPt hfin idOf B0 B0
    (sessSendByteCap ℓ) (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9)
    hB0Fit hBFit hHeadSend hHeadRecv
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
    fun p => (hPt p).trans (by decide)
  have hPtEq := primQueryBnd_cka_opCap_qPtEq_le hw0 hw64 hw192 hfin hPt768
  have hQCh : ∀ x, (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q (.inr (.inr .chall)) x ≤ 750000 :=
    fun x => (ckaSessQueryCode_opCap_chal_le C K Dh encPt encT decT lam hw0 (sessOpAnsCap ℓ)
      .chall x).trans (by dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)
  have hQS : ∀ x, (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q (.inr (.inr .send)) x ≤ 750000 :=
    fun x => (ckaSessQueryCode_opCap_chal_le C K Dh encPt encT decT lam hw0 (sessOpAnsCap ℓ)
      .send x).trans (by dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)
  have hQSB : ∀ x, (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q (.inr (.inr .sendBad)) x ≤ 750000 :=
    fun x => (ckaSessQueryCode_opCap_chal_le C K Dh encPt encT decT lam hw0 (sessOpAnsCap ℓ)
      .sendBad x).trans (by dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)
  have hQR : ∀ x, (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q (.inr (.inr .receive)) x ≤ 750000 :=
    fun x => (ckaSessQueryCode_opCap_chal_le C K Dh encPt encT decT lam hw0 (sessOpAnsCap ℓ)
      .receive x).trans (by dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)
  have hQCr : ∀ x, (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q (.inr (.inr .corr)) x ≤ 800000 :=
    fun x => (ckaSessQueryCode_opCap_chal_le C K Dh encPt encT decT lam hw0 (sessOpAnsCap ℓ)
      .corr x).trans (by dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)
  have htL_le : ∀ l, tL = some l → l + 4 ≤ qep_c + 2 := fun l hl => by
    subst hl; exact admissibleLastLeakGuesses_some_add_le htL
  have htL4 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 4) := fun l hl => by
    have h := htL_le l hl
    exact ⟨fits_const_le hw64 (by omega), fits_const_le hw64 (by omega)⟩
  have hTH : Fits w (healEpoch tL + 1) := by
    cases hs : tL with
    | none => exact fits_const_le hw64 (by dsimp only [healEpoch]; norm_num)
    | some l =>
        have h := htL_le l hs
        exact fits_const_le hw64 (by dsimp only [healEpoch]; omega)
  have hActEq : redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT idOf lam (qep_c + 1) q tL par =
      compilePureAuxRed
        (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
        (redCKAAuthDFPaperBucketProgGen (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps tL par) := by
    unfold redCKAAuthDFPaperBucketAtomicProg compileCkaDFAtomic
    exact guardRed_pos hℓ _ _ _ _
  refine IdOuterDFTightExtra.of_eq hActEq
    (IdOuterDFTightExtra.of_sessOK_and_qDom hWin C K Dh encPt encT decT lam
      (ckaWireBij ℓ Pt) _ sessQueryMaxCka (fun _ => True) _
      (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (fun m st =>
        ValFitsW w (aEnc ℓ Pt) _ st ∧
        st.2 = (idOf .A, idOf .B) ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) B0 (2 * (q - m))
          (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st.1.1.1)
      (fun _ _ _ hR => hR.1)
      (valFitsW_qenc_of_sessFig8DFQPred hWin hQMax)
      (raw_B_cka_u_init_sessOK (n := n) (qep_c := qep_c) hw64 idOf tL par
        (ckaUXInit_le_outerDFXI ℓ q) hCkaOps le_rfl
        (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
          hw64 hw192 RAMMacros.none idOf hfin qc))
      (fun m tq hm htq =>
        raw_B_cka_u_handle_sessOK hw64 hℓ hq32 hPt idOf hqep_c tL htL4 hTH par
          (ckaUXStep_le_outerDFXS ℓ n q) hHeadEqE hHeadEqM hCkaOps
          (primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 hw64 hw192 hfin hPt768)
          le_rfl hPtEq hQCh hQS hQSB hQR hQCr m hm tq
          (sessFig8DFQPred_to_outerDFQinOf hWin htq))
      (wireQDom_cka_uncond hw0 _ _)
      (fun _ _ _ _ _ _ => wireQDom_cka_uncond hw0 _ _)
      (fun _ _ _ _ _ => wireQDom_cka_uncond hw0 _ _))

end CkaUTightExtra

/-- **`#57` (`dynBCkaU tL par`) general `DynOuterDFTightExtra` closer** matching
`DynOuterDFPhaseSpecs.hTightCkaU` and `BankedSessionSpecsS4DF2.dynB_cka_u_sessAdv1Spec`. -/
theorem dynBCkaU_tightExtra {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (par : Bool)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2)) :
    DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt encT decT lam
      (ckaWireBij ℓ Pt)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxCka (fun _ => True)
      (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par) := by
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtF
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkPt p).le.trans hkPt512
  refine DynSinglePair.to_dynOuterDFTightExtra hWin C K Dh encPt encT decT lam (ckaWireBij ℓ Pt) _
    sessQueryMaxCka (fun _ => True)
    (fun idA idB => dynSinglePair_B_cka_u C K idA idB Dh encPt encT decT lam qep q tL par)
    fun idA idB => ?_
  by_cases hq : qep ≤ q + 4
  · exact IdOuterDFTightExtra.of_eq
      (B_cka_u_clamped_le_eq C K idA idB Dh encPt encT decT lam hq tL par)
      (raw_B_cka_u_idOuterDFTightExtra hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam
        hq tL htL par)
  · by_cases hc : tL ∈ admissibleLastLeakGuesses 4 (((q + 4) + 1) + 1)
    · exact IdOuterDFTightExtra.of_eq
        (B_cka_u_clamped_gt_active_eq C K idA idB Dh encPt encT decT lam
          (Nat.lt_of_not_ge hq) tL hc par)
        (raw_B_cka_u_idOuterDFTightExtra hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT
          lam le_rfl tL hc par)
    · exact IdOuterDFTightExtra.of_eq
        (B_cka_u_clamped_gt_dummy_eq C K idA idB Dh encPt encT decT lam
          (Nat.lt_of_not_ge hq) tL hc par)
        (IdOuterDFTightExtra.of_dummyFig8SmDFRed hWin C K Dh encPt encT decT lam
          (ckaWireBij ℓ Pt) _ sessQueryMaxCka (fun _ => True))


/-! ## §3. `#53` (`dynChallSimDF_tightExtra`, Stateless Closer Requiring Only `RAMWordWindow w`) -/

section ChallSimDFTightExtra

private theorem fig8AdaptQDF_eval_eq_adaptQDFVal {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (q : (fig8SmCodecDF ℓ Pt).Q.denote) :
    (fig8AdaptQDF ℓ Pt C Dh encPt encT lam).eval (.cons q .nil) = adaptQDFVal q := by
  rcases q with _ | (_ | (_ | (_ | (_ | _)))) <;> rfl

private theorem fig8AdaptRDF_eval_eq_adaptRDFVal {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (r : (fig8SrcRDFT ℓ Pt).denote) (q : (fig8SmCodecDF ℓ Pt).Q.denote) :
    (fig8AdaptRDF ℓ Pt C Dh encPt encT lam).eval (.cons r (.cons q .nil)) = adaptRDFVal r q := by
  rcases q with _ | (_ | (_ | (_ | (_ | _)))) <;>
    rcases r with ((((_ | _) | _) | _) | _) | _ <;> rfl

private theorem encode_recvResult_clearMsg_le_local {M : Type} [BitCodec M]
    (t i : ℕ) (m? : Option M) :
    (BitCodec.encode (some (RecvResult.accepted t i (none : Option M)))).length ≤
      (BitCodec.encode (some (RecvResult.accepted t i m?))).length := by
  cases m? with
  | none => exact le_rfl
  | some _ => simp only [BitCodec.encode, List.length_cons, List.length_append, List.length_nil]; omega

private theorem sessSendMaxF8_le_queryMaxF8 (ℓ n : ℕ) : sessSendMaxF8 ℓ ≤ sessQueryMaxF8 ℓ n := by
  dsimp only [sessSendMaxF8, sessQueryMaxF8]; omega

section SmDFComb

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private structure SmDFOK (hw0 : 0 < w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} {t : Ty (smDFSrcSig ℓ Pt)}
    (c : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) Γ t)
    (P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop)
    (Post : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) →
      (mapTy (fSortSM ℓ Pt) t).denote → Prop) : Prop where
  raw : GsuppQDom
    (I := sessReI ℓ w Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0)
    (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)
      (sessFig8DFQPred ℓ n))
    P
    (liftReC (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
      (compilePureAuxComp (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) c))
    Post

private theorem SmDFOK.conseqPre {hw0 : 0 < w} {Γ : List (Ty (smDFSrcSig ℓ Pt))} {t : Ty (smDFSrcSig ℓ Pt)}
    {c : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) Γ t}
    {P P' : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Post : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) t).denote → Prop}
    (h : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam c P Post)
    (hP : ∀ ρ, P' ρ → P ρ) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam c P' Post :=
  ⟨fun ρ hp' => h.raw ρ (hP ρ hp')⟩

private theorem gsuppQDom_smDF_bind (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} {a b : Ty (smDFSrcSig ℓ Pt)}
    {c : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) Γ a}
    {k : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) (a :: Γ) b}
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (Qa : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) a).denote → Prop)
    {Qb : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) b).denote → Prop}
    (hc : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam c P Qa)
    (hk : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam k
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (fun ρ' y => Qb (envTl ρ') y)) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam (.bind c k) P Qb :=
  ⟨by dsimp only [compilePureAuxComp]; rw [liftReC_bind]; exact GsuppQDom.bind hc.raw hk.raw⟩

private theorem gsuppQDom_smDF_ret_noOp (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} {t : Ty (smDFSrcSig ℓ Pt)}
    {e : Expr (fig8SmOpsShallow ℓ Pt) Γ t} (he : ExprOps (fun _ => False) e)
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Post : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) t).denote → Prop}
    (hPost : ∀ ρ, P ρ →
      Post ρ ((compilePureAuxExpr (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) e).eval ρ)) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam (.ret e) P Post :=
  ⟨by
    let M := smDFPureAuxBundle ℓ Pt C Dh encPt encT lam
    dsimp only [compilePureAuxComp]
    rw [liftReC_ret_of_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      hw0 (compilePureAuxExpr M e)
      (liftQFree_of_exprOps_false C K Dh encPt encT decT lam _ (exprOps_compilePureAuxExpr_false M e he))]
    exact GsuppQDom.ret _ fun ρ hp => by rw [liftReX_eval]; exact hPost ρ hp⟩

private theorem gsuppQDom_smDF_ret_pair_fst (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} {a b : Ty (smDFSrcSig ℓ Pt)}
    {e₁ : Expr (fig8SmOpsShallow ℓ Pt) Γ a} {e₂ : Expr (fig8SmOpsShallow ℓ Pt) Γ b}
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Post : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) →
      ((mapTy (fSortSM ℓ Pt) a).denote × (mapTy (fSortSM ℓ Pt) b).denote) → Prop}
    (he₁ : LiftQFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) e₁))
    (hPost : ∀ ρ y₂, P ρ →
      Post ρ (((compilePureAuxExpr (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) e₁).eval ρ), y₂)) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam (.ret (.pair e₁ e₂)) P Post :=
  ⟨fun ρ hp => by
    let M := smDFPureAuxBundle ℓ Pt C Dh encPt encT lam
    dsimp only [compilePureAuxComp, compilePureAuxExpr]
    obtain ⟨hqd, hgs⟩ := (GsuppQDom.liftRe_ret_pair_fst (n_out := sessQueryMaxF8 ℓ n)
      (fig8SmDFWireBij ℓ Pt) hw0 _ _ (Post := fun ρ₀ y₁ => ∀ y₂, Post ρ₀ (y₁, y₂))
      (compilePureAuxExpr M e₁) (compilePureAuxExpr M e₂) he₁ (fun ρ₀ hp₀ y₂ => hPost ρ₀ y₂ hp₀)) ρ hp
    exact ⟨hqd, fun y hy => hgs y hy y.2⟩⟩

private theorem gsuppQDom_smDF_caseSum_var (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} {a b t : Ty (smDFSrcSig ℓ Pt)} {v : Var Γ (.sum a b)}
    {l : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) (a :: Γ) t}
    {r : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) (b :: Γ) t}
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (Qa : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) a).denote → Prop)
    (Qb : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) b).denote → Prop)
    {Post : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) t).denote → Prop}
    (he : ∀ ρ, P ρ →
      (∀ x, ρ.get (mapVarAux (fSortSM ℓ Pt) (.prod IdKey IdKey) v) = Sum.inl x → Qa ρ x) ∧
      (∀ y, ρ.get (mapVarAux (fSortSM ℓ Pt) (.prod IdKey IdKey) v) = Sum.inr y → Qb ρ y))
    (hl : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam l
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (fun ρ' z => Post (envTl ρ') z))
    (hr : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam r
      (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (fun ρ' z => Post (envTl ρ') z)) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam (.caseSum (.var v) l r) P Post :=
  ⟨by
    dsimp only [compilePureAuxComp, compilePureAuxExpr]
    rw [liftReC_caseSum_of_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) hw0 (.var (mapVarAux (fSortSM ℓ Pt) (.prod IdKey IdKey) v)) _ _ rfl]
    exact GsuppQDom.caseSum
      (hl.raw.conseq (fun ρ' ⟨hp, h⟩ => ⟨hp, (he _ hp).1 _ h⟩) (fun _ _ _ h => h))
      (hr.raw.conseq (fun ρ' ⟨hp, h⟩ => ⟨hp, (he _ hp).2 _ h⟩) (fun _ _ _ h => h))⟩

private theorem gsuppQDom_smDF_caseOpt_var (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} {a t : Ty (smDFSrcSig ℓ Pt)} {v : Var Γ (.opt a)}
    {noneBranch : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) Γ t}
    {someBranch : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) (a :: Γ) t}
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (Qa : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) a).denote → Prop)
    {Post : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) t).denote → Prop}
    (he : ∀ ρ x, P ρ → ρ.get (mapVarAux (fSortSM ℓ Pt) (.prod IdKey IdKey) v) = some x → Qa ρ x)
    (hNone : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam noneBranch
      (fun ρ => P ρ ∧ ρ.get (mapVarAux (fSortSM ℓ Pt) (.prod IdKey IdKey) v) = none) Post)
    (hSome : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam someBranch
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (fun ρ' z => Post (envTl ρ') z)) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam
      (.caseOpt (.var v) noneBranch someBranch) P Post :=
  ⟨by
    dsimp only [compilePureAuxComp, compilePureAuxExpr]
    rw [liftReC_caseOpt_of_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) hw0 (.var (mapVarAux (fSortSM ℓ Pt) (.prod IdKey IdKey) v)) _ _ rfl]
    exact GsuppQDom.caseOpt he hNone.raw
      (hSome.raw.conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h))⟩

private theorem gsuppQDom_smDF_caseOpt_triv (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} {a t : Ty (smDFSrcSig ℓ Pt)}
    {e : Expr (fig8SmOpsShallow ℓ Pt) Γ (.opt a)}
    {noneBranch : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) Γ t}
    {someBranch : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) (a :: Γ) t}
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Post : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) t).denote → Prop}
    (hNone : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam noneBranch P Post)
    (hSome : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam someBranch
      (fun ρ' => P (envTl ρ')) (fun ρ' z => Post (envTl ρ') z)) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam
      (.caseOpt e noneBranch someBranch) P Post :=
  ⟨GsuppQDom.liftRe_caseOpt_triv (fig8SmDFWireBij ℓ Pt) hw0 _ _ _ _ _ hNone.raw hSome.raw⟩

private theorem gsuppQDom_smDF_ite_triv (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} {t : Ty (smDFSrcSig ℓ Pt)}
    {b : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool}
    {c d : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt) Γ t}
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Post : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) t).denote → Prop}
    (hc : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam c P Post)
    (hd : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam d P Post) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam (.ite b c d) P Post :=
  ⟨GsuppQDom.liftRe_ite_triv (fig8SmDFWireBij ℓ Pt) hw0 _ _ _ _ _ hc.raw hd.raw⟩

private theorem gsuppQDom_smDF_query_raw (hw0 : 0 < w)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (g : SMTagDF)
    (e' : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ' ((fig8SmIfaceDF ℓ Pt).dom g))
    (he : LiftQFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam e')
    {P : Env Γ' → Prop} {Post : Env Γ' → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop}
    (hq : ∀ ρ, P ρ →
      (BitCodec.encode (fig8DFToQ ℓ Pt g (e'.eval ρ))).length ≤ sessQueryMaxF8 ℓ n ∧
      sessFig8DFQPred ℓ n (fig8DFToQ ℓ Pt g (e'.eval ρ)))
    (ha : ∀ ρ (y : ((fig8SmIfaceDF ℓ Pt).cod g).denote), P ρ →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w (fig8DFAnsCap ℓ q n g) fig8CapNat (.inr (.inr g)) (e'.eval ρ) y →
      Post ρ y) :
    GsuppQDom
      (I := sessReI ℓ w Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0)
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)
        (sessFig8DFQPred ℓ n))
      P
      (liftReC (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (.bind (.ret e')
          (Comp.query (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) g (.var .zero))))
      Post := by
  rw [liftReC_bind,
    liftReC_ret_of_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 _ he,
    liftReC_query_of_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 g (.var .zero) rfl]
  refine GsuppQDom.bind (Qa := fun ρ x => x = e'.eval ρ)
    (GsuppQDom.ret _ fun ρ _ => by rw [liftReX_eval]) ?_
  refine GsuppQDom.query
    (I := sessReI ℓ w Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0)
    (.inr (.inr g)) (.var .zero)
    (fun ρ' ⟨hp, hx⟩ => by
      rcases ρ' with _ | ⟨x0, ρ⟩
      have hx' : (x0 : ((fig8SmIfaceDF ℓ Pt).dom g).denote) = e'.eval ρ := hx
      change (BitCodec.encode (fig8DFToQ ℓ Pt g x0)).length ≤ sessQueryMaxF8 ℓ n ∧
        sessFig8DFQPred ℓ n (fig8DFToQ ℓ Pt g x0)
      rw [hx']; exact hq ρ hp)
    (fun ρ' y ⟨hp, hx⟩ hAns => by
      rcases ρ' with _ | ⟨x0, ρ⟩
      have hx' : (x0 : ((fig8SmIfaceDF ℓ Pt).dom g).denote) = e'.eval ρ := hx
      have hAns' : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (fig8DFAnsCap ℓ q n g) fig8CapNat (.inr (.inr g)) x0 y := hAns
      rw [hx'] at hAns'; exact ha ρ y hp hAns')

private theorem gsuppQDom_simTransmit {Δ qep : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} (vs : Var Γ mirrorTy)
    (va : Var Γ (.prod .bool (.prod (.base .msg) (.opt (.base .coins)))))
    (p : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256))
    (hfit : fig8DFQueryFit (Pt := Pt) ℓ n (.inl (.inl (.inl (.inl (.inl (p, m, r))))))) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam
      (simTransmitC'DFPaper Δ qep (.var vs) (.var va))
      (fun ρ => ρ.get (mapVarAux (fSortSM ℓ Pt) (.prod IdKey IdKey) va) =
        (partyToBool p, ((lpubV m.1, m.2), r)))
      (fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl y.1)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
  have hNoneCap : ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl none)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    rw [fig8SmRTSer_bits_inl_none, List.length_singleton]; omega
  dsimp only [simTransmitC'DFPaper]
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ x => x.2 = (partyToBool p, ((lpubV m.1, m.2), r))
  · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) fun _ hp => hp
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ optC =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl optC)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · refine ⟨gsuppQDom_smDF_query_raw hw0 .tr _ rfl ?_
      fun _ _ _ hAns => by rw [fig8SmRTSer_bits_arm0]; exact hAns.1⟩
    rintro (_ | ⟨x0, _⟩) ⟨_, hx⟩; rcases m with ⟨pub, plain⟩
    have hx' : x0.2 = (partyToBool p, ((lpubV pub, plain), r)) := hx
    change (BitCodec.encode (fig8DFToQ ℓ Pt .tr (x0.2.1, (x0.2.2.1, none)))).length ≤ sessQueryMaxF8 ℓ n ∧
      sessFig8DFQPred ℓ n (fig8DFToQ ℓ Pt .tr (x0.2.1, (x0.2.2.1, none)))
    rw [hx']; dsimp only [fig8DFToQ]; rw [boolToParty_partyToBool, lpubOfV_lpubV]
    have hstrip := encode_tr_strip_le (Pt := Pt) p (pub, plain) r
    rw [encode_sum_inr_len] at hstrip
    have hlen : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (p, (pub, plain), (none : Option (BitVec 256))))))) : (Fig8DFG Pt ℓ).Domain)).length ≤ sessSendMaxF8 ℓ := by
      dsimp only [fig8DFQueryFit] at hfit; omega
    exact ⟨hlen.trans (sessSendMaxF8_le_queryMaxF8 ℓ n), hlen, trivial⟩
  refine gsuppQDom_smDF_caseOpt_var hw0 ?_ ?_ ?_ ?_
  · exact fun _ ct => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some ct))).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · rintro (_ | ⟨_, _⟩) ct ⟨_, hcap⟩ rfl; exact hcap
  · exact gsuppQDom_smDF_ret_pair_fst hw0 rfl fun _ _ _ => hNoneCap
  · exact gsuppQDom_smDF_caseOpt_triv hw0
      (gsuppQDom_smDF_ret_pair_fst hw0 rfl (by rintro (_ | ⟨_, _⟩) _ ⟨_, hcap⟩; exact hcap))
      (gsuppQDom_smDF_ret_pair_fst hw0 rfl (by rintro (_ | ⟨_, _ | ⟨_, _⟩⟩) _ ⟨_, hcap⟩; exact hcap))

private theorem gsuppQDom_simChall {Δ qep : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} (vs : Var Γ mirrorTy)
    (va : Var Γ (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins))))))
    (p : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256))
    (hfit : fig8DFQueryFit (Pt := Pt) ℓ n (.inl (.inl (.inl (.inl (.inr (p, m₀, m₁, r))))))) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam
      (simChallC'DFPaper Δ qep (.var vs) (.var va))
      (fun ρ => ρ.get (mapVarAux (fSortSM ℓ Pt) (.prod IdKey IdKey) va) =
        (partyToBool p, ((lpubV m₀.1, m₀.2), ((lpubV m₁.1, m₁.2), r))))
      (fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl y.1)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
  have hNoneCap : ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl none)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    rw [fig8SmRTSer_bits_inl_none, List.length_singleton]; omega
  dsimp only [simChallC'DFPaper]
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ x => x.2 = (partyToBool p, ((lpubV m₀.1, m₀.2), ((lpubV m₁.1, m₁.2), r)))
  · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) fun _ hp => hp
  refine gsuppQDom_smDF_caseOpt_triv hw0 (gsuppQDom_smDF_ret_pair_fst hw0 rfl fun _ _ _ => hNoneCap) ?_
  refine gsuppQDom_smDF_ite_triv hw0 (gsuppQDom_smDF_ret_pair_fst hw0 rfl fun _ _ _ => hNoneCap) ?_
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ optC =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl optC)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · refine ⟨gsuppQDom_smDF_query_raw hw0 .tr _ rfl ?_
      fun _ _ _ hAns => by rw [fig8SmRTSer_bits_arm0]; exact hAns.1⟩
    rintro (_ | ⟨_, _ | ⟨x0, _⟩⟩) ⟨_, hx⟩; rcases m₀ with ⟨pub0, plain0⟩; rcases m₁ with ⟨pub1, plain1⟩
    have hx' : x0.2 = (partyToBool p, ((lpubV pub0, plain0), ((lpubV pub1, plain1), r))) := hx
    let bBit : Bool := x0.1.2.1
    change (BitCodec.encode (fig8DFToQ ℓ Pt .tr
        (x0.2.1, ((if bBit then x0.2.2.2.1 else x0.2.2.1), none)))).length ≤ sessQueryMaxF8 ℓ n ∧
      sessFig8DFQPred ℓ n (fig8DFToQ ℓ Pt .tr (x0.2.1, ((if bBit then x0.2.2.2.1 else x0.2.2.1), none)))
    rw [hx']
    have hstrip := encode_ch_to_tr_strip_le (Pt := Pt) bBit p (pub0, plain0) (pub1, plain1) r
    rw [encode_sum_inr_len] at hstrip
    have htoQ : fig8DFToQ ℓ Pt .tr
        (partyToBool p, ((if bBit then (lpubV pub1, plain1) else (lpubV pub0, plain0)), none)) =
        .inl (.inl (.inl (.inl (.inl (p, (if bBit then (pub1, plain1) else (pub0, plain0)), none))))) := by
      cases bBit <;> (simp only [↓reduceIte, Bool.false_eq_true, fig8DFToQ]; rw [boolToParty_partyToBool, lpubOfV_lpubV])
    rw [htoQ]
    have hlen : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (p, (if bBit then (pub1, plain1) else (pub0, plain0)), (none : Option (BitVec 256))))))) :
        (Fig8DFG Pt ℓ).Domain)).length ≤ sessSendMaxF8 ℓ := by
      dsimp only [fig8DFQueryFit] at hfit; omega
    exact ⟨hlen.trans (sessSendMaxF8_le_queryMaxF8 ℓ n), hlen, trivial⟩
  refine gsuppQDom_smDF_caseOpt_var hw0 ?_ ?_ ?_ ?_
  · exact fun _ ct => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some ct))).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · rintro (_ | ⟨_, _⟩) ct ⟨_, hcap⟩ rfl; exact hcap
  · exact gsuppQDom_smDF_ret_pair_fst hw0 rfl fun _ _ _ => hNoneCap
  · exact gsuppQDom_smDF_ret_pair_fst hw0 rfl (by rintro (_ | ⟨_, _⟩) _ ⟨_, hcap⟩; exact hcap)

private theorem gsuppQDom_simDeliver {K_f : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} (vs : Var Γ mirrorTy)
    (va : Var Γ (.prod .bool (.base .ct))) (p : Party) (c : Fig8C Pt)
    (htq : sessFig8DFQPred ℓ n (.inl (.inl (.inl (.inr (p, c)))))) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam
      (simDeliverCDF K_f (.var vs) (.var va))
      (fun ρ => ρ.get (mapVarAux (fSortSM ℓ Pt) (.prod IdKey IdKey) va) = (partyToBool p, fig8CtV c))
      (fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y.1))).length ≤
        2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
  have hNoneCap : ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl none))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by rw [fig8SmRTSer_bits_arm1]; change 1 ≤ _; omega
  dsimp only [simDeliverCDF]
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ x => x.2 = (partyToBool p, fig8CtV c)
  · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) fun _ hp => hp
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ optRr =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl optRr))).length ≤
        2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · exact ⟨gsuppQDom_smDF_query_raw hw0 .dl _ rfl
      (by rintro (_ | ⟨x0, _⟩) ⟨_, hx⟩
          have hx' : x0.2 = (partyToBool p, fig8CtV c) := hx
          change (BitCodec.encode (fig8DFToQ ℓ Pt .dl x0.2)).length ≤ sessQueryMaxF8 ℓ n ∧
            sessFig8DFQPred ℓ n (fig8DFToQ ℓ Pt .dl x0.2)
          rw [hx']; dsimp only [fig8DFToQ]; rw [boolToParty_partyToBool, fig8CtOfV_fig8CtV]
          exact ⟨htq.1, htq⟩)
      fun _ _ _ hAns => by rw [fig8SmRTSer_bits_arm1]; exact hAns.1⟩
  refine gsuppQDom_smDF_caseOpt_var hw0 ?_ ?_ ?_ ?_
  · exact fun _ rr => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · rintro (_ | ⟨_, _⟩) rr ⟨_, hcap⟩ rfl; exact hcap
  · exact gsuppQDom_smDF_ret_pair_fst hw0 rfl fun _ _ _ => hNoneCap
  refine gsuppQDom_smDF_caseSum_var hw0 ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => True
  · exact fun _ tim => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr tim))))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · rintro (_ | ⟨_, _⟩) ⟨_, hcap⟩; exact ⟨fun _ _ => trivial, fun _ hEq => by subst hEq; exact hcap⟩
  · exact gsuppQDom_smDF_ret_pair_fst hw0 rfl fun _ _ _ => ansCap_arm1_rejected w n
  refine gsuppQDom_smDF_caseOpt_triv hw0
    (gsuppQDom_smDF_ret_pair_fst hw0 rfl (by rintro (_ | ⟨_, _⟩) _ ⟨_, hcap⟩; exact hcap)) ?_
  refine gsuppQDom_smDF_ret_pair_fst hw0 rfl fun ρ5 _ ⟨_, hcap⟩ => ?_
  let cond := (compilePureAuxExpr (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
    (mChallContainsE K_f (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
      (recPos (.var .zero)))).eval ρ5
  change ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
      (.inr (.inl (some (.inr ((ρ5.get (.succ .zero)).1,
        (ρ5.get (.succ .zero)).2.1, if cond then none else (ρ5.get (.succ .zero)).2.2)))))).length ≤
    2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  rcases ρ5 with _ | ⟨_, _ | ⟨⟨t', i', m?⟩, _⟩⟩; dsimp only at hcap ⊢
  cases cond
  · exact hcap
  · rw [fig8SmRTSer_bits_arm1] at hcap ⊢; exact (encode_recvResult_clearMsg_le_local t' i' _).trans hcap

private theorem gsuppQDom_simInject {K_f : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} (vs : Var Γ mirrorTy)
    (va : Var Γ (.prod .bool (.base .ct))) (p : Party) (c : Fig8C Pt)
    (htq : sessFig8DFQPred ℓ n (.inl (.inl (.inr (p, c))))) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam
      (simInjectCDF K_f (.var vs) (.var va))
      (fun ρ => ρ.get (mapVarAux (fSortSM ℓ Pt) (.prod IdKey IdKey) va) = (partyToBool p, fig8CtV c))
      (fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y.1))).length ≤
        2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
  have hNoneCap : ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl none))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by rw [fig8SmRTSer_bits_arm1]; change 1 ≤ _; omega
  dsimp only [simInjectCDF]
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ x => x.2 = (partyToBool p, fig8CtV c)
  · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) fun _ hp => hp
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ optRr =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl optRr))).length ≤
        2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · exact ⟨gsuppQDom_smDF_query_raw hw0 .ij _ rfl
      (by rintro (_ | ⟨x0, _⟩) ⟨_, hx⟩
          have hx' : x0.2 = (partyToBool p, fig8CtV c) := hx
          change (BitCodec.encode (fig8DFToQ ℓ Pt .ij x0.2)).length ≤ sessQueryMaxF8 ℓ n ∧
            sessFig8DFQPred ℓ n (fig8DFToQ ℓ Pt .ij x0.2)
          rw [hx']; dsimp only [fig8DFToQ]; rw [boolToParty_partyToBool, fig8CtOfV_fig8CtV]
          exact ⟨htq.1, htq⟩)
      fun _ _ _ hAns => by rw [fig8SmRTSer_bits_arm1]; exact hAns.1⟩
  refine gsuppQDom_smDF_caseOpt_var hw0 ?_ ?_ ?_ ?_
  · exact fun _ rr => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · rintro (_ | ⟨_, _⟩) rr ⟨_, hcap⟩ rfl; exact hcap
  · exact gsuppQDom_smDF_ret_pair_fst hw0 rfl fun _ _ _ => hNoneCap
  refine gsuppQDom_smDF_caseSum_var hw0 ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => True
  · exact fun _ tim => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr tim))))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · rintro (_ | ⟨_, _⟩) ⟨_, hcap⟩; exact ⟨fun _ _ => trivial, fun _ hEq => by subst hEq; exact hcap⟩
  · exact gsuppQDom_smDF_ret_pair_fst hw0 rfl fun _ _ _ => ansCap_arm1_rejected w n
  · exact gsuppQDom_smDF_ret_pair_fst hw0 rfl (by rintro (_ | ⟨_, _⟩) _ ⟨_, hcap⟩; exact hcap)

private theorem gsuppQDom_simCorr {K_f : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} (vs : Var Γ mirrorTy) (va : Var Γ .bool) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam
      (simCorrCDFPaper K_f (.var vs) (.var va)) (fun _ => True)
      (fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr y.1))).length ≤ 2 ^ 28 * (q + 2)) := by
  have hNoneCap : ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr none))).length ≤
      2 ^ 28 * (q + 2) := by rw [fig8SmRTSer_bits_arm2]; change 1 ≤ _; omega
  dsimp only [simCorrCDFPaper]
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ _ => True
  · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) fun _ _ => trivial
  refine gsuppQDom_smDF_ite_triv hw0 (gsuppQDom_smDF_ret_pair_fst hw0 rfl fun _ _ _ => hNoneCap) ?_
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ res =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr res))).length ≤ 2 ^ 28 * (q + 2)
  · exact ⟨gsuppQDom_smDF_query_raw hw0 .cr _ rfl
      (fun ρ' _ => by
        let pOut := boolToParty ((envHd ρ').2)
        have hpLen : (BitCodec.encode pOut).length = 1 := by rcases pOut with _ | _ <;> rfl
        have hcrLen : (BitCodec.encode (Sum.inl (Sum.inr pOut) : (Fig8DFG Pt ℓ).Domain)).length ≤
            sessQueryMaxF8 ℓ n := by
          rw [encode_sum_inl_len, encode_sum_inr_len, hpLen]; dsimp only [sessQueryMaxF8]; omega
        exact ⟨hcrLen, hcrLen, trivial⟩)
      fun _ _ _ hAns => by rw [fig8SmRTSer_bits_arm2]; exact hAns.1⟩
  · exact gsuppQDom_smDF_ite_triv hw0
      (gsuppQDom_smDF_ret_pair_fst hw0 rfl (by rintro (_ | ⟨_, _⟩) _ ⟨_, hcap⟩; exact hcap))
      (gsuppQDom_smDF_ret_pair_fst hw0 rfl (by rintro (_ | ⟨_, _⟩) _ ⟨_, hcap⟩; exact hcap))

private theorem gsuppQDom_simDeliverForge {K_f : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} (vs : Var Γ mirrorTy)
    (va : Var Γ (.prod .bool (.prod (.base .ct) (.base .ct))))
    (p : Party) (c₁ c₂ : Fig8C Pt) (htq : sessFig8DFQPred ℓ n (.inr (p, c₁, c₂))) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam
      (simDeliverForgeCDF K_f (.var vs) (.var va))
      (fun ρ => ρ.get (mapVarAux (fSortSM ℓ Pt) (.prod IdKey IdKey) va) =
        (partyToBool p, (fig8CtV c₁, fig8CtV c₂)))
      (fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y.1))).length ≤
        2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
  have hNoneCap : ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl none))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by rw [fig8SmRTSer_bits_arm1]; change 1 ≤ _; omega
  dsimp only [simDeliverForgeCDF]
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ x => x.2 = (partyToBool p, (fig8CtV c₁, fig8CtV c₂))
  · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) fun _ hp => hp
  refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
  · exact fun _ optRr =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl optRr))).length ≤
        2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · exact ⟨gsuppQDom_smDF_query_raw hw0 .df _ rfl
      (by rintro (_ | ⟨x0, _⟩) ⟨_, hx⟩
          have hx' : x0.2 = (partyToBool p, (fig8CtV c₁, fig8CtV c₂)) := hx
          change (BitCodec.encode (fig8DFToQ ℓ Pt .df x0.2)).length ≤ sessQueryMaxF8 ℓ n ∧
            sessFig8DFQPred ℓ n (fig8DFToQ ℓ Pt .df x0.2)
          rw [hx']; dsimp only [fig8DFToQ]
          rw [boolToParty_partyToBool, fig8CtOfV_fig8CtV, fig8CtOfV_fig8CtV]
          exact ⟨htq.1, htq⟩)
      fun _ _ _ hAns => by rw [fig8SmRTSer_bits_arm1]; exact hAns.1⟩
  refine gsuppQDom_smDF_caseOpt_var hw0 ?_ ?_ ?_ ?_
  · exact fun _ rr => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · rintro (_ | ⟨_, _⟩) rr ⟨_, hcap⟩ rfl; exact hcap
  · exact gsuppQDom_smDF_ret_pair_fst hw0 rfl fun _ _ _ => hNoneCap
  refine gsuppQDom_smDF_caseSum_var hw0 ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => True
  · exact fun _ tim => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr tim))))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  · rintro (_ | ⟨_, _⟩) ⟨_, hcap⟩; exact ⟨fun _ _ => trivial, fun _ hEq => by subst hEq; exact hcap⟩
  · exact gsuppQDom_smDF_ret_pair_fst hw0 rfl fun _ _ _ => ansCap_arm1_rejected w n
  · exact gsuppQDom_smDF_ret_pair_fst hw0 rfl (by rintro (_ | ⟨_, _⟩) _ ⟨_, hcap⟩; exact hcap)

private theorem gsuppQDom_simHandleC'DFPaper {qep' : ℕ} (hw0 : 0 < w)
    (tq : (Fig8DFG Pt ℓ).Domain) (htq : sessFig8DFQPred ℓ n tq) :
    SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam
      (simHandleC'DFPaper q 3 qep')
      (fun ρ => envHd (envTl ρ) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
      (fun _ (y : (fig8SrcRDFT ℓ Pt).denote × _) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
          (adaptRDFVal y.1 ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤ sessFig8DFAnsCap ℓ q n tq) := by
  dsimp only [simHandleC'DFPaper]
  refine gsuppQDom_smDF_caseSum_var hw0 ?_ ?_ ?_ ?_ ?_
  · exact fun _ x5 => adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) = Sum.inl x5
  · exact fun _ xDf => adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) = Sum.inr xDf
  · rintro (_ | ⟨_, _ | ⟨_, _⟩⟩) hp; exact ⟨fun _ hx => hp.symm.trans hx, fun _ hy => hp.symm.trans hy⟩
  · refine gsuppQDom_smDF_caseSum_var hw0 ?_ ?_ ?_ ?_ ?_
    · exact fun _ x4 => adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) = Sum.inl (Sum.inl x4)
    · exact fun _ xCr => adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) = Sum.inl (Sum.inr xCr)
    · rintro (_ | ⟨_, _⟩) ⟨_, h5⟩
      exact ⟨fun _ hx => h5.trans (congrArg Sum.inl hx), fun _ hy => h5.trans (congrArg Sum.inl hy)⟩
    · refine gsuppQDom_smDF_caseSum_var hw0 ?_ ?_ ?_ ?_ ?_
      · exact fun _ x3 => adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) = Sum.inl (Sum.inl (Sum.inl x3))
      · exact fun _ xIj => adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) = Sum.inl (Sum.inl (Sum.inr xIj))
      · rintro (_ | ⟨_, _⟩) ⟨_, h4⟩
        exact ⟨fun _ hx => h4.trans (congrArg (Sum.inl ∘ Sum.inl) hx),
          fun _ hy => h4.trans (congrArg (Sum.inl ∘ Sum.inl) hy)⟩
      · refine gsuppQDom_smDF_caseSum_var hw0 ?_ ?_ ?_ ?_ ?_
        · exact fun _ x2 => adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) = Sum.inl (Sum.inl (Sum.inl (Sum.inl x2)))
        · exact fun _ xDl => adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) = Sum.inl (Sum.inl (Sum.inl (Sum.inr xDl)))
        · rintro (_ | ⟨_, _⟩) ⟨_, h3⟩
          exact ⟨fun _ hx => h3.trans (congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl) hx),
            fun _ hy => h3.trans (congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl) hy)⟩
        · refine gsuppQDom_smDF_caseSum_var hw0 ?_ ?_ ?_ ?_ ?_
          · exact fun _ xTr => adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) =
              Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl xTr))))
          · exact fun _ xCh => adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) =
              Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr xCh))))
          · rintro (_ | ⟨_, _⟩) ⟨_, h2⟩
            exact ⟨fun _ hx => h2.trans (congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) hx),
              fun _ hy => h2.trans (congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) hy)⟩
          · rcases tq with (((((⟨p, ⟨pub, m⟩, r⟩ | _) | _) | _) | _) | _)
            · refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
              · exact fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl y.1)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16
              · refine (gsuppQDom_simTransmit (Δ := 3) (qep := qep') hw0
                  (.succ (.succ (.succ (.succ (.succ .zero))))) .zero p (pub, m) r htq.1).conseqPre ?_
                rintro (_ | ⟨_, _⟩) ⟨_, hEq⟩
                have h0 : adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inl (p, (pub, m), r))))))) =
                    .inl (.inl (.inl (.inl (.inl (partyToBool p, ((lpubV pub, m), r)))))) := by cases r <;> rfl
                rw [h0] at hEq; injection hEq with h1; injection h1 with h2; injection h2 with h3
                injection h3 with h4; injection h4 with h5; exact h5.symm
              · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) (by rintro (_ | ⟨_, _⟩) ⟨_, hcap⟩; cases r <;> exact hcap)
            all_goals exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
          · rcases tq with (((((_ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | _) | _) | _) | _)
            · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
            · refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
              · exact fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl y.1)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16
              · refine (gsuppQDom_simChall (Δ := 3) (qep := qep') hw0
                  (.succ (.succ (.succ (.succ (.succ .zero))))) .zero
                  p (pub0, m0) (pub1, m1) r htq.1).conseqPre ?_
                rintro (_ | ⟨_, _⟩) ⟨_, hEq⟩
                have h0 : adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc
                    (.inl (.inl (.inl (.inl (.inr (p, (pub0, m0), (pub1, m1), r))))))) =
                    .inl (.inl (.inl (.inl (.inr (partyToBool p, ((lpubV pub0, m0), ((lpubV pub1, m1), r))))))) := by
                  cases r <;> rfl
                rw [h0] at hEq; injection hEq with h1; injection h1 with h2; injection h2 with h3
                injection h3 with h4; injection h4 with h5; exact h5.symm
              · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) (by rintro (_ | ⟨_, _⟩) ⟨_, hcap⟩; cases r <;> exact hcap)
            all_goals exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
        · rcases tq with (((((_ | _) | ⟨p, c⟩) | _) | _) | _)
          · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
          · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
          · refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
            · exact fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y.1))).length ≤
                2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
            · exact (gsuppQDom_simDeliver (K_f := q) hw0 (.succ (.succ (.succ (.succ .zero)))) .zero p c htq).conseqPre
                (by rintro (_ | ⟨_, _⟩) ⟨_, hEq⟩; injection hEq with h1; injection h1 with h2
                    injection h2 with h3; injection h3 with h4; exact h4.symm)
            · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) (by rintro (_ | ⟨_, _⟩) ⟨_, hcap⟩; exact hcap)
          all_goals exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
      · rcases tq with (((((_ | _) | _) | ⟨p, c⟩) | _) | _)
        · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
        · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
        · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
        · refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
          · exact fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y.1))).length ≤
              2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
          · exact (gsuppQDom_simInject (K_f := q) hw0 (.succ (.succ (.succ .zero))) .zero p c htq).conseqPre
              (by rintro (_ | ⟨_, _⟩) ⟨_, hEq⟩; injection hEq with h1; injection h1 with h2
                  injection h2 with h3; exact h3.symm)
          · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) (by rintro (_ | ⟨_, _⟩) ⟨_, hcap⟩; exact hcap)
        all_goals exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
    · rcases tq with (((((_ | _) | _) | _) | p) | _)
      · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
      · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
      · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
      · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
      · refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
        · exact fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr y.1))).length ≤ 2 ^ 28 * (q + 2)
        · exact (gsuppQDom_simCorr (K_f := q) hw0 (.succ (.succ .zero)) .zero).conseqPre fun _ _ => trivial
        · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) (by rintro (_ | ⟨_, _⟩) ⟨_, hcap⟩; exact hcap)
      · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
  · rcases tq with (((((_ | _) | _) | _) | _) | ⟨p, c₁, c₂⟩)
    · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
    · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
    · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
    · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
    · exact ⟨fun _ ⟨_, hEq⟩ => nomatch hEq⟩
    · refine gsuppQDom_smDF_bind hw0 ?_ ?_ ?_
      · exact fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y.1))).length ≤
          2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
      · exact (gsuppQDom_simDeliverForge (K_f := q) hw0 (.succ .zero) .zero p c₁ c₂ htq).conseqPre
          (by rintro (_ | ⟨_, _⟩) ⟨_, hEq⟩; injection hEq with h1; exact h1.symm)
      · exact gsuppQDom_smDF_ret_noOp hw0 (by exact ⟨trivial, trivial⟩) (by rintro (_ | ⟨_, _⟩) ⟨_, hcap⟩; exact hcap)

end SmDFComb

private theorem exprOps_fig8AdaptQDF_false (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) :
    ExprOps (fun _ => False) (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) :=
  ⟨trivial, trivial, ⟨trivial, trivial, ⟨trivial, trivial,
    ⟨trivial, trivial, ⟨trivial, trivial, trivial⟩⟩⟩⟩⟩

private theorem exprOps_fig8AdaptRDF_false (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) :
    ExprOps (fun _ => False) (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptRDF, ExprOps]; decide

private theorem smDFCompilePureAuxRed_handle_gsuppQDom {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (CryptoGames.SM.smCodecDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool)
    (tq : (Fig8DFG Pt ℓ).Domain)
    (hCore : SmDFOK (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam R.handle
      (fun ρ => envHd (envTl ρ) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
      (fun _ y =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
          (adaptRDFVal y.1 ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤ sessFig8DFAnsCap ℓ q n tq)) :
    GsuppQDom
      (I := sessReI ℓ w Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0)
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)
        (sessFig8DFQPred ℓ n))
      (fun ρ => envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc tq)
      (liftReC (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (compilePureAuxRed (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
          (smDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) R).handle)
      (fun _ v => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq) := by
  let Ad := smDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam
  dsimp only [compilePureAuxRed]
  rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_bind]
  have he1 : LiftQFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (Expr.snd (.var .zero) :
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          [.prod (mapTy (fSortSM ℓ Pt) R.σ) (.prod IdKey IdKey),
           (fig8SmCodecDF ℓ Pt).Q] (.prod IdKey IdKey)) :=
    liftQFree_of_exprOps_false C K Dh encPt encT decT lam _ trivial
  have he2 : LiftQFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (Expr.letE (.var (.succ (.succ .zero))) (ReductionDsl.Expr.wkTop1 Ad.adaptQ) :
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          [.prod IdKey IdKey, .prod (mapTy (fSortSM ℓ Pt) R.σ) (.prod IdKey IdKey),
           (fig8SmCodecDF ℓ Pt).Q] (fig8SrcQDFT ℓ Pt)) :=
    liftQFree_of_exprOps_false C K Dh encPt encT decT lam _
      ⟨trivial, exprOps_renameM_false _ _ (exprOps_fig8AdaptQDF_false ℓ C Dh encPt encT lam)⟩
  have he3 : LiftQFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (Expr.fst (.var (.succ (.succ .zero))) :
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          [fig8SrcQDFT ℓ Pt, .prod IdKey IdKey,
           .prod (mapTy (fSortSM ℓ Pt) R.σ) (.prod IdKey IdKey),
           (fig8SmCodecDF ℓ Pt).Q] (mapTy (fSortSM ℓ Pt) R.σ)) :=
    liftQFree_of_exprOps_false C K Dh encPt encT decT lam _ trivial
  have he4 : LiftQFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (Expr.pair (.letE (.fst (.var .zero)) (callAdaptR Ad.adaptR))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))) :
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          [.prod (fig8SrcRDFT ℓ Pt) (mapTy (fSortSM ℓ Pt) R.σ),
           mapTy (fSortSM ℓ Pt) R.σ, fig8SrcQDFT ℓ Pt, .prod IdKey IdKey,
           .prod (mapTy (fSortSM ℓ Pt) R.σ) (.prod IdKey IdKey),
           (fig8SmCodecDF ℓ Pt).Q] _) :=
    liftQFree_of_exprOps_false C K Dh encPt encT decT lam _
      ⟨⟨trivial, exprOps_renameM_false _ _ (exprOps_fig8AdaptRDF_false ℓ C Dh encPt encT lam)⟩,
        trivial, trivial⟩
  rw [liftReC_ret_of_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 _ he1,
    liftReC_ret_of_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 _ he2,
    liftReC_ret_of_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 _ he3,
    liftReC_ret_of_qFree (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 _ he4]
  refine GsuppQDom.bind (Qa := fun _ _ => True) (GsuppQDom.ret _ fun _ _ => trivial) ?_
  refine GsuppQDom.bind (Qa := fun _ qSrc => qSrc = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
    (GsuppQDom.ret _ fun ρ₁ ⟨hqEq, _⟩ => by
      rw [liftReX_eval]; rcases ρ₁ with _ | ⟨aux, _ | ⟨st, _ | ⟨q0, _ | _⟩⟩⟩
      have hqEq' : q0 = (fig8SmCodecDF ℓ Pt).qenc tq := hqEq
      change (fig8AdaptQDF ℓ Pt C Dh encPt encT lam).eval (.cons q0 .nil) = _
      rw [hqEq']; exact fig8AdaptQDF_eval_eq_adaptQDFVal C Dh encPt encT lam _) ?_
  refine GsuppQDom.bind (Qa := fun _ _ => True) (GsuppQDom.ret _ fun _ _ => trivial) ?_
  dsimp only [ReductionDsl.Comp.wkTop3]; rw [liftReC_renameM]
  refine GsuppQDom.bind
    (Qa := fun _ (rs : (fig8SrcRDFT ℓ Pt).denote × (mapTy (fSortSM ℓ Pt) R.σ).denote) =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
        (adaptRDFVal rs.1 ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤ sessFig8DFAnsCap ℓ q n tq)
    (GsuppQDom.renameM _
      (fun ρ₃ => .cons (envHd ρ₃) (.cons (envHd (envTl ρ₃)) (.cons (envHd (envTl (envTl ρ₃))) .nil)))
      (fun ρ₃ _ v => by
        rcases ρ₃ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
        rcases v with _ | (_ | (_ | w0)) <;> first | rfl | nomatch w0)
      hCore.raw (fun _ ⟨⟨_, hqSrc⟩, _⟩ => hqSrc) (fun _ _ _ hcap => hcap)) ?_
  refine GsuppQDom.ret _ fun ρ₄ ⟨⟨⟨⟨hqEq, _⟩, _⟩, _⟩, hcap⟩ => ?_
  rw [liftReX_eval]
  rcases ρ₄ with _ | ⟨rs, _ | ⟨s1, _ | ⟨qSrc, _ | ⟨aux, _ | ⟨s0, _ | ⟨q0, _ | _⟩⟩⟩⟩⟩⟩
  have hqEq' : q0 = (fig8SmCodecDF ℓ Pt).qenc tq := hqEq
  have hcap' : ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
      (adaptRDFVal rs.1 ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤ sessFig8DFAnsCap ℓ q n tq := hcap
  change ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
      ((callAdaptR (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)).eval
        (.cons rs.1 (.cons rs (.cons s1 (.cons qSrc (.cons aux (.cons s0 (.cons q0 .nil))))))))).length ≤
    sessFig8DFAnsCap ℓ q n tq
  rw [callAdaptR_eval, hqEq', fig8AdaptRDF_eval_eq_adaptRDFVal]; exact hcap'

private theorem challSimDF_active_idOuterDFTightExtra {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let M := smDFPureAuxBundle ℓ Pt C Dh encPt encT lam
    let Ad := smDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam
    let R := challSimDF'PaperProg q 3 qep'
    IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fig8SmDFWireBij ℓ Pt)
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessQueryMaxF8 ℓ n) (sessFig8DFQPred ℓ n)
      (compilePureAuxRed M Ad R) := by
  intro M Ad R
  let hw0 := pos_of_ramWordWindow hWin
  have hInitNoQ : QueriesIn (fun _ => False) (compilePureAuxRed M Ad R).init := by
    dsimp only [compilePureAuxRed, R, challSimDF'PaperProg, simInitCDF, compilePureAuxComp, M,
      smDFPureAuxBundle, smDFSampMacro, callMacroAux, ReductionDsl.Comp.wkTop2, QueriesIn]
    simp only [queriesIn_renameM_iff, QueriesIn, and_self]
  have hFinNoQ : QueriesIn (fun _ => False) (compilePureAuxRed M Ad R).finish := by
    dsimp only [compilePureAuxRed, R, challSimDF'PaperProg, compilePureAuxComp,
      ReductionDsl.Comp.wkTop3, QueriesIn]
    simp only [queriesIn_renameM_iff, QueriesIn, and_self]
  exact IdOuterDFTightExtra.of_stateless hWin C K Dh encPt encT decT lam
    (fig8SmDFWireBij ℓ Pt) _ (sessQueryMaxF8 ℓ n) (sessFig8DFQPred ℓ n)
    (compilePureAuxRed M Ad R) hInitNoQ hFinNoQ fun tq htq =>
      smDFCompilePureAuxRed_handle_gsuppQDom hw0 C K idA idB Dh encPt encT decT lam R tq
        (gsuppQDom_simHandleC'DFPaper hw0 tq htq)

end ChallSimDFTightExtra

/-- **`#53` (`dynChallSimDF`) general `DynOuterDFTightExtra` closer**. -/
theorem dynChallSimDF_tightExtra {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt encT decT lam
      (fig8SmDFWireBij ℓ Pt)
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n_red) fig8CapNat)
      (sessQueryMaxF8 ℓ n_red) (sessFig8DFQPred ℓ n_red)
      (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  refine DynSinglePair.to_dynOuterDFTightExtra hWin C K Dh encPt encT decT lam
    (fig8SmDFWireBij ℓ Pt) _ (sessQueryMaxF8 ℓ n_red) (sessFig8DFQPred ℓ n_red)
    (fun idA idB => dynSinglePair_challSimDF C K idA idB Dh encPt encT decT lam qep q)
    fun idA idB => ?_
  have hClampEq :
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF =
        guardRed (ℓ < 10 ^ 6)
          (compilePureAuxRed (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
            (smDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
            (challSimDF'PaperProg q 3 (min qep (q + 4) + 1)))
          .unit (.inl .none) (.bool false) := by
    rw [v1SessionRedsHaltedClamped_eq]
    by_cases hle : qep ≤ q + 4
    · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle,
        v1SessionRedsHaltedRaw_eq, Nat.min_eq_left hle]; rfl
    · have hgt : q + 4 < qep := Nat.lt_of_not_ge hle
      rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam hgt,
        v1SessionRedsHaltedRaw_eq, Nat.min_eq_right (Nat.le_of_lt hgt)]; rfl
  exact IdOuterDFTightExtra.of_eq hClampEq
    (IdOuterDFTightExtra.guardRed hWin C K Dh encPt encT decT lam (fig8SmDFWireBij ℓ Pt) _
      (sessQueryMaxF8 ℓ n_red) (sessFig8DFQPred ℓ n_red) (ℓ < 10 ^ 6) _ fun _ =>
        challSimDF_active_idOuterDFTightExtra hWin C K idA idB Dh encPt encT decT lam)

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtra
