/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaOpMacro and fsPureAuxBundle appear in exported FsG helpers
public import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase  -- proof-setup: allow-public-import toSessOpsC appears in exported liftReC_eq_of_liftC_eq signature
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynFig8RedFSAuth and defaultIdKey appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs  -- proof-setup: allow-public-import DynFig8TightExtra, sessFig8QPred, and sessFsQPred appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK  -- proof-setup: allow-public-import FsRS and FsMsg appear in exported gsupp_ckaOpMacro_fsReceive_sum_le
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fsaeadHeaderWireBij appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessQueryMaxFs appears in exported signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles
import Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds
import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8SimFsEngine
import Computational.Proofs.WordRAM.Session.Fig8SimFsExtEpoch
import Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA
import Computational.Proofs.WordRAM.Session.Fig8SimFsMacroB
import Computational.Proofs.WordRAM.Session.Fig8SimFsQinClamp
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.RedFSAuthAdapters
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.RedFSAuthInst
import Computational.Proofs.WordRAM.Session.RedFSAuthPkg
import Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst
import Computational.Proofs.WordRAM.Session.RedFSAuthPosts
import Computational.Proofs.WordRAM.Session.RedFSAuthReach
import Computational.Proofs.WordRAM.Session.RouterMacroCerts
import Computational.Proofs.WordRAM.Session.RouterQuerySessOK
import Computational.Proofs.WordRAM.Session.SessKitSOK

/-!
# Dynamic `Fig8` Tight Output & Query-Domain Certificates for `#48–#49` (`Session/Fig8DynTightOutAndQDomFs`)

**Not trusted.** Proves `DynFig8TightExtra` for the unauthenticated `FsG Pt ℓ`-targeted `Fig8`
reductions of `#22` Session `s3`:
* **`#48` (`dynRedFSPriv_tightExtra`)**: `dynFig8SingleRed ((v1SessionRedsHaltedClamped …).fig8.redFSPriv i)`.
* **`#49` (`dynRedFSPrivCoin_tightExtra`)**: `dynFig8SingleRed ((v1SessionRedsHaltedClamped …).fig8.redFSPrivCoin i)`.

Also provides `IdFig8TightExtra.to_elimDynRed` (lifting static `IdFig8TightExtra` across
`elimDynRed` via `ElimDynTransferEval`) and shared `FsG` `WireQDom`/`GsuppQDom` helpers consumed by
`Fig8DynTightOutAndQDomFsAuth` (`#47` + Regime A / B witnesses).

LEAVES: `#22` (`TCH-2` Session `s3`, `#48–#49` + `#47` transfer).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaSMCodec ckaSMQ)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag fsaeadHeaderAdIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses boolEq isSomeE orE otherE pGet posEpoch posIdx
  sendsInE)
open CryptoGames.SM.Construction (Header Mode fsCommitC fsFsRecvC fsFsSendC fsRevealC fsStartRecvC
  fsStartSendC healEpoch hooksFSC implUniEC redFSPrivUniCoinProg redFSPrivUniProg redFsPolUni)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cAcceptE cAfterCorrE cAuthOKE cChallContainsE
  cCorrAllowedE cEpMgmtE cGsB cGsEpoch cGsIdx cGsSetStP cGsSetWin cGsSt cGsTy cGsWin cInTransitE
  cMustBeCorrectE cRecMsg cRecPos cRecTy cRecordE cSafeChE cSafeInjE cTrivialE challEC commitEC
  corrDoomE corrEC deliverEC esAbort esG esH esMk esSetAbort esSetG esSetH esTy implEC injectEC
  leakDoomE modeCfgEC transmitEC vRecvC vRecvStep1C vSendC vSendStep1C vpId vpMk vpRoot vpSetVR
  vpSetVS vpTcur vpTcurNat vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (Fig8G FsG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr FSAEADTag IdKey Iface Ops PlainT Sig Ty Var anyML
  atomicFig8Ops atomicPureOps atomicSamplers atomicSessionOps atomicSig consumeFirstML fig8CtT
  fig8HdrT fig8SmCodec findML foldML fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT fsaeadHeaderIface
  iterM lctOfV lctT liftRen lpubOfV lpubT mapML smRrT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFs

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl encode_sum_inr lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux guardRed mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro ckaToFig8Adapters compileFsAtomic
  fSortCKA fig8CkaOpsShallow fig8SrcRT fsPureAuxBundle fsSampMacro)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff wireQDom_pure)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (foldML_append_single iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW ansGuard gsupp
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le encode_fsRecvStOfV_len_le encode_fsSendStOfV_len_eq encode_lctOfV_len_eq encode_lpubOfV_len_eq encode_nat_len_le_of_lt_pow encode_optRecv_list_len_eq encode_opt_pt_len_le fig8SmRTSer_bits_arm2_some_eq fig8SplitIn_sessOK_sessDynKit)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase (compTagsIn
  compTagsIn_compilePureAuxComp compTagsIn_dropSamplePtC compTagsIn_inlOpsC compTagsIn_liftC
  compTagsIn_liftE compTagsIn_liftReC compTagsIn_mono compTagsIn_reSampC compTagsIn_renameM
  dropSamplePtC_renameM envGet_succ envGet_zero envHd_cons envTl_cons
  gsupp_liftReE_caseOpt3_ret gsupp_liftReE_caseOpt_none gsupp_liftReE_pair_fst_of_qFree
  guardQ_of_false liftChalPred liftNoChalPred liftNoChal_imp liftReC_eq_reDrop
  mem_gsupp_liftReE_callPureMacro mem_gsupp_liftReE_cpa_op mem_gsupp_pure_self
  mem_of_gsupp_findML mem_of_gsupp_liftReE_let_findB noSamp_renameM qFree_renameM
  reDrop_congr reDrop_renameM reSampC_renameM sessChalQDomWhere_fs_cr sessChalQDomWhere_fs_cs
  sessFsQPred_cr toSessOpsC wireQDom_bind_pure_right wireQDom_foldML wireQDom_liftReC_csCr
  wireQDom_liftReC_noQuery wireQDom_liftReE wireQDom_of_compTagsIn)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv defaultIdKey dynExtOps dynInTy
  elimDynComp elimDynRed instDynComp instDynRed noLIdsC pureOpLiftFig8 pureOpLiftSession ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFig8RedFSAuth dynFig8RedFSAuthExt
  dynFig8RedFSAuthExt_inst)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (pureOpEmbSession
  wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal adaptRVal ckaCompilePureAuxRed_handle_sessOK ckaCompilePureAuxRed_init_sessOK fig8AdaptQ_eval_eq fig8AdaptR_match_and_outBound)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (CPS CRR CSMQ CSMR vrCostSum)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (CM exprHasNoOps liftQFree_of_hasNoOps
  liftReE_cpa_noOp)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (optPtBitsLe)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC fig8ToSessOps inlOpsC inlOpsE
  inlOpsE_eval isSamplePt liftSessBaseRed noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface
  sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds (noLIdsRed_dynFig8RedFSAuthExt)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs (DynFig8TightExtra
  DynSinglePair.to_dynFig8TightExtra GsuppQDom IdFig8TightExtra dynFig8TightExtra_mk
  dynSinglePair_redFSPriv dynSinglePair_redFSPrivCoin fig8AnsCap_of_match_arm0
  fig8AnsCap_of_match_arm2 fig8SmRTSer_inl_none_le_ansCap fig8SmRTSer_inr_inl_none_le_ansCap
  fig8SmRTSer_inr_inr_none_le_ansCap fig8TightArm0_of_lct fig8TightArm0_of_valFitsW
  fig8TightArm1_of_msg40 fig8TightArm1_of_valFitsW fig8TightArm2_of_valFitsW idFig8TightExtra_mk
  sessChalQDomWhere sessFig8QPred sessFsQPred sessFsQPred_cs wireQDom_anyML wireQDom_consumeFirstML
  wireQDom_findML wireQDom_mapML wireQDom_query wireQDom_sample)
open Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK (FsEs FsEsSrcTy FsHdr FsHsSrcTy FsLct FsMsg
  FsPs FsRS FsSS FsSig FsVpSrcTy fsRevealC_priv_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsReI)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_caseOpt_of_qFree
  liftReC_caseSum_of_qFree liftReC_ite_of_qFree liftReC_query_of_qFree liftReC_ret_of_qFree
  liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmRTSer
  fig8SmRTSer_bits_arm0)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8XI fig8XS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8SimFsEngine (FsEsInv challEC_fs_esInv_sessOK fsB0
  fsB0_eq fsCertAnsRe_gsuppFiniteAll fsMOK fsMacroCerts_of_slice implUniEC_fs_esInv_sessOK
  redFSPrivUniCoin_init_fs_sessOK redFSPrivUni_init_fs_sessOK transmitEC_fs_esInv_sessOK
  vrSkSum_eq_vrCostSum)
open Computational.Proofs.WordRAM.Session.Fig8SimFsExtEpoch (ExtEpochEs ExtEpochVp
  fsCacheExtInv_of_fsHsInv implUniEC_handle_extEpoch_post)
open Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA (SessOK.and_post fsCertAnsRe
  fsLocalRawCap fsMCap fsTrRawCap fsWLen)
open Computational.Proofs.WordRAM.Session.Fig8SimFsQinClamp (adaptQVal_fsQin_bounds
  clamped_redFSPrivCoin_eq_of_gt clamped_redFSPrivCoin_eq_of_le clamped_redFSPriv_eq_of_gt
  clamped_redFSPriv_eq_of_le fig8QinOf_valFitsW)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8OfQ fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReC_renameM liftReE
  liftReE_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8QueryFit fsAnsCap fsQueryFit
  sessQueryMaxF8 sessQueryMaxFs sessSendMaxF8 sessSendMaxFs)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (sessOpByteCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (fsChalAnsA_at_proj)

attribute [local irreducible] sessReSampFn

/-! ## §1. `FsG` Tag Discharges & Thin `GsuppQDom.liftRe_*` Wrappers over `AutoSessFig8FsDynQDomBase` -/

section QDomAndCombinators

theorem encode_nat_len_le_388_of_lt60 {m : ℕ} (hm : m < 2 ^ 60) :
    (BitCodec.encode m).length ≤ 388 :=
  encode_nat_len_le_of_lt_pow (k := 192)
    (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by decide : 60 ≤ 192)))

theorem encode_hdr_len_le_901 {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hdr : FsHdr Pt) (hep : hdr.1 < 2 ^ 60) :
    (BitCodec.encode hdr).length ≤ 901 := by
  rcases hdr with ⟨ep, t?⟩
  dsimp only at hep
  rw [encode_prod_length]
  dsimp only
  have h1 := encode_nat_len_le_388_of_lt60 hep
  have h2 := encode_opt_pt_len_le hPt t?
  omega

theorem sessChalQDomWhere_fs_tr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (n : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote)
    (hep : x.1.1 < 2 ^ 60)
    (hmsg : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.1, x.2.2)).length ≤ sessSendMaxF8 ℓ) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (.inr (.inr .tr)) x := by
  have hhdr := encode_hdr_len_le_901 hPt x.1 hep
  have hsend : (BitCodec.encode (fsHdrToQ ℓ Pt .tr x)).length ≤ sessSendMaxFs ℓ := by
    rcases x with ⟨hdr, m⟩
    dsimp only at hhdr hmsg
    dsimp only [fsHdrToQ, sessSendMaxFs, sessSendMaxF8] at hmsg ⊢
    simp only [encode_sum_inl, List.length_cons]
    rw [encode_prod_length]
    dsimp only
    have h16 : (2 ^ 16 : ℕ) = 65536 := rfl
    have h20 : (2 ^ 20 : ℕ) = 1048576 := rfl
    omega
  have hmax : sessSendMaxFs ℓ ≤ sessQueryMaxFs ℓ n := by
    dsimp only [sessSendMaxFs, sessSendMaxF8, sessQueryMaxFs]
    have h16 : (2 ^ 16 : ℕ) = 65536 := rfl
    have h20 : (2 ^ 20 : ℕ) = 1048576 := rfl
    have h23 : (2 ^ 23 : ℕ) = 8388608 := rfl
    omega
  exact ⟨hsend.trans hmax, hsend, hep⟩

theorem sessChalQDomWhere_fs_ch {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (n : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .ch).denote)
    (hep : x.1.1 < 2 ^ 60)
    (hpair : (BitCodec.encode ((lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.1.1, x.2.1.2),
        (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.2.1, x.2.2.2))).length ≤ sessSendMaxF8 ℓ) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (.inr (.inr .ch)) x := by
  have hhdr := encode_hdr_len_le_901 hPt x.1 hep
  have hsend : (BitCodec.encode (fsHdrToQ ℓ Pt .ch x)).length ≤ sessSendMaxFs ℓ := by
    rcases x with ⟨hdr, m0, m1⟩
    dsimp only at hhdr hpair
    dsimp only [fsHdrToQ, sessSendMaxFs, sessSendMaxF8] at hpair ⊢
    simp only [encode_sum_inl, encode_sum_inr, List.length_cons]
    rw [encode_prod_length (hdr, _)]
    dsimp only
    have h16 : (2 ^ 16 : ℕ) = 65536 := rfl
    have h20 : (2 ^ 20 : ℕ) = 1048576 := rfl
    omega
  have hmax : sessSendMaxFs ℓ ≤ sessQueryMaxFs ℓ n := by
    dsimp only [sessSendMaxFs, sessSendMaxF8, sessQueryMaxFs]
    have h16 : (2 ^ 16 : ℕ) = 65536 := rfl
    have h20 : (2 ^ 20 : ℕ) = 1048576 := rfl
    have h23 : (2 ^ 23 : ℕ) = 8388608 := rfl
    omega
  exact ⟨hsend.trans hmax, hsend, hep⟩

theorem sessChalQDomWhere_fs_dl {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (n : ℕ) (x : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote)
    (hep : x.1.1 < 2 ^ 60) (hidx : x.2.1 < 2 ^ 60)
    (hc : (BitCodec.encode (x.1, lctOfV (ℓ := ℓ) (Pt := Pt) x.2)).length ≤ sessQueryMaxF8 ℓ n) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (.inr (.inr .dl)) x := by
  rcases x with ⟨hdr, ct⟩
  have hlen : (BitCodec.encode (fsHdrToQ ℓ Pt .dl (hdr, ct))).length ≤ sessQueryMaxFs ℓ n := by
    dsimp only [fsHdrToQ, sessQueryMaxFs, sessQueryMaxF8] at hc ⊢
    simp only [encode_sum_inl, encode_sum_inr, List.length_cons]
    have h22 : (2 ^ 22 : ℕ) = 4194304 := rfl
    have h23 : (2 ^ 23 : ℕ) = 8388608 := rfl
    omega
  exact ⟨hlen, hlen, hep, hidx⟩

theorem sessChalQDomWhere_fs_ij {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (n : ℕ) (x : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote)
    (hep : x.1.1 < 2 ^ 60) (hidx : x.2.1 < 2 ^ 60)
    (hc : (BitCodec.encode (x.1, lctOfV (ℓ := ℓ) (Pt := Pt) x.2)).length ≤ sessQueryMaxF8 ℓ n) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (.inr (.inr .ij)) x := by
  rcases x with ⟨hdr, ct⟩
  have hlen : (BitCodec.encode (fsHdrToQ ℓ Pt .ij (hdr, ct))).length ≤ sessQueryMaxFs ℓ n := by
    dsimp only [fsHdrToQ, sessQueryMaxFs, sessQueryMaxF8] at hc ⊢
    simp only [encode_sum_inr, List.length_cons]
    have h22 : (2 ^ 22 : ℕ) = 4194304 := rfl
    have h23 : (2 ^ 23 : ℕ) = 8388608 := rfl
    omega
  exact ⟨hlen, hlen, hep, hidx⟩


section LiftReWrappers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {n_out : ℕ} {qPredOut : W.Domain → Prop}

omit [BitCodec W.Domain] in
theorem liftReC_eq_of_liftC_eq
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t)
    (heq : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (toSessOpsC C K Dh encPt encT decT lam I c) = d)
    (hns : noSamp isSamplePt d = true) :
    liftReC C K Dh encPt encT decT lam I hw0 c =
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC d hns) :=
  reDrop_congr _ heq _ hns

theorem GsuppQDom.liftRe_ret_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (hPost : ∀ ρ, P ρ → Post ρ (e.eval ρ)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) Post :=
  AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_qFree hI hq hPost

theorem GsuppQDom.liftRe_ret_pair_fst_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t₁.denote → Prop}
    (a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₁)
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₂)
    (hqa : LiftQFree (W := W) C K Dh encPt encT decT lam a)
    (hPost : ∀ ρ, P ρ → Post ρ (a.eval ρ)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.ret (.pair a b))) (fun ρ v => Post ρ v.1) :=
  AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ret_pair_fst_qFree hI a b hqa hPost

theorem GsuppQDom.liftRe_ite_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam b)
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hc : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) (fun ρ => P ρ ∧ b.eval ρ = true)
      (liftReC C K Dh encPt encT decT lam I hw0 c) Post)
    (hd : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) (fun ρ => P ρ ∧ b.eval ρ = false)
      (liftReC C K Dh encPt encT decT lam I hw0 d) Post) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Post :=
  AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ite_qFree hI hq hc hd

theorem GsuppQDom.liftRe_ite_any (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hc : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 c) Post)
    (hd : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 d) Post) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Post :=
  AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_ite_any hI b hc hd

theorem GsuppQDom.liftRe_caseOpt_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → b.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ b}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b}
    (hn : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) (fun ρ => P ρ ∧ e.eval ρ = none)
      (liftReC C K Dh encPt encT decT lam I hw0 n) Post)
    (hs : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut)
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Post (envTl ρ') y)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Post :=
  AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseOpt_qFree hI hq (fun _ _ _ h => h) hn hs

theorem GsuppQDom.liftRe_caseOpt_any (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → Option a.denote → Prop} {Post : Env Γ → b.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ b}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b}
    (he : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReE C K Dh encPt encT decT lam I hw0 e) Qa)
    (hn : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) (fun ρ => P ρ ∧ Qa ρ none)
      (liftReC C K Dh encPt encT decT lam I hw0 n) Post)
    (hs : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut)
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (some (envHd ρ')))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Post (envTl ρ') y)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Post :=
  AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseOpt_any hI e he hn hs

theorem GsuppQDom.liftRe_caseSum_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b c : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → c.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b))
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    {l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) c}
    {r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) c}
    (hl : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut)
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 l) (fun ρ' y => Post (envTl ρ') y))
    (hr : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut)
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 r) (fun ρ' y => Post (envTl ρ') y)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r)) Post :=
  AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseSum_qFree hI hq (fun _ _ _ h => h) (fun _ _ _ h => h) hl hr

theorem liftRe_query_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (g : I.Tag)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (I.dom g))
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hDom : ∀ ρ, P ρ → sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI n_out qPredOut (.inr (.inr g)) (e.eval ρ)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (Comp.query (I := withAtomicSmp I) g e))
      (fun ρ y => Ans (.inr (.inr g)) (e.eval ρ) y) :=
  AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_query_qFree hI g e hq hDom (fun _ _ _ hy => hy)

end LiftReWrappers

end QDomAndCombinators
/-! ## §2. Tight Output & Query-Domain for `#48` (`redFSPriv`) & `#49` (`redFSPrivCoin`) -/

section PrivTight

private theorem cpaQFree {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}
    {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    (h : exprHasNoOps e = true) :
    LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        e) :=
  liftQFree_of_hasNoOps C K Dh encPt encT decT lam _
    (Fig8CkaEngineSOK.compilePureAuxExpr_hasNoOps _ e h)

private theorem compTagsIn_fsPureAux_noQuery {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      Γ t}
    (hc : compTagsIn (fun _ : FSHdrTag => False) c) :
    compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (fun _ : FSAEADTag => False)
      (compilePureAuxComp (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        c) :=
  compTagsIn_compilePureAuxComp _
    (fun s => by rcases s with _ | _ | _ | _ | _ <;> exact trivial)
    (fun _ hg => False.elim hg)
    hc

private theorem compTagsIn_fsPureAux_csCr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      Γ t}
    (hc : compTagsIn (fun g : FSHdrTag => g = .cs ∨ g = .cr) c) :
    compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (fun g : FSAEADTag => g = .cs ∨ g = .cr)
      (compilePureAuxComp (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        c) :=
  compTagsIn_compilePureAuxComp _
    (fun s => by rcases s with _ | _ | _ | _ | _ <;> exact trivial)
    (fun g hg => by rcases hg with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
    hc


attribute [local irreducible] WireQDom gsupp GsuppQDom

@[simp] private theorem mapVarAux_zero {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (aux : Ty S₂)
    {t : Ty S₁} {Γ : List (Ty S₁)} :
    ReductionDsl.MacroLift.mapVarAux f aux (Var.zero : Var (t :: Γ) t) = .zero := rfl

@[simp] private theorem mapVarAux_succ {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (aux : Ty S₂)
    {t u : Ty S₁} {Γ : List (Ty S₁)} (v : Var Γ u) :
    ReductionDsl.MacroLift.mapVarAux f aux (Var.succ v : Var (t :: Γ) u) =
      .succ (ReductionDsl.MacroLift.mapVarAux f aux v) := rfl

section FsCpaCombinators

private abbrev FsAdIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
  {Ans : AnsPred (reSampI
    (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}

local notation "FsOO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)
local notation "FsMB" => fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
local notation "FsQDom" =>
  sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
local notation "FsCtx" => mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey)
local notation "FsTy" => mapTy (fSortCKA ℓ Pt)
local notation "liftFsC" => liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation "liftFsE" => liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0

private theorem fsCpa_bind {Γ : List (Ty (FsSig ℓ Pt))} {a b : Ty (FsSig ℓ Pt)}
    {P : Env (FsCtx Γ) → Prop} {Qa : Env (FsCtx Γ) → (FsTy a).denote → Prop}
    {Qb : Env (FsCtx Γ) → (FsTy b).denote → Prop}
    {c : Comp FsOO (FsAdIface ℓ Pt) Γ a} {k : Comp FsOO (FsAdIface ℓ Pt) (a :: Γ) b}
    (hc : GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB c)) Qa)
    (hk : GsuppQDom Ans FsQDom
      (fun (ρ' : Env (FsCtx (a :: Γ))) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftFsC (compilePureAuxComp FsMB k))
      (fun (ρ' : Env (FsCtx (a :: Γ))) y => Qb (envTl ρ') y)) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.bind c k))) Qb := by
  dsimp only [compilePureAuxComp]; rw [liftReC_bind]; exact GsuppQDom.bind hc hk

private theorem fsCpa_ret_true {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : Env (FsCtx Γ) → Prop} {e : Expr FsOO Γ t} :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.ret e))) (fun _ _ => True) :=
  AutoSessFig8FsDynQDomBase.GsuppQDom.mk_local fun ρ _ =>
    ⟨wireQDom_liftReE (fsaeadHeaderWireBij ℓ Pt) Ans (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) _ ρ, fun _ _ => trivial⟩

private theorem fsCpa_noQuery_true {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : Env (FsCtx Γ) → Prop} {c : Comp FsOO (FsAdIface ℓ Pt) Γ t}
    (hc : compTagsIn (fun _ : FSHdrTag => False) c) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB c)) (fun _ _ => True) :=
  AutoSessFig8FsDynQDomBase.GsuppQDom.mk_local fun ρ _ =>
    ⟨wireQDom_liftReC_noQuery C K Dh encPt encT decT lam hw0 Ans
      (compTagsIn_fsPureAux_noQuery hc) ρ, fun _ _ => trivial⟩

private theorem fsCpa_csCr_true {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : Env (FsCtx Γ) → Prop} {c : Comp FsOO (FsAdIface ℓ Pt) Γ t}
    (hc : compTagsIn (fun g : FSHdrTag => g = .cs ∨ g = .cr) c) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB c)) (fun _ _ => True) :=
  AutoSessFig8FsDynQDomBase.GsuppQDom.mk_local fun ρ _ =>
    ⟨wireQDom_liftReC_csCr C K Dh encPt encT decT lam hw0 Ans
      (compTagsIn_fsPureAux_csCr hc) ρ, fun _ _ => trivial⟩

private theorem fsCpa_ret_noOp {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : Env (FsCtx Γ) → Prop} {e : Expr FsOO Γ t}
    {Post : Env (FsCtx Γ) → (FsTy t).denote → Prop} (hno : exprHasNoOps e = true)
    (hPost : ∀ ρ, P ρ → Post ρ ((compilePureAuxExpr FsMB e).eval ρ)) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.ret e))) Post :=
  GsuppQDom.liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) _ (cpaQFree e hno) hPost

private theorem fsCpa_ret_pair_fst_noOp {Γ : List (Ty (FsSig ℓ Pt))} {t₁ t₂ : Ty (FsSig ℓ Pt)}
    {P : Env (FsCtx Γ) → Prop} {a : Expr FsOO Γ t₁} {b : Expr FsOO Γ t₂}
    {Post : Env (FsCtx Γ) → ((FsTy t₁).denote × (FsTy t₂).denote) → Prop}
    (hno : exprHasNoOps a = true)
    (hPost : ∀ ρ, P ρ → ∀ v, v.1 = (compilePureAuxExpr FsMB a).eval ρ → Post ρ v) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.ret (.pair a b)))) Post :=
  (GsuppQDom.liftRe_ret_pair_fst_qFree (fsaeadHeaderWireBij ℓ Pt) _ _ (cpaQFree a hno)
    (Post := fun ρ v1 => v1 = (compilePureAuxExpr FsMB a).eval ρ)
    fun _ _ => rfl).conseq (fun _ h => h) (fun _ _ h => h) (fun ρ v hp hv1 => hPost ρ hp v hv1)

private theorem fsCpa_ite_noOp {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : Env (FsCtx Γ) → Prop} {b : Expr FsOO Γ .bool}
    {c d : Comp FsOO (FsAdIface ℓ Pt) Γ t} {Post : Env (FsCtx Γ) → (FsTy t).denote → Prop}
    (hno : exprHasNoOps b = true)
    (hc : GsuppQDom Ans FsQDom (fun ρ => P ρ ∧ (compilePureAuxExpr FsMB b).eval ρ = true)
      (liftFsC (compilePureAuxComp FsMB c)) Post)
    (hd : GsuppQDom Ans FsQDom (fun ρ => P ρ ∧ (compilePureAuxExpr FsMB b).eval ρ = false)
      (liftFsC (compilePureAuxComp FsMB d)) Post) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.ite b c d))) Post :=
  GsuppQDom.liftRe_ite_qFree (fsaeadHeaderWireBij ℓ Pt) _ (cpaQFree b hno) hc hd

private theorem fsCpa_ite_any {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : Env (FsCtx Γ) → Prop} {b : Expr FsOO Γ .bool}
    {c d : Comp FsOO (FsAdIface ℓ Pt) Γ t} {Post : Env (FsCtx Γ) → (FsTy t).denote → Prop}
    (hc : GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB c)) Post)
    (hd : GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB d)) Post) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.ite b c d))) Post :=
  GsuppQDom.liftRe_ite_any (fsaeadHeaderWireBij ℓ Pt) _ hc hd

private theorem fsCpa_caseOpt_noOp {Γ : List (Ty (FsSig ℓ Pt))} {a b : Ty (FsSig ℓ Pt)}
    {P : Env (FsCtx Γ) → Prop} {e : Expr FsOO Γ (.opt a)}
    {nBr : Comp FsOO (FsAdIface ℓ Pt) Γ b} {sBr : Comp FsOO (FsAdIface ℓ Pt) (a :: Γ) b}
    {Post : Env (FsCtx Γ) → (FsTy b).denote → Prop} (hno : exprHasNoOps e = true)
    (hn : GsuppQDom Ans FsQDom (fun ρ => P ρ ∧ (compilePureAuxExpr FsMB e).eval ρ = none)
      (liftFsC (compilePureAuxComp FsMB nBr)) Post)
    (hs : GsuppQDom Ans FsQDom
      (fun (ρ' : Env (FsCtx (a :: Γ))) =>
        P (envTl ρ') ∧ (compilePureAuxExpr FsMB e).eval (envTl ρ') = some (envHd ρ'))
      (liftFsC (compilePureAuxComp FsMB sBr))
      (fun (ρ' : Env (FsCtx (a :: Γ))) y => Post (envTl ρ') y)) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.caseOpt e nBr sBr))) Post :=
  GsuppQDom.liftRe_caseOpt_qFree (fsaeadHeaderWireBij ℓ Pt) _ (cpaQFree e hno) hn hs

private theorem fsCpa_caseOpt_any {Γ : List (Ty (FsSig ℓ Pt))} {a b : Ty (FsSig ℓ Pt)}
    {P : Env (FsCtx Γ) → Prop} {e : Expr FsOO Γ (.opt a)}
    {Qa : Env (FsCtx Γ) → Option (FsTy a).denote → Prop}
    {nBr : Comp FsOO (FsAdIface ℓ Pt) Γ b} {sBr : Comp FsOO (FsAdIface ℓ Pt) (a :: Γ) b}
    {Post : Env (FsCtx Γ) → (FsTy b).denote → Prop}
    (he : GsuppQDom Ans FsQDom P (liftFsE (compilePureAuxExpr FsMB e)) Qa)
    (hn : GsuppQDom Ans FsQDom (fun ρ => P ρ ∧ Qa ρ none)
      (liftFsC (compilePureAuxComp FsMB nBr)) Post)
    (hs : GsuppQDom Ans FsQDom
      (fun (ρ' : Env (FsCtx (a :: Γ))) => P (envTl ρ') ∧ Qa (envTl ρ') (some (envHd ρ')))
      (liftFsC (compilePureAuxComp FsMB sBr))
      (fun (ρ' : Env (FsCtx (a :: Γ))) y => Post (envTl ρ') y)) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.caseOpt e nBr sBr))) Post :=
  GsuppQDom.liftRe_caseOpt_any (fsaeadHeaderWireBij ℓ Pt) _ he hn hs

private theorem fsCpa_caseSum_noOp {Γ : List (Ty (FsSig ℓ Pt))} {a b c : Ty (FsSig ℓ Pt)}
    {P : Env (FsCtx Γ) → Prop} {e : Expr FsOO Γ (.sum a b)}
    {l : Comp FsOO (FsAdIface ℓ Pt) (a :: Γ) c} {r : Comp FsOO (FsAdIface ℓ Pt) (b :: Γ) c}
    {Post : Env (FsCtx Γ) → (FsTy c).denote → Prop} (hno : exprHasNoOps e = true)
    (hl : GsuppQDom Ans FsQDom
      (fun (ρ' : Env (FsCtx (a :: Γ))) =>
        P (envTl ρ') ∧ (compilePureAuxExpr FsMB e).eval (envTl ρ') = .inl (envHd ρ'))
      (liftFsC (compilePureAuxComp FsMB l))
      (fun (ρ' : Env (FsCtx (a :: Γ))) y => Post (envTl ρ') y))
    (hr : GsuppQDom Ans FsQDom
      (fun (ρ' : Env (FsCtx (b :: Γ))) =>
        P (envTl ρ') ∧ (compilePureAuxExpr FsMB e).eval (envTl ρ') = .inr (envHd ρ'))
      (liftFsC (compilePureAuxComp FsMB r))
      (fun (ρ' : Env (FsCtx (b :: Γ))) y => Post (envTl ρ') y)) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.caseSum e l r))) Post :=
  GsuppQDom.liftRe_caseSum_qFree (fsaeadHeaderWireBij ℓ Pt) _ (cpaQFree e hno) hl hr

end FsCpaCombinators

theorem msg40_of_encode_msg_le {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {m : FsMsg ℓ}
    (hlen : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤
      2 * n + 48 * ℓ + 2 ^ 25) :
    9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25 := by
  rcases m with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
  rw [encode_prod_length, encode_lpubOfV_len_eq, encode_plain_len] at hlen
  cases ad? <;> dsimp only [optBytesLen] at hlen ⊢ <;> omega

private theorem fsCertAns_acc_msg40 {ℓ q n idx : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {m : FsMsg ℓ} (tag : FSAEADTag) (hcap : fsAnsCap ℓ q n tag = 2 * n + 48 * ℓ + 2 ^ 25)
    (hlen : (BitCodec.encode (some (CryptoGames.FSAEAD.ReceiveResult.accepted idx
      (some (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2))))).length ≤ fsAnsCap ℓ q n tag) :
    9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25 := by
  have hacc : (BitCodec.encode (some (CryptoGames.FSAEAD.ReceiveResult.accepted idx
      (some (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2))))).length =
      3 + (BitCodec.encode idx).length +
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length := by
    change (true :: true :: (BitCodec.encode idx ++
      (true :: BitCodec.encode (lpubOfV m.1, m.2)))).length = _
    simp only [List.length_cons, List.length_append]; omega
  rw [hacc, hcap] at hlen; exact msg40_of_encode_msg_le (by omega)

theorem fsCertAns_dl_msg40 {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} {x : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote} {idx : ℕ} {m : FsMsg ℓ}
    (hy : (fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q :
      AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))) (.inr (.inr .dl)) x
      (some (.inr (idx, some m)))) :
    9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25 :=
  fsCertAns_acc_msg40 (Pt := Pt) .dl rfl (fsChalAnsA_at_proj (capPrim := 0) .dl hy).1

theorem fsCertAns_ij_msg40 {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} {x : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote} {idx : ℕ} {m : FsMsg ℓ}
    (hy : (fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q :
      AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))) (.inr (.inr .ij)) x
      (some (.inr (idx, some m)))) :
    9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25 :=
  fsCertAns_acc_msg40 (Pt := Pt) .ij rfl (fsChalAnsA_at_proj (capPrim := 0) .ij hy).1

private theorem fsMOK_msg40 {ℓ n : ℕ} {Pt : Type} (hℓ : ℓ < 10 ^ 6) {m : CM ℓ Pt}
    (hm : fsMOK m) :
    9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25 := by
  have h1 : 9 * fsMCap ℓ ≤ 28 * ℓ + 2 ^ 20 := Nat.mul_div_le (28 * ℓ + 2 ^ 20) 9
  have h2 := Nat.mul_le_mul_left 9 hm.1
  have h3 := Nat.mul_le_mul_left 9 hm.2
  have h20 : (2 ^ 20 : ℕ) = 1048576 := rfl
  have h25 : (2 ^ 25 : ℕ) = 33554432 := rfl
  omega

/-- Tight arm-2 (`fig8AnsCap = 2 ^ 28 * (q + 2)`) bound for `fsRevealC_priv_sessOK`'s output
invariant (`#48` / `#49`). -/
private theorem fsReveal_tight_arm2 {ℓ w n q k iStar : ℕ} {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] (hw192 : w ≤ 192) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k ≤ q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {t : (Fig8G Pt ℓ).Domain} {ps : FsPs Pt}
    (hm : Fig8RMatch t (.inr (.inr (some ps))))
    (hps :
      let (_p, (_rk, (vs?, (vrTbl, (_γv, (_cur?, tc)))))) := ps
      tc ≤ k ∧
      Fits w tc ∧
      (∀ m, tc < m → vrTbl m = none) ∧
      (∀ ss, vs? = some ss → ss.2 ≤ fsCapNat + 2 * k) ∧
      (∀ ep ≤ tc, ∀ rck ri sk, vrTbl ep = some (rck, (ri, sk)) →
        Fits w ri ∧ ∀ e ∈ sk, Fits w e.1) ∧
      (∀ rs, vrTbl iStar = some rs →
        (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ fsAnsCap ℓ q n .cr ∨
          rs.2.2.length ≤ max (k * maxForwardJumps) ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps)) ∧
      ((List.range (tc + 1)).map fun ep =>
        if ep = iStar then 0 else
          match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤
        k * maxForwardJumps) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some ps)))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8AnsCap_of_match_arm2 hm]
  rcases ps with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
  rw [fig8SmRTSer_bits_arm2_some_eq]
  obtain ⟨htcK, _, _, hvs, hFitAll, hStar, hSkOther⟩ := hps
  have hvsLen : (BitCodec.encode (vs?.map (fsSendStOfV (ℓ := ℓ) (Pt := Pt)))).length ≤ 645 := by
    cases vs? with
    | none => rw [Option.map_none, encode_option_none_len]; omega
    | some ss =>
        rw [Option.map_some, encode_option_some_len]
        rcases ss with ⟨ck, idx⟩
        rw [encode_fsSendStOfV_len_eq]
        have hi60 : idx < 2 ^ 60 :=
          lt_of_le_of_lt (hvs (ck, idx) rfl) (by dsimp only [fsCapNat]; omega)
        have := encode_nat_len_le_388_of_lt60 hi60
        omega
  have hcka : (BitCodec.encode (ReductionDsl.ckaStOfV γv)).length ≤ 513 :=
    (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by norm_num)
  have hcur : (BitCodec.encode cur?).length ≤ 513 := encode_opt_pt_len_le hPt cur?
  have htcLen : (BitCodec.encode tc).length ≤ 388 :=
    encode_nat_len_le_388_of_lt60 (lt_of_le_of_lt htcK (by omega))
  let starCap : ℕ := 2 ^ 25 * (q + 3) + (645 + 645 * ((q + 1) * 25001 + 25000))
  have hRec192 : ∀ ep ≤ tc, ∀ rck ri sk, vrTbl ep = some (rck, (ri, sk)) →
      (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) (rck, (ri, sk)))).length ≤
        645 + sk.length * 645 := by
    intro ep hep rck ri sk hrs
    have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by omega) hw192
    obtain ⟨hriFit, hskFit⟩ := hFitAll ep hep rck ri sk hrs
    have hrec := encode_fsRecvStOfV_len_le (ℓ := ℓ) (Pt := Pt) (k := 192) rck ri sk
      (lt_of_lt_of_le hriFit hpow) (fun e he => lt_of_lt_of_le (hskFit e he) hpow)
    omega
  have hStarEnc : ∀ ep ≤ tc, ep = iStar → ∀ rs, vrTbl ep = some rs →
      (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ starCap := by
    intro ep hep heq rs hrs
    rcases rs with ⟨rck, ri, sk⟩
    have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
    rcases hStar (rck, (ri, sk)) (heq ▸ hrs) with hcr | hlen
    · rw [show fsAnsCap ℓ q n .cr = 2 ^ 25 * (fsQ q + 1) from rfl] at hcr
      have hcr' : 2 ^ 25 * (fsQ q + 1) ≤ 2 ^ 25 * (q + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      exact (hcr.trans hcr').trans (Nat.le_add_right _ _)
    · have hrec := hRec192 ep hep rck ri sk hrs
      have hmax : sk.length ≤ (q + 1) * 25001 + 25000 := by
        dsimp only [maxForwardJumps] at hlen; omega
      have hmul : sk.length * 645 ≤ ((q + 1) * 25001 + 25000) * 645 :=
        Nat.mul_le_mul_right 645 hmax
      dsimp only [starCap]; omega
  have hVr : (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map
      (Option.map (fsRecvStOfV (ℓ := ℓ) (Pt := Pt))))).length ≤
      1 + 647 * (tc + 1) + starCap +
        645 * ((List.range (tc + 1)).map fun ep =>
          if ep = iStar then 0 else
            match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum := by
    rw [encode_optRecv_list_len_eq]
    have haux : ∀ ks : List ℕ, ks.Nodup → (∀ ep ∈ ks, ep ≤ tc) →
        (((ks.map vrTbl).map (Option.map (fsRecvStOfV (ℓ := ℓ) (Pt := Pt)))).map
            fun o => 1 + (BitCodec.encode o).length).sum ≤
          647 * ks.length + (if iStar ∈ ks then starCap else 0) +
            645 * (ks.map fun ep =>
              if ep = iStar then 0 else
                match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum := by
      intro ks hnd hks
      induction ks with
      | nil => simp
      | cons ep tl ih =>
          rw [List.nodup_cons] at hnd
          have htl := ih hnd.2 (fun x hx => hks x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.mem_cons]
          by_cases hepS : ep = iStar
          · subst hepS
            have hnot : ep ∉ tl := hnd.1
            simp only [hnot, ↓reduceIte, true_or] at htl ⊢
            cases hk0 : vrTbl ep with
            | none => simp only [Option.map_none]; rw [encode_option_none_len]; omega
            | some rs =>
                simp only [Option.map_some]; rw [encode_option_some_len]
                have hst := hStarEnc ep (hks ep List.mem_cons_self) rfl rs hk0
                omega
          · have hneq : (iStar = ep) = False := propext ⟨fun h => hepS h.symm, False.elim⟩
            simp only [hepS, ↓reduceIte, hneq, false_or]
            cases hk0 : vrTbl ep with
            | none => simp only [Option.map_none]; rw [encode_option_none_len]; omega
            | some rs =>
                rcases rs with ⟨rck, ri, sk⟩
                simp only [Option.map_some]; rw [encode_option_some_len]
                have hrec := hRec192 ep (hks ep List.mem_cons_self) rck ri sk hk0
                omega
    have h := haux (List.range (tc + 1)) List.nodup_range
      (fun ep hep => by rw [List.mem_range] at hep; omega)
    rw [List.length_range] at h
    have hif : (if iStar ∈ List.range (tc + 1) then starCap else 0) ≤ starCap := by
      split <;> omega
    omega
  have hSkLe : ((List.range (tc + 1)).map fun ep =>
      if ep = iStar then 0 else
        match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ q * 25000 :=
    hSkOther.trans (by dsimp only [maxForwardJumps]; exact Nat.mul_le_mul_right 25000 hk)
  have htcQ : tc ≤ q := htcK.trans hk
  have h1 : 647 * (tc + 1) ≤ 647 * (q + 1) :=
    Nat.mul_le_mul_left 647 (Nat.add_le_add_right htcQ 1)
  have h2 := Nat.mul_le_mul_left 645 hSkLe
  have h25 : (2 ^ 25 : ℕ) = 33554432 := rfl
  have h28 : (2 ^ 28 : ℕ) = 268435456 := rfl
  dsimp only [starCap] at hVr
  omega

/-- Tight arm-0 bound from `hc.2.2.1.1.length ≤ fsTrRawCap ℓ` (`transmitEC` / `challEC` in
`#48` / `#49`). -/
private theorem fig8TightArm0_of_trRawCap {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {t : (Fig8G Pt ℓ).Domain} {hc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hm : Fig8RMatch t (.inl (some hc)))
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) hc)
    (hraw : hc.2.2.1.1.length ≤ fsTrRawCap ℓ) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some hc))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8AnsCap_of_match_arm0 hm, fig8SmRTSer_bits_arm0]
  rcases hc with ⟨⟨ep, t?⟩, ⟨idx, ⟨ct, tag⟩, salt⟩⟩
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hepBits : (BitCodec.encode ep).length ≤ 388 :=
    encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hvf.1.1 hpow)
  have hidxBits : (BitCodec.encode idx).length ≤ 388 :=
    encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hvf.2.1 hpow)
  have htBits : (BitCodec.encode t?).length ≤ 513 := encode_opt_pt_len_le hPt t?
  have hraw9 : 9 * ct.length ≤ 48 * ℓ + 2 ^ 25 := by
    dsimp only at hraw
    have hmul := Nat.mul_le_mul_left 9 hraw
    have hdiv : 9 * fsTrRawCap ℓ ≤ 48 * ℓ + 2 ^ 25 := Nat.mul_div_le (48 * ℓ + 2 ^ 25) 9
    omega
  change (true :: ((BitCodec.encode ep ++ BitCodec.encode t?) ++
      BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (idx, ((ct, tag), salt))))).length ≤ _
  simp only [List.length_cons, List.length_append]
  rw [encode_lctOfV_len_eq]
  have h16 : (2 ^ 16 : ℕ) = 65536 := rfl
  omega

/-- Unconditional `gsupp` membership for `cInTransitE` (`findB L (cGsTrans s0) ...`): any returned
`some r1` belongs to `(s0.eval ρ).2.2.2.2.2.2.1` (`cGsTrans`). -/
private theorem mem_trans_of_gsupp_cInTransitE {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
    {Ans : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Γ' : List (Ty (FsSig ℓ Pt))}
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (cGsTy (FsVpSrcTy ℓ Pt)))
    (qPartyE : Expr _ Γ' .bool)
    (cE : Expr _ Γ' (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsHdrCtSrcTy ℓ Pt))
    (hnoS : exprHasNoOps sE = true) (hnoQ : exprHasNoOps qPartyE = true)
    (hnoC : exprHasNoOps cE = true)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'))
    {o : Option (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsRec ℓ Pt)}
    (ho : o ∈ gsupp _ Ans (wireEval
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q)
          ($ᵗ (BitVec 256))) (cInTransitE (q + 1) sE qPartyE cE))) ρ))
    {r1 : Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsRec ℓ Pt}
    (hr1 : o = some r1) :
    r1 ∈ ((compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q)
      ($ᵗ (BitVec 256))) sE).eval ρ).2.2.2.2.2.2.1 := by
  let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
  have hqTup : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr MB (.pair sE (.pair qPartyE cE))) :=
    cpaQFree _ (Bool.and_eq_true_iff.2 ⟨hnoS, Bool.and_eq_true_iff.2 ⟨hnoQ, hnoC⟩⟩)
  exact mem_of_gsupp_liftReE_let_findB (q + 1)
    (compilePureAuxExpr MB (.pair sE (.pair qPartyE cE)))
    (compilePureAuxExpr MB (CryptoGames.SM.Engine.cGsTrans (.fst (.var .zero))))
    _ hqTup (cpaQFree _ rfl) ρ ho hr1


section IrreducibleFsRecv

theorem fsRecv_pubE_qFree {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr ℓ Pt C Dh encPt encT lam
        (Γ := [.prod (fsRecvStT (ℓ := ℓ) (Pt := Pt)) (.prod fig8HdrT lctT), .prod IdKey IdKey])
        (.snd (.snd (.snd (.var .zero))))) := rfl

theorem fsRecv_retE_qFree {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bCap : ℕ) :
    let inT : Ty (atomicSig ℓ Pt) := .prod fsRecvStT (.prod fig8HdrT lctT)
    let Γ₁ : List (Ty (atomicSig ℓ Pt)) := [lpubT, inT, .prod IdKey IdKey]
    let idx3 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (PlainT :: .prod (ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)) fsRecvStT :: Γ₁) .nat :=
      .fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (.some (.pair (.snd (.var (.succ .zero)))
        (.pair (.ite (.lt idx3 (.nat bCap)) idx3 (.nat bCap))
          (.pair (.var (.succ (.succ .zero))) (.var .zero)))) :
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (PlainT :: .prod (ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)) fsRecvStT :: Γ₁)
          (.opt (.prod fsRecvStT (.prod .nat (.prod lpubT PlainT))))) := rfl

attribute [local irreducible]
  liftReE
  Computational.Proofs.ReductionDsl.Fig8Atomic.unitsPowExpr
  Computational.Proofs.ReductionDsl.Fig8Atomic.chainGenExpr
  Computational.Proofs.ReductionDsl.Fig8Atomic.aeadDecExpr
  Computational.Proofs.ReductionDsl.Fig8Atomic.appAux

/-- Unconditional `gsupp` byte-sum bound on `ckaOpMacro ... (.fsReceive bCap)`. -/
theorem gsupp_ckaOpMacro_fsReceive_sum_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (B0 bCap : ℕ)
    (arg : (Ty.prod (fsRecvStT (ℓ := ℓ) (Pt := Pt)) (.prod fig8HdrT lctT)).denote)
    (ids : IdentityKey × IdentityKey)
    {res : Option (FsRS × ℕ × FsMsg ℓ)}
    (hres : res ∈ gsupp _ Ans (wireEval
      (liftReE C K Dh encPt encT decT lam I hw0
        (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive bCap)))
      (.cons arg (.cons ids .nil))))
    {rs' : FsRS} {i' : ℕ} {pub : (lpubT (ℓ := ℓ) (Pt := Pt)).denote} {pl : Plain ℓ}
    (hsome : res = some (rs', (i', (pub, pl)))) :
    pub.2.1.length + optBytesLen pub.2.2.2 ≤ arg.2.2.2.1.1.length + 8 := by
  let inT : Ty (atomicSig ℓ Pt) := .prod fsRecvStT (.prod fig8HdrT lctT)
  let Γ₁ : List (Ty (atomicSig ℓ Pt)) := [lpubT, inT, .prod IdKey IdKey]
  let pubE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [inT, .prod IdKey IdKey] (.opt lpubT) :=
    Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr ℓ Pt C Dh encPt encT lam
      (.snd (.snd (.snd (.var .zero))))
  let retE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (PlainT :: .prod (ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)) fsRecvStT :: Γ₁)
      (.opt (.prod fsRecvStT (.prod .nat (.prod lpubT PlainT)))) :=
    let idx3 := Expr.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    .some (.pair (.snd (.var (.succ .zero)))
      (.pair (.ite (.lt idx3 (.nat bCap)) idx3 (.nat bCap))
        (.pair (.var (.succ (.succ .zero))) (.var .zero))))
  have hpubEq : pubE.eval (.cons arg (.cons ids .nil)) =
      (Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr ℓ Pt C encT (.var .zero)).eval
        (.cons arg.2.2.2 .nil) := rfl
  suffices hpub : pubE.eval (.cons arg (.cons ids .nil)) = some pub from
    Computational.Proofs.WordRAM.Session.RedFSAuthReach.lPubOfExpr_eval_bytes_sum_le C encT
      arg.2.2.2 (by rwa [← hpubEq])
  have hqPub := fsRecv_pubE_qFree (ℓ := ℓ) (W := W) C K Dh encPt encT decT lam
  have hqRet := fsRecv_retE_qFree (ℓ := ℓ) (W := W) C K Dh encPt encT decT lam bCap
  rw [hsome] at hres
  obtain ⟨pub0, _, _, hpubEval, hfin⟩ :=
    gsupp_liftReE_caseOpt3_ret (e₁ := pubE) (retE := retE) hqPub hqRet (.cons arg (.cons ids .nil))
      hres
  dsimp only [retE] at hfin
  simp only [envGet_zero, envGet_succ, Expr.eval] at hfin
  have hpubEq0 : pub0 = pub := Option.some.inj
    (congrArg
      (Option.map fun x : FsRS × ℕ × (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ => x.2.2.1)
      hfin)
  rw [hpubEval, hpubEq0]

end IrreducibleFsRecv

/-- `GsuppQDom` for `callMacroAux argE (.query g₀ .v0)` when `argE` is `LiftQFree`. -/
private theorem gsuppQDom_callQuery_fs {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {lam : Pt} {hw0 : 0 < w}
    {Ans : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Δ : List (Ty (atomicSig ℓ Pt))} (g₀ : FSAEADTag)
    (argE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadHeaderIface ℓ Pt).dom g₀))
    (hqe : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam argE)
    {P : Env Δ → Prop}
    (hDom : ∀ ρ, P ρ →
      sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam)
        (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
        (.inr (.inr g₀)) (argE.eval ρ)) :
    GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.bind (.ret argE)
          (Comp.query (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) g₀ (.var .zero))))
      (fun ρ y => Ans (.inr (.inr g₀)) (argE.eval ρ) y) := by
  rw [liftReC_bind]
  exact GsuppQDom.bind
    (GsuppQDom.liftRe_ret_qFree (fsaeadHeaderWireBij ℓ Pt) _ hqe
      (Post := fun ρ x => x = argE.eval ρ) fun _ _ => rfl)
    ((liftRe_query_qFree (fsaeadHeaderWireBij ℓ Pt) g₀ (.var .zero) rfl
      fun ρ' hp' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        have hx : x = argE.eval ρ := hp'.2
        subst hx
        exact hDom ρ hp'.1).conseq
      (fun _ h => h) (fun _ _ h => h)
      (fun ρ' y hp' hy => by
        rcases ρ' with _ | ⟨x, ρ⟩
        have hx : x = argE.eval ρ := hp'.2
        subst hx
        exact hy))

section FsCpaQueryHelpers
variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
  {Ans : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}

local notation "FsOO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)
local notation "FsMB" => fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
local notation "FsQDom" =>
  sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam)
    (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
local notation "liftFsC" => liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0

private theorem gsuppQDom_cpa_query_tr {Γ' : List (Ty (FsSig ℓ Pt))}
    (e : Expr FsOO Γ' (.prod (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsHdrSrcTy ℓ Pt) (.base .msg)))
    (hno : exprHasNoOps e = true)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hDom : ∀ ρ, P ρ → FsQDom (.inr (.inr .tr)) ((compilePureAuxExpr FsMB e).eval ρ)) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.query (I := FsAdIface ℓ Pt) .tr e)))
      (fun ρ y => Ans (.inr (.inr .tr)) ((compilePureAuxExpr FsMB e).eval ρ) y) :=
  gsuppQDom_callQuery_fs .tr _ (cpaQFree _ hno) hDom

private theorem gsuppQDom_cpa_query_ch {Γ' : List (Ty (FsSig ℓ Pt))}
    (e : Expr FsOO Γ' (.prod (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsHdrSrcTy ℓ Pt)
      (.prod (.base .msg) (.base .msg))))
    (hno : exprHasNoOps e = true)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hDom : ∀ ρ, P ρ → FsQDom (.inr (.inr .ch)) ((compilePureAuxExpr FsMB e).eval ρ)) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.query (I := FsAdIface ℓ Pt) .ch e)))
      (fun ρ y => Ans (.inr (.inr .ch)) ((compilePureAuxExpr FsMB e).eval ρ) y) :=
  gsuppQDom_callQuery_fs .ch _ (cpaQFree _ hno) hDom

private theorem gsuppQDom_cpa_query_dl {Γ' : List (Ty (FsSig ℓ Pt))}
    (e : Expr FsOO Γ' (.prod (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsHdrSrcTy ℓ Pt) (.base .ct)))
    (hno : exprHasNoOps e = true)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hDom : ∀ ρ, P ρ → FsQDom (.inr (.inr .dl)) ((compilePureAuxExpr FsMB e).eval ρ)) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.query (I := FsAdIface ℓ Pt) .dl e)))
      (fun ρ y => Ans (.inr (.inr .dl)) ((compilePureAuxExpr FsMB e).eval ρ) y) :=
  gsuppQDom_callQuery_fs .dl _ (cpaQFree _ hno) hDom

private theorem gsuppQDom_cpa_query_ij {Γ' : List (Ty (FsSig ℓ Pt))}
    (e : Expr FsOO Γ' (.prod (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsHdrSrcTy ℓ Pt) (.base .ct)))
    (hno : exprHasNoOps e = true)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hDom : ∀ ρ, P ρ → FsQDom (.inr (.inr .ij)) ((compilePureAuxExpr FsMB e).eval ρ)) :
    GsuppQDom Ans FsQDom P (liftFsC (compilePureAuxComp FsMB (.query (I := FsAdIface ℓ Pt) .ij e)))
      (fun ρ y => Ans (.inr (.inr .ij)) ((compilePureAuxExpr FsMB e).eval ρ) y) :=
  gsuppQDom_callQuery_fs .ij _ (cpaQFree _ hno) hDom
end FsCpaQueryHelpers

/-- `GsuppQDom` (`WireQDom`) for `fsFsSendC` (`hooksFSC`). -/
private theorem fsFsSendC_gsuppQDom {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
    {Ans : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Γ' : List (Ty (FsSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsHsSrcTy ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' .nat)
    (ssvE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (.opt (.base .ss)))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsHdrSrcTy ℓ Pt))
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (.opt (.prod (.base .msg) (.base .msg))))
    (hnoH : exprHasNoOps hE = true) (hnoCtx : exprHasNoOps ctxE = true)
    (hnoP : exprHasNoOps pE = true) (hnoSsv : exprHasNoOps ssvE = true)
    (hnoHdr : exprHasNoOps hdrE = true) (hnoM : exprHasNoOps mE = true)
    (hnoPair : exprHasNoOps pairE = true)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
      ((compilePureAuxExpr MB hdrE).eval ρ).1 < 2 ^ 60 ∧
      match (compilePureAuxExpr MB pairE).eval ρ with
      | none =>
          let m0 := (compilePureAuxExpr MB mE).eval ρ
          (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m0.1, m0.2)).length ≤ sessSendMaxF8 ℓ
      | some mp =>
          (BitCodec.encode ((lpubOfV (ℓ := ℓ) (Pt := Pt) mp.1.1, mp.1.2),
            (lpubOfV (ℓ := ℓ) (Pt := Pt) mp.2.1, mp.2.2))).length ≤ sessSendMaxF8 ℓ) :
    GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
          (fsFsSendC 1 hE ctxE pE tE ssvE hdrE mE pairE)))
      (fun _ _ => True) := by
  let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
  have hnoTup : exprHasNoOps
      (.pair hE (.pair ctxE (.pair pE (.pair ssvE (.pair hdrE (.pair mE pairE)))))) = true := by
    simp [AutoSessFig8FsDynSessOK.exprHasNoOps, hnoH, hnoCtx, hnoP, hnoSsv, hnoHdr, hnoM, hnoPair]
  dsimp only [fsFsSendC]
  apply fsCpa_bind (Qa := fun ρ tup => tup = (compilePureAuxExpr MB
    (.pair hE (.pair ctxE (.pair pE (.pair ssvE (.pair hdrE (.pair mE pairE))))))).eval ρ)
  · exact fsCpa_ret_noOp hnoTup fun _ _ => rfl
  apply fsCpa_caseOpt_noOp
  · rfl
  · apply fsCpa_caseOpt_noOp
    · rfl
    · -- External `ssv0 = none`, `fsHsExt h0 = none`
      apply fsCpa_bind (Qa := fun _ _ => True)
      · exact fsCpa_csCr_true (by simp [compTagsIn])
      apply fsCpa_ite_noOp
      · rfl
      · exact fsCpa_ret_true
      apply fsCpa_bind (Qa := fun _ _ => True)
      · apply fsCpa_caseOpt_noOp
        · rfl
        · exact (gsuppQDom_cpa_query_tr _ rfl fun ρ3 hp3 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨tup, ρ0⟩⟩
            obtain ⟨⟨⟨⟨⟨⟨hp0, heq⟩, _⟩, _⟩, _⟩, _⟩, hpairNone⟩ := hp3
            obtain ⟨hhdr60, hmp⟩ := hPre ρ0 hp0
            simp only [envHd_cons, envTl_cons, envGet_zero, envGet_succ, mapVarAux_zero,
              mapVarAux_succ, compilePureAuxExpr, Expr.v1, Expr.eval] at heq hpairNone ⊢
            rw [heq] at hpairNone ⊢
            dsimp only [Expr.eval] at hpairNone ⊢
            rw [hpairNone] at hmp
            exact sessChalQDomWhere_fs_tr hPt n _ hhdr60 hmp).conseq
            (fun _ h => h) (fun _ _ h => h) (fun _ _ _ _ => trivial)
        · exact (gsuppQDom_cpa_query_ch _ rfl fun ρ4 hp4 => by
            rcases ρ4 with _ | ⟨mPair, _ | ⟨_, _ | ⟨tup, ρ0⟩⟩⟩
            obtain ⟨⟨⟨⟨⟨⟨hp0, heq⟩, _⟩, _⟩, _⟩, _⟩, hpairSome⟩ := hp4
            obtain ⟨hhdr60, hmp⟩ := hPre ρ0 hp0
            simp only [envHd_cons, envTl_cons, envGet_zero, envGet_succ, mapVarAux_zero,
              mapVarAux_succ, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2,
              Expr.eval] at heq hpairSome ⊢
            rw [heq] at hpairSome ⊢
            dsimp only [Expr.eval] at hpairSome ⊢
            rw [hpairSome] at hmp
            exact sessChalQDomWhere_fs_ch hPt n _ hhdr60 hmp).conseq
            (fun _ h => h) (fun _ _ h => h) (fun _ _ _ _ => trivial)
      · apply fsCpa_caseOpt_noOp
        · rfl
        · exact fsCpa_ret_true
        · exact fsCpa_ret_true
    · exact fsCpa_ret_true
  · exact fsCpa_ret_true

/-- `GsuppQDom` (`WireQDom`) for `vSendC` (`hooksFSC`). -/
private theorem vSendC_fs_gsuppQDom {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
    {Ans : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    (i : ℕ) {Γ' : List (Ty (FsSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsHsSrcTy ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' .bool)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsVpSrcTy ℓ Pt))
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (.opt (.base .ccoins)))
    (hnoH : exprHasNoOps hE = true) (hnoCtx : exprHasNoOps ctxE = true)
    (hnoP : exprHasNoOps pE = true) (hnoS : exprHasNoOps sE = true)
    (hnoM : exprHasNoOps mE = true) (hnoPair : exprHasNoOps pairE = true)
    (hnoR : exprHasNoOps rE = true)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
      ((compilePureAuxExpr MB sE).eval ρ).2.2.2.2.2.2 ≤ q ∧
      match (compilePureAuxExpr MB pairE).eval ρ with
      | none =>
          let m0 := (compilePureAuxExpr MB mE).eval ρ
          (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m0.1, m0.2)).length ≤ sessSendMaxF8 ℓ
      | some mp =>
          (BitCodec.encode ((lpubOfV (ℓ := ℓ) (Pt := Pt) mp.1.1, mp.1.2),
            (lpubOfV (ℓ := ℓ) (Pt := Pt) mp.2.1, mp.2.2))).length ≤ sessSendMaxF8 ℓ) :
    GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
          (vSendC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) hE ctxE pE sE mE pairE rE)))
      (fun _ _ => True) := by
  let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
  have hnoTup : exprHasNoOps
      (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE (.pair pairE rE)))))) = true := by
    simp [AutoSessFig8FsDynSessOK.exprHasNoOps, hnoH, hnoCtx, hnoP, hnoS, hnoM, hnoPair, hnoR]
  dsimp only [vSendC]
  apply fsCpa_bind (Qa := fun ρ tup => tup = (compilePureAuxExpr MB
    (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE (.pair pairE rE))))))).eval ρ)
  · exact fsCpa_ret_noOp hnoTup fun _ _ => rfl
  apply fsCpa_bind
    (Qa := fun _
        (out1 : (mapTy (fSortCKA ℓ Pt) (.prod (.opt (FsVpSrcTy ℓ Pt)) (FsHsSrcTy ℓ Pt))).denote) =>
      ∀ s1, out1.1 = some s1 → s1.2.2.2.2.2.2 ≤ q + 1)
  · -- `vSendStep1C`
    dsimp only [vSendStep1C]
    apply fsCpa_bind
      (Qa := fun
        (ρ1 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (.prod (FsHsSrcTy ℓ Pt) (.prod (cGsTy (FsVpSrcTy ℓ Pt))
            (.prod .bool (.prod (FsVpSrcTy ℓ Pt) (.prod (.base .msg)
              (.prod (.opt (.prod (.base .msg) (.base .msg))) (.opt (.base .ccoins))))))) :: Γ')))
        (tup1 : (mapTy (fSortCKA ℓ Pt)
          (.prod (FsHsSrcTy ℓ Pt) (.prod (cGsTy (FsVpSrcTy ℓ Pt))
            (.prod .bool (.prod (FsVpSrcTy ℓ Pt) (.opt (.base .ccoins))))))).denote) =>
        tup1.2.2.2.1 = (envHd ρ1).2.2.2.1)
    · apply fsCpa_ret_noOp
      · rfl
      · exact fun ρ1 _ => by rcases ρ1 with _ | ⟨_, _⟩; rfl
    apply fsCpa_ite_noOp
    · rfl
    · apply fsCpa_bind (Qa := fun _ _ => True)
      · exact fsCpa_noQuery_true (by
          simp [hooksFSC, CryptoGames.SM.Construction.fsStartSendC,
            CryptoGames.SM.Construction.rootFSC, CryptoGames.SM.Construction.lookupFC,
            compTagsIn])
      apply fsCpa_caseOpt_noOp
      · rfl
      · apply fsCpa_ret_noOp
        · rfl
        · exact fun _ _ _ hs1 => nomatch hs1
      · apply fsCpa_ret_noOp
        · rfl
        · exact fun ρ4 hp4 s1 hs1 => by
            rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨tup1, _ | ⟨tup0, ρ0⟩⟩⟩⟩
            obtain ⟨⟨⟨⟨⟨hp0, heq0⟩, hsEq⟩, _⟩, _⟩, _⟩ := hp4
            have htc0 : ((compilePureAuxExpr MB sE).eval ρ0).2.2.2.2.2.2 ≤ q := (hPre ρ0 hp0).1
            dsimp only [MB, vpMk, vpTcurNat, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2,
              Expr.v3, Expr.eval] at heq0 hsEq hs1 htc0
            simp only [envHd_cons, envTl_cons, envGet_zero, envGet_succ, mapVarAux_zero,
              mapVarAux_succ] at heq0 hsEq hs1
            have hs1Eq := Option.some.inj hs1.symm
            rw [hs1Eq, hsEq, heq0]
            exact Nat.succ_le_succ htc0
    · apply fsCpa_ret_noOp
      · rfl
      · exact fun ρ2 hp2 s1 hs1 => by
          rcases ρ2 with _ | ⟨tup1, _ | ⟨tup0, ρ0⟩⟩
          obtain ⟨⟨⟨hp0, heq0⟩, hsEq⟩, _⟩ := hp2
          have htc0 : ((compilePureAuxExpr MB sE).eval ρ0).2.2.2.2.2.2 ≤ q := (hPre ρ0 hp0).1
          dsimp only [MB, compilePureAuxExpr, Expr.v0, Expr.eval] at heq0 hsEq hs1 htc0
          simp only [envHd_cons, envTl_cons, envGet_zero, mapVarAux_zero] at heq0 hsEq hs1
          have hs1Eq := Option.some.inj hs1.symm
          rw [hs1Eq, hsEq, heq0]
          exact Nat.le_succ_of_le htc0
  · -- `match step1`
    apply fsCpa_caseOpt_noOp
    · rfl
    · exact fsCpa_ret_true
    apply fsCpa_caseOpt_noOp
    · rfl
    · exact fsCpa_ret_true
    apply fsCpa_bind (Qa := fun _ _ => True)
    · dsimp only [hooksFSC]
      exact fsFsSendC_gsuppQDom hPt _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl fun ρ4 hp4 => by
        rcases ρ4 with _ | ⟨v, _ | ⟨s1, _ | ⟨out1, _ | ⟨tup0, ρ0⟩⟩⟩⟩
        obtain ⟨⟨⟨⟨hp0, heq0⟩, hout1⟩, hs1Eq⟩, _⟩ := hp4
        dsimp only [MB, compilePureAuxExpr, Expr.v0, Expr.eval] at heq0 hs1Eq
        simp only [envHd_cons, envTl_cons, envGet_zero, mapVarAux_zero] at heq0 hs1Eq
        have hs1 := hout1 s1 hs1Eq
        obtain ⟨_, hmp⟩ := hPre ρ0 hp0
        have h32_60 : (2 ^ 32 : ℕ) ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) (by decide)
        dsimp only [MB, vpTcurNat, compilePureAuxExpr, Expr.v1, Expr.v3, Expr.eval] at hmp ⊢
        simp only [envGet_zero, envGet_succ, mapVarAux_zero, mapVarAux_succ]
        rw [heq0]
        dsimp only
        have h32 : q + 1 < 2 ^ 32 := by omega
        exact ⟨lt_of_le_of_lt hs1 (lt_of_lt_of_le h32 h32_60), hmp⟩
    · apply fsCpa_caseOpt_noOp
      · rfl
      · exact fsCpa_ret_true
      · exact fsCpa_ret_true

/-- Tight arm-1 message predicate (`msg40` OR `≤ sessQueryMaxF8 ℓ n / 9 + 8`). -/
private def TightArm1Msg (ℓ n : ℕ) (m : FsMsg ℓ) : Prop :=
  9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25 ∨
    m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8

private theorem fig8TightArm1_of_tightMsg {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] (hw192 : w ≤ 192)
    {t : (Fig8G Pt ℓ).Domain} {rr : CRR ℓ Pt}
    (hm : Fig8RMatch t (.inr (.inl (some rr))))
    (hvf : ValFitsW w (aEnc ℓ Pt) (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)) rr)
    (hmsg : ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' → TightArm1Msg ℓ n m') :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  refine fig8TightArm1_of_msg40 hw192 hm hvf fun ep idx mo m' hrr hmo => ?_
  rcases hmsg ep idx mo m' hrr hmo with h40 | hval
  · exact h40
  · have hwlen : 9 * (sessQueryMaxF8 ℓ n / 9) ≤ 2 * n + 36 * ℓ + 2 ^ 22 :=
      Nat.mul_div_le (sessQueryMaxF8 ℓ n) 9
    have h22 : (2 ^ 22 : ℕ) = 4194304 := rfl
    have h25 : (2 ^ 25 : ℕ) = 33554432 := rfl
    omega

/-- `GsuppQDom` (`WireQDom` + `TightArm1Msg`) for `fsFsRecvC` (`hooksFSC`). -/
private theorem fsFsRecvC_gsuppQDom {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
    {Γ' : List (Ty (FsSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsHsSrcTy ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' .nat)
    (rsvE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (.opt (.base .rs)))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsHdrSrcTy ℓ Pt))
    (eE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (.base .ct))
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (.opt cRecTy))
    (hnoH : exprHasNoOps hE = true) (hnoRsv : exprHasNoOps rsvE = true)
    (hnoHdr : exprHasNoOps hdrE = true) (hnoE : exprHasNoOps eE = true)
    (hnoRec : exprHasNoOps recE = true)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
      let hdr0 := (compilePureAuxExpr MB hdrE).eval ρ
      let e0 := (compilePureAuxExpr MB eE).eval ρ
      let rec0 := (compilePureAuxExpr MB recE).eval ρ
      hdr0.1 < 2 ^ 60 ∧ e0.1 < 2 ^ 60 ∧
      (BitCodec.encode (hdr0, lctOfV (ℓ := ℓ) (Pt := Pt) e0)).length ≤ sessQueryMaxF8 ℓ n ∧
      e0.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9 ∧
      (∀ r, rec0 = some r → fsMOK r.2.1)) :
    let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
          (fsFsRecvC (q + 1) (fsB0 q) hE ctxE pE tE rsvE hdrE eE recE)))
      (fun _ out => ∀ inner v' idx mOut,
        out.1 = some inner → inner = some (v', (idx, mOut)) → TightArm1Msg ℓ n mOut) := by
  intro Ans
  let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
  have hqTup : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr MB (.pair hE (.pair rsvE (.pair hdrE (.pair eE recE))))) :=
    cpaQFree _ (by
      simp [AutoSessFig8FsDynSessOK.exprHasNoOps, hnoH, hnoRsv, hnoHdr, hnoE, hnoRec])
  let retRecvTy : Ty (FsSig ℓ Pt) :=
    .prod (.opt (.opt (.prod (.opt (.base .rs)) (.prod .nat (.base .msg))))) (FsHsSrcTy ℓ Pt)
  let elemRecvTy : Ty (FsSig ℓ Pt) := .prod (.base .rs) (.prod .nat (.base .msg))
  let O_cka := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)
  let I_cka := fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
  -- Shared helper for the two local `CKAOp.fsReceive (fsB0 q)` branches
  have hLocalRecv : ∀ {Γ₁ : List (Ty (FsSig ℓ Pt))}
      (rsE1 : Expr O_cka Γ₁ (.base .rs))
      (hdrE1 : Expr O_cka Γ₁ (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsHdrSrcTy ℓ Pt))
      (eE1 : Expr O_cka Γ₁ (.base .ct))
      (hno1 : exprHasNoOps rsE1 = true) (hno2 : exprHasNoOps hdrE1 = true)
      (hno3 : exprHasNoOps eE1 = true)
      {P₁ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ₁) → Prop}
      (heLen : ∀ ρ₁, P₁ ρ₁ →
        ((compilePureAuxExpr MB eE1).eval ρ₁).2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9)
      {nBr : Comp O_cka I_cka Γ₁ retRecvTy}
      {sBr : Comp O_cka I_cka (elemRecvTy :: Γ₁) retRecvTy}
      (hnBr : GsuppQDom Ans
        (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
        (fun ρ₁ => P₁ ρ₁ ∧ True)
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxComp MB nBr))
        (fun _ (out : (mapTy MB.fSort retRecvTy).denote) => ∀ inner v' idx mOut,
          out.1 = some inner → inner = some (v', (idx, mOut)) → TightArm1Msg ℓ n mOut))
      (hsBr : GsuppQDom Ans
        (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
        (fun (ρ₂ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (elemRecvTy :: Γ₁))) =>
          P₁ (envTl ρ₂) ∧ TightArm1Msg ℓ n (envHd ρ₂).2.2)
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxComp MB sBr))
        (fun _ (out : (mapTy MB.fSort retRecvTy).denote) => ∀ inner v' idx mOut,
          out.1 = some inner → inner = some (v', (idx, mOut)) → TightArm1Msg ℓ n mOut)),
      GsuppQDom Ans
        (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P₁
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxComp MB
            (.caseOpt (Expr.op (O := O_cka) (CKAOp.fsReceive (fsB0 q))
              (.pair rsE1 (.pair hdrE1 eE1))) nBr sBr)))
        (fun _ (out : (mapTy MB.fSort retRecvTy).denote) => ∀ inner v' idx mOut,
          out.1 = some inner → inner = some (v', (idx, mOut)) → TightArm1Msg ℓ n mOut) := by
    intro Γ₁ rsE1 hdrE1 eE1 hno1 hno2 hno3 P₁ heLen nBr sBr hnBr hsBr
    refine fsCpa_caseOpt_any
      (Qa := fun _ (o : Option (FsRS × ℕ × FsMsg ℓ)) => ∀ x, o = some x → TightArm1Msg ℓ n x.2.2)
      (AutoSessFig8FsDynQDomBase.GsuppQDom.mk_local fun ρ₁ hp₁ =>
        ⟨wireQDom_liftReE (fsaeadHeaderWireBij ℓ Pt) Ans (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) _ ρ₁,
          fun o ho x hx => by
            have hqArg1 : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
                (compilePureAuxExpr MB (.pair rsE1 (.pair hdrE1 eE1))) :=
              cpaQFree _ (Bool.and_eq_true_iff.2 ⟨hno1, Bool.and_eq_true_iff.2 ⟨hno2, hno3⟩⟩)
            have hmacro := mem_gsupp_liftReE_cpa_op MB (CKAOp.fsReceive (fsB0 q))
              (.pair rsE1 (.pair hdrE1 eE1)) hqArg1 ρ₁ ho
            rcases x with ⟨rs', i', pub, pl⟩
            have hsum := gsupp_ckaOpMacro_fsReceive_sum_le (fsB0 q) (fsB0 q)
              ((compilePureAuxExpr MB (.pair rsE1 (.pair hdrE1 eE1))).eval ρ₁) _ hmacro hx
            dsimp only [compilePureAuxExpr, Expr.eval] at hsum
            have he0 := heLen ρ₁ hp₁
            dsimp only [TightArm1Msg]
            exact Or.inr (by omega)⟩)
      (hnBr.conseq (fun _ ⟨hp₁, _⟩ => ⟨hp₁, trivial⟩) (fun _ _ h => h) (fun _ _ _ h => h))
      (hsBr.conseq (fun _ ⟨hp₁, hm⟩ => ⟨hp₁, hm _ rfl⟩) (fun _ _ h => h) (fun _ _ _ h => h))
  have hnoTup : exprHasNoOps (.pair hE (.pair rsvE (.pair hdrE (.pair eE recE)))) = true := by
    simp [AutoSessFig8FsDynSessOK.exprHasNoOps, hnoH, hnoRsv, hnoHdr, hnoE, hnoRec]
  dsimp only [fsFsRecvC]
  apply fsCpa_bind (Qa := fun ρ tup => tup = (compilePureAuxExpr MB
    (.pair hE (.pair rsvE (.pair hdrE (.pair eE recE))))).eval ρ)
  · exact fsCpa_ret_noOp hnoTup fun _ _ => rfl
  apply fsCpa_caseOpt_noOp
  · rfl
  · -- `rsv0 = none`: `match fsHsExt h0`
    apply fsCpa_caseOpt_noOp
    · rfl
    · -- External `.dl` / `.ij`
      apply fsCpa_bind
        (Qa := fun _ resOpt => ∀ idx m, resOpt = some (.inr (idx, some m)) →
          9 * m.1.2.1.length + 9 * optBytesLen m.1.2.2.2 ≤ 2 * n + 40 * ℓ + 2 ^ 25)
      · apply fsCpa_caseOpt_any (Qa := fun _ _ => True)
        · exact AutoSessFig8FsDynQDomBase.GsuppQDom.mk_local fun ρ2 _ =>
            ⟨wireQDom_liftReE (fsaeadHeaderWireBij ℓ Pt) Ans (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) _ ρ2, fun _ _ => trivial⟩
        · -- `matched = none` → `.ij`
          exact (gsuppQDom_cpa_query_ij _ rfl fun ρ2 hp2 => by
            rcases ρ2 with _ | ⟨tup, ρ0⟩
            obtain ⟨⟨⟨⟨hp0, heq⟩, _⟩, _⟩, _⟩ := hp2
            obtain ⟨hhdr60, he60, hcLen, _, _⟩ := hPre ρ0 hp0
            simp only [envHd_cons, envTl_cons, envGet_zero, mapVarAux_zero, compilePureAuxExpr,
              Expr.v0, Expr.eval] at heq ⊢
            rw [heq]
            exact sessChalQDomWhere_fs_ij n _ hhdr60 he60 hcLen).conseq
            (fun _ h => h) (fun _ _ h => h)
            (fun _ y _ hy idx m hyEq => by subst hyEq; exact fsCertAns_ij_msg40 (hw0 := hw0) hy)
        · -- `matched = some _` → `.dl`
          exact (gsuppQDom_cpa_query_dl _ rfl fun ρ3 hp3 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨tup, ρ0⟩⟩
            obtain ⟨⟨⟨⟨hp0, heq⟩, _⟩, _⟩, _⟩ := hp3
            obtain ⟨hhdr60, he60, hcLen, _, _⟩ := hPre ρ0 hp0
            simp only [envHd_cons, envTl_cons, envGet_zero, envGet_succ, mapVarAux_zero,
              mapVarAux_succ, compilePureAuxExpr, Expr.v1, Expr.eval] at heq ⊢
            rw [heq]
            exact sessChalQDomWhere_fs_dl n _ hhdr60 he60 hcLen).conseq
            (fun _ h => h) (fun _ _ h => h)
            (fun _ y _ hy idx m hyEq => by subst hyEq; exact fsCertAns_dl_msg40 (hw0 := hw0) hy)
      · -- `match resOpt`
        apply fsCpa_caseOpt_noOp
        · rfl
        · apply fsCpa_ret_noOp
          · rfl
          · exact fun _ _ _ _ _ _ h => nomatch h
        · apply fsCpa_caseSum_noOp
          · rfl
          · apply fsCpa_ret_noOp
            · rfl
            · exact fun _ _ _ _ _ _ h1 h2 => by
                dsimp only [compilePureAuxExpr, Expr.eval] at h1
                injection h1 with h1; rw [← h1] at h2; cases h2
          · apply fsCpa_ret_pair_fst_noOp
            · rfl
            · exact fun ρ5 hp5 v hv1 inner v' idx mOut h1 h2 => by
                rw [hv1] at h1
                rcases ρ5 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨resOpt, _ | ⟨tup, ρ0⟩⟩⟩⟩
                obtain ⟨⟨⟨⟨⟨⟨hp0, heq⟩, _⟩, _⟩, hresPost⟩, hsomeEq⟩, hinrEq⟩ := hp5
                obtain ⟨_, _, _, _, hrecOK⟩ := hPre ρ0 hp0
                simp only [envHd_cons, envTl_cons, envGet_zero, envGet_succ, mapVarAux_zero,
                  mapVarAux_succ, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v3,
                  Expr.eval] at h1 heq hsomeEq hinrEq
                cases mo' with
                | none =>
                    cases hrec : tup.2.2.2.2 with
                    | none => rw [hrec] at h1; cases h1
                    | some r =>
                        rw [hrec] at h1
                        injection h1 with h1
                        rw [← h1] at h2
                        injection h2 with h2
                        injection h2 with _ h2
                        injection h2 with _ hmEq
                        rw [← hmEq]
                        have hrec0 : (compilePureAuxExpr MB recE).eval ρ0 = some r := by
                          rw [← hrec, heq]
                        exact Or.inl (fsMOK_msg40 hℓ (hrecOK r hrec0))
                | some msg =>
                    injection h1 with h1
                    rw [← h1] at h2
                    injection h2 with h2
                    injection h2 with _ h2
                    injection h2 with _ hmEq
                    rw [← hmEq]
                    have hresEq : resOpt = some (.inr (msgIdx, some msg)) := by
                      rw [hsomeEq, hinrEq]
                    exact Or.inl (hresPost msgIdx msg hresEq)
    · -- `fsHsExt h0 = some (ss, rs)` → local `fsReceive`
      refine hLocalRecv _ _ _ rfl rfl rfl
        (fun ρ3 hp3 => by
          rcases ρ3 with _ | ⟨_, _ | ⟨tup, ρ0⟩⟩
          obtain ⟨⟨⟨hp0, heq⟩, _⟩, _⟩ := hp3
          have he := (hPre ρ0 hp0).2.2.2.1
          simp only [envHd_cons, envTl_cons, envGet_zero, envGet_succ, mapVarAux_zero,
            mapVarAux_succ, compilePureAuxExpr, Expr.v1, Expr.eval] at heq ⊢
          rw [heq]; exact he) ?_ ?_
      · apply fsCpa_ret_pair_fst_noOp
        · rfl
        · exact fun _ _ v hv1 _ _ _ _ h1 h2 => by
            rw [hv1] at h1
            dsimp only [compilePureAuxExpr, Expr.eval] at h1
            injection h1 with h1; rw [← h1] at h2; cases h2
      · apply fsCpa_ret_pair_fst_noOp
        · rfl
        · exact fun ρ4 hp4 v hv1 _ _ _ mOut h1 h2 => by
            rw [hv1] at h1
            rcases ρ4 with _ | ⟨⟨rs', idx0, m0⟩, _⟩
            simp only [envGet_zero, mapVarAux_zero, compilePureAuxExpr, Expr.v0, Expr.eval] at h1
            injection h1 with h1
            rw [← h1] at h2
            injection h2 with h2
            injection h2 with _ h2
            injection h2 with _ hmEq
            rw [← hmEq]
            exact hp4.2
  · -- `rsv0 = some rs` → local `fsReceive`
    refine hLocalRecv _ _ _ rfl rfl rfl
      (fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨_, _ | ⟨tup, ρ0⟩⟩
        obtain ⟨⟨hp0, heq⟩, _⟩ := hp2
        have he := (hPre ρ0 hp0).2.2.2.1
        simp only [envHd_cons, envTl_cons, envGet_zero, envGet_succ, mapVarAux_zero,
          mapVarAux_succ, compilePureAuxExpr, Expr.v1, Expr.eval] at heq ⊢
        rw [heq]; exact he) ?_ ?_
    · apply fsCpa_ret_noOp
      · rfl
      · exact fun _ _ _ _ _ _ h1 h2 => by
          dsimp only [compilePureAuxExpr, Expr.eval] at h1
          injection h1 with h1; rw [← h1] at h2; cases h2
    · apply fsCpa_ret_noOp
      · rfl
      · exact fun ρ3 hp3 _ _ _ mOut h1 h2 => by
          rcases ρ3 with _ | ⟨⟨rs', idx0, m0⟩, _⟩
          simp only [envGet_zero, mapVarAux_zero, compilePureAuxExpr, Expr.v0, Expr.eval] at h1
          injection h1 with h1
          rw [← h1] at h2
          injection h2 with h2
          injection h2 with _ h2
          injection h2 with _ hmEq
          rw [← hmEq]
          exact hp3.2

/-- `GsuppQDom` (`WireQDom` + `TightArm1Msg`) for `vRecvC` (`hooksFSC`). -/
private theorem vRecvC_fs_gsuppQDom {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
    (i : ℕ) {Γ' : List (Ty (FsSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsHsSrcTy ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' .bool)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsVpSrcTy ℓ Pt))
    (cE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsHdrCtSrcTy ℓ Pt))
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (.opt cRecTy))
    (hnoH : exprHasNoOps hE = true) (hnoCtx : exprHasNoOps ctxE = true)
    (hnoP : exprHasNoOps pE = true) (hnoS : exprHasNoOps sE = true)
    (hnoC : exprHasNoOps cE = true) (hnoRec : exprHasNoOps recE = true)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
      let c0 := (compilePureAuxExpr MB cE).eval ρ
      let rec0 := (compilePureAuxExpr MB recE).eval ρ
      c0.1.1 < 2 ^ 60 ∧ c0.2.1 < 2 ^ 60 ∧
      (BitCodec.encode (c0.1, lctOfV (ℓ := ℓ) (Pt := Pt) c0.2)).length ≤ sessQueryMaxF8 ℓ n ∧
      c0.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9 ∧
      (∀ r, rec0 = some r → fsMOK r.2.1)) :
    let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
          (vRecvC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) hE ctxE pE sE cE recE)))
      (fun _ out => ∀ inner s2 t0 idx mOut,
        out.1 = some inner → inner = some (s2, (t0, (idx, mOut))) → TightArm1Msg ℓ n mOut) := by
  intro Ans
  let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
  have hnoTup : exprHasNoOps (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE))))) = true := by
    simp [AutoSessFig8FsDynSessOK.exprHasNoOps, hnoH, hnoCtx, hnoP, hnoS, hnoC, hnoRec]
  dsimp only [vRecvC]
  apply fsCpa_bind (Qa := fun ρ tup => tup = (compilePureAuxExpr MB
    (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE)))))).eval ρ)
  · exact fsCpa_ret_noOp hnoTup fun _ _ => rfl
  apply fsCpa_ite_noOp
  · rfl
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun _ _ _ _ _ _ _ h1 h2 => by
        dsimp only [compilePureAuxExpr, Expr.eval] at h1
        injection h1 with h1; rw [← h1] at h2; cases h2
  · apply fsCpa_bind (Qa := fun _ _ => True)
    · exact fsCpa_noQuery_true (by
        simp [vRecvStep1C, hooksFSC, CryptoGames.SM.Construction.fsStartRecvC,
          CryptoGames.SM.Construction.lookupFC, compTagsIn])
    apply fsCpa_caseOpt_noOp
    · rfl
    · apply fsCpa_ret_noOp
      · rfl
      · exact fun _ _ _ _ _ _ _ h => nomatch h
    · apply fsCpa_caseOpt_noOp
      · rfl
      · apply fsCpa_ret_noOp
        · rfl
        · exact fun _ _ _ _ _ _ _ h1 h2 => by
            dsimp only [compilePureAuxExpr, Expr.eval] at h1
            injection h1 with h1; rw [← h1] at h2; cases h2
      · apply fsCpa_caseOpt_noOp
        · rfl
        · apply fsCpa_ret_noOp
          · rfl
          · exact fun _ _ _ _ _ _ _ h1 h2 => by
              dsimp only [compilePureAuxExpr, Expr.eval] at h1
              injection h1 with h1; rw [← h1] at h2; cases h2
        · apply fsCpa_bind
            (Qa := fun _
              (out : Option (Option (Option FsRS × ℕ × FsMsg ℓ)) ×
                (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsHsSrcTy ℓ Pt)).denote) =>
              ∀ inner v' idx mOut,
                out.1 = some inner → inner = some (v', (idx, mOut)) → TightArm1Msg ℓ n mOut)
          · exact fsFsRecvC_gsuppQDom hℓ _ Expr.v4.snd.fst Expr.v4.snd.snd.fst
              Expr.v4.snd.snd.snd.snd.fst.fst.fst _ _ _ _ rfl rfl rfl rfl rfl fun ρ5 hp5 => by
              rcases ρ5 with _ | ⟨v, _ | ⟨s1, _ | ⟨step1Inner, _ | ⟨out1, _ | ⟨tup0, ρ0⟩⟩⟩⟩⟩
              obtain ⟨⟨⟨⟨⟨⟨hp0, heq0⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hp5
              have h0 := hPre ρ0 hp0
              simp only [envHd_cons, envTl_cons, compilePureAuxExpr, Expr.eval] at heq0 ⊢
              rw [heq0]
              exact h0
          · apply fsCpa_caseOpt_noOp
            · rfl
            · apply fsCpa_ret_noOp
              · rfl
              · exact fun _ _ _ _ _ _ _ h => nomatch h
            · apply fsCpa_caseOpt_noOp
              · rfl
              · apply fsCpa_ret_noOp
                · rfl
                · exact fun _ _ _ _ _ _ _ h1 h2 => by
                    dsimp only [compilePureAuxExpr, Expr.eval] at h1
                    injection h1 with h1; rw [← h1] at h2; cases h2
              · apply fsCpa_ret_noOp
                · rfl
                · exact fun ρ8 hp8 _ _ _ _ mOut h1 h2 => by
                    rcases ρ8 with _ | ⟨⟨v', idx, m0⟩, _ | ⟨resInner, _ | ⟨resOut, _⟩⟩⟩
                    obtain ⟨⟨⟨_, hpost⟩, hsome1⟩, hsome2⟩ := hp8
                    simp only [envHd_cons, envTl_cons, envGet_zero, envGet_succ, mapVarAux_zero,
                      mapVarAux_succ, compilePureAuxExpr, Expr.v0, Expr.v2,
                      Expr.eval] at h1 hsome1 hsome2
                    injection h1 with h1
                    rw [← h1] at h2
                    injection h2 with h2
                    injection h2 with _ h2
                    injection h2 with _ h2
                    injection h2 with _ hmEq
                    rw [← hmEq]
                    exact hpost resInner v' idx m0 hsome1 hsome2

/-- Unpacks `sessFig8QPred` + `adaptQVal` on the 5 `Fig8G` arms. -/
private theorem adaptQVal_qPred_unpack {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (t : (Fig8G Pt ℓ).Domain) (hq : sessFig8QPred ℓ n t) :
    match adaptQVal (ℓ := ℓ) (Pt := Pt) ((fig8SmCodec ℓ Pt).qenc t) with
    | .inl (.inl (.inl (.inl x))) =>
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.1.1, x.2.1.2)).length ≤ sessSendMaxF8 ℓ
    | .inl (.inl (.inl (.inr x))) =>
        (BitCodec.encode ((lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.1.1, x.2.1.2),
          (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.2.1.1, x.2.2.1.2))).length ≤ sessSendMaxF8 ℓ
    | .inl (.inl (.inr x)) =>
        x.2.1.1 < 2 ^ 60 ∧ x.2.2.1 < 2 ^ 60 ∧
        (BitCodec.encode (x.2.1, lctOfV (ℓ := ℓ) (Pt := Pt) x.2.2)).length ≤ sessQueryMaxF8 ℓ n ∧
        x.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9
    | .inl (.inr x) =>
        x.2.1.1 < 2 ^ 60 ∧ x.2.2.1 < 2 ^ 60 ∧
        (BitCodec.encode (x.2.1, lctOfV (ℓ := ℓ) (Pt := Pt) x.2.2)).length ≤ sessQueryMaxF8 ℓ n ∧
        x.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9
    | .inr _ => True := by
  obtain ⟨hfit, _, hlt60⟩ := hq
  rcases t with (((⟨p, ⟨pub, pl⟩, r⟩ | ⟨p, ⟨pub0, pl0⟩, ⟨pub1, pl1⟩, r⟩) |
      ⟨p, hdr, idx, ⟨raw, tag⟩, salt⟩) | ⟨p, hdr, idx, ⟨raw, tag⟩, salt⟩) | p
  · dsimp only [fig8SmCodec, adaptQVal, fig8QueryFit] at hfit ⊢
    rw [Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV]
    simp only [encode_sum_inl, List.length_cons, encode_prod_length] at hfit ⊢
    omega
  · dsimp only [fig8SmCodec, adaptQVal, fig8QueryFit] at hfit ⊢
    rw [Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV,
        Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV]
    simp only [encode_sum_inl, encode_sum_inr, List.length_cons, encode_prod_length] at hfit ⊢
    omega
  · dsimp only [fig8SmCodec, adaptQVal, ReductionDsl.fig8CtV, fig8QueryFit] at hfit hlt60 ⊢
    rw [Computational.Proofs.ReductionDsl.Fig8Atomic.lctOfV_lctV]
    simp only [encode_sum_inl, encode_sum_inr, List.length_cons] at hfit
    rw [encode_prod_length (p, _)] at hfit
    have hcLen : (BitCodec.encode (hdr, (idx, ((raw, tag), salt)))).length ≤ sessQueryMaxF8 ℓ n := by
      dsimp only at hfit; omega
    have hraw9 : raw.length * 9 ≤ sessQueryMaxF8 ℓ n := by
      have h1 := hcLen
      rw [encode_prod_length] at h1
      have h2 : (BitCodec.encode (idx, ((raw, tag), salt))).length =
          (BitCodec.encode idx).length + (9 * raw.length + 1) + 320 := by
        rw [← Computational.Proofs.ReductionDsl.Fig8Atomic.lctOfV_lctV (ℓ := ℓ) (Pt := Pt)
            (idx, ((raw, tag), salt)), encode_lctOfV_len_eq]
        dsimp only [ReductionDsl.lctV, ReductionDsl.wireSaltCtV]
      rw [h2] at h1
      omega
    dsimp only [ReductionDsl.lctV, ReductionDsl.wireSaltCtV]
    exact ⟨hlt60.1, hlt60.2, hcLen, Nat.le_div_iff_mul_le (by decide) |>.2 hraw9⟩
  · dsimp only [fig8SmCodec, adaptQVal, ReductionDsl.fig8CtV, fig8QueryFit] at hfit hlt60 ⊢
    rw [Computational.Proofs.ReductionDsl.Fig8Atomic.lctOfV_lctV]
    simp only [encode_sum_inl, encode_sum_inr, List.length_cons] at hfit
    rw [encode_prod_length (p, _)] at hfit
    have hcLen : (BitCodec.encode (hdr, (idx, ((raw, tag), salt)))).length ≤ sessQueryMaxF8 ℓ n := by
      dsimp only at hfit; omega
    have hraw9 : raw.length * 9 ≤ sessQueryMaxF8 ℓ n := by
      have h1 := hcLen
      rw [encode_prod_length] at h1
      have h2 : (BitCodec.encode (idx, ((raw, tag), salt))).length =
          (BitCodec.encode idx).length + (9 * raw.length + 1) + 320 := by
        rw [← Computational.Proofs.ReductionDsl.Fig8Atomic.lctOfV_lctV (ℓ := ℓ) (Pt := Pt)
            (idx, ((raw, tag), salt)), encode_lctOfV_len_eq]
        dsimp only [ReductionDsl.lctV, ReductionDsl.wireSaltCtV]
      rw [h2] at h1
      omega
    dsimp only [ReductionDsl.lctV, ReductionDsl.wireSaltCtV]
    exact ⟨hlt60.1, hlt60.2, hcLen, Nat.le_div_iff_mul_le (by decide) |>.2 hraw9⟩
  · exact trivial

private theorem cLeakE_eval_fst {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ' : List (Ty (FsSig ℓ Pt))}
    (gE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (cGsTy (FsVpSrcTy ℓ Pt)))
    (lE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' .nat)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')) :
    ((compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.Engine.cLeakE gE lE)).eval ρ).1 =
    ((compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
      gE).eval ρ).1 := rfl

private theorem cEpMgmtE_eval_some_fst {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ' : List (Ty (FsSig ℓ Pt))} (Δ qep : ℕ)
    (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE badE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' .bool)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'))
    {s1_gs : (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (cGsTy (FsVpSrcTy ℓ Pt))).denote}
    (h : (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
      (cEpMgmtE Δ qep sE pE badE)).eval ρ = some s1_gs) :
    s1_gs.1 = ((compilePureAuxExpr
      (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))) sE).eval ρ).1 := by
  let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
  let tup := ((compilePureAuxExpr MB sE).eval ρ,
    ((compilePureAuxExpr MB pE).eval ρ, (compilePureAuxExpr MB badE).eval ρ))
  let ρ1 : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (.prod (cGsTy (FsVpSrcTy ℓ Pt)) (.prod .bool .bool) :: Γ')) := .cons tup ρ
  let c1 := (compilePureAuxExpr MB
    (sendsInE Expr.v0.snd.fst ((pGet (cGsEpoch Expr.v0.fst) Expr.v0.snd.fst).add (Expr.nat 1)))).eval ρ1
  let c2 := (compilePureAuxExpr MB
    ((Expr.nat qep).lt ((pGet (cGsEpoch Expr.v0.fst) Expr.v0.snd.fst).add (Expr.nat 1)))).eval ρ1
  let c3 := (compilePureAuxExpr MB
    (Expr.v0.snd.snd.and (cSafeChE Δ Expr.v0.fst Expr.v0.snd.fst).not)).eval ρ1
  let c4 := (compilePureAuxExpr MB
    ((Expr.nat qep).lt (pGet (cGsEpoch Expr.v0.fst) Expr.v0.snd.fst))).eval ρ1
  let leakVal := (compilePureAuxExpr MB
    (CryptoGames.SM.Engine.cLeakE Expr.v0.fst
      ((pGet (cGsEpoch Expr.v0.fst) Expr.v0.snd.fst).add (Expr.nat 1)))).eval ρ1
  have hleak1 : leakVal.1 = tup.1.1 := cLeakE_eval_fst Expr.v0.fst _ ρ1
  change (if c1 = true then
      if c2 = true then none
      else
        let g' := if c3 = true then leakVal else tup.1
        some ((compilePureAuxExpr MB
          (CryptoGames.SM.Engine.cGsMk (cGsSt Expr.v0) (cGsB Expr.v0) (cGsWin Expr.v0)
            (CryptoGames.SM.pSet (cGsEpoch Expr.v0) Expr.v1.snd.fst
              ((pGet (cGsEpoch Expr.v0) Expr.v1.snd.fst).add (Expr.nat 1)))
            (CryptoGames.SM.pSet (cGsIdx Expr.v0) Expr.v1.snd.fst (Expr.nat 0))
            (CryptoGames.SM.Engine.cGsTL Expr.v0)
            (CryptoGames.SM.Engine.cGsTrans Expr.v0) (CryptoGames.SM.Engine.cGsChall Expr.v0)
            (CryptoGames.SM.Engine.cGsComp Expr.v0) (CryptoGames.SM.Engine.cGsMaxAcc Expr.v0)
            (CryptoGames.SM.Engine.cGsLeaks Expr.v0) (CryptoGames.SM.Engine.cGsCorrs Expr.v0))).eval
            (.cons g' ρ1))
    else
      if c4 = true then none else some tup.1) = some s1_gs at h
  cases hc1 : c1
  · rw [hc1] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hc4 : c4
    · rw [hc4] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact congrArg Prod.fst (Option.some.inj h).symm
    · rw [hc4] at h
      exact nomatch h
  · rw [hc1] at h
    simp only [↓reduceIte] at h
    cases hc2 : c2
    · rw [hc2] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hs1 := Option.some.inj h
      rw [← hs1]
      dsimp only [CryptoGames.SM.Engine.cGsMk, cGsSt, compilePureAuxExpr, Expr.v0, Expr.eval,
        envGet_zero, mapVarAux_zero]
      cases c3 <;> [exact rfl; exact hleak1]
    · rw [hc2] at h
      exact nomatch h

private theorem transmitEC_wireQDom {ℓ w n q qep' i : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
    {Γ' : List (Ty (FsSig ℓ Pt))}
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsEsSrcTy ℓ Pt))
    (xE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (hnoEs : exprHasNoOps esE = true) (hnoX : exprHasNoOps xE = true)
    (es0 : FsEs ℓ Pt)
    (x0 : Bool × FsMsg ℓ × Option (BitVec 256))
    (hVpTcur : ∀ p0 : Bool,
      (if p0 = true then es0.1.1.2 else es0.1.1.1).2.2.2.2.2.2 ≤ q)
    (hxMsg : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x0.2.1.1, x0.2.1.2)).length ≤
      sessSendMaxF8 ℓ)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'))
    (hesEval : (compilePureAuxExpr
      (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))) esE).eval ρ = es0)
    (hxEval : (compilePureAuxExpr
      (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))) xE).eval ρ = x0) :
    let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    WireQDom _ Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB
          (transmitEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
            (q + 1) (2 + 1) qep' (redFsPolUni 1 i) esE xE))) ρ) := by
  intro Ans MB
  have hnoPair : exprHasNoOps (.pair esE xE) = true := Bool.and_eq_true_iff.2 ⟨hnoEs, hnoX⟩
  have hG : GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (fun ρ' => ρ' = ρ)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB
          (transmitEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
            (q + 1) (2 + 1) qep' (redFsPolUni 1 i) esE xE)))
      (fun _ _ => True) := by
    dsimp only [transmitEC]
    apply fsCpa_bind (Qa := fun _ (tupTr : FsEs ℓ Pt × Bool × FsMsg ℓ × Option (BitVec 256)) =>
      tupTr = (es0, x0))
    · exact fsCpa_ret_noOp hnoPair fun ρ' hEq => by
        subst hEq; dsimp only [compilePureAuxExpr, Expr.eval]; rw [hesEval, hxEval]
    apply fsCpa_ite_noOp
    · rfl
    · exact fsCpa_ret_true
    apply fsCpa_caseOpt_noOp
    · rfl
    · exact fsCpa_ret_true
    apply fsCpa_ite_any
    · exact fsCpa_ret_true
    apply fsCpa_bind (Qa := fun _ _ => True)
    · exact vSendC_fs_gsuppQDom hq32 hPt i _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
        fun ρTr hpTr => by
          rcases ρTr with _ | ⟨s1_gs, _ | ⟨tupTr, ρ0⟩⟩
          obtain ⟨⟨⟨_, htrEq⟩, _⟩, hcEp⟩ := hpTr
          simp only [envHd_cons, envTl_cons] at htrEq hcEp
          have hstEq := cEpMgmtE_eval_some_fst _ _ _ _ _ _ hcEp
          simp only [envGet_zero, mapVarAux_zero, esG, compilePureAuxExpr, Expr.v0,
            Expr.eval] at hstEq
          simp only [envGet_zero, envGet_succ, mapVarAux_zero, mapVarAux_succ, pGet, cGsSt,
            compilePureAuxExpr, Expr.v0, Expr.v1, Expr.eval]
          rw [hstEq, htrEq]
          exact ⟨hVpTcur x0.1, hxMsg⟩
    · apply fsCpa_caseOpt_noOp
      · rfl
      · exact fsCpa_ret_true
      · exact fsCpa_ret_true
  exact (AutoSessFig8FsDynQDomBase.GsuppQDom.run hG ρ rfl).1

private theorem challEC_wireQDom {ℓ w n q qep' i : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
    {Γ' : List (Ty (FsSig ℓ Pt))}
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsEsSrcTy ℓ Pt))
    (xE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (hnoEs : exprHasNoOps esE = true) (hnoX : exprHasNoOps xE = true)
    (es0 : FsEs ℓ Pt)
    (x0 : Bool × FsMsg ℓ × FsMsg ℓ × Option (BitVec 256))
    (hVpTcur : ∀ p0 : Bool,
      (if p0 = true then es0.1.1.2 else es0.1.1.1).2.2.2.2.2.2 ≤ q)
    (hxPair : (BitCodec.encode ((lpubOfV (ℓ := ℓ) (Pt := Pt) x0.2.1.1, x0.2.1.2),
      (lpubOfV (ℓ := ℓ) (Pt := Pt) x0.2.2.1.1, x0.2.2.1.2))).length ≤ sessSendMaxF8 ℓ)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'))
    (hesEval : (compilePureAuxExpr
      (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))) esE).eval ρ = es0)
    (hxEval : (compilePureAuxExpr
      (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))) xE).eval ρ = x0) :
    let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    WireQDom _ Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB
          (challEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
            (q + 1) (2 + 1) qep' (modeCfgEC _ ⟨false, none, i⟩) (redFsPolUni 1 i) esE xE))) ρ) := by
  intro Ans MB
  have hnoPair : exprHasNoOps (.pair esE xE) = true := Bool.and_eq_true_iff.2 ⟨hnoEs, hnoX⟩
  have hG : GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (fun ρ' => ρ' = ρ)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB
          (challEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
            (q + 1) (2 + 1) qep' (modeCfgEC _ ⟨false, none, i⟩) (redFsPolUni 1 i) esE xE)))
      (fun _ _ => True) := by
    dsimp only [challEC, modeCfgEC]
    apply fsCpa_bind (Qa := fun _
        (tupCh : FsEs ℓ Pt × Bool × FsMsg ℓ × FsMsg ℓ × Option (BitVec 256)) =>
      tupCh = (es0, x0))
    · exact fsCpa_ret_noOp hnoPair fun ρ' hEq => by
        subst hEq; dsimp only [compilePureAuxExpr, Expr.eval]; rw [hesEval, hxEval]
    apply fsCpa_ite_noOp
    · rfl
    · exact fsCpa_ret_true
    apply fsCpa_caseOpt_noOp
    · rfl
    · exact fsCpa_ret_true
    apply fsCpa_ite_noOp
    · rfl
    · exact fsCpa_ret_true
    apply fsCpa_ite_any
    · exact fsCpa_ret_true
    apply fsCpa_bind (Qa := fun _ _ => True)
    · exact vSendC_fs_gsuppQDom hq32 hPt i _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
        fun ρCh hpCh => by
          rcases ρCh with _ | ⟨s1_gs, _ | ⟨tupCh, ρ0⟩⟩
          obtain ⟨⟨⟨⟨_, hchEq⟩, _⟩, hcEp⟩, _⟩ := hpCh
          simp only [envHd_cons, envTl_cons] at hchEq hcEp
          have hstEq := cEpMgmtE_eval_some_fst _ _ _ _ _ _ hcEp
          simp only [envGet_zero, mapVarAux_zero, esG, compilePureAuxExpr, Expr.v0,
            Expr.eval] at hstEq
          simp only [envGet_zero, envGet_succ, mapVarAux_zero, mapVarAux_succ, pGet, cGsSt,
            compilePureAuxExpr, Expr.v0, Expr.v1, Expr.eval]
          rw [hstEq, hchEq]
          exact ⟨hVpTcur x0.1, hxPair⟩
    · apply fsCpa_caseOpt_noOp
      · rfl
      · exact fsCpa_ret_true
      · exact fsCpa_ret_true
  exact (AutoSessFig8FsDynQDomBase.GsuppQDom.run hG ρ rfl).1

private theorem deliverEC_gsuppQDom {ℓ w n q i : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
    {Γ' : List (Ty (FsSig ℓ Pt))}
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsEsSrcTy ℓ Pt))
    (xE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (.prod .bool (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsHdrCtSrcTy ℓ Pt)))
    (hnoEs : exprHasNoOps esE = true) (hnoX : exprHasNoOps xE = true)
    (es0 : FsEs ℓ Pt)
    (hTransRecOK : ∀ r ∈ es0.1.2.2.2.2.2.2.1, fsMOK (Pt := Pt) r.2.1)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
      let xv := (compilePureAuxExpr MB xE).eval ρ
      (compilePureAuxExpr MB esE).eval ρ = es0 ∧
      xv.2.1.1 < 2 ^ 60 ∧ xv.2.2.1 < 2 ^ 60 ∧
      (BitCodec.encode (xv.2.1, lctOfV (ℓ := ℓ) (Pt := Pt) xv.2.2)).length ≤ sessQueryMaxF8 ℓ n ∧
      xv.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) :
    let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB
          (deliverEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
            (q + 1) maxForwardJumps (modeCfgEC _ ⟨false, none, i⟩) esE xE)))
      (fun _ (dlOut : Option (CRR ℓ Pt) × FsEs ℓ Pt) =>
        ∀ rr, dlOut.1 = some rr →
          ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' → TightArm1Msg ℓ n m') := by
  intro Ans MB
  have hnoPair : exprHasNoOps (.pair esE xE) = true := Bool.and_eq_true_iff.2 ⟨hnoEs, hnoX⟩
  dsimp only [deliverEC, modeCfgEC]
  apply fsCpa_bind (Qa := fun _ (tupDl : FsEs ℓ Pt × Bool × FsHdr Pt × FsLct) =>
    tupDl.1 = es0 ∧
    tupDl.2.2.1.1 < 2 ^ 60 ∧ tupDl.2.2.2.1 < 2 ^ 60 ∧
    (BitCodec.encode (tupDl.2.2.1, lctOfV (ℓ := ℓ) (Pt := Pt) tupDl.2.2.2)).length ≤
      sessQueryMaxF8 ℓ n ∧
    tupDl.2.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9)
  · exact fsCpa_ret_noOp hnoPair fun ρ hp => hPre ρ hp
  apply fsCpa_ite_noOp
  · rfl
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun _ _ _ h => nomatch h
  apply fsCpa_caseOpt_any
    (Qa := fun _ (o : Option (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsRec ℓ Pt)) =>
      ∀ r1, o = some r1 → fsMOK r1.2.1)
  · exact AutoSessFig8FsDynQDomBase.GsuppQDom.mk_local fun ρDl hpDl =>
      ⟨wireQDom_liftReE (fsaeadHeaderWireBij ℓ Pt) Ans (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) _ ρDl,
        fun o ho r1 hr1 => by
          have hmem := mem_trans_of_gsupp_cInTransitE
            (esG (.fst (.var .zero))) (otherE (.fst (.snd (.var .zero))))
            (.snd (.snd (.var .zero))) rfl rfl rfl ρDl ho hr1
          rcases ρDl with _ | ⟨tupDl, _⟩
          have hesEq : tupDl.1 = es0 := hpDl.1.2.1
          simp only [envGet_zero, mapVarAux_zero, esG, compilePureAuxExpr, Expr.eval] at hmem
          rw [hesEq] at hmem
          exact hTransRecOK r1 hmem⟩
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun _ _ _ h => nomatch h
  apply fsCpa_bind
    (Qa := fun _
      (out : Option (Option ((mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsVpSrcTy ℓ Pt)).denote ×
          ℕ × ℕ × FsMsg ℓ)) ×
        (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsHsSrcTy ℓ Pt)).denote) =>
      ∀ inner s2 t0 idx mOut,
        out.1 = some inner → inner = some (s2, (t0, (idx, mOut))) → TightArm1Msg ℓ n mOut)
  · exact vRecvC_fs_gsuppQDom hℓ i _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl fun ρR hpR => by
      rcases ρR with _ | ⟨r1, _ | ⟨tupDl, _⟩⟩
      obtain ⟨⟨⟨_, _, h1, h2, h3, h4⟩, _⟩, hr1OK⟩ := hpR
      exact ⟨h1, h2, h3, h4, fun r hr => by
        simp only [envGet_zero, mapVarAux_zero, compilePureAuxExpr, Expr.v0, Expr.eval] at hr
        injection hr with hr
        exact hr ▸ hr1OK r1 rfl⟩
  apply fsCpa_caseOpt_noOp
  · rfl
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun _ _ _ h => nomatch h
  apply fsCpa_caseOpt_noOp
  · rfl
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun _ _ _ h1 _ _ _ _ h2 _ => by
        dsimp only [compilePureAuxExpr, Expr.eval] at h1
        injection h1 with h1; rw [← h1] at h2; exact nomatch h2
  apply fsCpa_bind (Qa := fun _ _ => True)
  · exact fsCpa_noQuery_true (by simp [commitEC, hooksFSC, fsCommitC, compTagsIn])
  apply fsCpa_caseOpt_noOp
  · rfl
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun _ _ _ h => nomatch h
  · apply fsCpa_ret_pair_fst_noOp
    · rfl
    · exact fun ρAcc hpAcc v hv1 _ h1 _ _ _ m' h2 hmo => by
        rw [hv1] at h1
        rcases ρAcc with _ | ⟨s_acc, _ | ⟨accRes, _ | ⟨⟨st', t', i', m0⟩,
          _ | ⟨resInner, _ | ⟨recvOut, _⟩⟩⟩⟩⟩
        obtain ⟨⟨⟨⟨⟨_, hrecvPost⟩, hsome1⟩, hsome2⟩, _⟩, _⟩ := hpAcc
        simp only [envHd_cons, envTl_cons, envGet_zero, envGet_succ, mapVarAux_zero,
          mapVarAux_succ, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.eval] at h1 hsome1 hsome2
        injection h1 with h1
        rw [← h1] at h2
        injection h2 with h2
        injection h2 with _ h2
        injection h2 with _ hmoEq
        rw [← hmoEq] at hmo
        split at hmo
        · exact nomatch hmo
        · injection hmo with hmEq
          rw [← hmEq]
          exact hrecvPost resInner st' t' i' m0 hsome1 hsome2

private theorem injectEC_gsuppQDom {ℓ w n q qep' i : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
    {Γ' : List (Ty (FsSig ℓ Pt))}
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsEsSrcTy ℓ Pt))
    (xE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (.prod .bool (Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK.FsHdrCtSrcTy ℓ Pt)))
    (hnoEs : exprHasNoOps esE = true) (hnoX : exprHasNoOps xE = true)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
      let xv := (compilePureAuxExpr MB xE).eval ρ
      xv.2.1.1 < 2 ^ 60 ∧ xv.2.2.1 < 2 ^ 60 ∧
      (BitCodec.encode (xv.2.1, lctOfV (ℓ := ℓ) (Pt := Pt) xv.2.2)).length ≤ sessQueryMaxF8 ℓ n ∧
      xv.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) :
    let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB
          (injectEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
            (q + 1) (2 + 1) qep' (modeCfgEC _ ⟨false, none, i⟩) esE xE)))
      (fun _ (ijOut : Option (CRR ℓ Pt) × FsEs ℓ Pt) =>
        ∀ rr, ijOut.1 = some rr →
          ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' → TightArm1Msg ℓ n m') := by
  intro Ans MB
  have hnoPair : exprHasNoOps (.pair esE xE) = true := Bool.and_eq_true_iff.2 ⟨hnoEs, hnoX⟩
  dsimp only [injectEC, modeCfgEC]
  apply fsCpa_bind (Qa := fun _ (tupIj : FsEs ℓ Pt × Bool × FsHdr Pt × FsLct) =>
    tupIj.2.2.1.1 < 2 ^ 60 ∧ tupIj.2.2.2.1 < 2 ^ 60 ∧
    (BitCodec.encode (tupIj.2.2.1, lctOfV (ℓ := ℓ) (Pt := Pt) tupIj.2.2.2)).length ≤
      sessQueryMaxF8 ℓ n ∧
    tupIj.2.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9)
  · exact fsCpa_ret_noOp hnoPair fun ρ hp => hPre ρ hp
  apply fsCpa_ite_any
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun _ _ _ h => nomatch h
  apply fsCpa_bind
    (Qa := fun _
      (out : Option (Option ((mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsVpSrcTy ℓ Pt)).denote ×
          ℕ × ℕ × FsMsg ℓ)) ×
        (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsHsSrcTy ℓ Pt)).denote) =>
      ∀ inner s2 t0 idx mOut,
        out.1 = some inner → inner = some (s2, (t0, (idx, mOut))) → TightArm1Msg ℓ n mOut)
  · exact vRecvC_fs_gsuppQDom hℓ i _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl fun ρR hpR => by
      rcases ρR with _ | ⟨tupIj, _⟩
      exact ⟨hpR.2.1, hpR.2.2.1, hpR.2.2.2.1, hpR.2.2.2.2, fun _ h => nomatch h⟩
  apply fsCpa_caseOpt_noOp
  · rfl
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun _ _ _ h => nomatch h
  apply fsCpa_caseOpt_noOp
  · rfl
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun _ _ _ h1 _ _ _ _ h2 _ => by
        dsimp only [compilePureAuxExpr, Expr.eval] at h1
        injection h1 with h1; rw [← h1] at h2; exact nomatch h2
  apply fsCpa_ite_noOp
  · rfl
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun _ _ _ h1 _ _ _ _ h2 _ => by
        dsimp only [compilePureAuxExpr, Expr.eval] at h1
        injection h1 with h1; rw [← h1] at h2; exact nomatch h2
  apply fsCpa_ite_noOp
  · rfl
  · apply fsCpa_bind (Qa := fun _ _ => True)
    · exact fsCpa_noQuery_true (by simp [commitEC, hooksFSC, fsCommitC, compTagsIn])
    apply fsCpa_caseOpt_noOp
    · rfl
    · apply fsCpa_ret_noOp
      · rfl
      · exact fun _ _ _ h => nomatch h
    · apply fsCpa_ret_noOp
      · rfl
      · exact fun ρAcc hpAcc _ h1 _ _ _ m' h2 hmo => by
          rcases ρAcc with _ | ⟨s_acc, _ | ⟨accRes, _ | ⟨⟨st', t', i', m0⟩,
            _ | ⟨resInner, _ | ⟨recvOut, _⟩⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨⟨⟨⟨_, hrecvPost⟩, hsome1⟩, hsome2⟩, _⟩, _⟩, _⟩, _⟩ := hpAcc
          simp only [envHd_cons, envTl_cons, envGet_zero, envGet_succ, mapVarAux_zero,
            mapVarAux_succ, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2,
            Expr.eval] at h1 hsome1 hsome2
          injection h1 with h1
          rw [← h1] at h2
          injection h2 with h2
          injection h2 with _ h2
          injection h2 with _ hmoEq
          rw [← hmoEq] at hmo
          injection hmo with hmEq
          rw [← hmEq]
          exact hrecvPost resInner st' t' i' m0 hsome1 hsome2
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun _ _ _ h1 _ _ _ _ h2 _ => by
        dsimp only [compilePureAuxExpr, Expr.eval] at h1
        injection h1 with h1; rw [← h1] at h2; exact nomatch h2

private theorem compTagsIn_fsRevealC_csCr {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ' : List (Ty (FsSig ℓ Pt))} (L : ℕ) (mo : Mode)
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsHsSrcTy ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' .bool)
    (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsVpSrcTy ℓ Pt)) :
    compTagsIn (fun g : FSHdrTag => g = .cs ∨ g = .cr)
      (fsRevealC (sampKR := $ᵗ (BitVec 256)) (sampKC := $ᵗ (BitVec 256))
        (sampCCoins := $ᵗ (BitVec 256)) (sampI := $ᵗ Pt) (sampK := $ᵗ (BitVec 256))
        L mo hE ctxE pE vpE) := by
  dsimp only [fsRevealC, CryptoGames.SM.Construction.rangeListC, compTagsIn]
  repeat' first | refine ⟨?_, ?_⟩ | exact Or.inl rfl | exact Or.inr rfl | trivial

private theorem corrEC_tight_and_qDom {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    {qep' i kStep : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hkStep : kStep ≤ q)
    (t : (Fig8G Pt ℓ).Domain)
    (es0 : FsEs ℓ Pt)
    (hesFit : ValFitsW w (aEnc ℓ Pt)
      (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsEsSrcTy ℓ Pt)) es0)
    (hesInv : FsEsInv qep' q n i kStep es0 ∧ ExtEpochEs i es0)
    {Γ' : List (Ty (FsSig ℓ Pt))}
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsEsSrcTy ℓ Pt))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' .bool)
    (hnoEs : exprHasNoOps esE = true) (hnoP : exprHasNoOps pE = true)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      EnvFitsW w (aEnc ℓ Pt) ρ ∧
      (compilePureAuxExpr
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))) esE).eval ρ = es0) :
    let hw0 := pos_of_ramWordWindow hWin
    let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB
          (corrEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
            (q + 1) (redFsPolUni 1 i) esE pE)))
      (fun _ (crOut : Option (FsPs Pt) × FsEs ℓ Pt) =>
        ∀ st, crOut.1 = some st →
          Fig8RMatch t (.inr (.inr (some st))) →
            ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some st)))).length ≤
              fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  intro hw0 Ans MB
  refine AutoSessFig8FsDynQDomBase.GsuppQDom.mk_local fun ρ hp => ?_
  obtain ⟨hρFit, hesEval⟩ := hPre ρ hp
  have hfin : GsuppFiniteAll _ Ans :=
    fsCertAnsRe_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hWin hLaw C K Dh encPt encT decT lam
  let qc := fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q
  let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
  have mc := fsMacroCerts_of_slice hWin hℓ hW hq32 hLaw hPt C K Dh encPt encT decT idOf lam hfin
  let p0 : Bool := (compilePureAuxExpr MB pE).eval ρ
  have hnoPair : exprHasNoOps (.pair esE pE) = true := Bool.and_eq_true_iff.2 ⟨hnoEs, hnoP⟩
  have hsBounds :=
    Computational.Proofs.WordRAM.Session.Fig8SimFsEngine.fits_fsStep_bounds
      hWin.1 hq32 hkStep
  have hepBounds :=
    Computational.Proofs.WordRAM.Session.Fig8SimFsEngine.fits_fsEpoch_bounds
      hWin.1 hq32 hqep hi
  have hG : GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (fun ρ' => ρ' = ρ)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB
          (corrEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
            (q + 1) (redFsPolUni 1 i) esE pE)))
      (fun _ (crOut : Option (FsPs Pt) × FsEs ℓ Pt) =>
        ∀ st, crOut.1 = some st →
          Fig8RMatch t (.inr (.inr (some st))) →
            ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some st)))).length ≤
              fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
    dsimp only [corrEC]
    apply fsCpa_bind (Qa := fun _ (tupCr : FsEs ℓ Pt × Bool) => tupCr = (es0, p0))
    · exact fsCpa_ret_noOp hnoPair fun ρ' hEq => by
        subst hEq; dsimp only [compilePureAuxExpr, Expr.eval]; rw [hesEval]
    apply fsCpa_ite_any
    · apply fsCpa_ret_noOp
      · rfl
      · exact fun _ _ _ h => nomatch h
    apply fsCpa_ite_any
    · apply fsCpa_ret_noOp
      · rfl
      · exact fun _ _ _ h => nomatch h
    apply fsCpa_bind
      (Qa := fun _
        (revOut : Option (FsPs Pt) ×
          (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsHsSrcTy ℓ Pt)).denote) =>
        ∀ st0, revOut.1 = some st0 →
          ∀ (hm : Fig8RMatch t (.inr (.inr (some st0)))),
            ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some st0)))).length ≤
              fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1)
    · exact AutoSessFig8FsDynQDomBase.GsuppQDom.mk_local fun ρRev hpRev => by
        rcases ρRev with _ | ⟨tupCr, ρ0⟩
        obtain ⟨hρ0, htupCr⟩ := hpRev
        simp only [envHd_cons, envTl_cons] at hρ0 htupCr
        rw [hρ0]
        let v0Cr : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
            (.prod (FsEsSrcTy ℓ Pt) .bool :: Γ') (.prod (FsEsSrcTy ℓ Pt) .bool) := .var .zero
        have hcsCr : compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (fun g : FSAEADTag => g = .cs ∨ g = .cr)
            (compilePureAuxComp MB
              ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).reveal
                (esH (.fst v0Cr)) (esG (.fst v0Cr)) (.snd v0Cr)
                (pGet (cGsSt (esG (.fst v0Cr))) (.snd v0Cr)))) :=
          compTagsIn_fsPureAux_csCr
            (compTagsIn_fsRevealC_csCr (q + 1) ⟨false, none, i⟩
              (esH (.fst v0Cr)) (esG (.fst v0Cr)) (.snd v0Cr)
              (pGet (cGsSt (esG (.fst v0Cr))) (.snd v0Cr)))
        let revEnv : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
            (.prod (FsEsSrcTy ℓ Pt) .bool :: Γ')) :=
          Env.cons (t := mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (FsEsSrcTy ℓ Pt) .bool))
            (es0, p0) ρ
        have hρRevEq : Env.cons tupCr ρ = revEnv := congrArg (Env.cons · ρ) htupCr
        rw [hρRevEq]
        have hρRevFit : EnvFitsW w (aEnc ℓ Pt) revEnv := ⟨⟨hesFit, trivial⟩, hρFit⟩
        refine ⟨wireQDom_liftReC_csCr C K Dh encPt encT decT lam hw0 Ans hcsCr revEnv,
          fun revOut hrevOut st0 hrev1 hm => ?_⟩
        dsimp only [hooksFSC] at hrevOut
        have hRevSess := fsRevealC_priv_sessOK
          (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := Ans) (Wd := Wd)
          (qep := q) (k := 2 * kStep) (k_vp := kStep) (trRawCap := fsTrRawCap ℓ)
          (ptCap := 512) (natCap := fsCapNat) (crBits := fsAnsCap ℓ q n .cr)
          (q + 1) none i hsBounds.1 hsBounds.2.1 hepBounds.1 (Nat.lt_succ_of_le hkStep)
          mc.qry_cs_ok mc.qry_cr_ok
          (P := fun ρ' => ρ' = revEnv)
          (ctxE := esG (.fst (.var .zero))) (pE := .snd (.var .zero))
          (liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT)
            (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wd) MB
            (esH (.fst (.var .zero))) rfl (fun _ _ _ => trivial)
            (fun ρ' hEq _ => by subst hEq; exact hesInv.1.2))
          (liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT)
            (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wd) MB
            (pGet (cGsSt (esG (.fst (.var .zero)))) (.snd (.var .zero))) rfl
            (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, by split_ifs <;> trivial⟩)
            (fun ρ' hEq _ => by
              subst hEq
              dsimp only [revEnv]
              cases p0
              · have hEval :
                    (compilePureAuxExpr MB
                      (pGet (cGsSt (esG (.fst (.var .zero)))) (.snd (.var .zero)))).eval
                      (Env.cons (t := mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt)
                        (.prod (FsEsSrcTy ℓ Pt) .bool)) (es0, false) ρ) =
                    es0.1.1.1 := rfl
                rw [hEval]
                have hvp := hesInv.1.1.1
                have hex := hesInv.2.1
                rcases hEqVp : es0.1.1.1 with ⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩
                rw [hEqVp] at hvp hex
                obtain ⟨htc, _, hvrGt, _, _, hvs, _, hsum⟩ := hvp
                refine ⟨fun o ss ho hs0 => hvs o ho ss hs0, hvrGt, hex, ?_, htc⟩
                rw [vrSkSum_eq_vrCostSum (id0, rt0, vs0, vr0, γ0, cur0, tc0)]
                rw [Nat.zero_add] at hsum
                exact hsum
              · have hEval :
                    (compilePureAuxExpr MB
                      (pGet (cGsSt (esG (.fst (.var .zero)))) (.snd (.var .zero)))).eval
                      (Env.cons (t := mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt)
                        (.prod (FsEsSrcTy ℓ Pt) .bool)) (es0, true) ρ) =
                    es0.1.1.2 := rfl
                rw [hEval]
                have hvp := hesInv.1.1.2.1
                have hex := hesInv.2.2
                rcases hEqVp : es0.1.1.2 with ⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩
                rw [hEqVp] at hvp hex
                obtain ⟨htc, _, hvrGt, _, _, hvs, _, hsum⟩ := hvp
                refine ⟨fun o ss ho hs0 => hvs o ho ss hs0, hvrGt, hex, ?_, htc⟩
                rw [vrSkSum_eq_vrCostSum (id0, rt0, vs0, vr0, γ0, cur0, tc0)]
                rw [Nat.zero_add] at hsum
                exact hsum))
        have hps := (hRevSess.post _ rfl hρRevFit revOut hrevOut).2 st0 hrev1
        rw [fsB0_eq q] at hps
        exact fsReveal_tight_arm2 (iStar := i) hWin.2 hq32 hkStep hPt hm hps
    · apply fsCpa_caseOpt_noOp
      · rfl
      · apply fsCpa_ret_noOp
        · rfl
        · exact fun _ _ _ h => nomatch h
      · apply fsCpa_ret_noOp
        · rfl
        · exact fun ρFin hpFin st0 hst hm => by
            rcases ρFin with _ | ⟨st1, _ | ⟨revOut, _⟩⟩
            obtain ⟨⟨_, hpost⟩, hsome⟩ := hpFin
            simp only [envHd_cons, envTl_cons, envGet_zero, mapVarAux_zero, compilePureAuxExpr,
              Expr.v0, Expr.eval] at hst hsome
            have hstEq : st1 = st0 := Option.some.inj hst
            rw [hstEq] at hsome
            exact hpost st0 hsome hm
  exact AutoSessFig8FsDynQDomBase.GsuppQDom.run hG ρ rfl

private theorem implUniEC_adaptR_tight {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8G Pt ℓ).Domain) (r1 : CSMR ℓ Pt)
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R (adaptRVal r1 ((fig8SmCodec ℓ Pt).qenc t)))
    (hm : Fig8RMatch t (adaptRVal r1 ((fig8SmCodec ℓ Pt).qenc t)))
    (h0tr : ∀ hc, r1 = .inl (.inl (.inl (.inl (some hc)))) → hc.2.2.1.1.length ≤ fsTrRawCap ℓ)
    (h0ch : ∀ hc, r1 = .inl (.inl (.inl (.inr (some hc)))) → hc.2.2.1.1.length ≤ fsTrRawCap ℓ)
    (h1dl : ∀ rr, r1 = .inl (.inl (.inr (some rr))) →
      ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' → TightArm1Msg ℓ n m')
    (h1ij : ∀ rr, r1 = .inl (.inr (some rr)) →
      ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' → TightArm1Msg ℓ n m')
    (h2cr : ∀ st, r1 = .inr (some st) →
      Fig8RMatch t (.inr (.inr (some st))) →
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some st)))).length ≤
          fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
      (adaptRVal r1 ((fig8SmCodec ℓ Pt).qenc t))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  let Rty := (fig8SmCodec ℓ Pt).R
  change ValFitsW w (aEnc ℓ Pt) Rty _ at hvf
  rcases t with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _
  · rcases r1 with (((ct? | _) | _) | _) | _
    · dsimp only [adaptRVal, fig8SmCodec] at hvf hm ⊢
      cases ct? with
      | none => exact fig8SmRTSer_inl_none_le_ansCap w q n _
      | some hc => exact fig8TightArm0_of_trRawCap hw192 hPt hm hvf (h0tr hc rfl)
    all_goals exact fig8SmRTSer_inl_none_le_ansCap w q n _
  · rcases r1 with (((_ | ct?) | _) | _) | _
    · exact fig8SmRTSer_inl_none_le_ansCap w q n _
    · dsimp only [adaptRVal, fig8SmCodec] at hvf hm ⊢
      cases ct? with
      | none => exact fig8SmRTSer_inl_none_le_ansCap w q n _
      | some hc => exact fig8TightArm0_of_trRawCap hw192 hPt hm hvf (h0ch hc rfl)
    all_goals exact fig8SmRTSer_inl_none_le_ansCap w q n _
  · rcases r1 with ((_ | rr?) | _) | _
    · exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
    · dsimp only [adaptRVal, fig8SmCodec] at hvf hm ⊢
      cases rr? with
      | none => exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
      | some rr => exact fig8TightArm1_of_tightMsg hw192 hm hvf (h1dl rr rfl)
    all_goals exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
  · rcases r1 with (_ | rr?) | _
    · exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
    · dsimp only [adaptRVal, fig8SmCodec] at hvf hm ⊢
      cases rr? with
      | none => exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
      | some rr => exact fig8TightArm1_of_tightMsg hw192 hm hvf (h1ij rr rfl)
    · exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
  · rcases r1 with _ | st?
    · exact fig8SmRTSer_inr_inr_none_le_ansCap w q n _
    · dsimp only [adaptRVal, fig8SmCodec] at hm ⊢
      cases st? with
      | none => exact fig8SmRTSer_inr_inr_none_le_ansCap w q n _
      | some st => exact h2cr st rfl hm

private theorem valFitsW_of_inl {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {a b : Ty S} {v : (Ty.sum a b).denote} {x : a.denote}
    (hv : ValFitsW w enc (.sum a b) v) (hEq : v = .inl x) : ValFitsW w enc a x := by
  subst hEq; exact hv

private theorem valFitsW_of_inr {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {a b : Ty S} {v : (Ty.sum a b).denote} {y : b.denote}
    (hv : ValFitsW w enc (.sum a b) v) (hEq : v = .inr y) : ValFitsW w enc b y := by
  subst hEq; exact hv

private theorem transmitEC_tight_and_qDom {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    {qep' i kStep : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hkStep : kStep ≤ q)
    {Γ' : List (Ty (FsSig ℓ Pt))}
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsEsSrcTy ℓ Pt))
    (xE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (hnoEs : exprHasNoOps esE = true) (hnoX : exprHasNoOps xE = true)
    (es0 : FsEs ℓ Pt)
    (hesInv : FsEsInv qep' q n i kStep es0)
    (hVpTcur : ∀ p0 : Bool,
      (if p0 = true then es0.1.1.2 else es0.1.1.1).2.2.2.2.2.2 ≤ q)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
      ∃ x0,
        EnvFitsW w (aEnc ℓ Pt) ρ ∧
        Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w (aEnc ℓ Pt)
          (compilePureAuxExpr MB esE) ρ ∧
        Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w (aEnc ℓ Pt)
          (compilePureAuxExpr MB xE) ρ ∧
        (compilePureAuxExpr MB esE).eval ρ = es0 ∧
        (compilePureAuxExpr MB xE).eval ρ = x0 ∧
        (fsMOK (Pt := Pt) x0.2.1 ∧ True) ∧
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x0.2.1.1, x0.2.1.2)).length ≤
          sessSendMaxF8 ℓ) :
    let hw0 := pos_of_ramWordWindow hWin
    let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB
          (transmitEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
            (q + 1) (2 + 1) qep' (redFsPolUni 1 i) esE xE)))
      (fun _ (trOut : Option (FsHdr Pt × FsLct) × FsEs ℓ Pt) =>
        ∀ hc, trOut.1 = some hc → hc.2.2.1.1.length ≤ fsTrRawCap ℓ) := by
  intro hw0 Ans MB
  refine AutoSessFig8FsDynQDomBase.GsuppQDom.mk_local fun ρ hp => ?_
  obtain ⟨x0, hρFit, hFitEs, hFitX, hesEval, hxEval, hxBounds, hxMsg⟩ := hPre ρ hp
  have hfin : GsuppFiniteAll _ Ans :=
    fsCertAnsRe_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hWin hLaw C K Dh encPt encT decT lam
  let qc := fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q
  let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
  have mc := fsMacroCerts_of_slice hWin hℓ hW hq32 hLaw hPt C K Dh encPt encT decT idOf lam hfin
  have hTrSess := transmitEC_fs_esInv_sessOK hWin hq32 hqep hi hkStep mc
    (Γ := Γ')
    (P := fun ρ' => ρ' = ρ)
    (es := esE)
    (arg := xE)
    (liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT)
      (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wd) MB esE hnoEs
      (fun _ hEq _ => hEq ▸ hFitEs)
      (fun ρ' hEq _ => by subst hEq; rw [hesEval]; exact hesInv))
    (liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT)
      (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wd) MB xE hnoX
      (fun _ hEq _ => hEq ▸ hFitX)
      (fun ρ' hEq _ => by subst hEq; rw [hxEval]; exact hxBounds))
  have hWq := transmitEC_wireQDom (n := n) (qep' := qep') (i := i)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (idOf := idOf) (lam := lam) (hw0 := hw0) hq32 hPt
    esE xE hnoEs hnoX es0 x0 hVpTcur hxMsg ρ hesEval hxEval
  exact ⟨hWq, fun trOut htrOut hc hhc =>
    (hTrSess.post _ rfl hρFit trOut htrOut).2 hc hhc |>.2.2.2⟩

private theorem challEC_tight_and_qDom {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    {qep' i kStep : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hkStep : kStep ≤ q)
    {Γ' : List (Ty (FsSig ℓ Pt))}
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ' (FsEsSrcTy ℓ Pt))
    (xE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) Γ'
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (hnoEs : exprHasNoOps esE = true) (hnoX : exprHasNoOps xE = true)
    (es0 : FsEs ℓ Pt)
    (hesInv : FsEsInv qep' q n i kStep es0)
    (hVpTcur : ∀ p0 : Bool,
      (if p0 = true then es0.1.1.2 else es0.1.1.1).2.2.2.2.2.2 ≤ q)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ →
      let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
      ∃ x0,
        EnvFitsW w (aEnc ℓ Pt) ρ ∧
        Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w (aEnc ℓ Pt)
          (compilePureAuxExpr MB esE) ρ ∧
        Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w (aEnc ℓ Pt)
          (compilePureAuxExpr MB xE) ρ ∧
        (compilePureAuxExpr MB esE).eval ρ = es0 ∧
        (compilePureAuxExpr MB xE).eval ρ = x0 ∧
        (fsMOK (Pt := Pt) x0.2.1 ∧ fsMOK (Pt := Pt) x0.2.2.1 ∧ True) ∧
        (BitCodec.encode ((lpubOfV (ℓ := ℓ) (Pt := Pt) x0.2.1.1, x0.2.1.2),
          (lpubOfV (ℓ := ℓ) (Pt := Pt) x0.2.2.1.1, x0.2.2.1.2))).length ≤ sessSendMaxF8 ℓ) :
    let hw0 := pos_of_ramWordWindow hWin
    let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)) P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB
          (challEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
            (q + 1) (2 + 1) qep' (modeCfgEC _ ⟨false, none, i⟩) (redFsPolUni 1 i) esE xE)))
      (fun _ (chOut : Option (FsHdr Pt × FsLct) × FsEs ℓ Pt) =>
        ∀ hc, chOut.1 = some hc → hc.2.2.1.1.length ≤ fsTrRawCap ℓ) := by
  intro hw0 Ans MB
  refine AutoSessFig8FsDynQDomBase.GsuppQDom.mk_local fun ρ hp => ?_
  obtain ⟨x0, hρFit, hFitEs, hFitX, hesEval, hxEval, hxBounds, hxPair⟩ := hPre ρ hp
  have hfin : GsuppFiniteAll _ Ans :=
    fsCertAnsRe_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hWin hLaw C K Dh encPt encT decT lam
  let qc := fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q
  let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
  have mc := fsMacroCerts_of_slice hWin hℓ hW hq32 hLaw hPt C K Dh encPt encT decT idOf lam hfin
  have hChSess := challEC_fs_esInv_sessOK hWin hq32 hqep hi hkStep mc
    (Γ := Γ')
    (P := fun ρ' => ρ' = ρ)
    (es := esE)
    (arg := xE)
    (liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT)
      (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wd) MB esE hnoEs
      (fun _ hEq _ => hEq ▸ hFitEs)
      (fun ρ' hEq _ => by subst hEq; rw [hesEval]; exact hesInv))
    (liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT)
      (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wd) MB xE hnoX
      (fun _ hEq _ => hEq ▸ hFitX)
      (fun ρ' hEq _ => by subst hEq; rw [hxEval]; exact hxBounds))
  have hWq := challEC_wireQDom (n := n) (qep' := qep') (i := i)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (idOf := idOf) (lam := lam) (hw0 := hw0) hq32 hPt
    esE xE hnoEs hnoX es0 x0 hVpTcur hxPair ρ hesEval hxEval
  exact ⟨hWq, fun chOut hchOut hc hhc =>
    (hChSess.post _ rfl hρFit chOut hchOut).2 hc hhc |>.2.2.2⟩

/-- Combined `implUniEC` `GsuppQDom` (`WireQDom` across all 5 arms + tight `TightArm1Msg` on
`.deliver`/`.inject`, plus tight arm 0 from `transmitEC`/`challEC` and tight arm 2 from
`fsRevealC_priv_sessOK`). -/
private theorem implUniEC_tight_and_qDom {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (_hk : k < q)
    (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) (hqpred : sessFig8QPred ℓ n t)
    (es0 : FsEs ℓ Pt)
    (hesFit : ValFitsW w (aEnc ℓ Pt)
      (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsEsSrcTy ℓ Pt)) es0)
    (hesInv : FsEsInv qep' q n i (q - (k + 1)) es0 ∧ ExtEpochEs i es0) :
    let hw0 := pos_of_ramWordWindow hWin
    let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    let qv := adaptQVal (ℓ := ℓ) (Pt := Pt) ((fig8SmCodec ℓ Pt).qenc t)
    let ρc : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        [FsEsSrcTy ℓ Pt, ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)]) :=
      .cons es0 (.cons qv (.cons (idOf .A, idOf .B) .nil))
    let cm := liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (compilePureAuxComp MB
        (implUniEC (q + 1) (fsB0 q) 1 qep' maxForwardJumps i
          (.var .zero) (.var (.succ .zero))))
    WireQDom (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0) Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (wireEval cm ρc) ∧
    ∀ out ∈ gsupp _ Ans (wireEval cm ρc),
      let rOut := adaptRVal out.1 ((fig8SmCodec ℓ Pt).qenc t)
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R rOut →
      Fig8RMatch t rOut →
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits rOut).length ≤
        fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  intro hw0 Ans MB qv ρc cm
  let kStep := q - (k + 1)
  have hkStep : kStep ≤ q := Nat.sub_le _ _
  have hqUnp := adaptQVal_qPred_unpack t hqpred
  have hqBounds := adaptQVal_fsQin_bounds hPt t ht
  have hqvFit : ValFitsW w (aEnc ℓ Pt)
      (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt)
        (ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) qv := by
    have hqencFit : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) :=
      fig8QinOf_valFitsW (Pt := Pt) hWin hℓ hW t ht
    dsimp only [qv]
    rw [← fig8AdaptQ_eval_eq (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)]
    exact Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w (aEnc ℓ Pt)
      (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQ ℓ Pt C Dh encPt encT lam)
      (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil) ⟨hqencFit, trivial⟩
      (Computational.Proofs.WordRAM.Session.RedFSAuthAdapters.exprFitsW_fig8AdaptQ (w := w)
        (aEnc ℓ Pt) ((fig8SmCodec ℓ Pt).qenc t))
  have hIdsFit : ValFitsW w (aEnc ℓ Pt) (.prod IdKey IdKey) (idOf .A, idOf .B) :=
    ⟨Computational.Proofs.WordRAM.Session.RedFSAuthReach.valFitsW_idKey hWin.1 (idOf .A),
     Computational.Proofs.WordRAM.Session.RedFSAuthReach.valFitsW_idKey hWin.1 (idOf .B)⟩
  have hρcFit : EnvFitsW w (aEnc ℓ Pt) ρc := ⟨hesFit, hqvFit, hIdsFit, trivial⟩
  -- Helper: `vp.tcur ≤ kStep ≤ q` for both parties in `es0`
  have hVpTcur : ∀ p0 : Bool,
      (if p0 = true then es0.1.1.2 else es0.1.1.1).2.2.2.2.2.2 ≤ q := by
    intro p0
    cases p0
    · exact hesInv.1.1.1.1.trans hkStep
    · exact hesInv.1.1.2.1.1.trans hkStep
  have hTransRecOK : ∀ r ∈ es0.1.2.2.2.2.2.2.1, fsMOK (Pt := Pt) r.2.1 := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, htrMem, _⟩, _⟩ := hesInv.1
    exact fun r hr => ⟨(htrMem r hr).2.2.1, (htrMem r hr).2.2.2.1⟩
  -- Prove `GsuppQDom` on `cm` at `P := fun ρ => ρ = ρc`, yielding `WireQDom` and arm-specific
  -- tight output invariants on `out.1`!
  suffices hG : GsuppQDom Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (fun ρ => ρ = ρc) cm
      (fun _ (out : CSMR ℓ Pt × FsEs ℓ Pt) =>
        (∀ hc, out.1 = .inl (.inl (.inl (.inl (some hc)))) → hc.2.2.1.1.length ≤ fsTrRawCap ℓ) ∧
        (∀ hc, out.1 = .inl (.inl (.inl (.inr (some hc)))) → hc.2.2.1.1.length ≤ fsTrRawCap ℓ) ∧
        (∀ rr, out.1 = .inl (.inl (.inr (some rr))) →
          ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' → TightArm1Msg ℓ n m') ∧
        (∀ rr, out.1 = .inl (.inr (some rr)) →
          ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' → TightArm1Msg ℓ n m') ∧
        (∀ st, out.1 = .inr (some st) →
          Fig8RMatch t (.inr (.inr (some st))) →
            ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some st)))).length ≤
              fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1)) by
    obtain ⟨hwq, hpost⟩ := AutoSessFig8FsDynQDomBase.GsuppQDom.run hG ρc rfl
    refine ⟨hwq, fun out hout hvf hm => ?_⟩
    obtain ⟨h0tr, h0ch, h1dl, h1ij, h2cr⟩ := hpost out hout
    exact implUniEC_adaptR_tight hWin.2 hPt t out.1 hvf hm h0tr h0ch h1dl h1ij h2cr
  -- Unfold `implUniEC` to `implEC` 5-way sum dispatch WITHOUT unfolding `compilePureAuxComp`
  -- on the 5 arm handlers (`transmitEC`/`challEC`/`deliverEC`/`injectEC`/`corrEC`)!
  dsimp only [cm, implUniEC, implEC]
  apply fsCpa_bind (Qa := fun ρ tup => ρ = ρc ∧ tup = (es0, qv))
  · apply fsCpa_ret_noOp
    · rfl
    · exact fun ρ hp => ⟨hp, by subst hp; rfl⟩
  apply fsCpa_caseSum_noOp
  · rfl
  · apply fsCpa_caseSum_noOp
    · rfl
    · apply fsCpa_caseSum_noOp
      · rfl
      · apply fsCpa_caseSum_noOp
        · rfl
        · -- Arm 1/5: `.transmit x`
          apply fsCpa_bind
            (Qa := fun _ (trOut : Option (FsHdr Pt × FsLct) × FsEs ℓ Pt) =>
              ∀ hc, trOut.1 = some hc → hc.2.2.1.1.length ≤ fsTrRawCap ℓ)
          · exact transmitEC_tight_and_qDom hWin hℓ hW hq32 hLaw hPt C K Dh encPt encT decT
              idOf lam hqep hi hkStep _ _ rfl rfl es0 hesInv.1 hVpTcur fun ρ5 hp5 => by
              rcases ρ5 with _ | ⟨x, _ | ⟨s3, _ | ⟨s2, _ | ⟨s1, _ | ⟨tup, ρ0⟩⟩⟩⟩⟩
              obtain ⟨⟨⟨⟨⟨hρ0, _, htup⟩, hs1⟩, hs2⟩, hs3⟩, hx⟩ := hp5
              simp only [envHd_cons, envTl_cons] at hρ0 htup hs1 hs2 hs3 hx
              dsimp only [compilePureAuxExpr, Expr.v0, Expr.v4, Expr.eval,
                Computational.Proofs.WordRAM.Compile.Interface.exprFitsW] at hs1 hs2 hs3 hx ⊢
              simp only [envGet_zero, envGet_succ, mapVarAux_zero, mapVarAux_succ] at hs1 hs2 hs3 hx ⊢
              subst hρ0
              rw [htup] at hs1
              dsimp only at hs1
              have hqvEq : adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inl (.inl x))) := by
                change qv = _; rw [hs1, hs2, hs3, hx]
              have hs1Fit := valFitsW_of_inl hqvFit hs1
              have hs2Fit := valFitsW_of_inl hs1Fit hs2
              have hs3Fit := valFitsW_of_inl hs2Fit hs3
              have hxFit := valFitsW_of_inl hs3Fit hx
              have htupFit : ValFitsW w (aEnc ℓ Pt)
                  (.prod (mapTy (fSortCKA ℓ Pt) (FsEsSrcTy ℓ Pt))
                    (mapTy (fSortCKA ℓ Pt)
                      (ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
                        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
                        (RatchetSenderState (BitVec 256))
                        (RatchetReceiverState (BitVec 256) (BitVec 256))
                        (LibsignalMsgPublicPart × Plain ℓ)
                        (ℕ × LibsignalCiphertextWithSalt32)))) tup := by
                rw [htup]; exact ⟨hesFit, hqvFit⟩
              refine ⟨x, ⟨hxFit, hs3Fit, hs2Fit, hs1Fit, htupFit, hρcFit⟩, trivial, trivial,
                congrArg Prod.fst htup, rfl, ?_, ?_⟩
              · rw [hqvEq] at hqBounds; exact hqBounds
              · rw [hqvEq] at hqUnp; exact hqUnp
          · apply fsCpa_ret_noOp
            · rfl
            · exact fun ρ6 hp6 => by
                rcases ρ6 with _ | ⟨trOut, _⟩
                dsimp only [compilePureAuxExpr, Expr.v0, Expr.eval]
                simp only [envGet_zero, mapVarAux_zero]
                refine ⟨fun hc hEq => ?_, (fun _ hEq => by cases hEq),
                  (fun _ hEq => by cases hEq), (fun _ hEq => by cases hEq),
                  (fun _ hEq => by cases hEq)⟩
                exact hp6.2 hc (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hEq))))
        · -- Arm 2/5: `.challenge x`
          apply fsCpa_bind
            (Qa := fun _ (chOut : Option (FsHdr Pt × FsLct) × FsEs ℓ Pt) =>
              ∀ hc, chOut.1 = some hc → hc.2.2.1.1.length ≤ fsTrRawCap ℓ)
          · exact challEC_tight_and_qDom hWin hℓ hW hq32 hLaw hPt C K Dh encPt encT decT
              idOf lam hqep hi hkStep _ _ rfl rfl es0 hesInv.1 hVpTcur fun ρ5 hp5 => by
              rcases ρ5 with _ | ⟨x, _ | ⟨s3, _ | ⟨s2, _ | ⟨s1, _ | ⟨tup, ρ0⟩⟩⟩⟩⟩
              obtain ⟨⟨⟨⟨⟨hρ0, _, htup⟩, hs1⟩, hs2⟩, hs3⟩, hx⟩ := hp5
              simp only [envHd_cons, envTl_cons] at hρ0 htup hs1 hs2 hs3 hx
              dsimp only [compilePureAuxExpr, Expr.v0, Expr.v4, Expr.eval,
                Computational.Proofs.WordRAM.Compile.Interface.exprFitsW] at hs1 hs2 hs3 hx ⊢
              simp only [envGet_zero, envGet_succ, mapVarAux_zero, mapVarAux_succ] at hs1 hs2 hs3 hx ⊢
              subst hρ0
              rw [htup] at hs1
              dsimp only at hs1
              have hqvEq : adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inl (.inr x))) := by
                change qv = _; rw [hs1, hs2, hs3, hx]
              have hs1Fit := valFitsW_of_inl hqvFit hs1
              have hs2Fit := valFitsW_of_inl hs1Fit hs2
              have hs3Fit := valFitsW_of_inl hs2Fit hs3
              have hxFit := valFitsW_of_inr hs3Fit hx
              have htupFit : ValFitsW w (aEnc ℓ Pt)
                  (.prod (mapTy (fSortCKA ℓ Pt) (FsEsSrcTy ℓ Pt))
                    (mapTy (fSortCKA ℓ Pt)
                      (ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
                        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
                        (RatchetSenderState (BitVec 256))
                        (RatchetReceiverState (BitVec 256) (BitVec 256))
                        (LibsignalMsgPublicPart × Plain ℓ)
                        (ℕ × LibsignalCiphertextWithSalt32)))) tup := by
                rw [htup]; exact ⟨hesFit, hqvFit⟩
              refine ⟨x, ⟨hxFit, hs3Fit, hs2Fit, hs1Fit, htupFit, hρcFit⟩, trivial, trivial,
                congrArg Prod.fst htup, rfl, ?_, ?_⟩
              · rw [hqvEq] at hqBounds; exact hqBounds
              · rw [hqvEq] at hqUnp; exact hqUnp
          · apply fsCpa_ret_noOp
            · rfl
            · exact fun ρ6 hp6 => by
                rcases ρ6 with _ | ⟨chOut, _⟩
                dsimp only [compilePureAuxExpr, Expr.v0, Expr.eval]
                simp only [envGet_zero, mapVarAux_zero]
                refine ⟨(fun _ hEq => by cases hEq), fun hc hEq => ?_,
                  (fun _ hEq => by cases hEq), (fun _ hEq => by cases hEq),
                  (fun _ hEq => by cases hEq)⟩
                exact hp6.2 hc (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hEq))))
      · -- Arm 3/5: `.deliver x`
        apply fsCpa_bind
          (Qa := fun _ (dlOut : Option (CRR ℓ Pt) × FsEs ℓ Pt) =>
            ∀ rr, dlOut.1 = some rr →
              ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' → TightArm1Msg ℓ n m')
        · exact deliverEC_gsuppQDom hℓ _ _ rfl rfl es0 hTransRecOK fun ρ4 hp4 => by
            rcases ρ4 with _ | ⟨x, _ | ⟨s2, _ | ⟨s1, _ | ⟨tup, ρ0⟩⟩⟩⟩
            obtain ⟨⟨⟨⟨_, hρ0, htup⟩, hs1⟩, hs2⟩, hx⟩ := hp4
            dsimp only [compilePureAuxExpr, Expr.v0, Expr.v3, Expr.eval] at hρ0 htup hs1 hs2 hx ⊢
            simp only [envHd_cons, envTl_cons, envGet_zero, envGet_succ, mapVarAux_zero,
              mapVarAux_succ] at hρ0 htup hs1 hs2 hx ⊢
            subst hρ0
            rw [htup] at hs1 ⊢
            dsimp only at hs1 ⊢
            have hqvEq : adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inr x)) := by
              change qv = _; rw [hs1, hs2, hx]
            rw [hqvEq] at hqUnp
            exact ⟨rfl, hqUnp⟩
        · apply fsCpa_ret_noOp
          · rfl
          · exact fun ρ5 hp5 => by
              rcases ρ5 with _ | ⟨dlOut, _⟩
              dsimp only [compilePureAuxExpr, Expr.v0, Expr.eval]
              simp only [envGet_zero, mapVarAux_zero]
              refine ⟨(fun _ hEq => by cases hEq), (fun _ hEq => by cases hEq),
                fun rr hEq => ?_, (fun _ hEq => by cases hEq), (fun _ hEq => by cases hEq)⟩
              exact hp5.2 rr (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj hEq)))
    · -- Arm 4/5: `.inject x`
      apply fsCpa_bind
        (Qa := fun _ (ijOut : Option (CRR ℓ Pt) × FsEs ℓ Pt) =>
          ∀ rr, ijOut.1 = some rr →
            ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' → TightArm1Msg ℓ n m')
      · exact injectEC_gsuppQDom hℓ _ _ rfl rfl fun ρ3 hp3 => by
          rcases ρ3 with _ | ⟨x, _ | ⟨s1, _ | ⟨tup, ρ0⟩⟩⟩
          obtain ⟨⟨⟨_, hρ0, htup⟩, hs1⟩, hx⟩ := hp3
          dsimp only [compilePureAuxExpr, Expr.v0, Expr.eval] at hρ0 htup hs1 hx ⊢
          simp only [envHd_cons, envTl_cons, envGet_zero, mapVarAux_zero] at hρ0 htup hs1 hx ⊢
          subst hρ0
          rw [htup] at hs1
          dsimp only at hs1
          have hqvEq : adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inr x) := by
            change qv = _; rw [hs1, hx]
          rw [hqvEq] at hqUnp
          exact hqUnp
      · apply fsCpa_ret_noOp
        · rfl
        · exact fun ρ4 hp4 => by
            rcases ρ4 with _ | ⟨ijOut, _⟩
            dsimp only [compilePureAuxExpr, Expr.v0, Expr.eval]
            simp only [envGet_zero, mapVarAux_zero]
            refine ⟨(fun _ hEq => by cases hEq), (fun _ hEq => by cases hEq),
              (fun _ hEq => by cases hEq), fun rr hEq => ?_, (fun _ hEq => by cases hEq)⟩
            exact hp4.2 rr (Sum.inr.inj (Sum.inl.inj hEq))
  · -- Arm 5/5: `.corrupt p`
    apply fsCpa_bind
      (Qa := fun _ (crOut : Option (FsPs Pt) × FsEs ℓ Pt) =>
        ∀ st, crOut.1 = some st →
          Fig8RMatch t (.inr (.inr (some st))) →
            ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some st)))).length ≤
              fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1)
    · exact corrEC_tight_and_qDom hWin hℓ hW hq32 hLaw hPt C K Dh encPt encT decT idOf lam
        hqep hi hkStep t es0 hesFit hesInv _ _ rfl rfl fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨p0, _ | ⟨tup, ρ0⟩⟩
        obtain ⟨⟨_, hρ0, htup⟩, _⟩ := hp2
        simp only [envHd_cons, envTl_cons] at hρ0 htup
        subst hρ0
        have htupFit : ValFitsW w (aEnc ℓ Pt)
            (.prod (mapTy (fSortCKA ℓ Pt) (FsEsSrcTy ℓ Pt))
              (mapTy (fSortCKA ℓ Pt)
                (ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
                  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
                  (RatchetSenderState (BitVec 256))
                  (RatchetReceiverState (BitVec 256) (BitVec 256))
                  (LibsignalMsgPublicPart × Plain ℓ)
                  (ℕ × LibsignalCiphertextWithSalt32)))) tup := by
          rw [htup]; exact ⟨hesFit, hqvFit⟩
        refine ⟨⟨trivial, htupFit, hρcFit⟩, ?_⟩
        dsimp only [compilePureAuxExpr, Expr.v1, Expr.eval]
        simp only [envGet_zero, envGet_succ, mapVarAux_zero, mapVarAux_succ]
        exact congrArg Prod.fst htup
    · apply fsCpa_ret_noOp
      · rfl
      · exact fun ρ3 hp3 => by
          rcases ρ3 with _ | ⟨crOut, _⟩
          dsimp only [compilePureAuxExpr, Expr.v0, Expr.eval]
          simp only [envGet_zero, mapVarAux_zero]
          refine ⟨(fun _ hEq => by cases hEq), (fun _ hEq => by cases hEq),
            (fun _ hEq => by cases hEq), (fun _ hEq => by cases hEq), fun st hEq => ?_⟩
          exact hp3.2 st (Sum.inr.inj hEq)

private theorem compTagsIn_compilePureAuxRed_init
    {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι κ : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    {G : OracleSpec.{0, 0} κ} {C₁ : ReductionDsl.GameCodec S₁ G} {C₂ : ReductionDsl.GameCodec S₂ G}
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂}
    (ad : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT
      rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
    {U : I₂.Tag → Prop}
    (hInit : compTagsIn (I := I₂) U (compilePureAuxComp M R.init)) :
    compTagsIn (I := I₂) U (compilePureAuxRed M ad R).init := by
  dsimp only [compilePureAuxRed, ReductionDsl.Comp.wkTop2, compTagsIn]
  exact ⟨trivial, trivial, trivial, (compTagsIn_renameM U _ _).2 hInit, trivial⟩

private theorem compTagsIn_compilePureAuxRed_finish
    {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι κ : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    {G : OracleSpec.{0, 0} κ} {C₁ : ReductionDsl.GameCodec S₁ G} {C₂ : ReductionDsl.GameCodec S₂ G}
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂}
    (ad : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT
      rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
    {U : I₂.Tag → Prop}
    (hFin : compTagsIn (I := I₂) U (compilePureAuxComp M R.finish)) :
    compTagsIn (I := I₂) U (compilePureAuxRed M ad R).finish := by
  dsimp only [compilePureAuxRed, ReductionDsl.Comp.wkTop3, compTagsIn]
  exact ⟨trivial, trivial, trivial, (compTagsIn_renameM U _ _).2 hFin, trivial⟩

private theorem exprHasNoOps_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      exprHasNoOps e = true → exprHasNoOps (e.renameM ξ) = true
  | _, _, _, _, .var _, _ | _, _, _, _, .unit, _ | _, _, _, _, .bool _, _
  | _, _, _, _, .nat _, _ | _, _, _, _, .none, _ | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .op _ _, h => by cases h
  | _, _, _, ξ, .mulK _ a, h | _, _, _, ξ, .divK _ a, h | _, _, _, ξ, .modK _ a, h
  | _, _, _, ξ, .not a, h | _, _, _, ξ, .fst a, h | _, _, _, ξ, .snd a, h
  | _, _, _, ξ, .inl a, h | _, _, _, ξ, .inr a, h | _, _, _, ξ, .some a, h
  | _, _, _, ξ, .len a, h | _, _, _, ξ, .tconst a, h => exprHasNoOps_renameM ξ a h
  | _, _, _, ξ, .add a b, h | _, _, _, ξ, .sub a b, h | _, _, _, ξ, .lt a b, h
  | _, _, _, ξ, .eqN a b, h | _, _, _, ξ, .and a b, h | _, _, _, ξ, .pair a b, h
  | _, _, _, ξ, .cons a b, h | _, _, _, ξ, .take a b, h | _, _, _, ξ, .appendL _ a b, h
  | _, _, _, ξ, .tget a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact Bool.and_eq_true_iff.2 ⟨exprHasNoOps_renameM ξ a ha, exprHasNoOps_renameM ξ b hb⟩
  | _, _, _, ξ, .letE a b, h | _, _, _, ξ, .findB _ a b, h | _, _, _, ξ, .anyB _ a b, h
  | _, _, _, ξ, .mapB _ a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact Bool.and_eq_true_iff.2 ⟨exprHasNoOps_renameM ξ a ha, exprHasNoOps_renameM _ b hb⟩
  | _, _, _, ξ, .ite c a b, h | _, _, _, ξ, .tset c a b, h => by
      obtain ⟨⟨hc, ha⟩, hb⟩ := Bool.and_eq_true_iff.1 h |>.imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprHasNoOps_renameM ξ c hc, exprHasNoOps_renameM ξ a ha⟩,
          exprHasNoOps_renameM ξ b hb⟩
  | _, _, _, ξ, .caseOpt c a b, h => by
      obtain ⟨⟨hc, ha⟩, hb⟩ := Bool.and_eq_true_iff.1 h |>.imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprHasNoOps_renameM ξ c hc, exprHasNoOps_renameM ξ a ha⟩,
          exprHasNoOps_renameM _ b hb⟩
  | _, _, _, ξ, .caseSum c a b, h => by
      obtain ⟨⟨hc, ha⟩, hb⟩ := Bool.and_eq_true_iff.1 h |>.imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprHasNoOps_renameM ξ c hc, exprHasNoOps_renameM _ a ha⟩,
          exprHasNoOps_renameM _ b hb⟩
  | _, _, _, ξ, .foldrB _ c a b, h => by
      obtain ⟨⟨hc, ha⟩, hb⟩ := Bool.and_eq_true_iff.1 h |>.imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprHasNoOps_renameM ξ c hc, exprHasNoOps_renameM ξ a ha⟩,
          exprHasNoOps_renameM _ b hb⟩

private theorem fig8AdaptQ_wkTop1_hasNoOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    exprHasNoOps
      (ReductionDsl.Expr.wkTop1 (Γ := Γ)
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam).adaptQ) = true :=
  exprHasNoOps_renameM _ _ (rfl :
    exprHasNoOps (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam).adaptQ = true)

private theorem fig8AdaptR_call_hasNoOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    {a b c d e : Ty (atomicSig ℓ Pt)} :
    exprHasNoOps
      (Computational.Proofs.ReductionDsl.PureAuxMacroLift.callAdaptR
        (a := a) (b := b) (c := c) (d := d) (e := e)
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam).adaptR) = true :=
  exprHasNoOps_renameM _ _ (rfl :
    exprHasNoOps (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam).adaptR = true)

private theorem sessOK_kit_of_liftRe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : Computational.Proofs.WordRAM.Compile.DynSites.SiteD
      (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (h : SessOK w (aEnc ℓ Pt) A Wd P (liftReC C K Dh encPt encT decT lam I hw0 c) Q B) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (Computational.Proofs.WordRAM.Session.KitLiftRe.kitLiftC
        C K Dh encPt encT decT lam I hw0 c) Q B :=
  h

private theorem sessOK_liftRe_of_kit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : Computational.Proofs.WordRAM.Compile.DynSites.SiteD
      (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (h : SessOK w (aEnc ℓ Pt) A Wd P
      (Computational.Proofs.WordRAM.Session.KitLiftRe.kitLiftC
        C K Dh encPt encT decT lam I hw0 c) Q B) :
    SessOK w (aEnc ℓ Pt) A Wd P (liftReC C K Dh encPt encT decT lam I hw0 c) Q B :=
  h

/-- Pure-expression evaluation helper for `wkTop1 ad.adaptQ` (`0` `liftReC` / `wireEval`). -/
private theorem ckaAdaptQ_wkTop1_eval {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (σT : Ty (atomicSig ℓ Pt))
    (s : (σT.prod (.prod IdKey IdKey)).denote)
    (qencT : (fig8SmCodec ℓ Pt).Q.denote) :
    (ReductionDsl.Expr.wkTop1
      (Γ := (.prod IdKey IdKey) ::
        (σT.prod (.prod IdKey IdKey)) :: [(fig8SmCodec ℓ Pt).Q])
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam).adaptQ).eval
      (.cons qencT (.cons s.2 (.cons s (.cons qencT .nil)))) = adaptQVal qencT := by
  dsimp only [ckaToFig8Adapters, ReductionDsl.Expr.wkTop1]
  rw [Expr.renameM_eval (ρ₁ := .cons qencT .nil) _
    (fun ⦃_⦄ u => by rcases u with _ | u <;> [rfl; exact nomatch u])]
  exact fig8AdaptQ_eval_eq C Dh encPt encT lam qencT

/-- Pure-expression evaluation helper for `callAdaptR ad.adaptR` (`0` `liftReC` / `wireEval`). -/
private theorem ckaAdaptR_call_eval {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (σT : Ty (atomicSig ℓ Pt))
    (s : (σT.prod (.prod IdKey IdKey)).denote)
    (qencT : (fig8SmCodec ℓ Pt).Q.denote)
    (qv0 : (mapTy (fSortCKA ℓ Pt)
      (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).Q).denote)
    (out : ((mapTy (fSortCKA ℓ Pt)
      (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).R).prod σT).denote) :
    (Computational.Proofs.ReductionDsl.PureAuxMacroLift.callAdaptR
      (a := (mapTy (fSortCKA ℓ Pt)
        (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).R).prod σT)
      (b := σT)
      (c := mapTy (fSortCKA ℓ Pt)
        (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).Q)
      (d := .prod IdKey IdKey)
      (e := σT.prod (.prod IdKey IdKey))
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam).adaptR).eval
      (.cons out.1 (.cons out (.cons s.1 (.cons qv0 (.cons s.2 (.cons s (.cons qencT .nil))))))) =
    adaptRVal out.1 qencT := by
  dsimp only [ckaToFig8Adapters]
  rw [Computational.Proofs.ReductionDsl.PureAuxMacroLift.callAdaptR_eval]
  exact Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK.fig8AdaptR_eval_eq
    C Dh encPt encT lam out.1 qencT

/-- Adapter-free, bundle-free `wireEval` identity on the 4-bind `compilePureAuxRed.handle` skeleton
with `(σT, qT, rT, eQ, eR, c_hdl)` all 1-node free variables (`0` `generalize`, `0` `adaptR`, `0` `MB`!). -/
private theorem wireEval_liftReC_ckaHandle_skeleton {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (hw0 : 0 < w)
    (σT qT rT : Ty (atomicSig ℓ Pt))
    (eQ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      ((fig8SmCodec ℓ Pt).Q :: (.prod IdKey IdKey) ::
        (σT.prod (.prod IdKey IdKey)) :: [(fig8SmCodec ℓ Pt).Q]) qT)
    (eR : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (rT :: (rT.prod σT) :: σT :: qT :: (.prod IdKey IdKey) ::
        (σT.prod (.prod IdKey IdKey)) :: [(fig8SmCodec ℓ Pt).Q]) (fig8SmCodec ℓ Pt).R)
    (hNoQ : exprHasNoOps eQ = true)
    (hNoR : exprHasNoOps eR = true)
    (c_hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      [σT, qT, .prod IdKey IdKey] (rT.prod σT))
    (s : (σT.prod (.prod IdKey IdKey)).denote)
    (qencT : (fig8SmCodec ℓ Pt).Q.denote)
    (qv0 : qT.denote)
    (hqEval : eQ.eval (.cons qencT (.cons s.2 (.cons s (.cons qencT .nil)))) = qv0)
    (rf : rT.denote → ((fig8SmCodec ℓ Pt).R).denote)
    (hrEval : ∀ out : (rT.prod σT).denote,
      eR.eval (.cons out.1 (.cons out (.cons s.1 (.cons qv0 (.cons s.2 (.cons s (.cons qencT .nil))))))) =
        rf out.1) :
    wireEval
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.bind (.ret (.snd (.var .zero)))
          (.bind (.ret (.letE (.var (.succ (.succ .zero))) eQ))
            (.bind (.ret (.fst (.var (.succ (.succ .zero)))))
              (.bind (ReductionDsl.Comp.wkTop3 c_hdl)
                (.ret (.pair
                  (.letE (.fst (.var .zero)) eR)
                  (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))))))))
      (.cons s (.cons qencT .nil)) =
    (wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 c_hdl)
      (.cons s.1 (.cons qv0 (.cons s.2 .nil))) >>=
    fun out => pure (rf out.1, (out.2, s.2))) := by
  dsimp only [ReductionDsl.Comp.wkTop3]
  have hqQ : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
      (.letE (.var (.succ (.succ .zero))) eQ) :=
    liftQFree_of_hasNoOps C K Dh encPt encT decT lam _ (Bool.and_eq_true_iff.2 ⟨rfl, hNoQ⟩)
  have hqR : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
      (.pair (.letE (.fst (.var .zero)) eR)
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero)))))) :=
    liftQFree_of_hasNoOps C K Dh encPt encT decT lam _
      (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, hNoR⟩, rfl⟩)
  rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_bind,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (.snd (.var .zero)) rfl,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (.letE (.var (.succ (.succ .zero))) eQ) hqQ,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (.fst (.var (.succ (.succ .zero)))) rfl,
    liftReC_renameM,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (.pair (.letE (.fst (.var .zero)) eR)
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero)))))) hqR]
  dsimp only [wireEval]
  simp only [liftReX_eval, pure_bind, envGet_zero, envGet_succ, Expr.eval]
  rw [hqEval]
  rw [wireEval_renameM _ _
    (.cons s.1 (.cons qv0 (.cons s.2 .nil))) _
    (fun ⦃_⦄ v => by
      rcases v with _ | (_ | (_ | v))
      · rfl
      · rfl
      · rfl
      · exact nomatch v)]
  refine bind_congr fun out => ?_
  rw [hrEval out]

/-- Inductive `Comp` unfolding of `(compilePureAuxRed MB ad R).handle` (`0` `liftReC` / `wireEval`!). -/
private theorem ckaCompilePureAuxRed_handle_eq {ℓ q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
      (FsAdIface ℓ Pt) (Fig8G Pt ℓ)
      (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool) :
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    let ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    (compilePureAuxRed MB ad R).handle =
      .bind (.ret (.snd (.var .zero)))
        (.bind (.ret (.letE (.var (.succ (.succ .zero))) (ReductionDsl.Expr.wkTop1 ad.adaptQ)))
          (.bind (.ret (.fst (.var (.succ (.succ .zero)))))
            (.bind (ReductionDsl.Comp.wkTop3 (compilePureAuxComp MB R.handle))
              (.ret (.pair
                (.letE (.fst (.var .zero))
                  (Computational.Proofs.ReductionDsl.PureAuxMacroLift.callAdaptR ad.adaptR))
                (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero)))))))))) :=
  rfl

/-- Parametric `wireEval` identity for `(compilePureAuxRed MB (ckaToFig8Adapters ...) R).handle`
keeping `R` completely opaque (`0` unfolding of `R.handle`!). -/
private theorem wireEval_liftReC_ckaCompilePureAuxRed_handle {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hw0 : 0 < w)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
      (FsAdIface ℓ Pt) (Fig8G Pt ℓ)
      (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (s : (compilePureAuxRed
      (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ.denote)
    (qencT : (fig8SmCodec ℓ Pt).Q.denote) :
    wireEval
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxRed
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
          (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).handle)
      (.cons s (.cons qencT .nil)) =
    (wireEval
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))) R.handle))
      (.cons s.1 (.cons (adaptQVal qencT) (.cons s.2 .nil))) >>=
    fun out => pure (adaptRVal out.1 qencT, (out.2, s.2))) := by
  let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
  let ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  let CkaCd := ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
    Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  let σT := mapTy MB.fSort R.σ
  let qT := mapTy MB.fSort CkaCd.Q
  let rT := mapTy MB.fSort CkaCd.R
  exact Eq.trans
    (congrArg
      (fun c =>
        wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 c)
          (.cons s (.cons qencT .nil)))
      (ckaCompilePureAuxRed_handle_eq C Dh encPt encT idOf lam R))
    (wireEval_liftReC_ckaHandle_skeleton C K Dh encPt encT decT lam hw0 σT qT rT
      (ReductionDsl.Expr.wkTop1
        (Γ := (.prod IdKey IdKey) ::
          (σT.prod (.prod IdKey IdKey)) :: [(fig8SmCodec ℓ Pt).Q]) ad.adaptQ)
      (Computational.Proofs.ReductionDsl.PureAuxMacroLift.callAdaptR
        (a := rT.prod σT) (b := σT) (c := qT) (d := .prod IdKey IdKey)
        (e := σT.prod (.prod IdKey IdKey)) ad.adaptR)
      (fig8AdaptQ_wkTop1_hasNoOps C Dh encPt encT idOf lam)
      (fig8AdaptR_call_hasNoOps C Dh encPt encT idOf lam)
      (compilePureAuxComp MB R.handle)
      s qencT (adaptQVal qencT)
      (ckaAdaptQ_wkTop1_eval C Dh encPt encT idOf lam σT s qencT)
      (fun r => adaptRVal r qencT)
      (ckaAdaptR_call_eval C Dh encPt encT idOf lam σT s qencT (adaptQVal qencT)))

/-- Core `SessOK` step invariant (`FsEsInv` + `ExtEpochEs`) for `implUniEC` under `liftReC`. -/
private theorem implUniEC_cpa_step_sessOK {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    {qep' i kStep : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hkStep : kStep ≤ q)
    (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    let hw0 := pos_of_ramWordWindow hWin
    let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let hfin : GsuppFiniteAll _ Ans :=
      fsCertAnsRe_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hWin hLaw C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    let qencT := (fig8SmCodec ℓ Pt).qenc t
    let Pc : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        [FsEsSrcTy ℓ Pt, ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)]) → Prop :=
      fun ρ => (FsEsInv qep' q n i kStep (envHd ρ) ∧ ExtEpochEs i (envHd ρ)) ∧
        envHd (envTl ρ) = adaptQVal qencT ∧
        envHd (envTl (envTl ρ)) = (idOf .A, idOf .B)
    ∃ Bc, SessOK w (aEnc ℓ Pt) Ans Wd Pc
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB
          (implUniEC (q + 1) (fsB0 q) 1 qep' maxForwardJumps i (.var .zero) (.var (.succ .zero)))))
      (fun _ y => FsEsInv qep' q n i (kStep + 1) y.2 ∧ ExtEpochEs i y.2) Bc := by
  intro hw0 Ans hfin qc Wd MB qencT Pc
  have mc := fsMacroCerts_of_slice hWin hℓ hW hq32 hLaw hPt C K Dh encPt encT decT idOf lam hfin
  have hesCore := liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT)
    (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wd) (P := Pc)
    (Q := fun _ (ev : FsEs ℓ Pt) =>
      FsEsInv qep' q n i kStep ev ∧ ExtEpochVp i ev.1.1.1 ∧ ExtEpochVp i ev.1.1.2)
    MB (.var .zero) rfl (fun _ _ _ => trivial)
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨es, _⟩
      exact ⟨hP.1.1, hP.1.2.1, hP.1.2.2⟩)
  have hqCore := liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT)
    (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := Ans) (Wd := Wd) (P := Pc)
    (Q := fun _ (qv : CSMQ ℓ Pt) =>
      match qv with
      | .inl (.inl (.inl (.inl x))) => fsMOK (Pt := Pt) x.2.1 ∧ True
      | .inl (.inl (.inl (.inr x))) => fsMOK (Pt := Pt) x.2.1 ∧ fsMOK (Pt := Pt) x.2.2.1 ∧ True
      | .inl (.inl (.inr x)) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
      | .inl (.inr x) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
      | .inr _ => True)
    MB (.var (.succ .zero)) rfl (fun _ _ _ => trivial)
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨_, _ | ⟨qv0, _⟩⟩
      dsimp only [compilePureAuxExpr, Expr.eval]
      rw [show qv0 = adaptQVal qencT from hP.2.1]
      exact adaptQVal_fsQin_bounds hPt t ht)
  have hDisp := implUniEC_fs_esInv_sessOK hWin hℓ hW hq32 hPt hqep hi hkStep
    (ExtVp := ExtEpochVp i) (fun _ h => h) mc hesCore hqCore
  have hExt := implUniEC_handle_extEpoch_post (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (idOf := idOf) (lam := lam)
    (B0 := fsB0 q) (hw0 := hw0) (A := Ans) (Γ0 := []) (P := fun ρ => Pc ρ ∧ True)
    (q + 1) (fsB0 q) 1 qep' maxForwardJumps i
    (fun _ hP => ⟨hP.1.1.2, fsCacheExtInv_of_fsHsInv hP.1.1.1.2⟩)
  exact ⟨_, (SessOK.and_post (P2 := fun _ => True) hDisp hExt).conseq
    (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => ⟨h.1.1, h.2⟩) le_rfl⟩

/-- Parametric `IdFig8TightExtra` assembler for any `CostedReduction` with `.σ = FsEsSrcTy ℓ Pt`
and `.handle = implUniEC ...` (`c_init0` and `c_fin0` free 1-node variables!). -/
private theorem idFig8TightExtra_of_mkImplUniEC {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (qep' i : ℕ) (hqep : qep' ≤ q + 5) (hi : i < qep' + 2)
    {c_init0 c_fin0}
    (hnoInit : compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (fun _ : FSAEADTag => False)
      (compilePureAuxRed
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
        (⟨FsEsSrcTy ℓ Pt, c_init0,
          implUniEC (q + 1) (fsB0 q) 1 qep' maxForwardJumps i (.var .zero) (.var (.succ .zero)),
          c_fin0⟩ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
            (FsAdIface ℓ Pt) (Fig8G Pt ℓ)
            (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
              Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
              (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
              (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
            .unit .unit .bool .bool)).init)
    (hInitPost : ∀ v ∈ gsupp _
        (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
        (wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (pos_of_ramWordWindow hWin)
          (compilePureAuxRed
            (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
            (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
            (⟨FsEsSrcTy ℓ Pt, c_init0,
              implUniEC (q + 1) (fsB0 q) 1 qep' maxForwardJumps i (.var .zero) (.var (.succ .zero)),
              c_fin0⟩ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
                (FsAdIface ℓ Pt) (Fig8G Pt ℓ)
                (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
                  Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
                  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
                  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
                .unit .unit .bool .bool)).init) (.cons () .nil)),
      FsEsInv qep' q n i (q - q) v.2.1 ∧ ExtEpochEs i v.2.1 ∧ v.2.2 = (idOf .A, idOf .B))
    (hnoFin : compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (fun _ : FSAEADTag => False)
      (compilePureAuxRed
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
        (⟨FsEsSrcTy ℓ Pt, c_init0,
          implUniEC (q + 1) (fsB0 q) 1 qep' maxForwardJumps i (.var .zero) (.var (.succ .zero)),
          c_fin0⟩ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
            (FsAdIface ℓ Pt) (Fig8G Pt ℓ)
            (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
              Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
              (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
              (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
            .unit .unit .bool .bool)).finish) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fsaeadHeaderWireBij ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessFig8QPred ℓ n) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (compilePureAuxRed
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
        (⟨FsEsSrcTy ℓ Pt, c_init0,
          implUniEC (q + 1) (fsB0 q) 1 qep' maxForwardJumps i (.var .zero) (.var (.succ .zero)),
          c_fin0⟩ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
            (FsAdIface ℓ Pt) (Fig8G Pt ℓ)
            (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
              Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
              (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
              (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
            .unit .unit .bool .bool)) := by
  let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
  let ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  let hw0 := pos_of_ramWordWindow hWin
  let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
  let R0 : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
      (FsAdIface ℓ Pt) (Fig8G Pt ℓ)
      (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool :=
    ⟨FsEsSrcTy ℓ Pt, c_init0,
      implUniEC (q + 1) (fsB0 q) 1 qep' maxForwardJumps i (.var .zero) (.var (.succ .zero)),
      c_fin0⟩
  let R_cpa := compilePureAuxRed MB ad R0
  refine IdFig8TightExtra.of_eq (rfl : R_cpa = ⟨R_cpa.σ, R_cpa.init, R_cpa.handle, R_cpa.finish⟩)
    (idFig8TightExtra_mk hWin C K Dh encPt encT decT lam
      (fsaeadHeaderWireBij ℓ Pt) Ans (sessFig8QPred ℓ n) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (σ := R_cpa.σ) (c_init := R_cpa.init) (hdl := R_cpa.handle) (fin := R_cpa.finish)
      (fun k (s : FsEs ℓ Pt × (IdentityKey × IdentityKey)) =>
        FsEsInv qep' q n i (q - k) s.1 ∧ ExtEpochEs i s.1 ∧ s.2 = (idOf .A, idOf .B))
      (wireQDom_liftReC_noQuery C K Dh encPt encT decT lam hw0 Ans hnoInit (.cons () .nil))
      hInitPost
      ?_
      (fun _ _ s _ _ b =>
        wireQDom_liftReC_noQuery C K Dh encPt encT decT lam hw0 Ans hnoFin (.cons s (.cons b .nil))))
  intro k hk t ht hqpred s hsFit hsReach
  let kStep := q - (k + 1)
  have hkStep : kStep ≤ q := Nat.sub_le _ _
  have hkSucc : kStep + 1 = q - k := by dsimp only [kStep]; omega
  let qencT := (fig8SmCodec ℓ Pt).qenc t
  obtain ⟨_, hInner⟩ := implUniEC_cpa_step_sessOK hWin hℓ hq32 hW hLaw hPt C K Dh encPt encT decT
    idOf lam hqep hi hkStep t ht
  have hStepSess := sessOK_liftRe_of_kit (ckaCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) (hw0 := hw0) idOf
    (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
    (fsSampMacro ℓ Pt C Dh encPt encT lam ($ᵗ (BitVec 256)))
    MB.queryMacro
    R0
    (Pst := fun es => FsEsInv qep' q n i kStep es ∧ ExtEpochEs i es)
    (q := qencT)
    (Qc := fun _ y => FsEsInv qep' q n i (kStep + 1) y.2 ∧ ExtEpochEs i y.2)
    (Qout := fun v =>
      FsEsInv qep' q n i (q - k) v.2.1 ∧ ExtEpochEs i v.2.1 ∧ v.2.2 = (idOf .A, idOf .B))
    (sessOK_kit_of_liftRe hInner)
    (fun _ _ _ _ ⟨hes', hext'⟩ => by rw [hkSucc] at hes'; exact ⟨hes', hext', rfl⟩))
  obtain ⟨hwqCore, htightCore⟩ := implUniEC_tight_and_qDom hWin hℓ hW hq32 hLaw hPt
    C K Dh encPt encT decT idOf lam hqep hi hk t ht hqpred s.1 hsFit.1 ⟨hsReach.1, hsReach.2.1⟩
  let s_eta : R_cpa.σ.denote := (s.1, (idOf .A, idOf .B))
  have hsEta : s = s_eta := Prod.ext rfl hsReach.2.2
  have hLHS :
      wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 R_cpa.handle)
        (.cons s (.cons qencT .nil)) =
      wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 R_cpa.handle)
        (.cons s_eta (.cons qencT .nil)) :=
    congrArg (fun s' =>
      wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 R_cpa.handle)
        (.cons s' (.cons qencT .nil))) hsEta
  have hHdlWire := hLHS.trans
    (wireEval_liftReC_ckaCompilePureAuxRed_handle C K Dh encPt encT decT idOf lam hw0
      R0 s_eta qencT)
  have hqencFit : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q qencT :=
    fig8QinOf_valFitsW (Pt := Pt) hWin hℓ hW t ht
  refine ⟨?_, fun v hv hvFit hm _ => ⟨?_, ?_⟩⟩
  · exact Eq.mpr (congrArg
      (WireQDom _ Ans
        (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)))
      hHdlWire) ((wireQDom_bind_pure_right _ _).2 hwqCore)
  · exact hStepSess.post (.cons s (.cons qencT .nil))
      ⟨⟨hsReach.1, hsReach.2.1⟩, hsReach.2.2, rfl⟩ ⟨hsFit, hqencFit, trivial⟩ v hv
  · have hv' := Eq.mp (congrArg (fun oa => v ∈ gsupp _ Ans oa) hHdlWire) hv
    obtain ⟨out, hout, hvEq⟩ := mem_gsupp_bind hv'
    have hvPure := mem_gsupp_pure hvEq
    rw [hvPure] at hvFit hm ⊢
    exact htightCore out hout hvFit.1 hm

/-- Static `IdFig8TightExtra` for unclamped `compilePureAuxRed MB ad (redFSPrivUni{,Coin}Prog ...)`. -/
private theorem idFig8TightExtra_redFSPrivUni_cpa {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (qep' i : ℕ) (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (coinMode : Bool) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fsaeadHeaderWireBij ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessFig8QPred ℓ n) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (compilePureAuxRed
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
        (if coinMode then redFSPrivUniCoinProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i
         else redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i)) := by
  let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
  let ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  let hw0 := pos_of_ramWordWindow hWin
  let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
  have hfin : GsuppFiniteAll _ Ans :=
    fsCertAnsRe_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hWin hLaw C K Dh encPt encT decT lam
  let qc := fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q
  have mc := fsMacroCerts_of_slice hWin hℓ hW hq32 hLaw hPt C K Dh encPt encT decT idOf lam hfin
  cases coinMode
  · let R0 : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
        (FsAdIface ℓ Pt) (Fig8G Pt ℓ)
        (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
        .unit .unit .bool .bool :=
      redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i
    have hInitSess := sessOK_liftRe_of_kit (ckaCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (hw0 := hw0) idOf (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
      (fsSampMacro ℓ Pt C Dh encPt encT lam ($ᵗ (BitVec 256))) MB.queryMacro R0
      (Pin := fun _ => True) (Qc := fun y => FsEsInv qep' q n i 0 y.2 ∧ ExtEpochEs i y.2)
      (Qout := fun y => FsEsInv qep' q n i (q - q) y.2.1 ∧ ExtEpochEs i y.2.1 ∧ y.2.2 = (idOf .A, idOf .B))
      (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        hWin.1 hWin.2 RAMMacros.none idOf hfin qc)
      (sessOK_kit_of_liftRe (redFSPrivUni_init_fs_sessOK hWin hq32 hqep hi mc))
      (fun _ ⟨h1, h2⟩ => by rw [Nat.sub_self]; exact ⟨h1, h2, rfl⟩))
    exact IdFig8TightExtra.of_eq rfl
      (idFig8TightExtra_of_mkImplUniEC hWin hℓ hq32 hW hLaw hPt C K Dh encPt encT decT idOf lam
        qep' i hqep hi
        (compTagsIn_compilePureAuxRed_init MB ad _ (compTagsIn_fsPureAux_noQuery (by
          simp only [CryptoGames.SM.Construction.initFSEStateC,
            CryptoGames.SM.Construction.rootFSC, CryptoGames.SM.Construction.lookupFC,
            compTagsIn, and_self])))
        (fun v hv => hInitSess.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv)
        (compTagsIn_compilePureAuxRed_finish MB ad _ (compTagsIn_fsPureAux_noQuery (by
          simp only [compTagsIn, and_self]))))
  · let R0 : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
        (FsAdIface ℓ Pt) (Fig8G Pt ℓ)
        (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
        .unit .unit .bool .bool :=
      redFSPrivUniCoinProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i
    have hInitSess := sessOK_liftRe_of_kit (ckaCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (hw0 := hw0) idOf (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
      (fsSampMacro ℓ Pt C Dh encPt encT lam ($ᵗ (BitVec 256))) MB.queryMacro R0
      (Pin := fun _ => True) (Qc := fun y => FsEsInv qep' q n i 0 y.2 ∧ ExtEpochEs i y.2)
      (Qout := fun y => FsEsInv qep' q n i (q - q) y.2.1 ∧ ExtEpochEs i y.2.1 ∧ y.2.2 = (idOf .A, idOf .B))
      (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        hWin.1 hWin.2 RAMMacros.none idOf hfin qc)
      (sessOK_kit_of_liftRe (redFSPrivUniCoin_init_fs_sessOK hWin hq32 hqep hi mc))
      (fun _ ⟨h1, h2⟩ => by rw [Nat.sub_self]; exact ⟨h1, h2, rfl⟩))
    exact IdFig8TightExtra.of_eq rfl
      (idFig8TightExtra_of_mkImplUniEC hWin hℓ hq32 hW hLaw hPt C K Dh encPt encT decT idOf lam
        qep' i hqep hi
        (compTagsIn_compilePureAuxRed_init MB ad _ (compTagsIn_fsPureAux_noQuery (by
          simp only [CryptoGames.SM.Construction.initFSEStateC,
            CryptoGames.SM.Construction.rootFSC, CryptoGames.SM.Construction.lookupFC,
            compTagsIn, and_self])))
        (fun v hv => hInitSess.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv)
        (compTagsIn_compilePureAuxRed_finish MB ad _ (compTagsIn_fsPureAux_noQuery (by
          simp only [compTagsIn]))))

/-- **`#48` (`redFSPriv i`)**: dynamic `DynFig8TightExtra` certificate. -/
theorem dynRedFSPriv_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K idA idB Dh encPt encT decT
      lam (fsaeadHeaderWireBij ℓ Pt) (fsCertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (dynFig8SingleRed ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).fig8.redFSPriv i)) := by
  refine DynSinglePair.to_dynFig8TightExtra
    (dynSinglePair_redFSPriv C K idA idB Dh encPt encT decT lam qep q i) ?_
  by_cases hqep : qep ≤ q + 4
  · rw [clamped_redFSPriv_eq_of_le hqep]
    dsimp only [Computational.Proofs.SessionCostedFig8.Bundles.fig8RedsInst, compileFsAtomic]
    rw [← fsB0_eq q]
    exact IdFig8TightExtra.guardRed _ _ fun _ =>
      idFig8TightExtra_redFSPrivUni_cpa hWin hℓ hq32 hW hLaw hPt C K Dh encPt encT decT
        (idsOf idA idB) lam (qep + 1) i (by omega) (Nat.lt_succ_of_lt hi) false
  · rw [clamped_redFSPriv_eq_of_gt (Nat.lt_of_not_ge hqep)]
    split_ifs with hcl
    · dsimp only [Computational.Proofs.SessionCostedFig8.Bundles.fig8RedsInst, compileFsAtomic]
      rw [← fsB0_eq q]
      exact IdFig8TightExtra.guardRed _ _ fun _ =>
        idFig8TightExtra_redFSPrivUni_cpa hWin hℓ hq32 hW hLaw hPt C K Dh encPt encT decT
          (idsOf idA idB) lam (q + 4 + 1) i (by omega) (Nat.lt_succ_of_lt hcl) false
    · exact IdFig8TightExtra.of_dummyFig8SmRed hWin C K Dh encPt encT decT lam
        (fsaeadHeaderWireBij ℓ Pt) _ _ _ _

/-- **`#49` (`redFSPrivCoin i`)**: dynamic `DynFig8TightExtra` certificate. -/
theorem dynRedFSPrivCoin_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K idA idB Dh encPt encT decT
      lam (fsaeadHeaderWireBij ℓ Pt) (fsCertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (dynFig8SingleRed ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i)) := by
  refine DynSinglePair.to_dynFig8TightExtra
    (dynSinglePair_redFSPrivCoin C K idA idB Dh encPt encT decT lam qep q i) ?_
  by_cases hqep : qep ≤ q + 4
  · rw [clamped_redFSPrivCoin_eq_of_le hqep]
    dsimp only [Computational.Proofs.SessionCostedFig8.Bundles.fig8RedsInst, compileFsAtomic]
    rw [← fsB0_eq q]
    exact IdFig8TightExtra.guardRed _ _ fun _ =>
      idFig8TightExtra_redFSPrivUni_cpa hWin hℓ hq32 hW hLaw hPt C K Dh encPt encT decT
        (idsOf idA idB) lam (qep + 1) i (by omega) (Nat.lt_succ_of_lt hi) true
  · rw [clamped_redFSPrivCoin_eq_of_gt (Nat.lt_of_not_ge hqep)]
    split_ifs with hcl
    · dsimp only [Computational.Proofs.SessionCostedFig8.Bundles.fig8RedsInst, compileFsAtomic]
      rw [← fsB0_eq q]
      exact IdFig8TightExtra.guardRed _ _ fun _ =>
        idFig8TightExtra_redFSPrivUni_cpa hWin hℓ hq32 hW hLaw hPt C K Dh encPt encT decT
          (idsOf idA idB) lam (q + 4 + 1) i (by omega) (Nat.lt_succ_of_lt hcl) true
    · exact IdFig8TightExtra.of_dummyFig8SmRed hWin C K Dh encPt encT decT lam
        (fsaeadHeaderWireBij ℓ Pt) _ _ _ _

end PrivTight

/-! ## §3. Static-to-Dynamic `elimDynRed` Transfer (`IdFig8TightExtra.to_elimDynRed`) -/

section ElimDynTransfer

attribute [local irreducible] WireQDom gsupp GsuppQDom

private theorem ren2_get {ℓ : ℕ} {Pt : Type} (idA idB : IdentityKey)
    (ρTail : Env [dynInTy (ℓ := ℓ) (Pt := Pt) .unit])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [.unit, IdsT ℓ Pt] u) :
    (Env.cons () (.cons (idA, idB) ρTail)).get (ren2 v) =
      (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)).get v := by
  rcases v with _ | ⟨_ | v⟩
  · rfl
  · rfl
  · exact nomatch v

private theorem ren3_get {ℓ : ℕ} {Pt : Type} {σ bTy : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (s₀ : σ.denote) (qv : bTy.denote) (ρTail : Env [Ty.prod σ (IdsT ℓ Pt), bTy])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [σ, bTy, IdsT ℓ Pt] u) :
    (Env.cons s₀ (.cons qv (.cons (idA, idB) ρTail))).get (ren3 v) =
      (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)).get v := by
  rcases v with _ | ⟨_ | ⟨_ | v⟩⟩
  · rfl
  · rfl
  · rfl
  · exact nomatch v

private theorem wireEval_liftReC_elimDynRed_init {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool) :
    wireEval
      (liftReC C K Dh encPt encT decT lam I hw0
        (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).init)
      (.cons ((idA, idB), ()) .nil) =
    (wireEval
      (liftReC C K Dh encPt encT decT lam I hw0
        (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext).init)
      (.cons () .nil) >>= fun v => pure (v.1, (v.2, (idA, idB)))) := by
  let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
  dsimp only [elimDynRed, instDynRed]
  rw [liftReC_bind, liftReC_bind, liftReC_bind,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.fst .v0) rfl,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.snd .v1) rfl,
    liftReC_renameM,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0
      (.pair (.fst .v0) (.pair (.snd .v0) .v2)) rfl]
  dsimp only [wireEval]
  simp only [liftReX_eval, pure_bind, Expr.eval, Expr.v0, Expr.v1, Expr.v2, ReductionDsl.Env.get]
  rw [wireEval_renameM
      (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp LiftF R_ext.init))
      ren2
      (appendEnv (.cons () .nil) (.cons (idA, idB) .nil))
      (.cons () (.cons (idA, idB) (.cons ((idA, idB), ()) .nil)))
      (ren2_get idA idB _),
    Fig8DynFsAuthHoles.wireEval_liftReC_elimDynComp_eq C K Dh encPt encT decT lam I hw0 idA idB R_ext.init
      (.cons () .nil)]

private theorem wireEval_liftReC_elimDynRed_handle {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (s₀ : R_ext.σ.denote) (qv : (fig8SmCodec ℓ Pt).Q.denote) :
    wireEval
      (liftReC C K Dh encPt encT decT lam I hw0
        (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).handle)
      (.cons (s₀, (idA, idB)) (.cons qv .nil)) =
    (wireEval
      (liftReC C K Dh encPt encT decT lam I hw0
        (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext).handle)
      (.cons s₀ (.cons qv .nil)) >>= fun v => pure (v.1, (v.2, (idA, idB)))) := by
  let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
  dsimp only [elimDynRed, instDynRed]
  rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_bind,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.snd .v0) rfl,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 .v2 rfl,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.fst .v2) rfl,
    liftReC_renameM,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0
      (.pair (.fst .v0) (.pair (.snd .v0) .v3)) rfl]
  dsimp only [wireEval]
  simp only [liftReX_eval, pure_bind, Expr.eval, Expr.v0, Expr.v2, Expr.v3, ReductionDsl.Env.get]
  rw [wireEval_renameM
      (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp LiftF R_ext.handle))
      ren3
      (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil))
      (.cons s₀ (.cons qv (.cons (idA, idB) (.cons (s₀, (idA, idB)) (.cons qv .nil)))))
      (ren3_get idA idB s₀ qv _),
    Fig8DynFsAuthHoles.wireEval_liftReC_elimDynComp_eq C K Dh encPt encT decT lam I hw0 idA idB R_ext.handle
      (.cons s₀ (.cons qv .nil))]

private theorem wireEval_liftReC_elimDynRed_finish {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (s₀ : R_ext.σ.denote) (b : Bool) :
    wireEval
      (liftReC C K Dh encPt encT decT lam I hw0
        (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).finish)
      (.cons (s₀, (idA, idB)) (.cons b .nil)) =
    wireEval
      (liftReC C K Dh encPt encT decT lam I hw0
        (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext).finish)
      (.cons s₀ (.cons b .nil)) := by
  let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
  dsimp only [elimDynRed, instDynRed]
  rw [liftReC_bind, liftReC_bind, liftReC_bind,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.snd .v0) rfl,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 .v2 rfl,
    liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.fst .v2) rfl,
    liftReC_renameM]
  dsimp only [wireEval]
  simp only [liftReX_eval, pure_bind, Expr.eval, Expr.v0, Expr.v2, ReductionDsl.Env.get]
  rw [wireEval_renameM
      (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp LiftF R_ext.finish))
      ren3
      (appendEnv (.cons s₀ (.cons b .nil)) (.cons (idA, idB) .nil))
      _
      (fun ⦃_⦄ v => by
        rcases v with _ | ⟨_ | ⟨_ | v⟩⟩
        · rfl
        · rfl
        · rfl
        · exact nomatch v),
    Fig8DynFsAuthHoles.wireEval_liftReC_elimDynComp_eq C K Dh encPt encT decT lam I hw0 idA idB R_ext.finish
      (.cons s₀ (.cons b .nil))]

private theorem to_elimDynRed_handle {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (qPredIn : (Fig8G Pt ℓ).Domain → Prop)
    (n_out : ℕ) (qPredOut : W.Domain → Prop)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (Reach₀ : ℕ → R_ext.σ.denote → Prop)
    (hH₀ : ∀ k < q, ∀ t, fig8QinOf Pt ℓ w n t → qPredIn t →
      ∀ s₀ : R_ext.σ.denote, ValFitsW w (aEnc ℓ Pt) R_ext.σ s₀ → Reach₀ (k + 1) s₀ →
        WireQDom _ Ans (sessChalQDomWhere hI n_out qPredOut)
          (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
            (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext).handle)
            (.cons s₀ (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
        ∀ v ∈ gsupp _ Ans
            (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
              (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext).handle)
              (.cons s₀ (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          ValFitsW w (aEnc ℓ Pt) (.prod (fig8SmCodec ℓ Pt).R R_ext.σ) v →
          Fig8RMatch t v.1 →
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 →
          Reach₀ k v.2 ∧
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤
            fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1)
    {k : ℕ} (hk : k < q) {t : (Fig8G Pt ℓ).Domain} (hqin : fig8QinOf Pt ℓ w n t)
    (hqpred : qPredIn t)
    (s : (Ty.prod R_ext.σ (IdsT ℓ Pt)).denote)
    (hsFit : ValFitsW w (aEnc ℓ Pt) (.prod R_ext.σ (IdsT ℓ Pt)) s)
    (hReach : s.2 = (idA, idB) ∧ Reach₀ (k + 1) s.1) :
    WireQDom _ Ans (sessChalQDomWhere hI n_out qPredOut)
      (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).handle)
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
    ∀ v ∈ gsupp _ Ans
        (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
          (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).handle)
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
      ValFitsW w (aEnc ℓ Pt) (.prod (fig8SmCodec ℓ Pt).R (.prod R_ext.σ (IdsT ℓ Pt))) v →
      Fig8RMatch t v.1 →
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 →
      (v.2.2 = (idA, idB) ∧ Reach₀ k v.2.1) ∧
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤
        fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rcases s with ⟨s₀, ids⟩
  rcases hReach with ⟨rfl, hR₀⟩
  obtain ⟨hwq, hgs⟩ := hH₀ k hk t hqin hqpred s₀ hsFit.1 hR₀
  have hEq := wireEval_liftReC_elimDynRed_handle C K idA idB Dh encPt encT decT lam I
    (pos_of_ramWordWindow hWin) R_ext s₀ ((fig8SmCodec ℓ Pt).qenc t)
  refine ⟨?_, fun v hv hvFit hm hob => ?_⟩
  · rw [hEq]
    exact (wireQDom_bind_pure_right _ _).2 hwq
  · rw [hEq] at hv
    obtain ⟨v₀, hv₀, hvEq⟩ := mem_gsupp_bind hv
    have hvPure := mem_gsupp_pure hvEq
    rw [hvPure] at hvFit hm hob ⊢
    have h0 := hgs v₀ hv₀ ⟨hvFit.1, hvFit.2.1⟩ hm hob
    exact ⟨⟨rfl, h0.1⟩, h0.2⟩

/-- **Static-to-Dynamic `elimDynRed` transfer for `IdFig8TightExtra`**: lifts any static
`IdFig8TightExtra` certificate on `instDynRed LiftF idA idB R_ext` directly to
`DynFig8TightExtra` on `elimDynRed LiftF R_ext`! -/
theorem IdFig8TightExtra.to_elimDynRed {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {hWin : RAMWordWindow w}
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    {qPredIn : (Fig8G Pt ℓ).Domain → Prop}
    {n_out : ℕ} {qPredOut : W.Domain → Prop}
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hId : IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn
      n_out qPredOut
      (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext)) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam hI Ans qPredIn
      n_out qPredOut
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext) := by
  obtain ⟨Reach₀, hQI₀, hRI₀, hH₀, hF₀⟩ := hId.exists_extra
  exact DynFig8TightExtra.of_eq rfl
    (dynFig8TightExtra_mk hWin C K idA idB Dh encPt encT decT lam hI Ans qPredIn n_out qPredOut
      (σ := .prod R_ext.σ (IdsT ℓ Pt))
      (c_init := (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).init)
      (hdl := (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).handle)
      (fin := (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).finish)
      (fun k (s : R_ext.σ.denote × (IdentityKey × IdentityKey)) =>
        s.2 = (idA, idB) ∧ Reach₀ k s.1)
      (by
        rw [wireEval_liftReC_elimDynRed_init C K idA idB Dh encPt encT decT lam I
          (pos_of_ramWordWindow hWin) R_ext]
        exact (wireQDom_bind_pure_right _ _).2 hQI₀)
      (fun v hv => by
        rw [wireEval_liftReC_elimDynRed_init C K idA idB Dh encPt encT decT lam I
          (pos_of_ramWordWindow hWin) R_ext] at hv
        obtain ⟨v₀, hv₀, hvEq⟩ := mem_gsupp_bind hv
        rw [mem_gsupp_pure hvEq]
        exact ⟨rfl, hRI₀ v₀ hv₀⟩)
      (fun _ hk _ hqin hqpred s hsFit hReach =>
        to_elimDynRed_handle hWin C K idA idB Dh encPt encT decT lam hI Ans qPredIn n_out qPredOut
          R_ext Reach₀ hH₀ hk hqin hqpred s hsFit hReach)
      (fun k hk ⟨s₀, _⟩ hsFit ⟨hids, hR₀⟩ b => by
        subst hids
        rw [wireEval_liftReC_elimDynRed_finish C K idA idB Dh encPt encT decT lam I
          (pos_of_ramWordWindow hWin) R_ext s₀ b]
        exact hF₀ k hk s₀ hsFit.1 hR₀ b))

end ElimDynTransfer

end Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFs
