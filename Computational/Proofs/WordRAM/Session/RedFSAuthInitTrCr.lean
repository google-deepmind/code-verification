/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthReach  -- proof-setup: allow-public-import FsAuthReach, fsAuthRInitPred, RouterRInv, LocalRouterIn, LocalRouterOut, and RouterQueryCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly, noOpExpr, SrcROutOK, and RedFSAuth4ArmCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstSrcOK and liftReE appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import PrimQueryBnd, PrimAnsOk, and FitsBytesHead appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire
public import Computational.Proofs.WordRAM.Session.AutoSessRestRedFs  -- proof-setup: allow-public-import FsSig, FsOO, FsHsRaw, FsVpRaw, FsGsRaw, FsRecRaw, FsAnsPred, FsSiteD, and fsMultiBnd appear in exported signatures

/-!
# `#47 redFSAuth` `init`, `.tr`, & `.cr` Arm Discharges (`Session/RedFSAuthInitTrCr`, C7B-FS)

**Not trusted.** Discharges the **`hInit`** (`R.init` = `initFSMultiBucketAuthEStateC`) and
**`hTrCr`** (`.tr` transmit arm = `cEpMgmtE` + `vSendC` + `cRecordE`, and `.cr` corrupt arm =
`cCorrAllowedE` + `cAfterCorrE` + `fsMultiBucketAuthRevealC`) obligations of
`RedFSAuthReach.redFSAuth4ArmCert_of_arms`, parametric over `RouterQueryCert` (`hRouter`), at the
concrete `sessDynKit` + `fsQC` (`fsSessQueryCode_opCap`) + `fsCertAns` (`fsChalAnsA_opCap`)
hooks with `2 ^ 20 + bInit ≤ fig8XI ℓ q` and step budget `fig8XS ℓ n q`:

* **§1. Wire-Substitution `liftReE` Invariance (`SessOK.liftReE_substWire`), `withValFitsW`, &
  Source-Level `SubstSrcOK` Combinators**:
  * Proves `liftReE` commutes with `substExpr σ` (`substComp`) for any `isWireOnly` substitution
    `σ`, with exact invariance of `compFitsW`, `wireEval`, and `dynX`.
  * Provides `SessOK.withValFitsW` / `sWithFits` and 1-line `SubstSrcOK` rules
    (`ret_src`, `ret_noOp`, `ite_src`, `ite_noOp`, `caseOpt_src`, `caseOpt_noOp`, `caseSum_src`,
    `caseSum_noOp`).
* **§2. Concrete `fsQC` (`opCap`) & `fsCertAns` (`opCap`) `PrimQueryBnd`, `PrimAnsOk`, &
  `fsSendExpr` Certificate**:
  * Sharp per-tag `PrimQueryBnd` (`primQueryBnd_fsQC`) and `PrimAnsOk` (`primAnsOk_fsCertAns`),
    plus `fsSendExpr_of_primQueryBnd` via `Fig8CkaOpLift.fsSendExpr_sessOK` (valid across **all**
    `w ∈ [64, 192]` under `Fits w (ss.2 + 1)`, with **zero** `< 2 ^ 60` index restriction!).
* **§3. Shared Multi-Bucket Helper Certificates**:
  * `pbaTableLookupE`, `lookupMultiBucketFC`, `sessionsMemBucketE`, `sessionsIdxOfBucketE`,
    `sessionsLenBucketE`, `sessionsAppendOneBucketE`, `regSessMultiBucketE`,
    `regSessOptMultiBucketE`, and `rootFSMultiBucketAuthC`.
* **§4. `hInit` Discharge (`initFSMultiBucketAuthEStateC` → `FsAuthReach … q`)**.
* **§5. `.tr` & `.cr` Arm Discharges (`hTrCr` at `fig8XS ℓ n q`) & Concrete `FsAuthQPre`/`FsAuthQPost`**.
* **§6. Non-Vacuous Regime A (`w = 64, n = 2 ^ 20, q ≤ 2 ^ 24`) & Regime B (`w = 192, n = 2 ^ 130`)
  Witnesses with Real Hooks (`fsQC`, `fsCertAns`, `sessDynKit`, `FsAuthReach`)**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (Header healEpoch)
open CryptoVerification.E2E (Bytes idsOf vecU8)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicGroupOp AtomicPtEncOp AtomicPureOp AtomicSymOp
  AtomicUnifBase B BV128 BV256 Comp Env Expr IdKey Iface Ops PK PlainT PtT Sig Ty U32 U64 U8
  UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig ckaStT fig8CtOfV
  fig8CtT fig8HdrT fig8SmCodec fig8StOfV fig8StT fsRecvStT fsSendStOfV
  fsSendStT fsaeadHeaderIface lctOfV lctT lctV liftRen lpubOfV lpubT lpubV partyToBool
  wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (anyExtMultiBucketVRE
  fsMultiBucketAuthCommitC fsMultiBucketAuthFsSendC fsMultiBucketAuthRevealC
  fsMultiBucketAuthStartSendC hooksFSMultiBucketAuthC initFSMultiBucketAuthEStateC
  isExtMultiBucketEntryE lookupMultiBucketFC mbHsBook mbHsCache mbHsEmptyE mbHsGetBookAt mbHsLfWin
  mbHsMk mbHsSessionsTbl mbHsSetBookAt mbHsSetCache mbHsSetSessionsAt mbHsSetTableAt mbHsTableTbl
  pbaTableLookupE postLeakBucketE rangeListBucketC redFSAuthMultiBucketProg regSessMultiBucketE
  regSessOptMultiBucketE rootFSMultiBucketAuthC sessionsAppendOneBucketE sessionsIdxOfBucketE
  sessionsLenBucketE sessionsMemBucketE unliftMultiBucketEntryE unliftMultiBucketVRE
  validGuessBucketParAuthE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_prod_length encode_sum_inl encode_sum_inr encode_unit_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadEncExpr appAux chainGenExpr ckaInitAExpr
  ckaInitBExpr ckaSendExpr defaultEExpr eqPtExpr fsInitRecvExpr fsInitSendExpr fsSendExpr lamIExpr
  lctOfV_lctV lpubOfV_lpubV opPtEncPk opPure opSym pkLitExpr prngInitExpr prngUpExpr)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE
  qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 envId1 evalEnvMap
  evalEnvMap_liftEnv1 evalEnvMap_liftEnv2 evalEnvMap_liftEnvFst exprWk1 fsMultiPureAuxBundle
  fsaeadMultiAtomicIface liftEnv1 liftEnv2 liftEnvFold liftEnvFst routerQueryMacro routerStTy
  substExpr substExpr_eval toFsTag)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length
  encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length optPtBitsLe ptEncTag
  pureOpSite symTag valFitsW_bv128 valFitsW_bv256 valFitsW_bytes_of_le valFitsW_pk valFitsW_u32
  valFitsW_u64 valFitsW_u8)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessBaseWireBij sessPtIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsQC_cs_XQ_le fsQC_prim_XQ_le_opCap
  fsQC_samplePt_XQ_le_opCap fsQC_tr_XQ_le)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree SessOK.liftRe_ret liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap fig8XI fig8XS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsChalQC_tight mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_add liftReE_bool
  liftReE_callPureMacroAux liftReE_caseOpt liftReE_cons liftReE_eqN liftReE_fst liftReE_inl
  liftReE_inr liftReE_ite liftReE_ite_notQFree liftReE_letE liftReE_modK liftReE_nat liftReE_nil
  liftReE_none liftReE_of_qFree liftReE_op_ptEnc liftReE_op_pure liftReE_op_sym liftReE_pair
  liftReE_snd liftReE_some liftReE_sub liftReE_tconst liftReE_tset liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimAnsOk PrimQueryBnd
  chainGenExpr_ok ckaInitAExpr_ok ckaInitBExpr_ok ckaSendExpr_ok defaultEExpr_ok encode_idKey_length
  encode_opt_bv_length encode_opt_bytes_le eqPtExpr_ok fitsBytesHead_bytes fitsBytesHead_io
  fits_opFitsK_mul fsInitRecvExpr_ok fsInitSendExpr_ok lamIExpr_ok liftReE_appAux liftReE_proj
  pkLitExpr_ok primAnsOk_of_sessWireAnsA prngInitExpr_ok prngUpExpr_ok sessOpTag_len_grp
  sessOpTag_len_ptEnc sessOpTag_len_sym_hmac1 sessOpTag_len_sym_nonHmac valFitsW_pt)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (liftReE_foldrB)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (RedFSAuth4ArmCert env_get_succ
  env_get_zero exprFitsW_of_isWireOnly exprFitsW_substExpr exprWork_of_noOpExpr isWireOnly
  isWireOnly_liftEnv1 isWireOnly_liftEnvFst isWireOnly_renameM liftQFree_of_noOpExpr
  mkHandle5Arm noOpExpr noOpExpr_compilePureAuxExpr noOpExpr_of_isWireOnly rangeListBucketC_substOK
  sessDynKit_ws_eq_6)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (FsMultiCkaRed RouterQueryCert
  initRouterSt_valFitsW)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (SrcROutOK
 encode_nat_length_le_of_lt_pow encode_opt_partyState_le_fig8CrCap_of_vSLen
 encode_option_length_le encode_option_some_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (FsAuthReach FsAuthStTy LocalRouterIn
  LocalRouterOut RouterRInv SubstOK.wkTop3 SubstSrcOK.query_router_noOp
  SubstSrcOK.sample_bv256_fsMulti SubstSrcOK.sample_pt_fsMulti envInitTop2 envTop3
  fig8Qin_tr_unpack fsAuthCapIn fsAuthCapK fsAuthRInitPred isWireOnly_envInitTop2
  isWireOnly_envTop3 mkHandle5Arm_cr_substOK mkHandle5Arm_tr_substOK redFSAuth4ArmCert_of_arms
  valFitsW_idKey)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterStInv le_maxWNat_of_fits
  lpubShp maxWNat ofCaps wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire (SessOK.liftReE_substWire
  SessOK.substComp_wire SubstSrcOK.caseOpt_noOp SubstSrcOK.caseOpt_src SubstSrcOK.caseSum_noOp
  SubstSrcOK.caseSum_src SubstSrcOK.ite_noOp SubstSrcOK.ite_src SubstSrcOK.ret_noOp
  SubstSrcOK.ret_src envFitsW_evalEnvMap_of_wire isWireOnly_liftEnv2
  liftReE_substExpr_of_wire primQueryBnd_fsQC substComp)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair SubstSrcOK)
open Computational.Proofs.WordRAM.Session.AutoSessRestRedFs (FsAnsPred FsGsRaw FsHsRaw
  FsOO FsRecRaw FsSig FsSiteD FsVpRaw eval_cGsMk eval_cGsMk_fields eval_cons_aux
  eval_ite_aux eval_letE_aux eval_mbHsGetBookAt_none eval_mbHsGetBookAt_some
  eval_mbHsSetBookAt eval_pair_aux eval_some_aux exprFitsW_cGsMk exprFitsW_mbHsGetBookAt
  fits_const_le fsMapSamp fsMultiBnd liftReE_pureAux_op mkFsBundle pbaTableLookupE_ok
  sBind sCaseOpt sCaseSum sExPre sFalse sIte sNoOp sRet sRetSrc sWithFits sWithFitsConseq
  sessionsIdxOfBucketE_ok sessionsLenBucketE_ok sessionsMemBucketE_ok)

attribute [local irreducible]
  Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro

/-! ## §1. `withValFitsW`, Wire-Substitution `liftReE` Invariance, & `SubstSrcOK` Combinators -/

section SubstWire

@[simp] private theorem env_cons_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x :=
  (env_get_zero _).trans (envHd_cons _ _)

@[simp] private theorem env_cons_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get (.succ v) = ρ.get v :=
  (env_get_succ _ _).trans (congrArg (Env.get · v) (envTl_cons _ _))

end SubstWire

/-! ## §2. Concrete `fsQC` & `fsCertAns` `PrimQueryBnd`, `PrimAnsOk`, & `fsSendExpr` -/

section FsQCOps

theorem primAnsOk_fsCertAns {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    PrimAnsOk C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
      ((18 * ℓ + 2 ^ 14) / 9) ((18 * ℓ + 2 ^ 14) / 9) := by
  have hBase := primAnsOk_of_sessWireAnsA (ℓ := ℓ) (w := w) (cap := 18 * ℓ + 2 ^ 14)
    C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt) hw0
  exact ⟨hBase.aesEnc_len, hBase.sigEnc_len⟩

private theorem bits_le_of_fits {w n : ℕ} (hw0 : 0 < w) (h : Fits w n) :
    ReductionDsl.bits n ≤ w := by
  dsimp only [ReductionDsl.bits]; by_cases hn : n = 0
  · subst hn; simp; omega
  · have := Nat.log_lt_of_lt_pow hn h; omega

private theorem bits_le_succ (n : ℕ) : ReductionDsl.bits n ≤ n + 1 := by
  dsimp only [ReductionDsl.bits]; by_cases hn : n = 0
  · subst hn; simp
  · have := Nat.pow_log_le_self 2 hn; have := Nat.lt_two_pow_self (n := Nat.log 2 n); omega

private theorem liftReE_opPure_w192 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
    {P : Env Γ → Prop} {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (AtomicPureOp.dom ℓ Pt p)}
    {Qa : Env Γ → (AtomicPureOp.dom ℓ Pt p).denote → Prop}
    {Q : Env Γ → (AtomicPureOp.cod ℓ Pt p).denote → Prop} {Ba Bo : ℕ}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (ha : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hfit : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w (aEnc ℓ Pt) (AtomicPureOp.dom ℓ Pt p) x →
      ValFitsW w (aEnc ℓ Pt) (AtomicPureOp.cod ℓ Pt p) (AtomicPureOp.eval ℓ Pt p x) ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p x + 1)) ∧
      1377 * (atomicPureOps ℓ Pt).cost p + 1377 * compSz ℓ Pt w p x ≤ Bo ∧
      Q ρ (AtomicPureOp.eval ℓ Pt p x)) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (opPure ℓ Pt C Dh encPt encT lam p a))
      Q (Ba + Bo) :=
  liftReE_op_pure (hw0 := hw0) p ha fun ρ x hp hqa hx =>
    let ⟨h1, h2, h3, h4⟩ := hfit ρ x hp hqa hx
    ⟨h1, h2, (qb.ok_pure p x).trans h3, h4⟩

/-- First half of `aeadEncExpr` (`signalMsgEncode` producing `raw` with `raw.length ≤ capRaw`),
valid across **all** `w ∈ [64, 192]`. -/
private theorem aeadEncExpr_raw_ok_w192 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hWin : RAMWordWindow w)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) Wd)
    {capEnc capRaw pqB addrB : ℕ}
    (pa : PrimAnsOk C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) A capEnc capRaw)
    {P : Env [.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT), .prod IdKey IdKey] → Prop}
    (hpub : ∀ ρ, P ρ → (envHd ρ).2.1.2.2.1.length ≤ pqB ∧ optBytesLen (envHd ρ).2.1.2.2.2.2 ≤ addrB)
    (hHeadEnc : FitsBytesHead w ℓ capEnc) (hHeadRaw : FitsBytesHead w ℓ capRaw) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let argT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT)
    let mksT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod BV256 (.prod BV128 U32))
    let Γ₁ : List (Ty (atomicSig ℓ Pt)) := [mksT, argT, .prod IdKey IdKey]
    let idsE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ (.prod IdKey IdKey) :=
      .ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ .zero)))))))) (.nat 1))
        (.var (.succ (.succ .zero)))
        (.pair (.snd (.var (.succ (.succ .zero)))) (.fst (.var (.succ (.succ .zero)))))
    let rawE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ (B 32) :=
      opSym ℓ Pt C Dh encPt encT lam .signalMsgEncode
        (.pair
          (.pair (opPure ℓ Pt C Dh encPt encT lam (.u8Lit currentVersion) .unit)
            (.pair (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ .zero)))))))
                (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey) (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero)))
              (.pair (opPure ℓ Pt C Dh encPt encT lam .u32OfNat
                  (.sub (.fst (.fst (.fst (.snd (.var (.succ .zero)))))) (.nat 1)))
                (.fst (.snd (.fst (.snd (.var (.succ .zero)))))))))
          (.pair
            (opSym ℓ Pt C Dh encPt encT lam .aes256CbcEnc
              (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.var (.succ .zero)))))))
            (.pair (.fst (.snd (.snd (.fst (.snd (.var (.succ .zero)))))))
              (.pair (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero))))))))
                (.pair (.fst idsE) (.pair (.snd idsE) (.fst (.snd (.var .zero)))))))))
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ' => P (envTl ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 rawE)
      (fun _ raw => raw.length ≤ capRaw)
      (10000 + max 160000 qb.qPtEnc + qb.qAesEnc +
        (qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase)) := by
  intro hw0 argT mksT Γ₁ idsE rawE
  have hw : 64 ≤ w := hWin.1
  let P₁ : Env Γ₁ → Prop := fun ρ' => P (envTl ρ')
  have prj : ∀ {t} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ t),
      LiftQFree (W := W) C K Dh encPt encT decT lam e →
      (∀ ρ, P₁ ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ) →
      (∀ ρ, P₁ ρ → exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ = 0) →
      SessOK w (aEnc ℓ Pt) A Wd P₁ (liftReE C K Dh encPt encT decT lam I hw0 e) (fun ρ x => x = e.eval ρ) 0 :=
    fun e hq hf hw' => liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₁ e hq hf hw'
  have hct := (liftReE_op_sym (hw0 := hw0) .aes256CbcEnc
    (prj (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.var (.succ .zero))))))
      rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
    (Bq := qb.qAesEnc) (fun _ x _ _ _ => qb.ok_aesEnc x)
    (fun _ x y _ _ _ hy => ⟨valFitsW_bytes_of_le (fitsBytesHead_bytes hw hHeadEnc ((pa.aesEnc_len x y hy).trans (Nat.le_add_right _ 64))) le_rfl, pa.aesEnc_len x y hy⟩)).conseq
    (fun _ h => h) (fun _ _ _ hy => hy) (Nat.zero_add _).le
  have hsrk := (liftReE_caseOpt (hw0 := hw0) (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := max 160000 qb.qPtEnc)
    (prj (.snd (.snd (.fst (.fst (.snd (.var (.succ .zero))))))) rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
    (fun _ _ _ _ => trivial)
    ((pkLitExpr_ok hw qb P₁ dummyKey).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) (Nat.le_max_left _ _))
    ((liftReE_op_ptEnc (hw0 := hw0) (liftReE_var (hw0 := hw0) (fun ρ'' => P₁ (envTl ρ'') ∧ True) .zero)
      (Bq := qb.qPtEnc) (fun _ x _ _ _ => qb.ok_ptEnc x) (fun _ _ y _ _ _ _ => ⟨valFitsW_pk hw y, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by rw [Nat.zero_add]; exact Nat.le_max_right _ _))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hids := (liftReE_ite (hw0 := hw0) (Q := fun _ _ => True) (Bbody := 0)
    (liftReE_eqN (hw0 := hw0)
      (liftReE_modK (hw0 := hw0) 2 (fits_const_le hw (by norm_num))
        (prj (.fst (.snd (.fst (.fst (.snd (.var (.succ .zero))))))) rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])))
      (liftReE_nat (hw0 := hw0) P₁ 1 (fits_const_le hw (by norm_num))))
    ((liftReE_var (hw0 := hw0) P₁ (.succ (.succ .zero))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    ((prj (.pair (.snd (.var (.succ (.succ .zero)))) (.fst (.var (.succ (.succ .zero))))) rfl
      (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (B' := 0) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hu8 := (liftReE_opPure_w192 (A := A) (Q := fun _ _ => True) (Bo := 5000) (.u8Lit currentVersion) qb
    (liftReE_unit (hw0 := hw0) P₁) fun _ _ _ _ _ =>
      ⟨valFitsW_u8 hw _, fits_opFitsK_mul hw (by change 16 * (2 + 1) ≤ 2 ^ 50; norm_num), by show 1377 * 1 + 1377 * 2 ≤ 5000; omega, trivial⟩).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hcnt := (liftReE_opPure_w192 (A := A) (Q := fun _ _ => True) (Bo := 5000) .u32OfNat qb
    (liftReE_of_qFree (hw0 := hw0) (P := P₁) (Q := fun _ x => Fits w x)
      (.sub (.fst (.fst (.fst (.snd (.var (.succ .zero)))))) (.nat 1)) rfl
      (fun _ _ _ => ⟨trivial, fits_const_le hw (by norm_num : 1 < 2 ^ 64)⟩)
      (fun ρ' _ hρ' => by dsimp only [Γ₁] at ρ'; rcases ρ' with _ | ⟨_, _ | ⟨arg, _⟩⟩; exact fits_mono (Nat.sub_le _ _) hρ'.2.1.2.1.1.1)
      (fun _ _ _ => le_rfl))
    fun _ x _ hx _ => by
      have hdiv : ReductionDsl.bits x / 256 = 0 := by have := bits_le_of_fits hw0 hx; have := hWin.2; omega
      refine ⟨valFitsW_u32 hw _, ?_, ?_, trivial⟩
      · change Fits w (opFitsK * w * ((ReductionDsl.bits x / 256 + 2) + 1)); rw [hdiv]; exact fits_opFitsK_mul hw (by norm_num)
      · change 1377 * 1 + 1377 * (ReductionDsl.bits x / 256 + 2) ≤ 5000; rw [hdiv]; omega).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  exact (liftReE_op_sym (hw0 := hw0) .signalMsgEncode
    (liftReE_pair (hw0 := hw0)
      (liftReE_pair (hw0 := hw0) hu8 (liftReE_pair (hw0 := hw0) hsrk (liftReE_pair (hw0 := hw0) hcnt
        (prj (.fst (.snd (.fst (.snd (.var (.succ .zero)))))) rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])))))
      (liftReE_pair (hw0 := hw0) hct (liftReE_pair (hw0 := hw0)
        (prj (.fst (.snd (.snd (.fst (.snd (.var (.succ .zero))))))) rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
        (liftReE_pair (hw0 := hw0)
          (prj (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero)))))))) rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
          (liftReE_pair (hw0 := hw0) (liftReE_fst (hw0 := hw0) hids) (liftReE_pair (hw0 := hw0) (liftReE_snd (hw0 := hw0) hids)
            (prj (.fst (.snd (.var .zero))) rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))))))))
    (Bq := qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase)
    (fun ρ' x hp hqx _ => by
      rcases x with ⟨hdr, ct, pq, addr, idA, idB, mk⟩
      rcases hpub (envTl ρ') hp with ⟨hpb1, hpb2⟩
      have hpqEq : pq = (envHd (envTl ρ')).2.1.2.2.1 := by dsimp only [Γ₁, mksT, argT] at ρ'; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hqx.2.2.1
      have haddrEq : addr = (envHd (envTl ρ')).2.1.2.2.2.2 := by dsimp only [Γ₁, mksT, argT] at ρ'; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hqx.2.2.2.1
      have hq := qb.ok_sigEnc hdr ct pq addr idA idB mk
      have hopt : Computational.Proofs.WordRAM.Session.OuterDFPrngOps.optBytesLen addr = optBytesLen addr := by cases addr <;> rfl
      rw [hopt] at hq
      have hsum : ct.length + pq.length + optBytesLen addr ≤ capEnc + pqB + addrB := by
        have hctLen : ct.length ≤ capEnc := hqx.2.1
        rw [hpqEq, haddrEq]; omega
      have := Nat.mul_le_mul_left qb.qSigEncSlope hsum
      omega)
    (fun _ x y _ _ _ hy => ⟨valFitsW_bytes_of_le (fitsBytesHead_bytes hw hHeadRaw ((pa.sigEnc_len x y hy).trans (Nat.le_add_right _ 64))) le_rfl, pa.sigEnc_len x y hy⟩)).conseq
    (fun _ h => h) (fun _ _ _ hy => hy) (by omega)

/-- Full `aeadEncExpr` certificate valid across **all** `w ∈ [64, 192]` (`RAMWordWindow w`, zero
`< 2 ^ 60` assumption!). -/
theorem aeadEncExpr_ok_w192 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hWin : RAMWordWindow w)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) Wd)
    {capEnc capRaw pqB addrB : ℕ}
    (pa : PrimAnsOk C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) A capEnc capRaw)
    {P : Env [.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT),
      .prod IdKey IdKey] → Prop}
    (hpub : ∀ ρ, P ρ → (envHd ρ).2.1.2.2.1.length ≤ pqB ∧
      optBytesLen (envHd ρ).2.1.2.2.2.2 ≤ addrB)
    (hHead : FitsBytesHead w ℓ (max (capEnc + pqB + addrB) capRaw)) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (aeadEncExpr ℓ Pt C Dh encPt encT lam))
      (fun _ c => c.1.1.length ≤ capRaw)
      (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
        (qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase) +
        1377 * (6 * (capRaw / 32)) + 260000) := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw : 64 ≤ w := hWin.1
  have hHeadEnc : FitsBytesHead w ℓ capEnc := fits_mono (Nat.mul_le_mul_left (16 * w) (by omega)) hHead
  have hHeadRaw : FitsBytesHead w ℓ capRaw := fits_mono (Nat.mul_le_mul_left (16 * w) (by omega)) hHead
  let argT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT)
  let mksT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod BV256 (.prod BV128 U32))
  let Γ₀ : List (Ty (atomicSig ℓ Pt)) := [argT, .prod IdKey IdKey]
  let Γ₁ : List (Ty (atomicSig ℓ Pt)) := mksT :: Γ₀
  let Γ₂ : List (Ty (atomicSig ℓ Pt)) := B 32 :: Γ₁
  let P₂ : Env Γ₂ → Prop := fun ρ2 => (envHd ρ2).length ≤ capRaw
  have u32Lit0 := (liftReE_opPure_w192 (A := A) (Q := fun _ _ => True) (Bo := 5000) (.u32Lit 0#32) qb
    (liftReE_unit (hw0 := hw0) P) fun _ _ _ _ _ =>
      ⟨valFitsW_u32 hw _, fits_opFitsK_mul hw (by change 16 * (2 + 1) ≤ 2 ^ 50; norm_num), by show 1377 * 1 + 1377 * 2 ≤ 5000; omega, trivial⟩).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hmks := (liftReE_op_sym (hw0 := hw0) .deriveMsgKeys
    (liftReE_pair (hw0 := hw0)
      (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P (.fst (.var .zero)) rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
      (liftReE_pair (hw0 := hw0) u32Lit0
        (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var .zero))))))))
          rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))))
    (Bq := qb.qDerive) (fun _ x _ _ _ => qb.ok_derive x)
    (fun _ _ y _ _ _ _ => ⟨⟨valFitsW_bv256 hw y.1, valFitsW_bv256 hw y.2.1, valFitsW_bv128 hw y.2.2.1, valFitsW_u32 hw y.2.2.2⟩, trivial⟩)).conseq
    (B' := 5000 + qb.qDerive) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hraw := aeadEncExpr_raw_ok_w192 hWin qb pa hpub hHeadEnc hHeadRaw
  have hv0P2 := liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.var .zero) rfl
    (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])
  have hlen_op := (liftReE_opPure_w192 (A := A) (Q := fun (ρ2 : Env Γ₂) (m : ℕ) => m = (envHd ρ2).length ∧ m ≤ capRaw)
    (Bo := 1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 20000) (.bytesLen 32) qb hv0P2
    fun ρ2 raw hp hq _ => by
      have hr0 : raw = envHd ρ2 := by dsimp only [Γ₂, Γ₁, mksT, Γ₀, argT] at ρ2; rcases ρ2 with _ | ⟨_, _⟩; exact hq
      have hr : raw.length ≤ capRaw := hr0 ▸ hp
      have hbl := bits_le_succ raw.length
      have hio : (atomicPureOps ℓ Pt).ioW (.bytesLen 32) raw = ((raw.length + 31) / 32 + 1) + (ReductionDsl.bits raw.length / 256 + 1) := rfl
      refine ⟨fits_mono (by omega : raw.length ≤ 9 * raw.length + 1) (fitsBytesHead_bytes hw hHeadRaw (by omega)),
        fitsBytesHead_io hHeadRaw (by rw [hio]; omega),
        by change 1377 * 8 + 1377 * (atomicPureOps ℓ Pt).ioW (.bytesLen 32) raw ≤ _; rw [hio]; omega,
        by rw [hr0]; rfl, hr⟩).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  have hn_op := (liftReE_sub (hw0 := hw0) hlen_op (liftReE_nat (hw0 := hw0) P₂ 8 (fits_const_le hw (by norm_num)))).conseq
    (Q' := fun (ρ2 : Env Γ₂) (n : ℕ) => n = (envHd ρ2).length - 8 ∧ n ≤ capRaw)
    (fun _ h => h) (fun _ _ _ ⟨a, b, ha, hb, heq⟩ => by
      change b = 8 at hb; subst hb heq; exact ⟨by rw [ha.1], (Nat.sub_le a 8).trans ha.2⟩) (Nat.add_zero _).le
  have hser := (liftReE_opPure_w192 (A := A) (Q := fun _ ser => ser.length ≤ capRaw)
    (Bo := 1377 * (2 * (capRaw / 32)) + 1377 * (capRaw / 256) + 60000) (.bytesTake 32) qb
    (liftReE_pair (hw0 := hw0) hn_op hv0P2)
    fun ρ2 ⟨n, raw⟩ hp hq _ => by
      have hr0 : raw = envHd ρ2 := by dsimp only [Γ₂, Γ₁, mksT, Γ₀, argT] at ρ2; rcases ρ2 with _ | ⟨_, _⟩; exact hq.2
      have hr : raw.length ≤ capRaw := hr0 ▸ hp
      have hn : n ≤ capRaw := hq.1.2
      have hbt := bits_le_succ n
      have htlen : (raw.take n).length ≤ capRaw := (List.length_take_le' n raw).trans hr
      have hio : (atomicPureOps ℓ Pt).ioW (.bytesTake 32) (n, raw) =
          (1 + (ReductionDsl.bits n / 256 + 1) + ((raw.length + 31) / 32 + 1)) + (((raw.take n).length + 31) / 32 + 1) := rfl
      have hbd : ReductionDsl.bits n / 256 ≤ capRaw / 256 + 1 :=
        (Nat.div_le_div_right (hbt.trans (Nat.add_le_add_right hn 1))).trans (by omega)
      have hd1 : (raw.length + 31) / 32 ≤ capRaw / 32 + 1 := (Nat.div_le_div_right (Nat.add_le_add_right hr 31)).trans (by omega)
      have hd2 : ((raw.take n).length + 31) / 32 ≤ capRaw / 32 + 1 := (Nat.div_le_div_right (Nat.add_le_add_right htlen 31)).trans (by omega)
      refine ⟨valFitsW_bytes_of_le (ℓ := ℓ) (Pt := Pt) (M := capRaw) (fitsBytesHead_bytes hw hHeadRaw (Nat.le_add_right capRaw 64)) htlen,
        fitsBytesHead_io hHeadRaw (by rw [hio]; omega),
        by change 1377 * 33 + 1377 * (atomicPureOps ℓ Pt).ioW (.bytesTake 32) (n, raw) ≤ _; rw [hio]; omega, htlen⟩)
  have hdrop := liftReE_opPure_w192 (A := A) (Q := fun _ bs => bs.length ≤ 8)
    (Bo := 1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 60000) (.bytesDrop 32) qb
    (liftReE_pair (hw0 := hw0) hn_op hv0P2)
    fun ρ2 ⟨n, raw⟩ hp hq _ => by
      have hr0 : raw = envHd ρ2 := by dsimp only [Γ₂, Γ₁, mksT, Γ₀, argT] at ρ2; rcases ρ2 with _ | ⟨_, _⟩; exact hq.2
      have hr : raw.length ≤ capRaw := hr0 ▸ hp
      have hne : n = raw.length - 8 := hq.1.1.trans (by rw [hr0])
      have hdlen : (raw.drop n).length ≤ 8 := by rw [List.length_drop, hne]; omega
      have hbt := bits_le_succ n
      have hio : (atomicPureOps ℓ Pt).ioW (.bytesDrop 32) (n, raw) =
          (1 + (ReductionDsl.bits n / 256 + 1) + ((raw.length + 31) / 32 + 1)) + (((raw.drop n).length + 31) / 32 + 1) := rfl
      have hbd : ReductionDsl.bits n / 256 ≤ capRaw / 256 + 1 :=
        (Nat.div_le_div_right (hbt.trans (Nat.add_le_add_right (hne ▸ (Nat.sub_le _ _).trans hr) 1))).trans (by omega)
      have hd1 : (raw.length + 31) / 32 ≤ capRaw / 32 + 1 := (Nat.div_le_div_right (Nat.add_le_add_right hr 31)).trans (by omega)
      refine ⟨valFitsW_bytes_of_le (ℓ := ℓ) (Pt := Pt) (M := 8) (fits_const_le hw (by norm_num : 9 * 8 + 1 < 2 ^ 64)) hdlen,
        fitsBytesHead_io hHeadRaw (by rw [hio]; omega),
        by change 1377 * 33 + 1377 * (atomicPureOps ℓ Pt).ioW (.bytesDrop 32) (n, raw) ≤ _; rw [hio]; omega, hdlen⟩
  have htk8 := liftReE_opPure_w192 (A := A) (Q := fun _ bs => bs.length ≤ 8) (Bo := 62000) (.bytesTakeK 32 8) qb hdrop
    fun _ bs _ hbs _ => by
      have htlen : (bs.take 8).length ≤ 8 := List.length_take_le 8 bs
      have hio : (atomicPureOps ℓ Pt).ioW (.bytesTakeK 32 8) bs = ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) := rfl
      refine ⟨valFitsW_bytes_of_le (ℓ := ℓ) (Pt := Pt) (M := 8) (fits_const_le hw (by norm_num : 9 * 8 + 1 < 2 ^ 64)) htlen,
        fits_mono (Nat.mul_le_mul_left (opFitsK * w) (by rw [hio]; omega)) (fits_opFitsK_mul hw (by norm_num : 16 * 5 ≤ 2 ^ 50)),
        by change 1377 * 40 + 1377 * (atomicPureOps ℓ Pt).ioW (.bytesTakeK 32 8) bs ≤ 62000; rw [hio]; omega, htlen⟩
  have htag := liftReE_opPure_w192 (A := A) (Q := fun _ _ => True) (Bo := 17000) .bytesToU64Le qb htk8
    fun _ bs _ hbs _ => by
      have hio : (atomicPureOps ℓ Pt).ioW .bytesToU64Le bs = ((bs.length + 31) / 32 + 1) + 1 := rfl
      refine ⟨valFitsW_u64 hw _,
        fits_mono (Nat.mul_le_mul_left (opFitsK * w) (by rw [hio]; omega)) (fits_opFitsK_mul hw (by norm_num : 16 * 4 ≤ 2 ^ 50)),
        by change 1377 * 8 + 1377 * (atomicPureOps ℓ Pt).ioW .bytesToU64Le bs ≤ 17000; rw [hio]; omega, trivial⟩
  have hsfx := (liftReE_pair (hw0 := hw0) (liftReE_pair (hw0 := hw0) hser htag)
    (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.fst (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
      rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))).conseq
    (B' := 1377 * (6 * (capRaw / 32)) + 245000)
    (fun _ h => h) (fun _ _ _ hy => hy.1.1)
    (by have : 4 * (capRaw / 256) ≤ capRaw / 32 := by omega
        omega)
  unfold aeadEncExpr
  refine (liftReE_letE (hw0 := hw0) (Qb := fun _ (c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) => c.1.1.length ≤ capRaw) hmks
    (liftReE_letE (hw0 := hw0) (Qb := fun _ (c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) => c.1.1.length ≤ capRaw)
      (hraw.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hsfx.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`fsSendExpr` (`CKAOp.fsSend`)** valid across **all** `w ∈ [64, 192]` (`RAMWordWindow w`)
under `Fits w (ss.2 + 1)` (**zero** `< 2 ^ 60` index restriction!). -/
theorem fsSendExpr_of_primQueryBnd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) Wd)
    (pa : PrimAnsOk C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) A
      ((18 * ℓ + 2 ^ 14) / 9) ((18 * ℓ + 2 ^ 14) / 9)) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
        let (ss, _, pub, _) := envHd ρ
        Fits w (ss.2 + 1) ∧
        pub.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen pub.2.2.2 ≤ 4 * ℓ + 2 ^ 17)
      (liftReE C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (fsSendExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ res =>
        res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ (18 * ℓ + 2 ^ 14) / 9)
      ((2 * qb.qHmac1 + 20000) +
        (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
          (qb.qSigEncSlope * ((18 * ℓ + 2 ^ 14) / 9 + (4 * ℓ + 2 ^ 17) + (4 * ℓ + 2 ^ 17)) +
            qb.qSigEncBase) +
          1377 * (6 * (((18 * ℓ + 2 ^ 14) / 9) / 32)) + 260000)) := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw : 64 ≤ w := hWin.1
  let rawCap : ℕ := (18 * ℓ + 2 ^ 14) / 9
  let pqB : ℕ := 4 * ℓ + 2 ^ 17
  let inT : Ty (atomicSig ℓ Pt) := .prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT))
  let P₀ : Env [inT, .prod IdKey IdKey] → Prop := fun ρ =>
    let (ss, _, pub, _) := envHd ρ; Fits w (ss.2 + 1) ∧ pub.2.1.length ≤ pqB ∧ optBytesLen pub.2.2.2 ≤ pqB
  have hHead : FitsBytesHead w ℓ (max (rawCap + pqB + pqB) rawCap) := by
    unfold FitsBytesHead
    have hw192 : w ≤ 192 := hWin.2
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) hw)
    rw [Nat.max_eq_left (by omega)]
    exact lt_of_le_of_lt (Nat.mul_le_mul (show 16 * w ≤ 16 * 192 by omega) le_rfl) (by dsimp only [rawCap, pqB]; omega)
  let P₁ : Env [.prod BV256 BV256, inT, .prod IdKey IdKey] → Prop := fun ρ' => P₀ (envTl ρ')
  have hcg := chainGenExpr_ok hw qb
    ((liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₀ (.fst (.fst (.var .zero))) rfl
      (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
  let i1E : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.prod BV256 BV256, inT, .prod IdKey IdKey] .nat :=
    .add (.snd (.fst (.var (.succ .zero)))) (.nat 1)
  have hi1 := liftReE_of_qFree (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (P := P₁) (Q := fun ρ' n => n = (envHd (envTl ρ')).1.2 + 1) (B := 0) i1E rfl
    (fun ρ' hp _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨trivial, fits_const_le hw (by norm_num : 1 < 2 ^ 64), hp.1⟩)
    (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl) (fun _ _ _ => le_rfl)
  let encArgE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.prod BV256 BV256, inT, .prod IdKey IdKey]
      (.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT)) :=
    .pair (.snd (.var .zero)) (.pair (.pair (.pair i1E (.fst (.snd (.var (.succ .zero)))))
      (.fst (.snd (.snd (.var (.succ .zero)))))) (.snd (.snd (.snd (.var (.succ .zero))))))
  let Pf : Env ([.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT), .prod IdKey IdKey] : List (Ty (atomicSig ℓ Pt))) → Prop :=
    fun ρ => (envHd ρ).2.1.2.2.1.length ≤ pqB ∧ optBytesLen (envHd ρ).2.1.2.2.2.2 ≤ pqB
  have hct := liftReE_appAux (hw0 := hw0) (Pf := Pf) (.succ (.succ .zero))
    (liftReE_of_qFree (hw0 := hw0) (P := P₁) (Q := fun ρ' x => x = encArgE.eval ρ') encArgE rfl
      (fun ρ' hp _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨trivial, ⟨⟨⟨trivial, fits_const_le hw (by norm_num : 1 < 2 ^ 64), hp.1⟩, trivial⟩, trivial⟩, trivial⟩)
      (fun _ _ _ => rfl) (fun _ _ _ => le_rfl))
    (fun ρ' x hp hx => by subst hx; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2)
    (aeadEncExpr_ok_w192 hWin qb pa (P := Pf) (fun _ h => h) hHead)
  unfold fsSendExpr
  exact (liftReE_letE (hw0 := hw0)
    (Qb := fun (ρ : Env [inT, .prod IdKey IdKey]) (res : ((fsSendStT (ℓ := ℓ) (Pt := Pt)).prod lctT).denote) =>
      res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧ res.2.2.1.1.length ≤ rawCap) hcg
    ((liftReE_pair (hw0 := hw0)
      (liftReE_pair (hw0 := hw0)
        (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₁ (.fst (.var .zero)) rfl
          (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])) hi1)
      (liftReE_pair (hw0 := hw0) hi1 hct)).conseq
      (fun _ h => h.1) (fun _ _ _ ⟨⟨_, h1⟩, h2, _, _, h3⟩ => ⟨h1, h2, h3⟩) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ hy => hy) (by dsimp only [rawCap, pqB]; omega)

end FsQCOps

/-! ## §3. Shared Multi-Bucket Helper Certificates -/

section MultiBucketHelpers

abbrev FsMultiSig (ℓ : ℕ) (Pt : Type) : Sig := FsSig ℓ Pt
abbrev FsMultiOps (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (B0 : ℕ) : Ops (FsMultiSig ℓ Pt) := FsOO ℓ Pt C Dh encPt encT idOf lam B0
abbrev FsMultiHsRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) := FsHsRaw ℓ Pt
abbrev FsAuthHsTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := mapTy (fSortCKA ℓ Pt) (FsHsRaw ℓ Pt)
abbrev FsAuthVpRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) := FsVpRaw ℓ Pt
abbrev FsAuthVpTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := mapTy (fSortCKA ℓ Pt) (FsVpRaw ℓ Pt)

/-- Hook-state structural invariant mirroring `FsAuthReach.{cache_ok, tbl_len, sess_len, book_ok}`. -/
@[expose] def MbHsInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (sIdxCap tblCap sessCap bkCap : ℕ) (hs : (FsAuthHsTy ℓ Pt).denote) : Prop :=
  (∀ e ce sIdx, hs.1 e = some ce → ce.2.2.2 = some sIdx → sIdx ≤ sIdxCap) ∧
  (∀ e, (hs.2.1 e).length ≤ tblCap) ∧
  (∀ e, (hs.2.2.1 e).length ≤ sessCap) ∧
  (∀ sIdx bk, hs.2.2.2.1 sIdx = some bk →
    bk.2.1 ≤ bkCap ∧ bk.2.2.length ≤ bkCap ∧
    ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)

theorem MbHsInv.empty {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (sIdxCap tblCap sessCap bkCap : ℕ) :
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap
      (fun _ => none, fun _ => [], fun _ => [], fun _ => none, false) :=
  ⟨(fun _ _ _ h => by cases h), (fun _ => Nat.zero_le _),
   (fun _ => Nat.zero_le _), (fun _ _ h => by cases h)⟩

theorem MbHsInv.mono {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {sIdxCap tblCap sessCap bkCap tblCap' sessCap' bkCap' : ℕ}
    (ht : tblCap ≤ tblCap') (hs : sessCap ≤ sessCap') (hb : bkCap ≤ bkCap')
    {h : (FsAuthHsTy ℓ Pt).denote}
    (hh : MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap h) :
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap' sessCap' bkCap' h :=
  ⟨hh.1, fun e => (hh.2.1 e).trans ht, fun e => (hh.2.2.1 e).trans hs,
   fun sIdx bk hbk =>
     let ⟨b1, b2, b3⟩ := hh.2.2.2 sIdx bk hbk
     ⟨b1.trans hb, b2.trans hb, b3⟩⟩

/-- `SubstSrcOK` for `lookupMultiBucketFC L hE tE ikE`: preserves `cache`, `sessions`, `book`, and
grows `table` length by at most `+ 1`, with dynamic work `≤ L * qb.qPtEq + 6`. -/
theorem lookupMultiBucketFC_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w} (hw64 : 64 ≤ w)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (stage la : Bool) (sIdx qep' qR B0 L : ℕ) (hL : Fits w L)
    {sIdxCap tblCap sessCap bkCap : ℕ} (hTblFit : Fits w (tblCap + 1))
    {Γ : List (Ty (FsMultiSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄,
      Var (mapCtx
        (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort
        (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (hr : isWireOnly rExpr = true)
    (hE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsMultiHsRawTy ℓ Pt))
    (tE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ikE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    {P : Env Δ → Prop}
    (hhNo : noOpExpr hE = true) (htNo : noOpExpr tE = true) (hiNo : noOpExpr ikE = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr
          (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0)
          (.pair hE (.pair tE ikE))) (evalEnvMap envMap ρ))
    (hInv : ∀ ρ, P ρ →
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap
        ((compilePureAuxExpr
          (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0)
          hE).eval (evalEnvMap envMap ρ))) :
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := Γ) envMap rExpr P
      (lookupMultiBucketFC L hE tE ikE)
      (fun ρ v =>
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) sessCap bkCap v.1.2 ∧
        v.2 = rExpr.eval ρ)
      (L * qb.qPtEq + 6) := by
  intro M mapSamp qImpl
  dsimp only [lookupMultiBucketFC]
  refine sBind (M := M)
    (sRet (M := M) henv hr (by simp [noOpExpr, hhNo, htNo, hiNo]) hFit
      (Q := fun ρ (v : ((FsAuthHsTy ℓ Pt).denote × ℕ × Pt) × (routerStTy ℓ Pt).denote) =>
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap v.1.1 ∧ v.2 = rExpr.eval ρ)
      (fun ρ hp => ⟨hInv ρ hp, rfl⟩)) ?_ (Nat.zero_add _).le
  have henv1 := isWireOnly_liftEnvFst (a := .prod (FsAuthHsTy ℓ Pt) (.prod .nat (PtT (ℓ := ℓ) (Pt := Pt)))) (rStTy := routerStTy ℓ Pt) henv
  have hLookup := pbaTableLookupE_ok (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (B0 := B0)
    (sampM := M.sampMacro) (queryM := M.queryMacro) hL qb
    (Γ := .prod (FsMultiHsRawTy ℓ Pt) (.prod .nat (.base .i)) :: Γ) (P := fun _ => True)
    (.tget (mbHsTableTbl (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))
    (sNoOp (M := M) (A := Ans) (Wd := Wd) _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
    (sNoOp (M := M) (A := Ans) (Wd := Wd) _ rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
  refine SubstSrcOK.conseq (B := L * qb.qPtEq + max 6 6) ?_ (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine SubstSrcOK.caseOpt_src (M := M) (mapSamp := mapSamp) (qImpl := qImpl) (rExpr := .snd (.var .zero)) (Bn := 6) (Bs := 6)
    henv1 hLookup (fun _ _ => trivial) (fun _ _ _ _ => trivial) ?_ ?_
  · refine sBind (M := M)
      (SubstSrcOK.sample_bv256_fsMulti stage la sIdx qep' qR B0
        (Γ := .prod (FsMultiHsRawTy ℓ Pt) (.prod .nat (.base .i)) :: Γ) (liftEnvFst envMap) (.snd (.var .zero))
        rfl (fun _ _ => trivial) .k (Or.inr (Or.inr (Or.inr rfl)))
        (fun _ _ _ => ⟨hWs, fun y _ => valFitsW_bv256 hw64 y⟩) (fun ρ' v => v.2 = (envHd ρ').2)
        (fun ρ' _ _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl) rfl)
      (sRet (M := M) (isWireOnly_liftEnvFst henv1) rfl rfl
        (fun ρ'' hp'' _ => by
          rcases ρ'' with _ | ⟨⟨kNew, r1⟩, _ | ⟨⟨⟨h0, t0, ik0⟩, r0⟩, ρ⟩⟩
          simp only [evalEnvMap_liftEnvFst]
          exact ⟨trivial, trivial, ⟨⟨trivial, trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fits_mono (Nat.succ_le_succ (hp''.1.1.2.1.2.1 t0)) hTblFit⟩⟩, trivial, trivial, trivial⟩⟩)
        (fun ρ'' hp'' => by
          rcases ρ'' with _ | ⟨⟨kNew, r1⟩, _ | ⟨⟨⟨h0, t0, ik0⟩, r0⟩, ρ⟩⟩
          obtain ⟨⟨⟨_, hInv0, hr0⟩, _⟩, hr1⟩ := hp''
          dsimp only [envHd_cons, envTl_cons] at hInv0 hr0 hr1; simp only [evalEnvMap_liftEnvFst]
          refine ⟨⟨hInv0.1, fun e => ?_, hInv0.2.2.1, hInv0.2.2.2⟩, hr1.trans hr0⟩
          dsimp only [mbHsSetTableAt, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook, mbHsLfWin, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, ReductionDsl.MacroLift.mapVarAux]
          simp only [env_get_zero, env_get_succ]; split_ifs
          · exact Nat.succ_le_succ (hInv0.2.1 _)
          · exact (hInv0.2.1 e).trans (Nat.le_succ _))) (Nat.add_zero _).le
  · exact sRet (M := M) (isWireOnly_liftEnv1 henv1) (rExpr := Expr.var (.succ .zero) |>.snd) rfl rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ'' hp'' => by rcases ρ'' with _ | ⟨kFound, _ | ⟨⟨⟨h0, t0, ik0⟩, r0⟩, ρ⟩⟩; exact ⟨hp''.1.2.1.mono (Nat.le_succ _) le_rfl le_rfl, hp''.1.2.2⟩)

private theorem foldr_cons_singleton {α : Type} (ik : α) :
    ∀ (xs : List α), xs.foldr (fun x acc => x :: acc) [ik] = xs ++ [ik]
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (foldr_cons_singleton ik xs)

/-- `SessOK` for `regSessMultiBucketE L gMain tL hE tE ikE`: when `t0 ≤ qep' + 2` and `L ≤ q + 1`,
returns `(sIdx', h')` with `sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1` and `MbHsInv` with
`sessCap + 1`, costing `2 * L * qb.qPtEq`. -/
theorem regSessMultiBucketE_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w} (hw64 : 64 ≤ w)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (q qep' qR B0 L : ℕ) (gMain : Bool) (tL : Option ℕ)
    (hLq : L ≤ q + 1) (hL1 : Fits w (L + 1)) (hTH : Fits w (healEpoch tL))
    {sIdxCap tblCap sessCap bkCap : ℕ}
    (hsIdxCap : (q + 1) * (qep' + 2) + (q + 1) + 1 ≤ sIdxCap)
    (hsIdxFit : Fits w sIdxCap)
    {Γ : List (Ty (FsMultiSig ℓ Pt))}
    (hE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsMultiHsRawTy ℓ Pt))
    (tE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ikE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    {P : Env (mapCtx
      (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort
      (.prod IdKey IdKey) Γ) → Prop}
    (hhNo : noOpExpr hE = true) (htNo : noOpExpr tE = true) (hiNo : noOpExpr ikE = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr
          (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0)
          (.pair hE (.pair tE ikE))) ρ)
    (hPre : ∀ ρ, P ρ →
      let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap ((compilePureAuxExpr M hE).eval ρ) ∧
      (compilePureAuxExpr M tE).eval ρ ≤ qep' + 2) :
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (regSessMultiBucketE L gMain tL hE tE ikE)))
      (fun _ res =>
        res.1 ≤ sIdxCap ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap (sessCap + 1) bkCap res.2)
      (2 * L * qb.qPtEq) := by
  intro M
  have hL : Fits w L := fits_mono (Nat.le_succ L) hL1
  have hOffFit : Fits w (if gMain then 0 else 1) := by cases gMain <;> exact fits_const_le hw64 (by norm_num)
  have hArg := sNoOp (A := Ans) (Wd := Wd) (.pair hE (.pair tE ikE)) (by simp [noOpExpr, hhNo, htNo, hiNo])
    (Q := fun _ (v : (FsAuthHsTy ℓ Pt).denote × ℕ × Pt) =>
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap v.1 ∧ v.2.1 ≤ qep' + 2)
    hFit (fun ρ hp _ => hPre ρ hp)
  dsimp only [regSessMultiBucketE, compilePureAuxExpr]
  refine (liftReE_letE (Qb := fun _ (res : ℕ × (FsAuthHsTy ℓ Pt).denote) =>
      res.1 ≤ sIdxCap ∧ MbHsInv sIdxCap tblCap (sessCap + 1) bkCap res.2) hArg ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  let P₁ : Env (mapCtx M.fSort (.prod IdKey IdKey) (.prod (FsMultiHsRawTy ℓ Pt) (.prod .nat (.base .i)) :: Γ)) → Prop :=
    fun ρ' => P (envTl ρ') ∧ MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap (envHd ρ').1 ∧ (envHd ρ').2.1 ≤ qep' + 2
  have hSesOk := sNoOp (M := M) (A := Ans) (Wd := Wd) (P := P₁) (Q := fun _ _ => True)
    (.tget (mbHsSessionsTbl (.fst .v0)) (.fst (.snd .v0))) rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
  have hIkOk := sNoOp (M := M) (A := Ans) (Wd := Wd) (P := P₁) (Q := fun _ _ => True)
    (.snd (.snd .v0)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hMem := sessionsMemBucketE_ok (Ans := Ans) (Wd := Wd) (B0 := B0) (sampM := M.sampMacro) (queryM := M.queryMacro) hL qb _ _ hSesOk hIkOk
  have hMulSub : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.mulK L (.sub (.fst (.snd (.var .zero))) (.nat (healEpoch tL)))))
      (fun _ m => m ≤ (q + 1) * (qep' + 2)) 0 :=
    SessOK.liftRe_ret (enc := aEnc ℓ Pt) _ rfl
      (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, t0, _⟩, _⟩; exact ⟨hL, ⟨trivial, hTH⟩, fits_mono ((Nat.mul_le_mul hLq ((Nat.sub_le _ _).trans hp'.2.2)).trans (by omega)) hsIdxFit⟩)
      (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, t0, _⟩, _⟩; exact Nat.mul_le_mul hLq ((Nat.sub_le _ _).trans hp'.2.2))
      (fun _ _ _ => le_rfl)
  have hOffE : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.nat (if gMain then 0 else 1))) (fun _ o => o ≤ 1) 0 :=
    SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) _ rfl (fun _ _ _ => hOffFit)
      (fun _ _ _ => by dsimp only [Expr.eval]; cases gMain <;> simp) (fun _ _ _ => le_rfl)
  have mkIdxSum : ∀ {eB : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) _ .nat} {Bb : ℕ},
      SessOK w (aEnc ℓ Pt) Ans Wd P₁ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 eB) (fun _ b => b ≤ L) Bb →
      SessOK w (aEnc ℓ Pt) Ans Wd P₁
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (.add (.add (.mulK L (.sub (.fst (.snd (.var .zero))) (.nat (healEpoch tL)))) eB) (.nat (if gMain then 0 else 1))))
        (fun _ s => s ≤ sIdxCap) Bb := fun hB =>
    (liftReE_add ((liftReE_add hMulSub hB
      (fun _ _ _ _ ha hb => fits_mono ((Nat.add_le_add ha (hb.trans hLq)).trans ((Nat.le_succ _).trans hsIdxCap)) hsIdxFit)).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, ha, hb, hy⟩ => hy ▸ Nat.add_le_add ha (hb.trans hLq)) (Nat.zero_add _).le) hOffE
      (fun _ _ _ _ ha hb => fits_mono ((Nat.add_le_add ha hb).trans hsIdxCap) hsIdxFit)).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, ha, hb, hy⟩ => hy ▸ (Nat.add_le_add ha hb).trans hsIdxCap) (Nat.add_zero _).le
  have hBrTrue := (liftReE_pair
    (mkIdxSum (sessionsIdxOfBucketE_ok (Ans := Ans) (Wd := Wd) (B0 := B0) (sampM := M.sampMacro) (queryM := M.queryMacro) hL qb _ _ hSesOk hIkOk))
    (SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P₁)
      (Q := fun _ h => MbHsInv sIdxCap tblCap (sessCap + 1) bkCap h) (B := 0) (.fst (.var .zero)) rfl
      (fun _ _ _ => by simp [exprFitsW]) (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, _, _⟩, _⟩; exact hp'.2.1.mono le_rfl (Nat.le_succ _) le_rfl) (fun _ _ _ => le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
  have hH1 : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (mbHsSetSessionsAt (.fst .v0) (.fst (.snd .v0))
          (sessionsAppendOneBucketE L (.tget (mbHsSessionsTbl (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))))))
      (fun _ h => MbHsInv sIdxCap tblCap (sessCap + 1) bkCap h) 0 := by
    refine sNoOp _ (by simp [mbHsSetSessionsAt, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook, mbHsLfWin, sessionsAppendOneBucketE, noOpExpr, Expr.v0, Expr.v1])
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨⟨h0, t0, ik0⟩, ρ⟩
        refine ⟨trivial, trivial, ⟨trivial, trivial, ?_⟩, trivial, trivial⟩
        dsimp only [sessionsAppendOneBucketE, compilePureAuxExpr, exprFitsW, Expr.eval, mbHsSessionsTbl]
        refine ⟨hL, ⟨trivial, trivial⟩, ⟨trivial, trivial, fits_const_le hw64 (by norm_num)⟩, fun j x hget => ⟨trivial, trivial, ?_⟩⟩
        have hjlt : j < ((h0.2.2.1 t0).take L).length := by
          have h1 := (List.getElem?_eq_some_iff.mp hget).1
          simpa [compilePureAuxExpr, mbHsSessionsTbl, Expr.v0, ReductionDsl.MacroLift.mapVarAux, Expr.eval] using h1
        have htk := List.length_take_le L (h0.2.2.1 t0)
        change Fits w ((List.foldr (fun y acc => y :: acc) [ik0] (((h0.2.2.1 t0).take L).drop (j + 1))).length + 1)
        rw [foldr_cons_singleton, List.length_append, List.length_drop, List.length_singleton]; exact fits_mono (by omega) hL1)
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨⟨h0, t0, ik0⟩, ρ⟩
        have hInv0 := hp'.2.1; refine ⟨hInv0.1, hInv0.2.1, fun e => ?_, hInv0.2.2.2⟩
        dsimp only [mbHsSetSessionsAt, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook, mbHsLfWin, sessionsAppendOneBucketE, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, ReductionDsl.MacroLift.mapVarAux]
        simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]; split_ifs
        · change (List.foldr (fun y acc => y :: acc) [ik0] ((h0.2.2.1 t0).take L)).length ≤ sessCap + 1
          rw [foldr_cons_singleton, List.length_append, List.length_singleton, List.length_take]
          exact Nat.succ_le_succ ((Nat.min_le_right _ _).trans (hInv0.2.2.1 t0))
        · exact (hInv0.2.2.1 e).trans (Nat.le_succ _))
  have hBrFalse := (liftReE_pair
    (mkIdxSum (sessionsLenBucketE_ok (Ans := Ans) (Wd := Wd) (B0 := B0) (sampM := M.sampMacro) (queryM := M.queryMacro) hL1 _ hSesOk)) hH1).conseq
    (fun _ h => h) (fun _ _ _ h => h) le_rfl
  exact (liftReE_ite (a := .prod .nat (FsAuthHsTy ℓ Pt))
    (Q := fun _ res => res.1 ≤ sIdxCap ∧ MbHsInv sIdxCap tblCap (sessCap + 1) bkCap res.2)
    (Bbody := L * qb.qPtEq) hMem hBrTrue (hBrFalse.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by ring_nf; exact le_rfl)

/-- `SessOK` for `regSessOptMultiBucketE L gMain tL hE tE sidE`: only requires `t0 ≤ qep' + 2`
when `sid ≠ none` (since `none` returns `(none, h0)` without evaluating `L * (t0 - healEpoch tL)`!). -/
theorem regSessOptMultiBucketE_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w} (hw64 : 64 ≤ w)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (q qep' qR B0 L : ℕ) (gMain : Bool) (tL : Option ℕ)
    (hLq : L ≤ q + 1) (hL1 : Fits w (L + 1)) (hTH : Fits w (healEpoch tL))
    {sIdxCap tblCap sessCap bkCap : ℕ}
    (hsIdxCap : (q + 1) * (qep' + 2) + (q + 1) + 1 ≤ sIdxCap)
    (hsIdxFit : Fits w sIdxCap)
    {Γ : List (Ty (FsMultiSig ℓ Pt))}
    (hE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsMultiHsRawTy ℓ Pt))
    (tE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (sidE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .i)))
    {P : Env (mapCtx
      (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort
      (.prod IdKey IdKey) Γ) → Prop}
    (hhNo : noOpExpr hE = true) (htNo : noOpExpr tE = true) (hsidNo : noOpExpr sidE = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr
          (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0)
          (.pair hE (.pair tE sidE))) ρ)
    (hPre : ∀ ρ, P ρ →
      let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap ((compilePureAuxExpr M hE).eval ρ) ∧
      (∀ ik, (compilePureAuxExpr M sidE).eval ρ = some ik →
        (compilePureAuxExpr M tE).eval ρ ≤ qep' + 2)) :
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (regSessOptMultiBucketE L gMain tL hE tE sidE)))
      (fun _ res =>
        (∀ sIdx', res.1 = some sIdx' → sIdx' ≤ sIdxCap) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap (sessCap + 1) bkCap res.2)
      (4 * L * qb.qPtEq) := by
  intro M
  have hArg := sNoOp (A := Ans) (Wd := Wd) (.pair hE (.pair tE sidE)) (by simp [noOpExpr, hhNo, htNo, hsidNo])
    (Q := fun _ (v : (FsAuthHsTy ℓ Pt).denote × ℕ × Option Pt) =>
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap v.1 ∧ (∀ ik, v.2.2 = some ik → v.2.1 ≤ qep' + 2))
    hFit (fun ρ hp _ => hPre ρ hp)
  dsimp only [regSessOptMultiBucketE, compilePureAuxExpr]
  refine (liftReE_letE (b := .prod (.opt .nat) (FsAuthHsTy ℓ Pt))
    (Qb := fun _ (res : Option ℕ × (FsAuthHsTy ℓ Pt).denote) =>
      (∀ sIdx', res.1 = some sIdx' → sIdx' ≤ sIdxCap) ∧ MbHsInv sIdxCap tblCap (sessCap + 1) bkCap res.2)
    hArg ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  let P₁ : Env (mapCtx M.fSort (.prod IdKey IdKey) (.prod (FsMultiHsRawTy ℓ Pt) (.prod .nat (.opt (.base .i))) :: Γ)) → Prop :=
    fun ρ' => P (envTl ρ') ∧ MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap (envHd ρ').1 ∧
      (∀ ik, (envHd ρ').2.2 = some ik → (envHd ρ').2.1 ≤ qep' + 2)
  let P₂ : Env (mapCtx M.fSort (.prod IdKey IdKey) (.base .i :: .prod (FsMultiHsRawTy ℓ Pt) (.prod .nat (.opt (.base .i))) :: Γ)) → Prop :=
    fun ρ'' => P₁ (envTl ρ'') ∧ (envHd (envTl ρ'')).2.1 ≤ qep' + 2
  have hReg := regSessMultiBucketE_ok (Ans := Ans) (Wd := Wd) hw64 qb q qep' qR B0 L gMain tL
    hLq hL1 hTH hsIdxCap hsIdxFit (.fst .v1) (.fst (.snd .v1)) .v0 rfl rfl rfl (P := P₂)
    (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ'' hp'' => by rcases ρ'' with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact ⟨hp''.1.2.1, hp''.2⟩)
  exact (liftReE_caseOpt
    (Qa := fun (ρ' : Env (mapCtx M.fSort (.prod IdKey IdKey) (.prod (FsMultiHsRawTy ℓ Pt) (.prod .nat (.opt (.base .i))) :: Γ))) _ => (envHd ρ').2.1 ≤ qep' + 2)
    (Bbody := 4 * L * qb.qPtEq)
    (SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P₁) (Q := fun ρ' s => s = (envHd ρ').2.2) (B := 0)
      (.snd (.snd (.var .zero))) rfl (fun _ _ _ => by simp [exprFitsW]) (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl) (fun _ _ _ => le_rfl))
    (fun ρ' ik hp' hs => hp'.2.2 ik hs.symm)
    ((SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P₁) (B := 0)
      (Expr.pair (Expr.none (t := .nat)) (.fst (.var .zero))) rfl (fun _ _ _ => by simp [exprFitsW])
      (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, _, _⟩, _⟩; exact ⟨(fun _ h => by cases h), hp'.2.1.mono le_rfl (Nat.le_succ _) le_rfl⟩)
      (fun _ _ _ => le_rfl)).conseq (fun _ h => h.1) (fun _ _ _ h => h) (Nat.zero_le _))
    ((liftReE_pair (liftReE_some (liftReE_fst hReg)) (liftReE_snd hReg)).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨_, ⟨_, hp1, h1⟩, h2⟩, ⟨_, hp2, h3⟩⟩ => ⟨fun _ hs => by rw [h2, h1] at hs; cases hs; exact hp1.1, h3 ▸ hp2.2⟩)
      (by ring_nf; exact le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- `SubstSrcOK` for `rootFSMultiBucketAuthC L Δcka qep tL par hE tE plE ikE σE`:
evaluates `(hE, tE, plE, ikE, σE)` via caller-supplied `hArgs` (`Bargs`), runs at most 2×
`CKAOp.prngUp` or 1× `CKAOp.prngUp` + 1× `lookupMultiBucketFC L` (or `CKASamp.i` + `CKASamp.k`),
establishes `(∀ ik, sid = some ik → t0 ≤ qep + 1)` from the `!(qep + 1 < t0)` guard, and
preserves `MbHsInv` (`tblCap → tblCap + 1`). -/
theorem rootFSMultiBucketAuthC_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w} (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (stage la par : Bool) (sIdx qep' qR B0 L Δcka : ℕ) (tL : Option ℕ)
    (hL : Fits w L) (hQepFit : Fits w (qep' + 2)) (hDeltaFit : Fits w (2 + Δcka))
    (htLFit : ∀ x, tL = some x → Fits w (x + (2 + Δcka)))
    (hTHFit : Fits w (healEpoch tL))
    {sIdxCap tblCap sessCap bkCap Bargs : ℕ} (hTblFit : Fits w (tblCap + 1))
    {Γ : List (Ty (FsMultiSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄,
      Var (mapCtx
        (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort
        (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (hr : isWireOnly rExpr = true)
    (hE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsMultiHsRawTy ℓ Pt))
    (tE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (plE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (ikE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    (σE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    {P₀ : Env (mapCtx
      (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort
      (.prod IdKey IdKey) Γ) → Prop}
    {P : Env Δ → Prop}
    (hP : ∀ ρ, P ρ → P₀ (evalEnvMap envMap ρ))
    (hArgs :
      let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
      SessOK w (aEnc ℓ Pt) Ans Wd P₀
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr M (.pair hE (.pair tE (.pair plE (.pair ikE σE))))))
        (fun ρ₀ tup =>
          MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap tup.1 ∧
          tup.2.1 = (compilePureAuxExpr M tE).eval ρ₀)
        Bargs) :
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := Γ) envMap rExpr P
      (rootFSMultiBucketAuthC L Δcka qep' tL par hE tE plE ikE σE)
      (fun ρ v =>
        (∀ ik, v.1.1.2.2 = some ik →
          (compilePureAuxExpr M tE).eval (evalEnvMap envMap ρ) ≤ qep' + 1) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) sessCap bkCap v.1.2 ∧
        v.2 = rExpr.eval ρ)
      (Bargs + (qb.qExtractPrf + qb.qRootExpand) +
        max (qb.qSamplePt + 6 + (qb.qExtractPrf + qb.qRootExpand)) (L * qb.qPtEq + 6)) := by
  intro M mapSamp qImpl
  have h2 : Fits w 2 := fits_const_le hw64 (by norm_num)
  have h1 : Fits w 1 := fits_const_le hw64 (by norm_num)
  have hQep1 : Fits w (qep' + 1) := fits_mono (Nat.le_succ _) hQepFit
  let Bup : ℕ := qb.qExtractPrf + qb.qRootExpand
  let Btail : ℕ := max (qb.qSamplePt + 6 + Bup) (L * qb.qPtEq + 6)
  dsimp only [rootFSMultiBucketAuthC]
  refine sBind (M := M)
    (SubstSrcOK.ret_src (M := M) henv hr hArgs hP
      (Q := fun ρ (v : ((FsAuthHsTy ℓ Pt).denote × ℕ × Bool × Pt × BitVec 256) × (routerStTy ℓ Pt).denote) =>
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap v.1.1 ∧
        v.1.2.1 = (compilePureAuxExpr M tE).eval (evalEnvMap envMap ρ) ∧ v.2 = rExpr.eval ρ)
      (fun _ _ _ ⟨hI, ht⟩ => ⟨hI, ht, rfl⟩)) ?_ (by rw [Nat.add_assoc])
  let tupT : Ty (FsMultiSig ℓ Pt) := .prod (FsMultiHsRawTy ℓ Pt) (.prod .nat (.prod .bool (.prod (.base .i) (.base .sig))))
  let outRootT : Ty (FsMultiSig ℓ Pt) := .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) (FsMultiHsRawTy ℓ Pt)
  let Δ1 : List (Ty (atomicSig ℓ Pt)) := .prod (mapTy M.fSort tupT) (routerStTy ℓ Pt) :: Δ
  have henv1 := isWireOnly_liftEnvFst (a := mapTy M.fSort tupT) (rStTy := routerStTy ℓ Pt) henv
  let Qout : Env Δ1 → ((BitVec 256 × BitVec 256 × Option Pt) × (FsAuthHsTy ℓ Pt).denote) × (routerStTy ℓ Pt).denote → Prop :=
    fun ρ1 v => (∀ ik, v.1.1.2.2 = some ik → (envHd ρ1).1.2.1 ≤ qep' + 1) ∧
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) sessCap bkCap v.1.2 ∧ v.2 = (envHd ρ1).2
  have hUpGen : ∀ (Γ₁ : List (Ty (FsMultiSig ℓ Pt)))
      (σA : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ (.base .sig))
      (ikA : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ (.base .i)),
      noOpExpr σA = true → noOpExpr ikA = true →
      (∀ ρ₀, exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M (.pair σA ikA)) ρ₀) →
      SessOK w (aEnc ℓ Pt) Ans Wd (fun (_ : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ₁)) => True)
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr M (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.prngUp (.pair σA ikA))))
        (fun _ _ => True) Bup := fun _ σA ikA hσNo hikNo hFitA =>
    (liftReE_pureAux_op (Ans := Ans) (Wd := Wd) M CKAOp.prngUp (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ _ => True)
      (sNoOp (.pair σA ikA) (by simp [noOpExpr, hσNo, hikNo]) (fun ρ₀ _ _ => hFitA ρ₀) (fun _ _ _ => trivial))
      (fun _ _ _ _ => trivial) (prngUpExpr_ok (A := Ans) hw64 qb _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hP0Up := hUpGen (tupT :: Γ) (.snd (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd .v0)))) rfl rfl (fun _ => ⟨trivial, trivial⟩)
  have hRetBothNone : ∀ {P1 : Env Δ1 → Prop},
      (∀ ρ1, P1 ρ1 → MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1) →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := tupT :: Γ) (t := outRootT)
        (liftEnvFst envMap) (.snd (.var .zero)) P1
        (.ret (.pair (.pair (.fst (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0)
              CKAOp.prngUp (.pair (.snd (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd .v0)))))))
            (.pair (.snd (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0)
                CKAOp.prngUp (.pair (.snd (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd .v0)))))))
              (Expr.none (S := FsMultiSig ℓ Pt) (t := .base CryptoGames.CKA.CKASort.i)))) (.fst .v0)))
        Qout (2 * Bup) := fun hI1 =>
    let P0Inv : Env (mapCtx M.fSort (.prod IdKey IdKey) (tupT :: Γ)) → Prop :=
      fun ρ₀ => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap (envHd ρ₀).1
    SubstSrcOK.ret_src henv1 rfl
      ((liftReE_pair (liftReE_pair (liftReE_fst (hP0Up.conseq (P' := P0Inv) (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl))
          (liftReE_pair (liftReE_snd (hP0Up.conseq (P' := P0Inv) (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl))
            (SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P0Inv) (Q := fun _ (x : Option Pt) => x = none) (B := 0) .none rfl
              (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl))))
        (SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := P0Inv)
          (Q := fun _ h => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) sessCap bkCap h) (B := 0) (.fst (.var .zero)) rfl
          (fun _ _ _ => by simp [exprFitsW])
          (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨⟨_, _⟩, _⟩; exact hp₀.mono (Nat.le_succ _) le_rfl le_rfl)
          (fun _ _ _ => le_rfl))).conseq
        (Q' := fun _ (v : (BitVec 256 × BitVec 256 × Option Pt) × (FsAuthHsTy ℓ Pt).denote) =>
          v.1.2.2 = none ∧ MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) sessCap bkCap v.2)
        (fun _ h => h) (fun _ _ _ h => ⟨h.1.2.2, h.2⟩) (by omega))
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact hI1 _ hp1)
      (fun ρ1 _ _ ⟨hn, hi⟩ => ⟨(fun _ h => by rw [hn] at h; cases h), hi, by rcases ρ1 with _ | ⟨_, _⟩; rfl⟩)
  refine sIte (M := M) (Bc := Bup + Btail) (Bd := Bup + Btail) henv1 rfl
    (fun _ _ _ => OuterDFEnginePureSOK.exprFitsW_orE trivial ⟨hQep1, trivial⟩)
    ((hRetBothNone fun ρ1 hp1 => hp1.1.2.1).conseq (fun _ h => h)
      (fun ρ1 v hp1 hq => ⟨fun ik hik => hp1.1.2.2.1 ▸ hq.1 ik hik, hq.2.1, hq.2.2.trans hp1.1.2.2.2⟩)
      (by dsimp only [Bup, Btail]; omega)) ?_ (Nat.max_self _).le
  have ht0Le : ∀ (ρ1 : Env Δ1),
      ((compilePureAuxExpr M (Γ := tupT :: Γ) (CryptoGames.SM.orE (.fst (.snd (.snd .v0))) (.lt (.nat (qep' + 1)) (.fst (.snd .v0))))).eval
        (evalEnvMap (liftEnvFst (a := mapTy M.fSort tupT) (rStTy := routerStTy ℓ Pt) envMap) ρ1) = false) →
      (envHd ρ1).1.2.1 ≤ qep' + 1 := fun ρ1 hOr => by
    dsimp only [Δ1] at ρ1; rcases ρ1 with _ | ⟨⟨⟨_, t0, pl0, _, _⟩, _⟩, _⟩
    change (if pl0 then true else decide (qep' + 1 < t0)) = false at hOr
    cases pl0; exact Nat.le_of_not_lt (decide_eq_false_iff_not.mp hOr); cases hOr
  have hFitVG : ∀ (ρ1 : Env Δ1), exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr M (Γ := tupT :: Γ) (validGuessBucketParAuthE Δcka tL par (.fst (.snd .v0))))
      (evalEnvMap (liftEnvFst (a := mapTy M.fSort tupT) (rStTy := routerStTy ℓ Pt) envMap) ρ1) := fun ρ1 => by
    dsimp only [validGuessBucketParAuthE]
    refine ⟨OuterDFEnginePureSOK.exprFitsW_validGuessE
        (by cases ht : tL with | none => exact trivial | some x => exact fits_mono (Nat.le_add_right x _) (htLFit x ht))
        trivial (fun x hx => by
          have htl : tL = some x := by
            cases ht : tL with
            | none => simp [CryptoGames.SM.Engine.optNatLit, compilePureAuxExpr, Expr.eval, ht] at hx
            | some y => rw [ht] at hx; exact congrArg some (Option.some.inj (by simpa [CryptoGames.SM.Engine.optNatLit, compilePureAuxExpr, Expr.eval] using hx))
          exact ⟨hDeltaFit, htLFit x htl⟩), ⟨trivial, ?_⟩⟩
    split_ifs <;> exact ⟨⟨h2, trivial⟩, h1⟩
  have hSampBranch : ∀ (someIr : Bool) {P1 : Env Δ1 → Prop},
      (∀ ρ1, P1 ρ1 → MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1 ∧ (someIr = true → (envHd ρ1).1.2.1 ≤ qep' + 1)) →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := tupT :: Γ) (t := outRootT)
        (liftEnvFst envMap) (.snd (.var .zero)) P1
        (.bind (.sample CKASamp.i .unit) (.bind (.sample CKASamp.k .unit) (.ret (.pair (.pair
          (.fst (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.prngUp (.pair (.snd (.snd (.snd (.snd .v2)))) .v1)))
          (.pair .v0 (if someIr then .some .v1 else Expr.none (S := FsMultiSig ℓ Pt) (t := .base CryptoGames.CKA.CKASort.i)))) (.fst .v2)))))
        Qout (qb.qSamplePt + 6 + Bup) := fun someIr {P1} hI1 => by
    have henv3 := isWireOnly_liftEnvFst (a := BV256) (rStTy := routerStTy ℓ Pt) (isWireOnly_liftEnvFst (a := PtT (ℓ := ℓ) (Pt := Pt)) (rStTy := routerStTy ℓ Pt) henv1)
    have hUpIr := hUpGen (.base .k :: .base .i :: tupT :: Γ) (.snd (.snd (.snd (.snd .v2)))) .v1 rfl rfl (fun _ => ⟨trivial, trivial⟩)
    let Pleaf : Env (mapCtx M.fSort (.prod IdKey IdKey) (.base .k :: .base .i :: tupT :: Γ)) → Prop :=
      fun ρ₀ => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap (envHd (envTl (envTl ρ₀))).1
    have hOptE : SessOK w (aEnc ℓ Pt) Ans Wd Pleaf
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr M (if someIr then Expr.some .v1 else Expr.none (S := FsMultiSig ℓ Pt) (t := .base CryptoGames.CKA.CKASort.i))))
        (fun _ o => ∀ ik, o = some ik → someIr = true) 0 := by
      cases someIr
      · exact SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (B := 0) .none rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ _ h => by cases h) (fun _ _ _ => le_rfl)
      · exact SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (B := 0) (.some (.var (.succ .zero))) rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ _ _ => rfl) (fun _ _ _ => le_rfl)
    refine sBind (M := M)
      (SubstSrcOK.sample_pt_fsMulti (Ans := Ans) (Wd := Wd) stage la sIdx qep' qR B0 (Γ := tupT :: Γ) (liftEnvFst envMap) (.snd (.var .zero)) (P := P1)
        rfl (fun _ _ => trivial) (fun _ _ _ => ⟨qb.ok_samplePt (), fun y _ => valFitsW_pt hw64 hPt y⟩)
        (fun ρ1 v => v.2 = (envHd ρ1).2) (fun ρ1 _ _ _ _ => by rcases ρ1 with _ | ⟨_, _⟩; rfl))
      (sBind (M := M)
        (SubstSrcOK.sample_bv256_fsMulti (Ans := Ans) (Wd := Wd) stage la sIdx qep' qR B0 (Γ := .base .i :: tupT :: Γ)
          (liftEnvFst (liftEnvFst envMap)) (.snd (.var .zero)) (P := fun ρ2 => P1 (envTl ρ2) ∧ (envHd ρ2).2 = (envHd (envTl ρ2)).2)
          rfl (fun _ _ => trivial) .k (Or.inr (Or.inr (Or.inr rfl))) (fun _ _ _ => ⟨hWs, fun y _ => valFitsW_bv256 hw64 y⟩)
          (fun ρ2 v => v.2 = (envHd ρ2).2) (fun ρ2 _ _ _ => by rcases ρ2 with _ | ⟨_, _⟩; rfl) rfl)
        (SubstSrcOK.ret_src henv3 rfl
          ((liftReE_pair (liftReE_pair (liftReE_fst (hUpIr.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl))
              (liftReE_pair (SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (Q := fun _ _ => True) (B := 0) (.var .zero) rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) hOptE))
            (SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := Pleaf)
              (Q := fun _ h => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) sessCap bkCap h) (B := 0)
              (.fst (.var (.succ (.succ .zero)))) rfl (fun _ _ _ => by simp [exprFitsW])
              (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp₀.mono (Nat.le_succ _) le_rfl le_rfl) (fun _ _ _ => le_rfl))).conseq
            (Q' := fun _ (y : (BitVec 256 × BitVec 256 × Option Pt) × (FsAuthHsTy ℓ Pt).denote) =>
              (∀ ik, y.1.2.2 = some ik → someIr = true) ∧ MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) sessCap bkCap y.2)
            (B' := Bup) (fun _ h => h) (fun _ _ _ h => ⟨h.1.2.2, h.2⟩) (by omega))
          (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩; exact (hI1 _ hp3.1.1).1)
          (fun ρ3 _ hp3 ⟨ho, hi⟩ => by rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, ρ1⟩⟩; exact ⟨fun ik hik => (hI1 ρ1 hp3.1.1).2 (ho ik hik), hi, hp3.2.trans hp3.1.2⟩)) le_rfl) (by omega)
  have hLookupBranch : ∀ (someIk : Bool) {P1 : Env Δ1 → Prop},
      (∀ ρ1, P1 ρ1 → MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1 ∧ (someIk = true → (envHd ρ1).1.2.1 ≤ qep' + 1)) →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := tupT :: Γ) (t := outRootT)
        (liftEnvFst envMap) (.snd (.var .zero)) P1
        (.bind (lookupMultiBucketFC L (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))))
          (.ret (.pair (.pair
              (.fst (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.prngUp (.pair (.snd (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd (.snd .v1)))))))
              (.pair (.fst .v0) (if someIk then .some (.fst (.snd (.snd (.snd .v1)))) else Expr.none (S := FsMultiSig ℓ Pt) (t := .base CryptoGames.CKA.CKASort.i)))) (.snd .v0))))
        Qout ((L * qb.qPtEq + 6) + Bup) := fun someIk {P1} hI1 => by
    have henv2 := isWireOnly_liftEnvFst (a := .prod BV256 (FsAuthHsTy ℓ Pt)) (rStTy := routerStTy ℓ Pt) henv1
    have hUpIk := hUpGen (.prod (.base .k) (FsMultiHsRawTy ℓ Pt) :: tupT :: Γ) (.snd (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd (.snd .v1)))) rfl rfl (fun _ => ⟨trivial, trivial⟩)
    let Pleaf : Env (mapCtx M.fSort (.prod IdKey IdKey) (.prod (.base .k) (FsMultiHsRawTy ℓ Pt) :: tupT :: Γ)) → Prop :=
      fun ρ₀ => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) sessCap bkCap (envHd ρ₀).2
    have hOptE : SessOK w (aEnc ℓ Pt) Ans Wd Pleaf
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr M (if someIk then Expr.some (.fst (.snd (.snd (.snd .v1)))) else Expr.none (S := FsMultiSig ℓ Pt) (t := .base CryptoGames.CKA.CKASort.i))))
        (fun _ o => ∀ ik, o = some ik → someIk = true) 0 := by
      cases someIk
      · exact SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (B := 0) .none rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ _ h => by cases h) (fun _ _ _ => le_rfl)
      · exact SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (B := 0) (.some (.fst (.snd (.snd (.snd (.var (.succ .zero))))))) rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ _ _ => rfl) (fun _ _ _ => le_rfl)
    exact SubstSrcOK.bind _
      (lookupMultiBucketFC_ok (Ans := Ans) (Wd := Wd) hw64 qb hWs stage la sIdx qep' qR B0 L hL hTblFit
        (Γ := tupT :: Γ) (liftEnvFst envMap) (.snd (.var .zero)) henv1 rfl (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))) rfl rfl rfl
        (P := P1) (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact (hI1 _ hp1).1))
      (SubstSrcOK.ret_src henv2 rfl
        ((liftReE_pair (liftReE_pair (liftReE_fst (hUpIk.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl))
            (liftReE_pair (SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (Q := fun _ _ => True) (B := 0) (.fst (.var .zero)) rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) hOptE))
          (SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (P := Pleaf)
            (Q := fun _ h => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) sessCap bkCap h) (B := 0)
            (.snd (.var .zero)) rfl (fun _ _ _ => by simp [exprFitsW])
            (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨⟨_, _⟩, _⟩; exact hp₀) (fun _ _ _ => le_rfl))).conseq
          (Q' := fun _ (y : (BitVec 256 × BitVec 256 × Option Pt) × (FsAuthHsTy ℓ Pt).denote) =>
            (∀ ik, y.1.2.2 = some ik → someIk = true) ∧ MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) sessCap bkCap y.2)
          (B' := Bup) (fun _ h => h) (fun _ _ _ h => ⟨h.1.2.2, h.2⟩) (by omega))
        (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact hp2.2.1)
        (fun ρ2 _ hp2 ⟨ho, hi⟩ => by rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨fun ik hik => (hI1 _ hp2.1).2 (ho ik hik), hi, hp2.2.2⟩))
  refine SubstSrcOK.conseq (Q := Qout) (B := Bup + Btail) ?_ (fun _ h => h)
    (fun ρ1 _ hp1 hq => ⟨fun ik hik => hp1.1.2.2.1 ▸ hq.1 ik hik, hq.2.1, hq.2.2.trans hp1.1.2.2.2⟩) le_rfl
  refine sIte (M := M) (Bc := Bup + Btail) (Bd := Bup + Btail) henv1 (by cases tL <;> cases par <;> rfl) (fun ρ1 _ _ => hFitVG ρ1) ?_ ?_ (Nat.max_self _).le
  · exact sIte (M := M) (Bc := Bup + Btail) (Bd := Bup + Btail) henv1 rfl (fun _ _ _ => ⟨trivial, trivial, hTHFit⟩)
      ((hSampBranch true fun ρ1 hp1 => ⟨hp1.1.1.1.2.1, fun _ => ht0Le ρ1 hp1.1.1.2⟩).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bup, Btail]; omega))
      ((hLookupBranch true fun ρ1 hp1 => ⟨hp1.1.1.1.2.1, fun _ => ht0Le ρ1 hp1.1.1.2⟩).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bup, Btail]; omega)) (Nat.max_self _).le
  · exact sIte (M := M) (Bc := Bup + Btail) (Bd := Bup + Btail) henv1 rfl (fun _ _ _ => ⟨trivial, trivial, hTHFit⟩)
      ((hSampBranch false fun ρ1 hp1 => ⟨hp1.1.1.1.2.1, fun h => by cases h⟩).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bup, Btail]; omega))
      (sIte (M := M) (Bc := Bup + Btail) (Bd := Bup + Btail) henv1 rfl (fun _ _ _ => ⟨trivial, hTHFit⟩)
        ((hLookupBranch false fun ρ1 hp1 => ⟨hp1.1.1.1.1.2.1, fun h => by cases h⟩).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bup, Btail]; omega))
        ((hRetBothNone fun ρ1 hp1 => hp1.1.1.1.1.2.1).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bup, Btail]; omega)) (Nat.max_self _).le) (Nat.max_self _).le

end MultiBucketHelpers

/-! ## §4. `hInit` & `hBInit` Discharge (`initFSMultiBucketAuthEStateC` → `FsAuthReach … q`) -/

section InitDischarge

open _root_.CryptoGames.SM.Engine (cGsInitE esMk mkPartiesE vpMk)

/-- Shared arithmetic word-width extraction for `#47 redFSAuth` from
`RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, `qep' ≤ q + 5`, `ℓ < 10 ^ 6`, and
`tL ∈ admissibleLastLeakGuesses 3 (qep' + 1)`. -/
structure FsAuthWordFit (ℓ w n q qep' : ℕ) (tL : Option ℕ) : Prop where
  fit0 : Fits w 0
  fit1 : Fits w 1
  fit2 : Fits w 2
  fit3 : Fits w 3
  fitL : Fits w (q + 1)
  fitL1 : Fits w (q + 2)
  fitQep2 : Fits w (qep' + 5)
  fitTH : Fits w (healEpoch tL)
  fitTL : ∀ x, tL = some x → Fits w (x + 5)
  fitSIdx : Fits w ((q + 1) * (qep' + 2) + (q + 1) + 1)
  fitCapK : Fits w (fsAuthCapK ℓ)
  fitCapIn : Fits w (fsAuthCapIn ℓ n)
  fitMaxAcc : Fits w (max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat + maxForwardJumps + 2)

theorem fsAuthWordFit_of_bounds {ℓ w n qep q qep' : ℕ} {tL : Option ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1)) :
    FsAuthWordFit ℓ w n q qep' tL := by
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW
  clear hW
  have hpow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hJumps : maxForwardJumps = 25000 := rfl
  have hFsCap : fsCapNat = 2 ^ 58 - 1 := rfl
  have hH1 : 2 ^ 50 * (q + 2) < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt (Nat.le_add_right _ _) hHead)
  have hH2 : 2 ^ 48 * (q + 2) ^ 2 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_le_of_lt (Nat.le_add_right _ _) hHead)
  have hH13 : 2 ^ 50 * (q + 2) + 2048 * (w + 1) * (q + 3) * (n + 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right _ _) _) hHead
  clear hHead
  have h2le : 2 ≤ 2048 * (w + 1) * (q + 3) := by
    have : 1 ≤ w + 1 := by omega
    have : 1 ≤ q + 3 := by omega
    nlinarith
  have hnBound : 2 * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) :=
    (Nat.mul_le_mul_right n h2le).trans (Nat.mul_le_mul_left _ (Nat.le_succ n))
  have hsIdxBound : (q + 1) * (qep' + 2) + (q + 1) + 1 ≤ 8 * (q + 2) ^ 2 := by nlinarith
  have htLBound : ∀ x, tL = some x → x ≤ qep' + 1 := by
    intro x hx
    subst hx
    simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      reduceCtorEq, false_or] at htL
    obtain ⟨m, hm, hmeq⟩ := htL
    cases hmeq
    omega
  have hthBound : healEpoch tL ≤ qep' + 4 := by
    cases ht : tL with
    | none => simp [healEpoch]
    | some x =>
      have hx := htLBound x ht
      simp only [healEpoch]
      omega
  have hCapKConst : fsAuthCapK ℓ ≤ 44388608 := by
    dsimp only [fsAuthCapK]
    have : (2 : ℕ) ^ 23 = 8388608 := by norm_num
    omega
  have hCapK50 : fsAuthCapK ℓ ≤ 2 ^ 50 * (q + 2) :=
    hCapKConst.trans
      (le_trans (by norm_num : 44388608 ≤ 2 ^ 50 * 2) (Nat.mul_le_mul_left _ (by omega)))
  have hFitQep2 : Fits w (qep' + 5) :=
    lt_of_le_of_lt
      (le_trans (show qep' + 5 ≤ 5 * (q + 2) by omega)
        (Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 2 ^ 50)))
      hH1
  refine
    { fit0 := fits_const_le hw64 (by norm_num)
      fit1 := fits_const_le hw64 (by norm_num)
      fit2 := fits_const_le hw64 (by norm_num)
      fit3 := fits_const_le hw64 (by norm_num)
      fitL := lt_of_le_of_lt
        (le_trans (show q + 1 ≤ 1 * (q + 2) by omega)
          (Nat.mul_le_mul_right _ (by norm_num : 1 ≤ 2 ^ 50))) hH1
      fitL1 := lt_of_le_of_lt
        (le_trans (show q + 2 ≤ 1 * (q + 2) by omega)
          (Nat.mul_le_mul_right _ (by norm_num : 1 ≤ 2 ^ 50))) hH1
      fitQep2 := hFitQep2
      fitTH := fits_mono (by omega) hFitQep2
      fitTL := fun x hx =>
        lt_of_le_of_lt
          (le_trans (show x + 5 ≤ 6 * (q + 2) by have := htLBound x hx; omega)
            (Nat.mul_le_mul_right _ (by norm_num : 6 ≤ 2 ^ 50))) hH1
      fitSIdx := lt_of_le_of_lt
        (hsIdxBound.trans (Nat.mul_le_mul_right _ (by norm_num : 8 ≤ 2 ^ 48))) hH2
      fitCapK := lt_of_le_of_lt hCapK50 hH1
      fitCapIn := by
        unfold Fits fsAuthCapIn
        rw [Nat.add_assoc, Nat.add_comm (2 * n)]
        exact lt_of_le_of_lt (Nat.add_le_add hCapK50 hnBound) hH13
      fitMaxAcc := by
        show max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat + maxForwardJumps + 2 < 2 ^ w
        rw [hJumps, hFsCap]
        rcases le_total ((2 * q + 1) * (25000 + 1)) (2 ^ 58 - 1) with hle | hge
        · rw [Nat.max_eq_right hle]
          exact lt_of_lt_of_le (by norm_num) hpow64
        · rw [Nat.max_eq_left hge]
          exact lt_of_le_of_lt
            (le_trans (show (2 * q + 1) * (25000 + 1) + 25000 + 2 ≤ 50002 * (q + 2) by omega)
              (Nat.mul_le_mul_right _ (by norm_num : 50002 ≤ 2 ^ 50))) hH1 }

/-- Exact dynamic `bInit` budget for `redFSAuthMultiBucketProg.init` at `fsQC` (`opCap`). -/
@[expose] def redFSAuthBInit (w q : ℕ) : ℕ :=
  let qPtLam := 3002 * 1024 + w + 13000
  let qPrf := 3002 * 1024 + w + 112000
  let qExp := 3002 * 1024 + w + 38000
  let qSmp := 149 * 1024 + w + 2000
  let qEq := 3002 * 1024 + w + 162000
  let qBase := 3002 * 1024 + w + 13000
  let qDh := 3002 * 1024 + w + 112000
  12 + (qPtLam + (qPrf + qExp) + max (qSmp + 6 + (qPrf + qExp)) ((q + 1) * qEq + 6)) +
    2 * ((qBase + qDh) + 8 * (q + 1) * qEq) + 4 * (q + 1) * qEq

/-- Discharges **`hBInit`**: `2 ^ 20 + redFSAuthBInit w q ≤ fig8XI ℓ q` (`= 2 ^ 20 * ℓ + 2 ^ 32 * (q + 2)`)
for every `w ≤ 192` and `ℓ, q : ℕ`. -/
theorem redFSAuthBInit_le_fig8XI {ℓ w q : ℕ} (hw192 : w ≤ 192) :
    2 ^ 20 + redFSAuthBInit w q ≤ fig8XI ℓ q := by
  unfold redFSAuthBInit fig8XI
  dsimp only
  have hEqBound : 3002 * 1024 + w + 162000 ≤ 3300000 := by omega
  have h1 : (q + 1) * (3002 * 1024 + w + 162000) ≤ (q + 1) * 3300000 :=
    Nat.mul_le_mul_left (q + 1) hEqBound
  have h8 : 8 * (q + 1) * (3002 * 1024 + w + 162000) ≤ 8 * (q + 1) * 3300000 :=
    Nat.mul_le_mul_left (8 * (q + 1)) hEqBound
  have h4 : 4 * (q + 1) * (3002 * 1024 + w + 162000) ≤ 4 * (q + 1) * 3300000 :=
    Nat.mul_le_mul_left (4 * (q + 1)) hEqBound
  omega

/-- Initial virtual party predicate (`q - q = 0` queries elapsed). -/
private def VpInitOK {ℓ : ℕ} {Pt : Type} (sIdxCap : ℕ)
    (vp : (mapTy (fSortCKA ℓ Pt) (FsVpRaw ℓ Pt)).denote) : Prop :=
  vp.2.2.2.2.2.2 = 0 ∧
  (∀ ss, vp.2.2.1 = some (.inl ss) → ss.2 = 0) ∧
  (∀ sIdx, vp.2.2.1 = some (.inr sIdx) → sIdx ≤ sIdxCap) ∧
  (∀ e > 0, vp.2.2.2.1 e = none) ∧
  (∀ e sIdx, vp.2.2.2.1 e = some (.inr sIdx) → sIdx ≤ sIdxCap) ∧
  (∀ e rs, vp.2.2.2.1 e = some (.inl rs) → rs.2.1 = 0 ∧ rs.2.2 = [])

/-- Discharges **`hInit`** of `RedFSAuthReach.redFSAuth4ArmCert_of_arms`:
`R.init` (`initFSMultiBucketAuthEStateC`) establishes `FsAuthReach … q` from `fsAuthRInitPred`
within budget `redFSAuthBInit w q`! -/
theorem redFSAuth_init_substSrcOK {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1)) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    let idOf := idsOf idA idB
    let gMain := decide (j = 0)
    let par := decide (Party.senderOf t == .A)
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [.unit])
      (envInitTop2 (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt))
      (.snd (.var .zero))
      (fun ρ => (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ fsAuthRInitPred ℓ w Pt (envHd ρ).2)
      R.init
      (fun _ v =>
        FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf q
          ((v.1.2, (idOf .A, idOf .B)), v.2))
      (redFSAuthBInit w q) := by
  intro hw0 Ans hfin qc Wd B0 sIdx qR idOf gMain par M R mapSamp qImpl
  let AnsR : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0 := Ans
  have hw64 : 64 ≤ w := hWin.1
  have wf := fsAuthWordFit_of_bounds hw64 hℓ hW hqep' htL
  let qb := primQueryBnd_fsQC (ℓ := ℓ) (w := w) (n := n) (q := q) hWin hLawfulPt hPt C K Dh encPt encT decT lam
  have hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6 :=
    le_of_eq (sessDynKit_ws_eq_6 hWin.1 hWin.2 hfin qc (UniformSamplerTag.base AtomicBaseUnif.bv256) ())
  let sIdxCap : ℕ := (q + 1) * (qep' + 2) + (q + 1) + 1
  let env0 := envInitTop2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
  have henv0 := isWireOnly_envInitTop2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
  have henv1 := isWireOnly_liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt) henv0
  have henv2 := isWireOnly_liftEnvFst (a := BV256) (rStTy := routerStTy ℓ Pt) henv1
  have henv3 := isWireOnly_liftEnvFst (a := BV256) (rStTy := routerStTy ℓ Pt) henv2
  let tupRootT : Ty (FsMultiSig ℓ Pt) :=
    .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) (FsMultiHsRawTy ℓ Pt)
  have henv4 := isWireOnly_liftEnvFst (a := mapTy M.fSort tupRootT) (rStTy := routerStTy ℓ Pt) henv3
  let GsInit (g : (mapTy M.fSort (FsGsRaw ℓ Pt)).denote) : Prop :=
    VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap g.1.1 ∧ VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap g.1.2 ∧
    g.2.1 = false ∧ g.2.2.1 = false ∧ g.2.2.2.1 = (0, 0) ∧ g.2.2.2.2.1 = (0, 0) ∧
    g.2.2.2.2.2.1 = none ∧ g.2.2.2.2.2.2.1 = [] ∧ g.2.2.2.2.2.2.2.1 = [] ∧
    g.2.2.2.2.2.2.2.2.2.1 = (fun _ => 0, fun _ => 0) ∧
    g.2.2.2.2.2.2.2.2.2.2.1 = [] ∧ g.2.2.2.2.2.2.2.2.2.2.2 = []
  let Qraw : Env [.prod .unit (routerStTy ℓ Pt), .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
      .prod (.prod .unit (.prod IdKey IdKey)) (routerStTy ℓ Pt), .unit] →
      (Unit × (FsAuthStTy ℓ Pt).denote) × (routerStTy ℓ Pt).denote → Prop :=
    fun _ v => (GsInit v.1.2.1.1 ∧ v.1.2.2 = none) ∧
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap 1 1 0 v.1.2.1.2.1 ∧ fsAuthRInitPred ℓ w Pt v.2
  refine SubstSrcOK.conseq (M := M) (t := .prod .unit R.σ)
    (Q := fun ρ v => Qraw ρ v ∧
      ValFitsW w (aEnc ℓ Pt) (.prod (.prod .unit (FsAuthStTy ℓ Pt)) (routerStTy ℓ Pt)) v)
    (B := redFSAuthBInit w q) ?_ (fun _ h => h) (fun _ v _ ⟨⟨⟨hGs, _⟩, hMb, hR⟩, hFitS, hFitR⟩ => ?_) le_rfl
  · refine sWithFits (M := M) (t := .prod .unit R.σ) (Q := Qraw) ?_
    dsimp only [R, redFSAuthMultiBucketProg, initFSMultiBucketAuthEStateC]
    let Qes : Env [.prod .unit (routerStTy ℓ Pt), .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
        .prod (.prod .unit (.prod IdKey IdKey)) (routerStTy ℓ Pt), .unit] →
        (mapTy M.fSort (CryptoGames.SM.Engine.esTy _ (FsMultiHsRawTy ℓ Pt))).denote ×
          (routerStTy ℓ Pt).denote → Prop :=
      fun _ ve => GsInit ve.1.1 ∧ MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap 1 1 0 ve.1.2.1 ∧ fsAuthRInitPred ℓ w Pt ve.2
    have hEs : SubstSrcOK K decT hw0 (aEnc ℓ Pt) AnsR Wd M mapSamp qImpl (Γ := [.unit])
        env0 (.snd (.var .zero))
        (fun ρ => (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ fsAuthRInitPred ℓ w Pt (envHd ρ).2)
        (initFSMultiBucketAuthEStateC (q + 1) 1 qep' gMain tL par (.bool false))
        Qes (redFSAuthBInit w q) := by
      dsimp only [initFSMultiBucketAuthEStateC]
      have hb0 : SubstSrcOK K decT hw0 (aEnc ℓ Pt) AnsR Wd M mapSamp qImpl (Γ := [.unit]) (t := .bool)
          env0 (.snd (.var .zero))
          (fun ρ => (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ fsAuthRInitPred ℓ w Pt (envHd ρ).2)
          (.ret (.bool false))
          (fun _ v => v.1 = false ∧ fsAuthRInitPred ℓ w Pt v.2) 0 :=
        sRet (M := M) henv0 rfl rfl (fun _ _ _ => trivial) (fun ρ hp => ⟨rfl, by rcases ρ with _ | ⟨_, _⟩; exact hp.2⟩)
      have hkr := SubstSrcOK.sample_bv256_fsMulti (idOf := idOf) (Ans := AnsR) (Wd := Wd)
        stage la sIdx qep' qR B0 (Γ := [.bool, .unit])
        (liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt) env0) (.snd (.var .zero))
        (P := fun ρ1 => (envHd ρ1).1 = false ∧ fsAuthRInitPred ℓ w Pt (envHd ρ1).2)
        rfl (fun _ _ => trivial) .kr (Or.inl rfl)
        (fun _ _ _ => ⟨hWs, fun y _ => valFitsW_bv256 hw64 y⟩)
        (fun ρ1 v => (envHd ρ1).1 = false ∧ fsAuthRInitPred ℓ w Pt v.2)
        (fun ρ1 _ hp1 _ => ⟨hp1.1, by rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2⟩) rfl
      have hkc := SubstSrcOK.sample_bv256_fsMulti (idOf := idOf) (Ans := AnsR) (Wd := Wd)
        stage la sIdx qep' qR B0 (Γ := [.base .kr, .bool, .unit])
        (liftEnvFst (a := BV256) (rStTy := routerStTy ℓ Pt) (liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt) env0))
        (.snd (.var .zero))
        (P := fun ρ2 => (envHd (envTl ρ2)).1 = false ∧ fsAuthRInitPred ℓ w Pt (envHd ρ2).2)
        rfl (fun _ _ => trivial) .kc (Or.inr (Or.inl rfl))
        (fun _ _ _ => ⟨hWs, fun y _ => valFitsW_bv256 hw64 y⟩)
        (fun ρ2 v => (envHd (envTl ρ2)).1 = false ∧ fsAuthRInitPred ℓ w Pt v.2)
        (fun ρ2 _ hp2 _ => ⟨hp2.1, by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2⟩) rfl
      let Γ3 : List (Ty (FsMultiSig ℓ Pt)) := [.base .kc, .base .kr, .bool, .unit]
      have hArgsRoot : SessOK w (aEnc ℓ Pt) AnsR Wd
          (fun (_ : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ3)) => True)
          (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M
            (.pair mbHsEmptyE (.pair (.nat 0) (.pair (.bool false)
              (.pair (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.lamI .unit)
                (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.prngInit .v1)))))))
          (fun ρ₀ tup => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap 0 0 0 tup.1 ∧
            tup.2.1 = (compilePureAuxExpr M (.nat 0 : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ3 .nat)).eval ρ₀)
          qb.qPtLam := by
        have hEmpty := sNoOp (M := M) (A := AnsR) (Wd := Wd)
          (mbHsEmptyE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ3 (FsMultiHsRawTy ℓ Pt)) rfl
          (P := fun _ => True) (Q := fun _ h => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap 0 0 0 h)
          (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩) (fun _ _ _ => MbHsInv.empty sIdxCap 0 0 0)
        have hLam := (liftReE_pureAux_op (Ans := AnsR) (Wd := Wd) (Γ := Γ3) M CKAOp.lamI
          (P := fun _ => True) (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ _ => True)
          (sNoOp (M := M) (A := AnsR) (Wd := Wd) .unit rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (fun _ _ _ _ => trivial) (lamIExpr_ok (A := AnsR) hw64 hPt qb _)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        have hPInit := (liftReE_pureAux_op (Ans := AnsR) (Wd := Wd) (Γ := Γ3) M CKAOp.prngInit
          (P := fun _ => True) (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ _ => True)
          (sNoOp (A := AnsR) (Wd := Wd) .v1 rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (fun _ _ _ _ => trivial) (prngInitExpr_ok (A := AnsR) _)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
        exact (liftReE_pair hEmpty (liftReE_pair (liftReE_nat (enc := aEnc ℓ Pt) (A := AnsR) (Wd := Wd) _ 0 wf.fit0)
          (liftReE_pair (liftReE_bool (enc := aEnc ℓ Pt) (A := AnsR) (Wd := Wd) _ false)
            (liftReE_pair hLam hPInit)))).conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) (by omega)
      have hRoot := rootFSMultiBucketAuthC_ok (Ans := AnsR) (Wd := Wd) hw64 hPt qb hWs
        stage la par sIdx qep' qR B0 (q + 1) 1 tL
        wf.fitL (fits_mono (by omega) wf.fitQep2) wf.fit3
        (fun x hx => fits_mono (by omega) (wf.fitTL x hx)) wf.fitTH wf.fit1
        (Γ := Γ3) (liftEnvFst (liftEnvFst (liftEnvFst env0))) (.snd (.var .zero)) henv3 rfl
        mbHsEmptyE (.nat 0) (.bool false)
        (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.lamI .unit)
        (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.prngInit .v1)
        (P := fun ρ3 => (envHd (envTl (envTl ρ3))).1 = false ∧ fsAuthRInitPred ℓ w Pt (envHd ρ3).2)
        (fun _ _ => trivial) hArgsRoot
      let Γ4 : List (Ty (FsMultiSig ℓ Pt)) := tupRootT :: Γ3
      let P4 : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ4) → Prop := fun ρ₀ =>
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap 1 0 0 (envHd ρ₀).2 ∧ (envHd (envTl (envTl (envTl ρ₀)))) = false
      let regPE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ4 (.prod (.opt .nat) (FsMultiHsRawTy ℓ Pt)) :=
        if gMain then regSessOptMultiBucketE (q + 1) true tL (.snd .v0) (.nat 0) (.snd (.snd (.fst .v0)))
        else .pair .none (.snd .v0)
      have hRegP : SessOK w (aEnc ℓ Pt) AnsR Wd P4
          (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M regPE))
          (fun _ res => (∀ sIdx', res.1 = some sIdx' → sIdx' ≤ sIdxCap) ∧ MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap 1 1 0 res.2)
          (4 * (q + 1) * qb.qPtEq) := by
        dsimp only [regPE]; cases gMain
        · exact (SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := AnsR) (Wd := Wd) (B := 0)
            (.pair (.none (t := .nat)) (.snd (.var .zero))) rfl (fun _ _ _ => by simp [exprFitsW])
            (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨⟨_, h1⟩, _⟩; exact ⟨(fun _ h => by cases h), hp₀.1.mono le_rfl (Nat.le_succ _) le_rfl⟩)
            (fun _ _ _ => le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)
        · exact regSessOptMultiBucketE_ok (Ans := AnsR) (Wd := Wd) hw64 qb q qep' qR B0 (q + 1)
            true tL le_rfl wf.fitL1 wf.fitTH le_rfl wf.fitSIdx (.snd .v0) (.nat 0) (.snd (.snd (.fst .v0))) rfl rfl rfl
            (fun _ _ _ => ⟨trivial, wf.fit0, trivial⟩)
            (fun ρ₀ hp₀ => by rcases ρ₀ with _ | ⟨⟨_, h1⟩, _⟩; exact ⟨hp₀.1, fun _ _ => Nat.zero_le _⟩)
      have mkSv : ∀ {α : Ty (FsMultiSig ℓ Pt)} {eInl : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ4 α}
          {Pα : (mapTy M.fSort α).denote → Prop},
          SessOK w (aEnc ℓ Pt) AnsR Wd P4
            (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M eInl))
            (fun _ x => Pα x) 0 →
          SessOK w (aEnc ℓ Pt) AnsR Wd P4
            (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
              (compilePureAuxExpr M (.caseOpt (.fst regPE) (.inl eInl) (.inr .v0))))
            (fun _ sv => (∀ a, sv = .inl a → Pα a) ∧ (∀ sIdx', sv = .inr sIdx' → sIdx' ≤ sIdxCap))
            (4 * (q + 1) * qb.qPtEq) := fun hInl =>
        (liftReE_caseOpt (Qa := fun _ x => x ≤ sIdxCap) (Bbody := 0) (liftReE_fst hRegP)
          (fun _ x _ ⟨_, hp, h1⟩ => hp.1 x h1.symm)
          ((liftReE_inl hInl).conseq (fun _ h => h.1)
            (fun _ _ _ ⟨_, ha, hEq⟩ => ⟨(fun _ h => by rw [hEq] at h; cases h; exact ha), (fun _ h => by rw [hEq] at h; cases h)⟩) le_rfl)
          ((liftReE_inr (liftReE_var _ .zero)).conseq (fun _ h => h)
            (fun ρ' _ hp' ⟨_, hx, hEq⟩ => by
              rcases ρ' with _ | ⟨x, _⟩
              exact ⟨(fun _ h => by rw [hEq] at h; cases h), (fun _ h => by rw [hEq] at h; cases h; subst hx; exact hp'.2)⟩) le_rfl)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      let ssv0E : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ4 (.sum (.base .ss) .nat) :=
        .caseOpt (.fst regPE) (.inl (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0)
      let rsv0E : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ4 (.sum (.base .rs) .nat) :=
        .caseOpt (.fst regPE) (.inl (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitReceiver (.fst (.snd (.fst .v0))))) (.inr .v0)
      have hSsv0 := mkSv (Pα := fun (s : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) => s.2 = 0)
        ((liftReE_pureAux_op (Ans := AnsR) (Wd := Wd) (Γ := Γ4) M CKAOp.fsInitSender
          (P := P4) (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ s => s.2 = 0)
          (sNoOp (A := AnsR) (Wd := Wd) (.fst (.snd (.fst .v0))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (fun _ _ _ _ => trivial) (fsInitSendExpr_ok (A := AnsR) hw64 _)).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hs⟩ => hs) le_rfl)
      have hRsv0 := mkSv (Pα := fun (s : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => s.2.1 = 0 ∧ s.2.2 = [])
        ((liftReE_pureAux_op (Ans := AnsR) (Wd := Wd) (Γ := Γ4) M CKAOp.fsInitReceiver
          (P := P4) (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ s => s.2.1 = 0 ∧ s.2.2 = [])
          (sNoOp (A := AnsR) (Wd := Wd) (.fst (.snd (.fst .v0))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (fun _ _ _ _ => trivial) (fsInitRecvExpr_ok (A := AnsR) hw64 _)).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hr⟩ => hr) le_rfl)
      let pABE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ4 _ :=
        mkPartiesE (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.ckaInitA .v1)
          (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.ckaInitB .v1) (.fst (.fst .v0)) ssv0E rsv0E
      have hPAB : SessOK w (aEnc ℓ Pt) AnsR Wd P4
          (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M pABE))
          (fun _ pAB => VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap pAB.1 ∧ VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap pAB.2)
          ((qb.qPtBase + qb.qPtDh) + 8 * (q + 1) * qb.qPtEq) := by
        have hγA := (liftReE_pureAux_op (Ans := AnsR) (Wd := Wd) (Γ := Γ4) M CKAOp.ckaInitA
          (P := P4) (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ _ => True)
          (sNoOp (A := AnsR) (Wd := Wd) .v1 rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (fun _ _ _ _ => trivial) (ckaInitAExpr_ok (A := AnsR) hw64 hPt qb _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        have hγB := (liftReE_pureAux_op (Ans := AnsR) (Wd := Wd) (Γ := Γ4) M CKAOp.ckaInitB
          (P := P4) (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ _ => True)
          (sNoOp (A := AnsR) (Wd := Wd) .v1 rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (fun _ _ _ _ => trivial) (ckaInitBExpr_ok (A := AnsR) _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
        have hσ := sNoOp (A := AnsR) (Wd := Wd) (.fst (.fst .v0) : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ4 (.base .sig))
          rfl (P := P4) (Q := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        let tup5T : Ty (FsMultiSig ℓ Pt) :=
          .prod (.base .γ) (.prod (.base .γ) (.prod (.base .sig) (.prod (.sum (.base .ss) .nat) (.sum (.base .rs) .nat))))
        have hBody := sNoOp (M := M) (A := AnsR) (Wd := Wd) (Γ := tup5T :: Γ4)
          (t := .prod (FsAuthVpRawTy ℓ Pt) (FsAuthVpRawTy ℓ Pt))
          (.pair (vpMk (.bool (CryptoGames.SM.partyEnc .A)) (.fst (.snd (.snd .v0))) .none
              (.tset (.tconst .none) (.nat 0) (.some (.snd (.snd (.snd (.snd .v0)))))) (.fst .v0) .none (.nat 0))
            (vpMk (.bool (CryptoGames.SM.partyEnc .B)) (.fst (.snd (.snd .v0)))
              (.some (.fst (.snd (.snd (.snd .v0))))) (.tconst .none) (.fst (.snd .v0)) .none (.nat 0))) rfl
          (P := fun ρ5 => P4 (envTl ρ5) ∧
            (True ∧ True ∧ True ∧
              ((∀ ss, (envHd ρ5).2.2.2.1 = .inl ss → ss.2 = 0) ∧ (∀ sIdx', (envHd ρ5).2.2.2.1 = .inr sIdx' → sIdx' ≤ sIdxCap)) ∧
              ((∀ rs, (envHd ρ5).2.2.2.2 = .inl rs → rs.2.1 = 0 ∧ rs.2.2 = []) ∧ (∀ sIdx', (envHd ρ5).2.2.2.2 = .inr sIdx' → sIdx' ≤ sIdxCap))))
          (Q := fun _ pAB => VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap pAB.1 ∧ VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap pAB.2)
          (fun _ _ _ => ⟨⟨trivial, trivial, trivial, ⟨trivial, wf.fit0, trivial⟩, trivial, trivial, wf.fit0⟩,
            ⟨trivial, trivial, trivial, trivial, trivial, trivial, wf.fit0⟩⟩)
          (fun ρ5 hp5 _ => by
            rcases ρ5 with _ | ⟨⟨γA0, γB0, σ0, ssB0, rsA0⟩, _⟩
            obtain ⟨_, _, _, _, hSs, hRs⟩ := hp5; dsimp only [envHd_cons] at hSs hRs
            refine ⟨⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
              (fun e he => by change (if e = 0 then some rsA0 else none) = none; exact ite_eq_right_iff.mpr fun h => absurd h (by omega)),
              (fun e sIdx' he => by change (if e = 0 then some rsA0 else none) = some (.inr sIdx') at he; split_ifs at he; exact hRs.2 sIdx' (Option.some.inj he)),
              (fun e rs he => by change (if e = 0 then some rsA0 else none) = some (.inl rs) at he; split_ifs at he; exact hRs.1 rs (Option.some.inj he))⟩,
              ⟨rfl, (fun ss h => hSs.1 ss (Option.some.inj h)), (fun sIdx' h => hSs.2 sIdx' (Option.some.inj h)),
               (fun _ _ => rfl), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩⟩)
        dsimp only [pABE, mkPartiesE, compilePureAuxExpr]
        exact (liftReE_letE (liftReE_pair hγA (liftReE_pair hγB (liftReE_pair hσ (liftReE_pair hSsv0 hRsv0)))) hBody).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by simp only [Nat.mul_assoc]; omega)
      have hGsTail := sNoOp (M := M) (A := AnsR) (Wd := Wd) (Γ := Γ4)
        (t := .prod .bool (.prod .bool (.prod (.prod .nat .nat) (.prod (.prod .nat .nat)
          (.prod (.opt .nat) (.prod (.list (FsRecRaw ℓ Pt)) (.prod (.list CryptoGames.SM.posTy)
            (.prod (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool)))
              (.prod (.prod (.tbl .nat) (.tbl .nat)) (.prod (.list .nat) (.list (.prod .bool .nat))))))))))))
        (.pair (.v3 : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ4 .bool)
          (.pair (.bool false) (.pair (.pair (.nat 0) (.nat 0)) (.pair (.pair (.nat 0) (.nat 0))
            (.pair (.none (t := .nat)) (.pair (.nil (t := CryptoGames.SM.Engine.cRecTy))
              (.pair (.nil (t := CryptoGames.SM.posTy))
                (.pair (.pair (.tconst (.tconst (.bool false))) (.tconst (.tconst (.bool false))))
                  (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0))) (.pair (.nil (t := .nat)) (.nil (t := .prod .bool .nat)))))))))))) rfl
        (P := P4) (Q := fun _ tl => tl.1 = false ∧ tl.2.1 = false ∧ tl.2.2.1 = (0, 0) ∧ tl.2.2.2.1 = (0, 0) ∧
          tl.2.2.2.2.1 = none ∧ tl.2.2.2.2.2.1 = [] ∧ tl.2.2.2.2.2.2.1 = [] ∧
          tl.2.2.2.2.2.2.2.2.1 = (fun _ => 0, fun _ => 0) ∧ tl.2.2.2.2.2.2.2.2.2.1 = [] ∧ tl.2.2.2.2.2.2.2.2.2.2 = [])
        (fun _ _ _ => ⟨trivial, trivial, ⟨wf.fit0, wf.fit0⟩, ⟨wf.fit0, wf.fit0⟩,
          trivial, trivial, trivial, ⟨trivial, trivial⟩, ⟨wf.fit0, wf.fit0⟩, trivial, trivial⟩)
        (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨b0, _⟩⟩⟩⟩; exact ⟨hp₀.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have hEsExpr : SessOK w (aEnc ℓ Pt) AnsR Wd P4
          (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr M (esMk (cGsInitE (.fst pABE) (.snd pABE) .v3) (.snd regPE) (.bool false))))
          (fun _ es => GsInit es.1 ∧ MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap 1 1 0 es.2.1)
          (2 * ((qb.qPtBase + qb.qPtDh) + 8 * (q + 1) * qb.qPtEq) + 4 * (q + 1) * qb.qPtEq) := by
        dsimp only [esMk, cGsInitE, compilePureAuxExpr]
        exact SessOK.conseq
          (liftReE_pair (liftReE_pair (liftReE_pair (liftReE_fst hPAB) (liftReE_snd hPAB)) hGsTail)
            (liftReE_pair (liftReE_snd hRegP) (liftReE_bool (enc := aEnc ℓ Pt) (A := AnsR) (Wd := Wd) _ false)))
          (fun _ h => h)
          (fun _ _ _ ⟨⟨⟨⟨_, hp1, h1⟩, ⟨_, hp2, h2⟩⟩, htl⟩, ⟨_, hreg, h3⟩, _⟩ => ⟨⟨h1 ▸ hp1.1, h2 ▸ hp2.2, htl⟩, h3 ▸ hreg.2⟩)
          (by simp only [Nat.mul_assoc]; omega)
      refine sBind (M := M) hb0 (sBind (M := M) (hkr.conseq (fun _ hp1 => hp1.2) (fun _ _ _ h => h) le_rfl)
        (sBind (M := M) (hkc.conseq (fun _ hp2 => hp2.2) (fun _ _ _ h => h) le_rfl)
          (sBind (M := M) (hRoot.conseq (fun _ hp3 => hp3.2) (fun _ _ _ h => h) le_rfl)
            (SubstSrcOK.ret_src henv4 rfl hEsExpr
              (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨⟨⟨_, h1⟩, r4⟩, _ | ⟨⟨_, r3⟩, _ | ⟨⟨_, r2⟩, _ | ⟨⟨b0, r1⟩, ρ0⟩⟩⟩⟩; exact ⟨hp4.2.2.1, hp4.1.1.1.2.1⟩)
              (fun ρ4 y hp4 ⟨hGs, hMb⟩ => by
                rcases ρ4 with _ | ⟨⟨_, r4⟩, _ | ⟨⟨_, r3⟩, _ | ⟨⟨_, r2⟩, _ | ⟨⟨_, r1⟩, ρ0⟩⟩⟩⟩
                dsimp only [envHd_cons, envTl_cons] at hp4
                exact ⟨hGs, hMb, by change fsAuthRInitPred ℓ w Pt r4; rw [hp4.2.2.2]; exact hp4.1.2.2⟩)) le_rfl) le_rfl) le_rfl)
        (by dsimp only [qb, primQueryBnd_fsQC, redFSAuthBInit]; simp only [Nat.mul_assoc]; omega)
    have henvEs := isWireOnly_liftEnvFst
      (a := mapTy M.fSort (CryptoGames.SM.Engine.esTy (FsAuthVpRawTy ℓ Pt) (FsMultiHsRawTy ℓ Pt)))
      (rStTy := routerStTy ℓ Pt) henv0
    exact sBind (M := M) hEs
      (sRet (M := M) (A := AnsR) (Wd := Wd)
        (Γ := [CryptoGames.SM.Engine.esTy (FsAuthVpRawTy ℓ Pt) (FsMultiHsRawTy ℓ Pt), .unit])
        (envMap := liftEnvFst env0) (rExpr := .snd (.var .zero)) henvEs rfl rfl
        (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨⟨esVal, rVal⟩, ρ0⟩
          rw [evalEnvMap_liftEnvFst]; simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]
          exact ⟨⟨hp1.2.1, rfl⟩, hp1.2.2.1, hp1.2.2.2⟩)) (Nat.add_zero _).le
  · obtain ⟨hVpA, hVpB, _, _, hEp, hIdx, hTL, hTr, hCh, hMa, hLk, hCr⟩ := hGs
    have hq0 : q - q = 0 := Nat.sub_self q
    refine
      { valFits_s := hFitS.2, valFits_r := hFitR, aux_eq := rfl, router_inv := ⟨0, Nat.zero_le _, hR.1⟩
        vp_ok := fun vp hvp => by
          have ⟨htcur, hss, hsIdxS, hvRgt, hvRinr, hvRinl⟩ : VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap vp := by
            rcases hvp with rfl | rfl <;> assumption
          refine ⟨htcur ▸ Nat.zero_le _, fun ss h => (hss ss h) ▸ Nat.zero_le _, hsIdxS,
            fun e he => hvRgt e (htcur ▸ he), hvRinr,
            fun e rs hrs => by obtain ⟨h1, h2⟩ := hvRinl e rs hrs; simp [h1, h2], ?_⟩
          rw [htcur]; dsimp only [List.range, List.range.loop, List.map, List.sum_cons, List.sum_nil]
          cases h0 : vp.2.2.2.1 0 with
          | none => exact Nat.zero_le _
          | some sv => cases sv with
            | inl rs => dsimp only; rw [(hvRinl 0 rs h0).2]; exact Nat.zero_le _
            | inr _ => exact Nat.zero_le _
        ep_le := by rw [hEp]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        idx_le := by rw [hIdx]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        tL_le := fun _ hx => by rw [hTL] at hx; cases hx
        trans_len := by rw [hTr]; exact Nat.zero_le _
        trans_ok := fun _ hx => by rw [hTr] at hx; cases hx
        chall_len := by rw [hCh]; exact Nat.zero_le _
        maxAcc_le := fun e => by rw [congrArg Prod.fst hMa, congrArg Prod.snd hMa]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        leaks_len := by rw [hLk]; exact Nat.zero_le _
        corrs_len := by rw [hCr]; exact Nat.zero_le _
        cache_ok := hMb.1
        tbl_len := fun e => (hMb.2.1 e).trans (by rw [hq0])
        sess_len := fun e => (hMb.2.2.1 e).trans (by rw [hq0])
        book_ok := fun sIdx' bk hbk => by
          obtain ⟨b1, b2, b3⟩ := hMb.2.2.2 sIdx' bk hbk
          exact ⟨b1.trans (Nat.zero_le _), b2.trans (Nat.zero_le _), b3⟩ }

end InitDischarge

/-! ## §5. `.tr` & `.cr` Arm Discharges (`hTrCr` at `fig8XS ℓ n q`) & Concrete `FsAuthQPre`/`FsAuthQPost` -/

section TrCrDischarge

open _root_.CryptoGames.SM (boolEq healedByE isSomeE leN ltOptE maxN maxOptE orE otherE pGet pSet
  posSender sendsInE)
open _root_.CryptoGames.SM.Engine (cAfterCorrE cCompInsertE cCompContainsE cCorrAllowedE cEpMgmtE
  cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSt cGsTL cGsTrans
  cGsTy cGsWin cLeakE cRecPos cRecordE cSafeChE esAbort esG esH esMk optNatLit realPartyE vSendC
  vSendStep1C vpΓ vpId vpMk vpRoot vpSetVS vpTcur vpTcurNat vpVR vpVS)

/-- Vacuous `SubstSrcOK` under a contradictory precondition (`P ρ → False`). -/
abbrev FsAuthGsRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) := FsGsRaw ℓ Pt

abbrev FsAuthGsTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (fSortCKA ℓ Pt) (FsAuthGsRawTy ℓ Pt)

/-- Per-party reachability invariant at `used` elapsed queries. -/
@[expose] def VpReachOK {ℓ : ℕ} {Pt : Type} (sIdxCap used : ℕ)
    (vp : (FsAuthVpTy ℓ Pt).denote) : Prop :=
  vp.2.2.2.2.2.2 ≤ used ∧
  (∀ ss, vp.2.2.1 = some (.inl ss) → ss.2 ≤ used) ∧
  (∀ sIdx, vp.2.2.1 = some (.inr sIdx) → sIdx ≤ sIdxCap) ∧
  (∀ e > vp.2.2.2.2.2.2, vp.2.2.2.1 e = none) ∧
  (∀ e sIdx, vp.2.2.2.1 e = some (.inr sIdx) → sIdx ≤ sIdxCap) ∧
  (∀ e rs, vp.2.2.2.1 e = some (.inl rs) →
    rs.2.1 ≤ used * (maxForwardJumps + 1) ∧
    rs.2.2.length ≤ used * maxForwardJumps) ∧
  ((List.range (vp.2.2.2.2.2.2 + 1)).map fun e =>
    match vp.2.2.2.1 e with | some (.inl rs) => rs.2.2.length | _ => 0).sum ≤
    used * maxForwardJumps

theorem VpReachOK.mono {ℓ : ℕ} {Pt : Type} {sIdxCap u₁ u₂ : ℕ} (hu : u₁ ≤ u₂)
    {vp : (FsAuthVpTy ℓ Pt).denote} (h : VpReachOK sIdxCap u₁ vp) :
    VpReachOK sIdxCap u₂ vp := by
  have hm1 := Nat.mul_le_mul_right (maxForwardJumps + 1) hu
  have hm0 := Nat.mul_le_mul_right maxForwardJumps hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1.trans hu, fun ss hs => (h2 ss hs).trans hu, h3, h4, h5,
    fun e rs hrs => ⟨(h6 e rs hrs).1.trans hm1, (h6 e rs hrs).2.trans hm0⟩, h7.trans hm0⟩

/-- Compact game-state slice of `FsAuthReach` at `used` elapsed queries (decoupling `leaks_len`
from `trans_len` so `cEpMgmtE` + `cRecordE` compose cleanly within a single `.tr` query). -/
structure FsAuthGsInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (sIdxCap qep' used leakCap maxAccCap : ℕ)
    (g : (FsAuthGsTy ℓ Pt).denote) : Prop where
  vpA        : VpReachOK sIdxCap used g.1.1
  vpB        : VpReachOK sIdxCap used g.1.2
  ep_le      : g.2.2.2.1.1 ≤ qep' + 2 ∧ g.2.2.2.1.2 ≤ qep' + 2
  idx_le     : g.2.2.2.2.1.1 ≤ used ∧ g.2.2.2.2.1.2 ≤ used
  tL_le      : ∀ x, g.2.2.2.2.2.1 = some x → x ≤ qep' + 2
  trans_len  : g.2.2.2.2.2.2.1.length ≤ used
  trans_ok   : ∀ rec ∈ g.2.2.2.2.2.2.1,
    rec.1.2.1 ≤ qep' + 2 ∧
    rec.1.2.2 ≤ used ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤
      sessSendMaxF8 ℓ ∧
    (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25
  chall_len  : g.2.2.2.2.2.2.2.1.length ≤ used
  maxAcc_le  : ∀ e, g.2.2.2.2.2.2.2.2.2.1.1 e ≤ maxAccCap ∧ g.2.2.2.2.2.2.2.2.2.1.2 e ≤ maxAccCap
  leaks_len  : g.2.2.2.2.2.2.2.2.2.2.1.length ≤ leakCap
  corrs_len  : g.2.2.2.2.2.2.2.2.2.2.2.length ≤ leakCap

private theorem FsAuthGsInv.monoLeak {ℓ sIdxCap qep' used l1 l2 maxAccCap : ℕ} {Pt : Type} [BitCodec Pt]
    {g : (FsAuthGsTy ℓ Pt).denote} (h : FsAuthGsInv sIdxCap qep' used l1 maxAccCap g) (hl : l1 ≤ l2) :
    FsAuthGsInv sIdxCap qep' used l2 maxAccCap g :=
  ⟨h.vpA, h.vpB, h.ep_le, h.idx_le, h.tL_le, h.trans_len, h.trans_ok, h.chall_len, h.maxAcc_le,
   h.leaks_len.trans hl, h.corrs_len.trans hl⟩

private theorem FsAuthGsInv.monoUsed {ℓ sIdxCap qep' u1 u2 leakCap maxAccCap : ℕ} {Pt : Type} [BitCodec Pt]
    {g : (FsAuthGsTy ℓ Pt).denote} (h : FsAuthGsInv sIdxCap qep' u1 leakCap maxAccCap g) (hu : u1 ≤ u2) :
    FsAuthGsInv sIdxCap qep' u2 leakCap maxAccCap g :=
  ⟨h.vpA.mono hu, h.vpB.mono hu, h.ep_le, ⟨h.idx_le.1.trans hu, h.idx_le.2.trans hu⟩, h.tL_le,
   h.trans_len.trans hu, fun rec hm => let ⟨a1, a2, a3, a4⟩ := h.trans_ok rec hm; ⟨a1, a2.trans hu, a3, a4⟩,
   h.chall_len.trans hu, h.maxAcc_le, h.leaks_len, h.corrs_len⟩

theorem _root_.Computational.Proofs.WordRAM.Session.RedFSAuthReach.FsAuthReach.toInv
    {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    {gMain la : Bool} {tL : Option ℕ} {par : Bool} {idOf : Party → IdentityKey} {k : ℕ}
    {sr : ((FsAuthStTy ℓ Pt).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote}
    (h : FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k sr) :
    let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
    let maxAccCap := max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
    FsAuthGsInv sIdxCap qep' (q - k) (q - k) maxAccCap sr.1.1.1.1 ∧
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (q - k + 1) (q - k + 1) (q - k) sr.1.1.1.2.1 ∧
    (∃ u ≤ 2 * (q - k), RouterStInv (fsAuthCapK ℓ) u (maxWNat w) sr.2) :=
  ⟨{ vpA := h.vp_ok _ (Or.inl rfl)
     vpB := h.vp_ok _ (Or.inr rfl)
     ep_le := h.ep_le
     idx_le := h.idx_le
     tL_le := h.tL_le
     trans_len := h.trans_len
     trans_ok := h.trans_ok
     chall_len := h.chall_len
     maxAcc_le := h.maxAcc_le
     leaks_len := h.leaks_len
     corrs_len := h.corrs_len },
   ⟨h.cache_ok, h.tbl_len, h.sess_len, h.book_ok⟩,
   h.router_inv⟩

theorem FsAuthReach.ofInv {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    {gMain la : Bool} {tL : Option ℕ} {par : Bool} {idOf : Party → IdentityKey} {k : ℕ}
    {st : (FsAuthStTy ℓ Pt).denote} {r : (routerStTy ℓ Pt).denote}
    (hFitS : ValFitsW w (aEnc ℓ Pt) (FsAuthStTy ℓ Pt) st)
    (hFitR : ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r)
    (hGs : FsAuthGsInv ((q + 1) * (qep' + 2) + (q + 1) + 1) qep' (q - k) (q - k)
      (max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat) st.1.1)
    (hMb : MbHsInv (ℓ := ℓ) (Pt := Pt) ((q + 1) * (qep' + 2) + (q + 1) + 1)
      (q - k + 1) (q - k + 1) (q - k) st.1.2.1)
    (hR : ∃ u ≤ 2 * (q - k), RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r) :
    FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
      ((st, (idOf .A, idOf .B)), r) where
  valFits_s := hFitS
  valFits_r := hFitR
  aux_eq := rfl
  router_inv := hR
  vp_ok vp hvp := by rcases hvp with rfl | rfl; exact hGs.vpA; exact hGs.vpB
  ep_le := hGs.ep_le
  idx_le := hGs.idx_le
  tL_le := hGs.tL_le
  trans_len := hGs.trans_len
  trans_ok := hGs.trans_ok
  chall_len := hGs.chall_len
  maxAcc_le := hGs.maxAcc_le
  leaks_len := hGs.leaks_len
  corrs_len := hGs.corrs_len
  cache_ok := hMb.1
  tbl_len := hMb.2.1
  sess_len := hMb.2.2.1
  book_ok := hMb.2.2.2

/-- `SubstSrcOK` for `fsMultiBucketAuthStartSendC (q + 1) 1 qep' gMain tL par`:
zero router queries (`r` unchanged!), advances `tblCap → tblCap + 1` and `sessCap → sessCap + 1`,
and returns `some (γ', tMsg, σ', ssv)` with `ssv` bounded by `0` (on `.inl`) or `sIdxCap` (on `.inr`). -/
theorem fsMultiBucketAuthStartSendC_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w} (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (stage la gMain par : Bool) (sIdx q qep' qR B0 : ℕ) (tL : Option ℕ)
    (hL : Fits w (q + 1)) (hL1 : Fits w (q + 2)) (hQepFit : Fits w (qep' + 2))
    (hDeltaFit : Fits w 3) (htLFit : ∀ x, tL = some x → Fits w (x + 3))
    (hTHFit : Fits w (healEpoch tL))
    {sIdxCap tblCap sessCap bkCap : ℕ}
    (hsIdxCap : (q + 1) * (qep' + 2) + (q + 1) + 1 ≤ sIdxCap) (hsIdxFit : Fits w sIdxCap)
    (hTblFit : Fits w (tblCap + 1))
    {Γ : List (Ty (FsMultiSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄,
      Var (mapCtx
        (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort
        (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (hr : isWireOnly rExpr = true)
    (hE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsMultiHsRawTy ℓ Pt))
    (ctxE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthGsRawTy ℓ Pt))
    (pE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (σE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (rE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .ccoins)))
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (htNo : noOpExpr tE = true)
    (hγNo : noOpExpr γE = true) (hσNo : noOpExpr σE = true) (hrENo : noOpExpr rE = true)
    {P : Env Δ → Prop}
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr M (.pair hE (.pair ctxE (.pair tE (.pair γE (.pair σE rE))))))
        (evalEnvMap envMap ρ))
    (hPre : ∀ ρ, P ρ →
      let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap
        ((compilePureAuxExpr M hE).eval (evalEnvMap envMap ρ))) :
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let BcSend := max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh)
    let Broot := BcSend + (qb.qExtractPrf + qb.qRootExpand) +
      max (qb.qSamplePt + 6 + (qb.qExtractPrf + qb.qRootExpand)) ((q + 1) * qb.qPtEq + 6)
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := Γ) envMap rExpr P
      (fsMultiBucketAuthStartSendC (q + 1) 1 qep' gMain tL par hE ctxE pE tE γE σE rE)
      (fun ρ v =>
        (∀ v1, v.1.1 = some v1 →
          (∀ ss, v1.2.2.2 = .inl ss → ss.2 = 0) ∧
          (∀ sIdx', v1.2.2.2 = .inr sIdx' → sIdx' ≤ sIdxCap)) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) (sessCap + 1) bkCap v.1.2 ∧
        v.2 = rExpr.eval ρ)
      (6 + Broot + (3 * BcSend + 28 * (q + 1) * qb.qPtEq)) := by
  intro M mapSamp qImpl BcSend Broot
  let tup6T : Ty (FsMultiSig ℓ Pt) :=
    .prod (FsMultiHsRawTy ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) (.prod .nat (.prod (.base .γ) (.prod (.base .sig) (.opt (.base .ccoins))))))
  let tupRootT : Ty (FsMultiSig ℓ Pt) :=
    .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) (FsMultiHsRawTy ℓ Pt)
  have h6No : noOpExpr (.pair hE (.pair ctxE (.pair tE (.pair γE (.pair σE rE))))) = true := by
    simp [noOpExpr, hhNo, hctxNo, htNo, hγNo, hσNo, hrENo]
  let env1 := liftEnvFst (a := mapTy M.fSort tup6T) (rStTy := routerStTy ℓ Pt) envMap
  have henv1 := isWireOnly_liftEnvFst (a := mapTy M.fSort tup6T) (rStTy := routerStTy ℓ Pt) henv
  have henv1s := isWireOnly_liftEnv1 (a := BV256) henv1
  have henv2 := isWireOnly_liftEnvFst (a := BV256) (rStTy := routerStTy ℓ Pt) henv1
  have henv3 := isWireOnly_liftEnvFst (a := mapTy M.fSort tupRootT) (rStTy := routerStTy ℓ Pt) henv2
  let Γ2 := .base .ccoins :: tup6T :: Γ; let Γ3 := tupRootT :: Γ2
  let P2_0 : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ2) → Prop := fun ρ₀ =>
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap (envHd (envTl ρ₀)).1
  let P3 : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ3) → Prop := fun ρ₀ =>
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) sessCap bkCap (envHd ρ₀).2 ∧
    (∀ ik, (envHd ρ₀).1.2.2 = some ik → (envHd (envTl (envTl ρ₀))).2.2.1 ≤ qep' + 2)
  refine sBind (M := M) (Bc := 0) (Bk := 6 + Broot + (3 * BcSend + 28 * (q + 1) * qb.qPtEq))
    (Qc := fun ρ (v : (mapTy M.fSort tup6T).denote × (routerStTy ℓ Pt).denote) =>
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap v.1.1 ∧ v.2 = rExpr.eval ρ)
    (sRet (M := M) henv hr h6No hFit fun ρ hp => ⟨hPre ρ hp, rfl⟩) ?_ (Nat.zero_add _).le
  refine sBind (M := M) (Bc := 6) (Bk := Broot + (3 * BcSend + 28 * (q + 1) * qb.qPtEq))
    (Qc := fun (ρ1 : Env (.prod (mapTy M.fSort tup6T) (routerStTy ℓ Pt) :: Δ))
      (vc : BitVec 256 × (routerStTy ℓ Pt).denote) =>
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1 ∧ vc.2 = (envHd ρ1).2)
    (sCaseOpt (M := M) (Bn := 6) (Bs := 0) henv1 rfl (fun _ _ _ => trivial)
      (SubstSrcOK.sample_bv256_fsMulti (idOf := idOf) (Ans := Ans) (Wd := Wd) (Bbv := 6)
        stage la sIdx qep' qR B0 (Γ := tup6T :: Γ) env1 (.snd (.var .zero))
        rfl (fun _ _ => trivial) .ccoins (Or.inr (Or.inr (Or.inl rfl)))
        (fun _ _ _ => ⟨hWs, fun y _ => valFitsW_bv256 hw64 y⟩)
        (fun ρ1 vc => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1 ∧ vc.2 = (envHd ρ1).2)
        (fun ρ1 _ hp1 _ => by rcases ρ1 with _ | ⟨_, _⟩; exact ⟨hp1.1.2.1, rfl⟩) rfl)
      (sRet (M := M) henv1s rfl rfl (fun _ _ _ => trivial) fun ρ1' hp1' => by
        rcases ρ1' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp1'.1.2.1, rfl⟩) (by omega))
    ?_ (by omega)
  have hArgsRoot : SessOK w (aEnc ℓ Pt) Ans Wd P2_0
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M
        (.pair (.fst .v1) (.pair (.fst (.snd (.snd .v1))) (.pair (postLeakBucketE tL (.fst (.snd .v1)))
          (.pair (.snd (.snd (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
            (.fst (.snd (.snd (.snd (.snd .v1)))))))))))
      (fun ρ₀ tup => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap tup.1 ∧
        tup.2.1 = (compilePureAuxExpr M (.fst (.snd (.snd .v1)) : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ2 .nat)).eval ρ₀)
      BcSend := by
    have hCS := (liftReE_pureAux_op (Ans := Ans) (Wd := Wd) (Γ := Γ2) M CKAOp.ckaSend (P := P2_0)
      (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ _ => True)
      (sNoOp (.pair (.fst (.snd (.snd (.snd .v1)))) .v0) rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
      (fun _ _ _ _ => trivial) (ckaSendExpr_ok (A := Ans) hw64 hPt qb _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    refine SessOK.conseq (liftReE_pair
      (sNoOp (M := M) (A := Ans) (Wd := Wd) (Γ := Γ2) (P := P2_0) (.fst .v1) rfl
        (Q := fun _ h => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap h) (fun _ _ _ => trivial)
        (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp₀))
      (liftReE_pair
        (sNoOp (M := M) (A := Ans) (Wd := Wd) (Γ := Γ2) (P := P2_0) (.fst (.snd (.snd .v1))) rfl
          (Q := fun ρ₀ t => t = (compilePureAuxExpr M (.fst (.snd (.snd .v1)) : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ2 .nat)).eval ρ₀)
          (fun _ _ _ => trivial) (fun _ _ _ => rfl))
        (liftReE_pair
          (sNoOp (M := M) (A := Ans) (Wd := Wd) (Γ := Γ2) (P := P2_0) (postLeakBucketE tL (.fst (.snd .v1))) (by cases tL <;> rfl)
            (Q := fun _ _ => True)
            (fun ρ₀ _ _ => by
              dsimp only [postLeakBucketE, compilePureAuxExpr, exprFitsW]; refine ⟨trivial, ?_⟩
              cases _ : ((compilePureAuxExpr M (cGsTL (.fst (.snd .v1)) : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ2 (.opt .nat))).eval ρ₀) with
              | none => exact trivial
              | some _ => exact OuterDFEnginePureSOK.exprFitsW_ltOptE (by cases ht : tL with | none => exact trivial | some x => exact fits_mono (by omega) (htLFit x ht)) trivial)
            (fun _ _ _ => trivial))
          (liftReE_pair (liftReE_snd (liftReE_snd hCS))
            (sNoOp (M := M) (A := Ans) (Wd := Wd) (Γ := Γ2) (P := P2_0) (.fst (.snd (.snd (.snd (.snd .v1))))) rfl
              (Q := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial))))))
      (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) (by dsimp only [BcSend]; omega)
  have hRoot := rootFSMultiBucketAuthC_ok (Ans := Ans) (Wd := Wd) hw64 hPt qb hWs
    stage la par sIdx qep' qR B0 (q + 1) 1 tL hL hQepFit hDeltaFit htLFit hTHFit hTblFit
    (Γ := Γ2) (liftEnvFst env1) (.snd (.var .zero)) henv2 rfl
    (.fst .v1) (.fst (.snd (.snd .v1))) (postLeakBucketE tL (.fst (.snd .v1)))
    (.snd (.snd (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
    (.fst (.snd (.snd (.snd (.snd .v1)))))
    (P := fun ρ2 => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap (envHd (envTl ρ2)).1.1 ∧ (envHd ρ2).2 = rExpr.eval (envTl (envTl ρ2)))
    (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp2.1) hArgsRoot
  refine sBind (M := M) (Bc := Broot) (Bk := 3 * BcSend + 28 * (q + 1) * qb.qPtEq)
    (hRoot.conseq (fun _ hp2 => ⟨hp2.2.1, hp2.2.2.trans hp2.1.2.2⟩) (fun _ _ _ h => h) le_rfl) ?_ le_rfl
  let cOutE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ3 (.prod (.base .γ) (.prod (.base .t) (.base .i))) :=
    Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v2)))) .v1)
  have hCOut : SessOK w (aEnc ℓ Pt) Ans Wd P3 (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M cOutE)) (fun _ _ => True) BcSend :=
    (liftReE_pureAux_op (Ans := Ans) (Wd := Wd) (Γ := Γ3) M CKAOp.ckaSend (P := P3)
      (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ _ => True)
      (sNoOp (.pair (.fst (.snd (.snd (.snd .v2)))) .v1) rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
      (fun _ _ _ _ => trivial) (ckaSendExpr_ok (A := Ans) hw64 hPt qb _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  let regPE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ3 (.prod (.opt .nat) (FsMultiHsRawTy ℓ Pt)) :=
    regSessOptMultiBucketE (q + 1) gMain tL (.snd .v0) (.fst (.snd (.snd .v2))) (.snd (.snd (.fst .v0)))
  have hRegP : SessOK w (aEnc ℓ Pt) Ans Wd P3 (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M regPE))
      (fun _ res => (∀ sIdx', res.1 = some sIdx' → sIdx' ≤ sIdxCap) ∧ MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) (sessCap + 1) bkCap res.2)
      (4 * (q + 1) * qb.qPtEq) :=
    regSessOptMultiBucketE_ok (Ans := Ans) (Wd := Wd) hw64 qb q qep' qR B0 (q + 1) gMain tL le_rfl hL1 hTHFit hsIdxCap hsIdxFit
      (.snd .v0) (.fst (.snd (.snd .v2))) (.snd (.snd (.fst .v0))) rfl rfl rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
      (fun ρ₀ hp₀ => by rcases ρ₀ with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hp₀.1, hp₀.2⟩)
  let ssvE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ3 (.sum (.base .ss) .nat) :=
    .caseOpt (.fst regPE) (.inl (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0)
  have hSsv : SessOK w (aEnc ℓ Pt) Ans Wd P3 (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M ssvE))
      (fun _ ssv => (∀ ss, ssv = .inl ss → ss.2 = 0) ∧ (∀ sIdx', ssv = .inr sIdx' → sIdx' ≤ sIdxCap)) (4 * (q + 1) * qb.qPtEq) := by
    have hInitS := (liftReE_pureAux_op (Ans := Ans) (Wd := Wd) (Γ := Γ3) M CKAOp.fsInitSender (P := P3)
      (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ s => s.2 = 0)
      (sNoOp (.fst (.snd (.fst .v0))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (fun _ _ _ _ => trivial) (fsInitSendExpr_ok (A := Ans) hw64 _)).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hs⟩ => hs) le_rfl
    exact (liftReE_caseOpt (Qa := fun _ x => x ≤ sIdxCap) (Bbody := 0) (liftReE_fst hRegP) (fun _ x _ ⟨_, hp, h1⟩ => hp.1 x h1.symm)
      ((liftReE_inl hInitS).conseq (fun _ h => h.1) (fun _ _ _ ⟨_, hs, hEq⟩ =>
        ⟨fun _ h => by rw [hEq] at h; injection h with h; subst h; exact hs, fun _ h => by rw [hEq] at h; cases h⟩) le_rfl)
      ((liftReE_inr (liftReE_var _ .zero)).conseq (fun _ h => h) (fun ρ' _ hp' ⟨_, hx, hEq⟩ => by
        rcases ρ' with _ | ⟨_, _⟩
        exact ⟨(fun _ h => by rw [hEq] at h; cases h), (fun _ h => by rw [hEq] at h; injection h with h; subst h; subst hx; exact hp'.2)⟩) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hSig' := sNoOp (M := M) (A := Ans) (Wd := Wd) (Γ := Γ3) (P := P3) (.fst (.fst .v0)) rfl (Q := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  let cache'E : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ3 _ :=
    .tset (mbHsCache (.snd regPE)) (.fst (.snd (.snd .v2))) (.some (.pair (.fst (.snd cOutE)) (.pair (.fst (.fst .v0)) (.pair (.fst (.snd (.fst .v0))) (.fst regPE)))))
  have hCache' : SessOK w (aEnc ℓ Pt) Ans Wd P3 (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M cache'E))
      (fun _ cTbl => ∀ e ce sIdx', cTbl e = some ce → ce.2.2.2 = some sIdx' → sIdx' ≤ sIdxCap) (BcSend + 8 * (q + 1) * qb.qPtEq) :=
    (liftReE_tset (liftReE_fst (liftReE_snd hRegP))
      (sNoOp (M := M) (A := Ans) (Wd := Wd) (Γ := Γ3) (P := P3) (.fst (.snd (.snd .v2))) rfl (Q := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (liftReE_some (liftReE_pair (liftReE_fst (liftReE_snd hCOut)) (liftReE_pair hSig'
        (liftReE_pair (sNoOp (M := M) (A := Ans) (Wd := Wd) (Γ := Γ3) (P := P3) (.fst (.snd (.fst .v0))) rfl (Q := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (liftReE_fst hRegP)))))).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨_, _, _, hc0, _, hov, hEq⟩ e ce sIdx' hce hs => by
        rw [hEq] at hce; simp only [Function.update] at hce; split_ifs at hce with he
        · subst he; obtain ⟨_, ⟨_, _, _, _, ⟨hopt, _⟩, hxEq⟩, hovEq⟩ := hov
          rw [hovEq] at hce; injection hce with hce; subst hce; rw [hxEq] at hs; exact hopt sIdx' hs
        · obtain ⟨_, ⟨_, ⟨_, hMb⟩, hpEq⟩, hc0Eq⟩ := hc0; rw [hc0Eq, hpEq] at hce; exact hMb.1 e ce sIdx' hce hs)
      (by simp only [Nat.mul_assoc]; omega)
  have hR2 : SessOK w (aEnc ℓ Pt) Ans Wd P3 (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.snd (compilePureAuxExpr M regPE)))
      (fun _ h2 => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) (sessCap + 1) bkCap h2) (4 * (q + 1) * qb.qPtEq) :=
    (liftReE_snd hRegP).conseq (fun _ h => h) (fun _ _ _ ⟨_, hp, hEq⟩ => hEq ▸ hp.2) le_rfl
  let h3E : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ3 (FsMultiHsRawTy ℓ Pt) := mbHsSetCache (.snd regPE) cache'E
  have hH3 : SessOK w (aEnc ℓ Pt) Ans Wd P3 (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M h3E))
      (fun _ h3 => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) (sessCap + 1) bkCap h3) (BcSend + 24 * (q + 1) * qb.qPtEq) :=
    (liftReE_pair hCache' (liftReE_pair
      ((liftReE_fst (liftReE_snd hR2)).conseq (fun _ h => h) (fun _ _ _ ⟨_, ⟨_, hm, h1⟩, h2⟩ => h2 ▸ h1 ▸ hm.2.1) le_rfl)
      (liftReE_pair
        ((liftReE_fst (liftReE_snd (liftReE_snd hR2))).conseq (fun _ h => h) (fun _ _ _ ⟨_, ⟨_, ⟨_, hm, h1⟩, h2⟩, h3⟩ => h3 ▸ h2 ▸ h1 ▸ hm.2.2.1) le_rfl)
        (liftReE_pair
          ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd hR2)))).conseq (fun _ h => h) (fun _ _ _ ⟨_, ⟨_, ⟨_, ⟨_, hm, h1⟩, h2⟩, h3⟩, h4⟩ => h4 ▸ h3 ▸ h2 ▸ h1 ▸ hm.2.2.2) le_rfl)
          ((liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd hR2)))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))))).conseq
      (fun _ h => h) (fun _ _ _ ⟨hc, htb, hse, hbk, _⟩ => ⟨hc, htb, hse, hbk⟩) (by simp only [Nat.mul_assoc]; omega)
  exact SubstSrcOK.ret_src henv3 rfl
    ((liftReE_pair (liftReE_some (liftReE_pair (liftReE_fst hCOut) (liftReE_pair (liftReE_fst (liftReE_snd hCOut)) (liftReE_pair hSig' hSsv)))) hH3).conseq
      (Q' := fun _ (res : Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Pt × BitVec 256 × ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ)) × (FsAuthHsTy ℓ Pt).denote) =>
        (∀ v1, res.1 = some v1 → (∀ ss, v1.2.2.2 = .inl ss → ss.2 = 0) ∧ (∀ sIdx', v1.2.2.2 = .inr sIdx' → sIdx' ≤ sIdxCap)) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (tblCap + 1) (sessCap + 1) bkCap res.2)
      (B' := 3 * BcSend + 28 * (q + 1) * qb.qPtEq)
      (fun _ h => h)
      (fun _ _ _ ⟨⟨_, hx, hSomeEq⟩, hh3⟩ => ⟨fun _ hv1 => by rw [hSomeEq] at hv1; injection hv1 with hv1; subst hv1; exact hx.2.2.2, hh3⟩)
      (by simp only [Nat.mul_assoc]; omega))
    (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨hp3.2.2.1, fun ik hik => (hp3.2.1 ik hik).trans (Nat.le_succ _)⟩)
    (fun ρ3 _ hp3 ⟨hOpt, hh3⟩ => by rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨hOpt, hh3, hp3.2.2.2.trans (hp3.1.2.2.trans hp3.1.1.2.2)⟩)

private theorem encode_ct_bounds_of_enc {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {hdr : Header Pt} (hhdr : hdr.1 < 2 ^ 192)
    {ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hbEnc : (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
    (hOptCt : (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ 48 * ℓ + 2 ^ 25 + 640) :
    (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
    (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr, ct)))).length ≤ 48 * ℓ + 2 ^ 26 := by
  refine ⟨hbEnc, ?_⟩
  change (BitCodec.encode (some (hdr, lctOfV ct))).length ≤ 48 * ℓ + 2 ^ 26
  rw [RedFSAuthPosts.encode_opt_fig8Ct_length_eq]
  have hH1 := RedFSAuthPosts.encode_nat_length_le_of_lt_pow hhdr
  have hH2 : (BitCodec.encode hdr.2).length ≤ 768 + 1 := RedFSAuthPosts.encode_option_length_le hdr.2 fun p _ => hPt p
  have : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  omega

/-- Ciphertext bit-length bounds from local `fsSendExpr` (`ct.2.1.1.length ≤ (18 * ℓ + 2 ^ 14) / 9`)
or `defaultEExpr` (`ct.2.1.1 = []`). -/
private theorem encode_ct_bounds_of_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {hdr : Header Pt} (hhdr : hdr.1 < 2 ^ 192)
    {ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote} (hidx : ct.1 < 2 ^ 192)
    (hbytes : ct.2.1.1.length ≤ (18 * ℓ + 2 ^ 14) / 9) :
    (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
    (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr, ct)))).length ≤ 48 * ℓ + 2 ^ 26 := by
  have hbEnc : (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 := by
    rw [bv8List_encode_length]; have : (2 : ℕ) ^ 14 = 16384 := by norm_num
    have : (2 : ℕ) ^ 25 = 33554432 := by norm_num
    omega
  exact encode_ct_bounds_of_enc hPt hhdr hbEnc (by
    rw [RedFSAuthPosts.encode_opt_lct_length_eq (ℓ := ℓ) (Pt := Pt) ct]
    have hI := RedFSAuthPosts.encode_nat_length_le_of_lt_pow hidx; rw [bv8List_encode_length] at hbEnc; omega)

/-- Ciphertext bit-length bounds from external `fsCertAns` on `.tr`. -/
private theorem encode_ct_bounds_of_fsAns_tr {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {hdr : Header Pt} (hhdr : hdr.1 < 2 ^ 192)
    {x2 : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote} {ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hAns : fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .tr)) x2 (some ct)) :
    (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
    (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr, ct)))).length ≤ 48 * ℓ + 2 ^ 26 := by
  have h1 : (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ fsAnsCap ℓ q n .tr := hAns.1
  dsimp only [fsAnsCap] at h1
  exact encode_ct_bounds_of_enc hPt hhdr
    (by have hl := RedFSAuthPosts.encode_opt_lct_length_eq (ℓ := ℓ) (Pt := Pt) ct; rw [bv8List_encode_length]; omega)
    (by omega)

/-- Ciphertext bit-length bounds from `LocalRouterOut` on `.tr` (`u + 1 < 2 ^ 192`). -/
private theorem encode_ct_bounds_of_localRouterOut_tr {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] {C : Crypto} {encT : Pt → PublicKey}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {hdr : Header Pt} (hhdr : hdr.1 < 2 ^ 192)
    {u : ℕ} (hu1 : u + 1 < 2 ^ 192) {x2 : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote}
    {ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hOut : LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .tr x2 (some ct)) :
    (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
    (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr, ct)))).length ≤ 48 * ℓ + 2 ^ 26 := by
  have hidx : ct.1 < 2 ^ 192 := lt_of_le_of_lt hOut.1 hu1
  have hser : (BitCodec.encode ct.2.1.1).length ≤ 36 * ℓ + 2 ^ 23 := hOut.2.1.1.2
  have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have hc25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have hbEnc : (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 := by omega
  exact encode_ct_bounds_of_enc hPt hhdr hbEnc (by
    rw [RedFSAuthPosts.encode_opt_lct_length_eq (ℓ := ℓ) (Pt := Pt) ct]
    have hI := RedFSAuthPosts.encode_nat_length_le_of_lt_pow hidx; rw [bv8List_encode_length] at hser; omega)

private abbrev MbHsBookEntryOK (ℓ bkCap : ℕ) {Pt : Type} [BitCodec Pt]
    (entry : Bool × ℕ × List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) : Prop :=
  entry.2.1 ≤ bkCap ∧ entry.2.2.length ≤ bkCap ∧ ∀ te ∈ entry.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25

/-- `MbHsInv` preservation for `mbHsSetBookAt`. -/
private theorem mbHsInv_setBook {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {sIdxCap tblCap sessCap bkCap : ℕ}
    {h : (FsAuthHsTy ℓ Pt).denote} (hInv : MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap h)
    (sIdx' : ℕ) (entry : Bool × ℕ × List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote))
    (hEnt : MbHsBookEntryOK ℓ bkCap entry) :
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap
      (h.1, h.2.1, h.2.2.1, Function.update h.2.2.2.1 sIdx' (some entry), h.2.2.2.2) := by
  refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, fun j bk hbk => ?_⟩
  simp only [Function.update] at hbk; split_ifs at hbk with hj
  · subst hj; injection hbk with hbk; subst hbk; exact hEnt
  · exact hInv.2.2.2 j bk hbk

private abbrev FsSendTup7RawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (FsMultiHsRawTy ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool (.prod (.sum (.base .ss) .nat)
    (.prod (.prod .nat (.opt (.base .t))) (.prod (.base .msg) (.opt (.prod (.base .msg) (.base .msg))))))))

private abbrev FsSendOutRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) (FsMultiHsRawTy ℓ Pt)

private abbrev FsMultiIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private structure FsSendTup7Inv {ℓ w qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (sIdxCap tblCap sessCap used : ℕ) (t7 : (mapTy (fSortCKA ℓ Pt) (FsSendTup7RawTy ℓ Pt)).denote) : Prop where
  pair_none : t7.2.2.2.2.2.2 = none
  mbInv : MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap used t7.1
  tL_le : ∀ x, t7.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2
  ss_le : ∀ ss, t7.2.2.2.1 = .inl ss → ss.2 ≤ used
  sIdx_le : ∀ sIdx', t7.2.2.2.1 = .inr sIdx' → sIdx' ≤ sIdxCap
  hdr_fit : Fits w t7.2.2.2.2.1.1
  pq_le : t7.2.2.2.2.2.1.1.2.1.length ≤ 4 * ℓ + 2 ^ 17
  ad_le : optBytesLen t7.2.2.2.2.2.1.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17
  enc_le : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) t7.2.2.2.2.2.1.1, t7.2.2.2.2.2.1.2)).length ≤ sessSendMaxF8 ℓ
  sat_pub : Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) t7.2.2.2.2.2.1.1
  sat_plain : Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) t7.2.2.2.2.2.1.2

/-- Step R1 of `fsMultiBucketAuthFsSendC_none_ok` (`.inr sIdx'`): optional `.cs` router query. -/
private theorem fsMultiBucketAuthFsSendC_okStep {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} (hWin : RAMWordWindow w)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ} (hc : RouterQueryCert idOf (pos_of_ramWordWindow hWin) Ans Wd stage la sIdx qR RInv QPre QPost qB)
    {sIdxCap tblCap sessCap used : ℕ} (huLt : 2 * used + 1 < 2 * q) (hEpDeltaFit : Fits w (qep' + 5))
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit, x.1 ≤ sIdxCap → QPre .cs u x)
    {Γ : List (Ty (FsMultiSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let OO := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0
    let IIM := FsMultiIface ℓ Pt
    let tup7T := FsSendTup7RawTy ℓ Pt
    let okHT : Ty (FsMultiSig ℓ Pt) := .prod .bool (FsMultiHsRawTy ℓ Pt)
    let envR := liftEnv1 (a := mapTy M.fSort .nat) (liftEnvFst (a := mapTy M.fSort tup7T) (rStTy := routerStTy ℓ Pt) envMap)
    let rR : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (.nat :: .prod (mapTy M.fSort tup7T) (routerStTy ℓ Pt) :: Δ) (routerStTy ℓ Pt) := exprWk1 (.snd (.var .zero))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := .nat :: tup7T :: Γ) (t := okHT) envR rR
      (fun ρR => FsSendTup7Inv (w := w) (qep' := qep') sIdxCap tblCap sessCap used (envHd (envTl ρR)).1 ∧
        envHd ρR ≤ sIdxCap ∧ (∃ u ≤ 2 * used, RInv u (envHd (envTl ρR)).2))
      (.ite (.and (.not (cSafeChE 3 (.fst (.snd .v1)) (.fst (.snd (.snd .v1))))) (.not (.fst (mbHsGetBookAt (.fst .v1) .v0))))
        (.bind (Comp.query (O := OO) (I := IIM) FSHdrTag.cs (.pair .v0 .unit))
          (.caseOpt .v0 (.ret (.pair (.bool false) (.fst .v2)))
            (.ret (.pair (.bool true) (mbHsSetBookAt (.fst .v3) .v2 (.pair (.bool true) (.pair
              (.fst (.snd (mbHsGetBookAt (.fst .v3) .v2))) (.snd (.snd (mbHsGetBookAt (.fst .v3) .v2))))))))))
        (.ret (.pair (.bool true) (.fst .v1))))
      (fun _ vok => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap used vok.1.2 ∧ (∃ u1 ≤ 2 * used + 1, RInv u1 vok.2))
      (qB .cs) := by
  intro hw0 M mapSamp qImpl OO IIM tup7T okHT envR rR
  have h0Fit : Fits w 0 := fits_const_le hWin.1 (by norm_num); have h3Fit : Fits w 3 := fits_const_le hWin.1 (by norm_num)
  have henv1rM : ∀ ⦃u⦄ v, isWireOnly (envR (u := u) v) = true := isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv)
  have henvCs := isWireOnly_liftEnvFst (a := mapTy M.fSort (.opt (.base .ss))) (rStTy := routerStTy ℓ Pt) henv1rM
  have henvCsS := isWireOnly_liftEnv1 (a := mapTy M.fSort (.base .ss)) henvCs
  refine sIte (M := M) (Bc := qB .cs) (Bd := 0) henv1rM rfl
    (fun ρR hpR _ => by
      rcases ρR with _ | ⟨sIdx', _ | ⟨⟨t7, r1⟩, ρ⟩⟩
      exact ⟨⟨⟨trivial, trivial⟩, OuterDFEnginePureSOK.exprFitsW_healedByE trivial (OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial) fun x hx => by
        dsimp only [envR] at hx; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hx
        simp only [cGsTL, compilePureAuxExpr, Expr.v1, mapVarAux, Expr.eval, env_cons_get_zero, env_cons_get_succ] at hx
        exact ⟨h3Fit, fits_mono (Nat.add_le_add_right (hpR.1.tL_le x hx) 3) hEpDeltaFit⟩⟩,
        exprFitsW_mbHsGetBookAt M h0Fit (.fst .v1) .v0 (evalEnvMap envR (.cons sIdx' (.cons (t7, r1) ρ))) trivial trivial⟩)
    ?_
    (sRet (M := M) henv1rM rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρR ⟨⟨hp1, _, ⟨u, hu, hrInv⟩⟩, _⟩ => by
      rcases ρR with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; dsimp only [envR, rR, exprWk1, Expr.renameM]; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      simp only [compilePureAuxExpr, Expr.eval, Expr.v1, mapVarAux, env_cons_get_zero, env_cons_get_succ]
      exact ⟨hp1.mbInv, u, hu.trans (by omega), hrInv⟩)
    (Nat.max_zero _).le
  refine (sExPre (P := fun u (ρR : Env (.nat :: .prod (mapTy M.fSort tup7T) (routerStTy ℓ Pt) :: Δ)) =>
      u ≤ 2 * used ∧ FsSendTup7Inv (w := w) (qep' := qep') sIdxCap tblCap sessCap used (envHd (envTl ρR)).1 ∧ envHd ρR ≤ sIdxCap ∧ RInv u (rR.eval ρR))
    fun u => ?_).conseq
    (fun ρR ⟨⟨hp1, hsIdx, ⟨u, hu, hrInv⟩⟩, _⟩ => by rcases ρR with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨u, hu, hp1, hsIdx, hrInv⟩)
    (fun _ _ _ h => h) le_rfl
  by_cases hu : u ≤ 2 * used
  · have hQCs := SubstSrcOK.query_router_noOp hc .cs u (qep' := qep') (B0 := B0) (Γ := .nat :: tup7T :: Γ) envR rR (.pair .v0 .unit)
      (P := fun ρR => u ≤ 2 * used ∧ FsSendTup7Inv (w := w) (qep' := qep') sIdxCap tblCap sessCap used (envHd (envTl ρR)).1 ∧ envHd ρR ≤ sIdxCap ∧ RInv u (rR.eval ρR))
      (Q := fun _ y => RInv (u + 1) y.2) (fun _ v => noOpExpr_of_isWireOnly _ (henv1rM v)) rfl rfl
      (fun _ _ => ⟨fun _ v => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (henv1rM v) _, ⟨trivial, trivial⟩, trivial⟩)
      (fun ρR hpR => by rcases ρR with _ | ⟨sIdx', _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hQPre_cs u (by omega) (sIdx', ()) hpR.2.2.1, hpR.2.2.2⟩)
      (fun _ _ _ _ hri => hri)
    refine sBind (M := M) (Bc := qB .cs) (Bk := 0) hQCs ?_ (Nat.add_zero _).le
    exact sCaseOpt (M := M) (Bn := 0) (Bs := 0) henvCs rfl (fun _ _ _ => trivial)
      (sRet (M := M) henvCs rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρC ⟨⟨hpC, hri⟩, _⟩ => by
        rcases ρC with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; dsimp only [envR]; rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        simp only [compilePureAuxExpr, Expr.eval, Expr.v2, mapVarAux, env_cons_get_zero, env_cons_get_succ]; exact ⟨hpC.2.1.mbInv, u + 1, by omega, hri⟩)
      (sRet (M := M) henvCsS rfl rfl
        (fun ρCS _ _ => by
          have hBkF := exprFitsW_mbHsGetBookAt M h0Fit (.fst .v3) .v2 (evalEnvMap (liftEnv1 (liftEnvFst envR)) ρCS) trivial trivial
          exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial, ⟨trivial, ⟨hBkF, hBkF⟩⟩⟩, trivial⟩)
        (fun ρCS hpCS => by
          rcases ρCS with _ | ⟨ss, _ | ⟨⟨csOpt, _⟩, _ | ⟨sIdx', _ | ⟨⟨t7, _⟩, ρ⟩⟩⟩⟩
          have hInv0 := hpCS.1.1.2.1.mbInv
          dsimp only [envR, exprWk1, Expr.renameM]; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, eval_pair_aux M, eval_mbHsSetBookAt M]
          let ρeval := Env.cons ss (.cons csOpt (.cons sIdx' (.cons t7 (evalEnvMap envMap ρ))))
          have hiEq : (compilePureAuxExpr M (.v2 : Expr OO (.base .ss :: .opt (.base .ss) :: .nat :: tup7T :: Γ) .nat)).eval ρeval = sIdx' := by
            simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v2, mapVarAux, env_cons_get_zero, env_cons_get_succ]
          have hhEq : (compilePureAuxExpr M (.fst .v3 : Expr OO (.base .ss :: .opt (.base .ss) :: .nat :: tup7T :: Γ) _)).eval ρeval = t7.1 := by
            simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ]
          rw [hiEq, hhEq]; refine ⟨mbHsInv_setBook hInv0 sIdx' _ ?_, u + 1, by omega, hpCS.1.2⟩
          rw [eval_pair_aux M, eval_pair_aux M]
          cases hbk : t7.1.2.2.2.1 sIdx' with
          | none =>
            have hN := eval_mbHsGetBookAt_none M (.fst .v3) .v2 ρeval (by simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v2, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ]; exact hbk)
            change MbHsBookEntryOK (Pt := Pt) ℓ used (_, ((compilePureAuxExpr M (mbHsGetBookAt (.fst .v3) .v2)).eval ρeval).2.1, ((compilePureAuxExpr M (mbHsGetBookAt (.fst .v3) .v2)).eval ρeval).2.2)
            rw [hN]; exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => nomatch h⟩
          | some b =>
            have hS := eval_mbHsGetBookAt_some M (.fst .v3) .v2 ρeval (by simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v2, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ]; exact hbk)
            change MbHsBookEntryOK (Pt := Pt) ℓ used (_, ((compilePureAuxExpr M (mbHsGetBookAt (.fst .v3) .v2)).eval ρeval).2.1, ((compilePureAuxExpr M (mbHsGetBookAt (.fst .v3) .v2)).eval ρeval).2.2)
            rw [hS]; exact hInv0.2.2.2 sIdx' b hbk))
      le_rfl
  · exact sFalse fun _ h => hu h.1

/-- Step R2 of `fsMultiBucketAuthFsSendC_none_ok` (`.inr sIdx'`): `.tr` router query + book update. -/
private theorem fsMultiBucketAuthFsSendC_afterOk {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ} (hc : RouterQueryCert idOf (pos_of_ramWordWindow hWin) Ans Wd stage la sIdx qR RInv QPre QPost qB)
    {sIdxCap tblCap sessCap used : ℕ} (huLt : 2 * used + 1 < 2 * q) (h2qLt192 : 2 * q < 2 ^ 192) (hU1Fit : Fits w (used + 1))
    (hQPre_tr : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote,
      x.1 ≤ sIdxCap → x.2.1.1 < 2 ^ 192 → (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.2.1, x.2.2.2)).length ≤ sessSendMaxF8 ℓ →
      LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .tr x.2 → QPre .tr u x)
    (hQPost_tr : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) y1, QPost .tr u x y1 →
      (x.1 = sIdx ∧ fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .tr)) x.2 y1) ∨
      (x.1 ≠ sIdx ∧ LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .tr x.2 y1))
    {Γ : List (Ty (FsMultiSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let OO := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0
    let IIM := FsMultiIface ℓ Pt
    let tup7T := FsSendTup7RawTy ℓ Pt; let outT := FsSendOutRawTy ℓ Pt
    let okHT : Ty (FsMultiSig ℓ Pt) := .prod .bool (FsMultiHsRawTy ℓ Pt)
    let envR := liftEnv1 (a := mapTy M.fSort .nat) (liftEnvFst (a := mapTy M.fSort tup7T) (rStTy := routerStTy ℓ Pt) envMap)
    let envR1 := liftEnvFst (a := mapTy M.fSort okHT) (rStTy := routerStTy ℓ Pt) envR
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := okHT :: .nat :: tup7T :: Γ) (t := outT) envR1 (.snd (.var .zero))
      (fun ρR1 => (FsSendTup7Inv (w := w) (qep' := qep') sIdxCap tblCap sessCap used (envHd (envTl (envTl ρR1))).1 ∧ envHd (envTl ρR1) ≤ sIdxCap) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap used (envHd ρR1).1.2 ∧ (∃ u1 ≤ 2 * used + 1, RInv u1 (envHd ρR1).2))
      (.ite (.not (.fst .v0)) (.ret (.pair .none (.snd .v0)))
        (.bind (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))
            (Comp.query (O := OO) (I := IIM) FSHdrTag.tr (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))))
            (Comp.query (O := OO) (I := IIM) FSHdrTag.ch (.pair .v2 (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) .v0))))
          (.caseOpt .v0 (.ret (.pair .none (.snd .v1)))
            (.ret (.pair (.some (.pair (.inr .v3) .v0))
              (let bk1 := mbHsGetBookAt (.snd .v2) .v3
               let cnt' := Expr.add (.fst (.snd bk1)) (.nat 1)
               let tr' := Expr.cons (.pair cnt' (.pair (.fst (.snd (.snd (.snd (.snd .v4))))) .v0)) (.snd (.snd bk1))
               mbHsSetBookAt (.snd .v2) .v3 (.pair (.fst bk1) (.pair cnt' tr'))))))))
      (fun ρR1 v =>
        let hdr0 := (envHd (envTl (envTl ρR1))).1.2.2.2.2.1
        (∀ vpOut, v.1.1 = some vpOut → (∀ ss', vpOut.1 = .inl ss' → ss'.2 ≤ used + 1) ∧ (∀ sIdx', vpOut.1 = .inr sIdx' → sIdx' ≤ sIdxCap) ∧
          (BitCodec.encode vpOut.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧ (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr0, vpOut.2)))).length ≤ 48 * ℓ + 2 ^ 26) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap (used + 1) v.1.2 ∧ (∃ u' ≤ 2 * (used + 1), RInv u' v.2))
      (qB .tr) := by
  intro hw0 M mapSamp qImpl OO IIM tup7T outT okHT envR envR1
  have h0Fit : Fits w 0 := fits_const_le hWin.1 (by norm_num); have h1Fit : Fits w 1 := fits_const_le hWin.1 (by norm_num)
  have hpow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have henvR1 : ∀ ⦃u⦄ v, isWireOnly (envR1 (u := u) v) = true := isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv))
  have henvCt := isWireOnly_liftEnvFst (a := mapTy M.fSort (.opt (.base .ct))) (rStTy := routerStTy ℓ Pt) henvR1
  have henvCtS := isWireOnly_liftEnv1 (a := mapTy M.fSort (.base .ct)) henvCt
  let ΓR1 := okHT :: .nat :: tup7T :: Γ
  refine sIte (M := M) (Bc := 0) (Bd := qB .tr) henvR1 rfl (fun _ _ _ => trivial)
    (sRet (M := M) henvR1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρR1 ⟨⟨_, hMb1, ⟨u1, hu1, hri⟩⟩, _⟩ => by
      rcases ρR1 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; dsimp only [envR1, envR]; rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]
      exact ⟨(fun _ h => nomatch h), hMb1.mono le_rfl le_rfl (Nat.le_succ _), u1, hu1.trans (by omega), hri⟩)
    ?_ (Nat.zero_max _).le
  refine (sExPre (P := fun u1 (ρR1 : Env (.prod (mapTy M.fSort okHT) (routerStTy ℓ Pt) :: .nat :: .prod (mapTy M.fSort tup7T) (routerStTy ℓ Pt) :: Δ)) =>
      u1 ≤ 2 * used + 1 ∧ FsSendTup7Inv (w := w) (qep' := qep') sIdxCap tblCap sessCap used (envHd (envTl (envTl ρR1))).1 ∧
      envHd (envTl ρR1) ≤ sIdxCap ∧ MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap used (envHd ρR1).1.2 ∧ RInv u1 (envHd ρR1).2)
    fun u1 => ?_).conseq (fun _ ⟨⟨⟨hp1, hsIdx⟩, hMb1, ⟨u1, hu1, hri⟩⟩, _⟩ => ⟨u1, hu1, hp1, hsIdx, hMb1, hri⟩) (fun _ _ _ h => h) le_rfl
  by_cases hu1 : u1 ≤ 2 * used + 1
  · have hu1Lt2q : u1 < 2 * q := by omega
    refine sBind (M := M) (Bc := qB .tr) (Bk := 0)
      (Qc := fun (ρR1 : Env (.prod (mapTy M.fSort okHT) (routerStTy ℓ Pt) :: .nat :: .prod (mapTy M.fSort tup7T) (routerStTy ℓ Pt) :: Δ))
          (y : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote × (routerStTy ℓ Pt).denote) =>
        QPost .tr u1 (envHd (envTl ρR1), ((envHd (envTl (envTl ρR1))).1.2.2.2.2.1, (envHd (envTl (envTl ρR1))).1.2.2.2.2.2.1)) y.1 ∧ RInv (u1 + 1) y.2)
      (sCaseOpt (M := M) (Bn := qB .tr) (Bs := 0) henvR1 rfl (fun _ _ _ => trivial)
        (SubstSrcOK.query_router_noOp hc .tr u1 (qep' := qep') (B0 := B0) (Γ := ΓR1) envR1 (.snd (.var .zero))
          (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))))
          (fun _ v => noOpExpr_of_isWireOnly _ (henvR1 v)) rfl rfl
          (fun _ _ => ⟨fun _ v => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (henvR1 v) _, ⟨trivial, trivial, trivial⟩, trivial⟩)
          (fun ρR1 ⟨hpU, _⟩ => by
            rcases ρR1 with _ | ⟨⟨_, _⟩, _ | ⟨sIdx', _ | ⟨⟨t7, _⟩, _⟩⟩⟩; dsimp only [envR1, envR]; rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            simp only [compilePureAuxExpr, Expr.eval, Expr.v1, Expr.v2, mapVarAux, env_cons_get_zero, env_cons_get_succ]
            have hp1 := hpU.2.1
            have hSatHdr : Sat (aEnc ℓ Pt) fig8HdrT (ofCaps (fsAuthCapK ℓ) 0 (maxWNat w) fig8HdrT) t7.2.2.2.2.1 :=
              ⟨RouterMacroCerts.le_maxWNat_of_fits hp1.hdr_fit, by
                cases t7.2.2.2.2.1.2 with
                | none => exact trivial
                | some pt => exact ⟨by change 1 ≤ fsAuthCapK ℓ + 2; omega, (hPt pt).trans (by
                    dsimp only [fsAuthCapK, ofCaps, fig8HdrT, PtT]
                    have : (2 : ℕ) ^ 23 = 8388608 := by norm_num
                    omega)⟩⟩
            exact ⟨hQPre_tr u1 hu1Lt2q (sIdx', (t7.2.2.2.2.1, t7.2.2.2.2.2.1)) hpU.2.2.1 (lt_of_lt_of_le hp1.hdr_fit hpow192) hp1.enc_le ⟨hSatHdr, hp1.sat_pub, hp1.sat_plain⟩, hpU.2.2.2.2⟩)
          (fun ρR1 _ _ hqp hri => by
            rcases ρR1 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; dsimp only [envR1, envR] at hqp
            rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hqp
            simp only [compilePureAuxExpr, Expr.eval, Expr.v1, Expr.v2, mapVarAux, env_cons_get_zero, env_cons_get_succ] at hqp; exact ⟨hqp, hri⟩))
        (sFalse fun ρP ⟨⟨_, hp1, _⟩, hEq⟩ => by
          rcases ρP with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨t7, _⟩, _⟩⟩⟩⟩; simp only [envTl_cons, envHd_cons] at hp1 hEq; dsimp only [envR1, envR] at hEq
          rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hEq
          simp only [compilePureAuxExpr, Expr.eval, Expr.v2, mapVarAux, env_cons_get_zero, env_cons_get_succ] at hEq; rw [hp1.pair_none] at hEq; cases hEq)
        (Nat.max_zero _).le)
      ?_ (Nat.add_zero _).le
    exact sCaseOpt (M := M) (Bn := 0) (Bs := 0) henvCt rfl (fun _ _ _ => trivial)
      (sRet (M := M) henvCt rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρCt ⟨⟨⟨_, _, _, hMb1, _⟩, _, hri⟩, _⟩ => by
        rcases ρCt with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; dsimp only [envR1, envR]
        rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        simp only [compilePureAuxExpr, Expr.eval, Expr.v1, mapVarAux, env_cons_get_zero, env_cons_get_succ]
        exact ⟨(fun _ h => nomatch h), hMb1.mono le_rfl le_rfl (Nat.le_succ _), u1 + 1, by omega, hri⟩)
      (sRet (M := M) henvCtS rfl rfl
        (fun ρCtS ⟨⟨hpU, _⟩, _⟩ _ => by
          rcases ρCtS with _ | ⟨ct, _ | ⟨⟨ctOpt, _⟩, _ | ⟨⟨⟨ok, h1⟩, _⟩, _ | ⟨sIdx', _ | ⟨⟨t7, _⟩, ρ⟩⟩⟩⟩⟩
          dsimp only [envR1, envR]; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          let ρeval : Env (mapCtx M.fSort (.prod IdKey IdKey) (.base .ct :: .opt (.base .ct) :: ΓR1)) :=
            Env.cons ct (.cons ctOpt (.cons (ok, h1) (.cons sIdx' (.cons t7 (evalEnvMap envMap ρ)))))
          have hBk1F := exprFitsW_mbHsGetBookAt M h0Fit (.snd .v2) .v3 ρeval trivial trivial
          have hBkLe : ((compilePureAuxExpr M (mbHsGetBookAt (.snd .v2) .v3 : Expr OO (.base .ct :: .opt (.base .ct) :: ΓR1) _)).eval ρeval).2.1 + 1 ≤ used + 1 ∧
              ((compilePureAuxExpr M (mbHsGetBookAt (.snd .v2) .v3 : Expr OO (.base .ct :: .opt (.base .ct) :: ΓR1) _)).eval ρeval).2.2.length + 1 ≤ used + 1 := by
            cases hbk : h1.2.2.2.1 sIdx' with
            | none =>
              rw [eval_mbHsGetBookAt_none M (.snd .v2) .v3 ρeval (by simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v2, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ]; exact hbk)]
              exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _)⟩
            | some b =>
              rw [eval_mbHsGetBookAt_some M (.snd .v2) .v3 ρeval (by simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v2, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ]; exact hbk)]
              exact ⟨Nat.succ_le_succ (hpU.2.2.2.1.2.2.2 sIdx' b hbk).1, Nat.succ_le_succ (hpU.2.2.2.1.2.2.2 sIdx' b hbk).2.1⟩
          exact ⟨⟨trivial, trivial⟩, trivial, trivial, trivial, ⟨trivial, trivial, ⟨hBk1F, ⟨hBk1F, h1Fit, fits_mono hBkLe.1 hU1Fit⟩,
            ⟨⟨⟨hBk1F, h1Fit, fits_mono hBkLe.1 hU1Fit⟩, trivial, trivial⟩, hBk1F, fits_mono hBkLe.2 hU1Fit⟩⟩⟩, trivial⟩)
        (fun ρCtS ⟨⟨hpU, hqp, hri⟩, hSomeEq⟩ => by
          rcases ρCtS with _ | ⟨ct, _ | ⟨⟨ctOpt, _⟩, _ | ⟨⟨⟨ok, h1⟩, _⟩, _ | ⟨sIdx', _ | ⟨⟨t7, _⟩, ρ⟩⟩⟩⟩⟩
          simp only [envTl_cons, envHd_cons] at hSomeEq; dsimp only [envR1, envR, exprWk1, Expr.renameM] at hSomeEq ⊢
          rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hSomeEq
          simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero] at hSomeEq; subst hSomeEq
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          have hhdrLt : t7.2.2.2.2.1.1 < 2 ^ 192 := lt_of_lt_of_le hpU.2.1.hdr_fit hpow192
          have hctB : (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧ (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (t7.2.2.2.2.1, ct)))).length ≤ 48 * ℓ + 2 ^ 26 := by
            rcases hQPost_tr u1 hu1Lt2q _ (some ct) hqp with ⟨_, hAns⟩ | ⟨_, hOut⟩
            · exact encode_ct_bounds_of_fsAns_tr hPt hhdrLt hAns
            · exact encode_ct_bounds_of_localRouterOut_tr hPt hhdrLt (by omega) hOut
          rw [eval_pair_aux M, eval_mbHsSetBookAt M]
          let ρeval : Env (mapCtx M.fSort (.prod IdKey IdKey) (.base .ct :: .opt (.base .ct) :: ΓR1)) :=
            Env.cons ct (Env.cons (t := mapTy M.fSort (.opt (.base .ct))) (some ct) (.cons (ok, h1) (.cons sIdx' (.cons t7 (evalEnvMap envMap ρ)))))
          have hiEq : (compilePureAuxExpr M (.v3 : Expr OO (.base .ct :: .opt (.base .ct) :: ΓR1) .nat)).eval ρeval = sIdx' := by
            simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ]
          have hhEq : (compilePureAuxExpr M (.snd .v2 : Expr OO (.base .ct :: .opt (.base .ct) :: ΓR1) _)).eval ρeval = h1 := by
            simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v2, mapVarAux, env_cons_get_zero, env_cons_get_succ]
          rw [hiEq, hhEq]
          refine ⟨(fun _ hv => by
            simp only [compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ] at hv
            injection hv with hv; subst hv; exact ⟨(fun _ h => nomatch h), (fun _ h => by injection h with h; subst h; exact hpU.2.2.1), hctB.1, hctB.2⟩),
            mbHsInv_setBook (hpU.2.2.2.1.mono le_rfl le_rfl (Nat.le_succ _)) sIdx' _ ?_, u1 + 1, by omega, hri⟩
          rw [eval_pair_aux M, eval_pair_aux M, eval_cons_aux M, eval_pair_aux M, eval_pair_aux M]
          cases hbk : h1.2.2.2.1 sIdx' with
          | none =>
            have hN := eval_mbHsGetBookAt_none M (.snd .v2) .v3 ρeval (by simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v2, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ]; exact hbk)
            change MbHsBookEntryOK (Pt := Pt) ℓ (used + 1) (_, ((compilePureAuxExpr M (mbHsGetBookAt (.snd .v2) .v3)).eval ρeval).2.1 + 1, (_, _, ct) :: ((compilePureAuxExpr M (mbHsGetBookAt (.snd .v2) .v3)).eval ρeval).2.2)
            rw [hN]; exact ⟨by dsimp only; omega, by dsimp only [List.length]; omega, fun _ hte => by rcases List.mem_cons.mp hte with rfl | hm; exact hctB.1; exact nomatch hm⟩
          | some b =>
            have hS := eval_mbHsGetBookAt_some M (.snd .v2) .v3 ρeval (by simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v2, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ]; exact hbk)
            change MbHsBookEntryOK (Pt := Pt) ℓ (used + 1) (_, ((compilePureAuxExpr M (mbHsGetBookAt (.snd .v2) .v3)).eval ρeval).2.1 + 1, (_, _, ct) :: ((compilePureAuxExpr M (mbHsGetBookAt (.snd .v2) .v3)).eval ρeval).2.2)
            rw [hS]; obtain ⟨b1, b2, b3⟩ := hpU.2.2.2.1.2.2.2 sIdx' b hbk
            exact ⟨Nat.succ_le_succ b1, Nat.succ_le_succ b2, fun te hte => by rcases List.mem_cons.mp hte with rfl | hm; exact hctB.1; exact b3 te hm⟩))
      le_rfl
  · exact sFalse fun _ h => hu1 h.1

/-- `SubstSrcOK` for `fsMultiBucketAuthFsSendC 1 la` on `.tr` (`pairE = .none`):
handles both local `fsSendExpr` (`.inl ss`) and external/simulated router `.cs` + `.tr` queries
(`.inr sIdx'`), advancing router query index `u ≤ 2 * used` to `u' ≤ 2 * (used + 1)`. -/
theorem fsMultiBucketAuthFsSendC_none_ok {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    (_hAnsEq : Ans = fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (pos_of_ramWordWindow hWin) Wd)
    (pa : PrimAnsOk C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (pos_of_ramWordWindow hWin) Ans ((18 * ℓ + 2 ^ 14) / 9) ((18 * ℓ + 2 ^ 14) / 9))
    {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf (pos_of_ramWordWindow hWin) Ans Wd stage la sIdx qR RInv QPre QPost qB)
    {sIdxCap tblCap sessCap used : ℕ}
    (huLt : 2 * used + 1 < 2 * q)
    (h2qLt192 : 2 * q < 2 ^ 192)
    (hU1Fit : Fits w (used + 1))
    (hEpDeltaFit : Fits w (qep' + 5))
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit, x.1 ≤ sIdxCap → QPre .cs u x)
    (hQPre_tr : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote,
      x.1 ≤ sIdxCap → x.2.1.1 < 2 ^ 192 →
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.2.1, x.2.2.2)).length ≤ sessSendMaxF8 ℓ →
      LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .tr x.2 → QPre .tr u x)
    (hQPost_tr : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) y1,
      QPost .tr u x y1 →
      (x.1 = sIdx ∧ fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .tr)) x.2 y1) ∨
      (x.1 ≠ sIdx ∧ LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .tr x.2 y1))
    {Γ : List (Ty (FsMultiSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄,
      Var (mapCtx
        (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort
        (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (hr : isWireOnly rExpr = true)
    (hE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsMultiHsRawTy ℓ Pt))
    (ctxE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthGsRawTy ℓ Pt))
    (pE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ssvE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .ss) .nat))
    (hdrE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .nat (.opt (.base .t))))
    (mE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (pairE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.opt (.prod (.base .msg) (.base .msg))))
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hssvNo : noOpExpr ssvE = true) (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true)
    (hpairNo : noOpExpr pairE = true)
    {P : Env Δ → Prop}
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr M
          (.pair hE (.pair ctxE (.pair pE (.pair ssvE (.pair hdrE (.pair mE pairE)))))))
        (evalEnvMap envMap ρ))
    (hPre : ∀ ρ, P ρ →
      let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
      let ρ₀ := evalEnvMap envMap ρ
      let h0 := (compilePureAuxExpr M hE).eval ρ₀
      let ctx0 := (compilePureAuxExpr M ctxE).eval ρ₀
      let ssv0 := (compilePureAuxExpr M ssvE).eval ρ₀
      let hdr0 := (compilePureAuxExpr M hdrE).eval ρ₀
      let m0 := (compilePureAuxExpr M mE).eval ρ₀
      (compilePureAuxExpr M pairE).eval ρ₀ = none ∧
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap used h0 ∧
      (∀ x, ctx0.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
      (∀ ss, ssv0 = .inl ss → ss.2 ≤ used) ∧
      (∀ sIdx', ssv0 = .inr sIdx' → sIdx' ≤ sIdxCap) ∧
      Fits w hdr0.1 ∧
      m0.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧
      optBytesLen m0.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17 ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m0.1, m0.2)).length ≤ sessSendMaxF8 ℓ ∧
      Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) m0.1 ∧
      Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) m0.2 ∧
      (∃ u ≤ 2 * used, RInv u (rExpr.eval ρ))) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let BfsSend := (2 * qb.qHmac1 + 20000) +
      (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
        (qb.qSigEncSlope * ((18 * ℓ + 2 ^ 14) / 9 + (4 * ℓ + 2 ^ 17) + (4 * ℓ + 2 ^ 17)) +
          qb.qSigEncBase) +
        1377 * (6 * (((18 * ℓ + 2 ^ 14) / 9) / 32)) + 260000)
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := Γ) envMap rExpr P
      (fsMultiBucketAuthFsSendC 1 la hE ctxE pE tE ssvE hdrE mE pairE)
      (fun ρ v =>
        let hdr0 := (compilePureAuxExpr M hdrE).eval (evalEnvMap envMap ρ)
        (∀ vpOut, v.1.1 = some vpOut →
          (∀ ss', vpOut.1 = .inl ss' → ss'.2 ≤ used + 1) ∧
          (∀ sIdx', vpOut.1 = .inr sIdx' → sIdx' ≤ sIdxCap) ∧
          (BitCodec.encode vpOut.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
          (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr0, vpOut.2)))).length ≤
            48 * ℓ + 2 ^ 26) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap (used + 1) v.1.2 ∧
        (∃ u' ≤ 2 * (used + 1), RInv u' v.2))
      (max (2 * BfsSend) (qB .cs + qB .tr)) := by
  intro hw0 M mapSamp qImpl BfsSend
  let tup7T := FsSendTup7RawTy ℓ Pt; let outT := FsSendOutRawTy ℓ Pt
  have h7No : noOpExpr (.pair hE (.pair ctxE (.pair pE (.pair ssvE (.pair hdrE (.pair mE pairE)))))) = true := by
    simp [noOpExpr, hhNo, hctxNo, hpNo, hssvNo, hhdrNo, hmNo, hpairNo]
  have henv1 := isWireOnly_liftEnvFst (a := mapTy M.fSort tup7T) (rStTy := routerStTy ℓ Pt) henv
  have henv1l := isWireOnly_liftEnv1 (a := fsSendStT) henv1
  refine sBind (M := M) (Bc := 0) (Bk := max (2 * BfsSend) (qB .cs + qB .tr))
    (Qc := fun ρ (v : (mapTy M.fSort tup7T).denote × (routerStTy ℓ Pt).denote) =>
      v.1.2.2.2.2.1 = (compilePureAuxExpr M hdrE).eval (evalEnvMap envMap ρ) ∧
      FsSendTup7Inv (w := w) (qep' := qep') sIdxCap tblCap sessCap used v.1 ∧ (∃ u ≤ 2 * used, RInv u v.2))
    (sRet (M := M) henv hr h7No hFit fun ρ hp => by
      have hp0 := hPre ρ hp
      exact ⟨rfl, ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2.1, hp0.2.2.2.2.2.1,
        hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.2.1⟩, hp0.2.2.2.2.2.2.2.2.2.2.2⟩)
    ?_ (Nat.zero_add _).le
  refine sCaseSum (M := M) (Bl := 2 * BfsSend) (Br := qB .cs + qB .tr) henv1 rfl (fun _ _ _ => trivial) ?_ ?_ le_rfl
  · -- `.inl ss`: local `fsSendExpr_of_primQueryBnd`
    let ΓL := .base .ss :: tup7T :: Γ
    let P0L : Env (mapCtx M.fSort (.prod IdKey IdKey) ΓL) → Prop := fun ρ₀ =>
      (envHd ρ₀).2 ≤ used ∧ Fits w (envHd (envTl ρ₀)).2.2.2.2.1.1 ∧
      (envHd (envTl ρ₀)).2.2.2.2.2.1.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen (envHd (envTl ρ₀)).2.2.2.2.2.1.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17 ∧
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap used (envHd (envTl ρ₀)).1
    let oE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) ΓL (.prod (.base .ss) (.base .ct)) :=
      Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsSend
        (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
    have hO : SessOK w (aEnc ℓ Pt) Ans Wd P0L (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M oE))
        (fun ρ₀ res => res.1.2 = (envHd ρ₀).2 + 1 ∧ res.2.1 = (envHd ρ₀).2 + 1 ∧ res.2.2.1.1.length ≤ (18 * ℓ + 2 ^ 14) / 9) BfsSend :=
      (liftReE_pureAux_op (Ans := Ans) (Wd := Wd) (Γ := ΓL) M CKAOp.fsSend (P := P0L)
        (Qa := fun ρ₀ x => x.1.2 = (envHd ρ₀).2 ∧ x.2.2.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen x.2.2.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17)
        (Pop := fun ρm => let (ss, _, pub, _) := envHd ρm; Fits w (ss.2 + 1) ∧ pub.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen pub.2.2.2 ≤ 4 * ℓ + 2 ^ 17)
        (Qop := fun ρm res => res.1.2 = (envHd ρm).1.2 + 1 ∧ res.2.1 = (envHd ρm).1.2 + 1 ∧ res.2.2.1.1.length ≤ (18 * ℓ + 2 ^ 14) / 9)
        (sNoOp (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))) rfl
          (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨rfl, hp₀.2.2.1, hp₀.2.2.2.1⟩))
        (fun _ _ hp₀ hx => ⟨fits_mono (by rw [hx.1]; exact Nat.succ_le_succ hp₀.1) hU1Fit, hx.2⟩)
        (fsSendExpr_of_primQueryBnd hWin hℓ qb pa)).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hr⟩ => ⟨hx.1 ▸ hr.1, hx.1 ▸ hr.2.1, hr.2.2⟩) (Nat.zero_add _).le
    have hLeafL : SessOK w (aEnc ℓ Pt) Ans Wd P0L
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (t := outT) (.pair (.some (.pair (.inl (.fst oE)) (.snd oE))) (.fst .v1))))
        (fun ρ₀ res => (∀ vpOut, res.1 = some vpOut → (∀ ss', vpOut.1 = .inl ss' → ss'.2 ≤ used + 1) ∧ (∀ sIdx', vpOut.1 = .inr sIdx' → sIdx' ≤ sIdxCap) ∧
          (BitCodec.encode vpOut.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧ (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) ((envHd (envTl ρ₀)).2.2.2.2.1, vpOut.2)))).length ≤ 48 * ℓ + 2 ^ 26) ∧
          MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap (used + 1) res.2) (2 * BfsSend) :=
      (liftReE_pair (liftReE_some (liftReE_pair (liftReE_inl (liftReE_fst hO)) (liftReE_snd hO)))
        (sNoOp (M := M) (A := Ans) (Wd := Wd) (Γ := ΓL) (.fst .v1) rfl (P := P0L)
          (Q := fun _ h => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap (used + 1) h) (fun _ _ _ => trivial)
          (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp₀.2.2.2.2.mono le_rfl le_rfl (Nat.le_succ _)))).conseq
        (fun _ h => h)
        (fun ρ₀ _ hp₀ ⟨⟨_, ⟨⟨_, ⟨_, ho1, hEq1⟩, hInlEq⟩, ⟨_, ho2, hEq2⟩⟩, hSomeEq⟩, hh⟩ => by
          refine ⟨fun vpOut hv => ?_, hh⟩; rw [hSomeEq] at hv; injection hv with hv; obtain ⟨hvp1, hvp2⟩ := Prod.mk.inj hv
          have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
          have hctB := encode_ct_bounds_of_local (ct := vpOut.2) hPt (lt_of_lt_of_le hp₀.2.1 hpow)
            (by rw [← hvp2, hEq2, ho2.2.1]; exact lt_of_le_of_lt (Nat.succ_le_succ hp₀.1) (lt_of_lt_of_le hU1Fit hpow)) (by rw [← hvp2, hEq2]; exact ho2.2.2)
          exact ⟨(fun _ h => by rw [← hvp1, hInlEq] at h; injection h with h; subst h; rw [hEq1, ho1.1]; exact Nat.succ_le_succ hp₀.1),
            (fun _ h => by rw [← hvp1, hInlEq] at h; cases h), hctB.1, hctB.2⟩) (by omega)
    exact SubstSrcOK.ret_src henv1l rfl hLeafL
      (fun ρL ⟨⟨_, _, hinv, _⟩, hss⟩ => by rcases ρL with _ | ⟨ss, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hinv.ss_le ss hss, hinv.hdr_fit, hinv.pq_le, hinv.ad_le, hinv.mbInv⟩)
      (fun ρL _ ⟨⟨_, hHdr, _, ⟨u, hu, hrInv⟩⟩, _⟩ ⟨hOpt, hh⟩ => by
        rcases ρL with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨by rw [← hHdr]; exact hOpt, hh, u, hu.trans (by omega), hrInv⟩)
  · -- `.inr sIdx'`: compose `fsMultiBucketAuthFsSendC_okStep` + `afterOk`
    exact (sBind (M := M) (Bc := qB .cs) (Bk := qB .tr)
      (Qb := fun (ρR : Env (.nat :: .prod (mapTy M.fSort tup7T) (routerStTy ℓ Pt) :: Δ))
        (v : (mapTy M.fSort outT).denote × (routerStTy ℓ Pt).denote) =>
        let hdr0 := (envHd (envTl ρR)).1.2.2.2.2.1
        (∀ vpOut, v.1.1 = some vpOut → (∀ ss', vpOut.1 = .inl ss' → ss'.2 ≤ used + 1) ∧ (∀ sIdx', vpOut.1 = .inr sIdx' → sIdx' ≤ sIdxCap) ∧
          (BitCodec.encode vpOut.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧ (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr0, vpOut.2)))).length ≤ 48 * ℓ + 2 ^ 26) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap (used + 1) v.1.2 ∧ (∃ u' ≤ 2 * (used + 1), RInv u' v.2))
      (fsMultiBucketAuthFsSendC_okStep hWin hc (sIdxCap := sIdxCap) (tblCap := tblCap) (sessCap := sessCap) (used := used) huLt hEpDeltaFit hQPre_cs (B0 := B0) envMap henv)
      ((fsMultiBucketAuthFsSendC_afterOk hWin hPt hc (qep' := qep') (B0 := B0) (sIdxCap := sIdxCap) (tblCap := tblCap) (sessCap := sessCap) (used := used) huLt h2qLt192 hU1Fit hQPre_tr hQPost_tr envMap henv).conseq
        (fun _ hpR1 => ⟨⟨hpR1.1.1, hpR1.1.2.1⟩, hpR1.2.1, hpR1.2.2⟩) (fun _ _ _ h => h) le_rfl) le_rfl).conseq
      (fun ρR ⟨⟨_, _, hinv, hR⟩, hsIdxEq⟩ => by rcases ρR with _ | ⟨sIdx', _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hinv, hinv.sIdx_le sIdx' hsIdxEq, hR⟩)
      (fun ρR _ ⟨⟨_, hHdr, _⟩, _⟩ ⟨hOpt, hMb, hR⟩ => by rcases ρR with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨by rw [← hHdr]; exact hOpt, hMb, hR⟩) le_rfl

/-- `VpReachOK` step when `vSendStep1C` advances `s0` to `tcur + 1` with `vS := some ssv`. -/
private theorem vpReachOK_step1 {ℓ : ℕ} {Pt : Type} {sIdxCap used : ℕ}
    {s0 : (FsAuthVpTy ℓ Pt).denote} (hs0 : VpReachOK sIdxCap used s0)
    (γ' : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) (T' : Pt) (σ' : BitVec 256)
    (ssv : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ)
    (hssv : (∀ ss, ssv = .inl ss → ss.2 = 0) ∧ (∀ sIdx', ssv = .inr sIdx' → sIdx' ≤ sIdxCap)) :
    VpReachOK sIdxCap (used + 1)
      (s0.1, σ', some ssv, s0.2.2.2.1, γ', some T', s0.2.2.2.2.2.2 + 1) := by
  obtain ⟨h1, _, _, h4, h5, h6, h7⟩ := hs0
  have hm1 := Nat.mul_le_mul_right (maxForwardJumps + 1) (Nat.le_succ used)
  have hm0 := Nat.mul_le_mul_right maxForwardJumps (Nat.le_succ used)
  refine ⟨Nat.succ_le_succ h1,
    (fun ss hs => by injection hs with hs; subst hs; rw [hssv.1 ss rfl]; exact Nat.zero_le _),
    (fun sIdx' hs => by injection hs with hs; exact hssv.2 sIdx' hs),
    (fun e he => h4 e (Nat.lt_of_succ_lt he)),
    h5,
    (fun e rs hrs => ⟨(h6 e rs hrs).1.trans hm1, (h6 e rs hrs).2.trans hm0⟩),
    ?_⟩
  dsimp only
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hNone : s0.2.2.2.1 (s0.2.2.2.2.2.2 + 1) = none := h4 _ (Nat.lt_succ_self _)
  rw [hNone]
  exact (Nat.add_zero _).le.trans (h7.trans hm0)

/-- `VpReachOK` preservation under `vpSetVS s1 (some v')`. -/
private theorem vpReachOK_setVS {ℓ : ℕ} {Pt : Type} {sIdxCap u : ℕ}
    {s1 : (FsAuthVpTy ℓ Pt).denote} (hs1 : VpReachOK sIdxCap u s1)
    (v' : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ)
    (hv' : (∀ ss', v' = .inl ss' → ss'.2 ≤ u) ∧ (∀ sIdx', v' = .inr sIdx' → sIdx' ≤ sIdxCap)) :
    VpReachOK sIdxCap u
      (s1.1, s1.2.1, some v', s1.2.2.2.1, s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) :=
  ⟨hs1.1,
   fun ss' h => by injection h with h; exact hv'.1 ss' h,
   fun sIdx' h => by injection h with h; exact hv'.2 sIdx' h,
   hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2⟩

abbrev FsAuthRecRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) := FsRecRaw ℓ Pt

section PureAuxEngine

variable {ℓ : ℕ} {Pt : Type}
  {O₁ : Ops (FsMultiSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
  {I₁ : Iface (FsMultiSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}

/-- Abstract `PureAuxBundle` with `fSort := fSortCKA ℓ Pt` over arbitrary `O₁, O₂` so `whnf`
never unfolds `atomicFig8Ops` or `ckaOpMacro` inside `DeliverForge` engine expressions. -/
private abbrev mkFsPureAux
    (opM : (o : O₁.Op) → Expr O₂ [mapTy (fSortCKA ℓ Pt) (O₁.dom o), auxT] (mapTy (fSortCKA ℓ Pt) (O₁.cod o)))
    (smpM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), auxT] (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (qryM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), auxT] (mapTy (fSortCKA ℓ Pt) (I₁.cod g))) :
    PureAuxBundle (FsMultiSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT :=
  ⟨fSortCKA ℓ Pt, opM, smpM, qryM⟩

private theorem eval_cGsCorrs
    (M : PureAuxBundle (FsMultiSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsMultiSig ℓ Pt))} (e : Expr O₁ Γ (FsAuthGsRawTy ℓ Pt))
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (cGsCorrs e)).eval ρ = ((compilePureAuxExpr M e).eval ρ).2.2.2.2.2.2.2.2.2.2.2 := rfl

private theorem eval_vpSetVS
    (M : PureAuxBundle (FsMultiSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsMultiSig ℓ Pt))} (sE : Expr O₁ Γ (FsAuthVpRawTy ℓ Pt))
    (vE : Expr O₁ Γ (.opt (.sum (.base .ss) .nat))) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (vpSetVS sE vE)).eval ρ =
      (let s := (compilePureAuxExpr M sE).eval ρ
       (s.1, s.2.1, (compilePureAuxExpr M vE).eval ρ, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2)) := by
  dsimp only [vpSetVS, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur, vpTcurNat, compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux]
  simp only [env_cons_get_zero]

variable [BitCodec Pt]
  {opM : (o : O₁.Op) → Expr O₂ [mapTy (fSortCKA ℓ Pt) (O₁.dom o), auxT] (mapTy (fSortCKA ℓ Pt) (O₁.cod o))}
  {smpM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), auxT] (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
  {qryM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), auxT] (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
  {Γ : List (Ty (FsMultiSig ℓ Pt))}

private theorem cLeakE_fsAuth_inv {qep' sIdxCap vpU used maxAccCap : ℕ}
    (sE : Expr O₁ Γ (FsAuthGsRawTy ℓ Pt)) (lE : Expr O₁ Γ .nat) (ρ : Env (mapCtx (fSortCKA ℓ Pt) auxT Γ))
    (hs : FsAuthGsInv sIdxCap qep' vpU used maxAccCap ((compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ))
    (hl : (compilePureAuxExpr (mkFsPureAux opM smpM qryM) lE).eval ρ ≤ qep' + 2) :
    let M := mkFsPureAux opM smpM qryM
    let out := (compilePureAuxExpr M (cLeakE sE lE)).eval ρ
    FsAuthGsInv sIdxCap qep' vpU (used + 1) maxAccCap out ∧
    out.2.2.2.1 = ((compilePureAuxExpr M sE).eval ρ).2.2.2.1 ∧
    out.2.2.2.2.2.2.2.2.2.2.2 = ((compilePureAuxExpr M sE).eval ρ).2.2.2.2.2.2.2.2.2.2.2 := by
  dsimp only; unfold cLeakE; rw [eval_letE_aux (mkFsPureAux opM smpM qryM), eval_cGsMk (mkFsPureAux opM smpM qryM)]
  have hPair : (compilePureAuxExpr (mkFsPureAux opM smpM qryM) (.pair sE lE)).eval ρ =
      ((compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ, (compilePureAuxExpr (mkFsPureAux opM smpM qryM) lE).eval ρ) := rfl
  rw [hPair]
  generalize (compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ = s0 at hs ⊢
  generalize (compilePureAuxExpr (mkFsPureAux opM smpM qryM) lE).eval ρ = l0 at hl ⊢
  have hm : (compilePureAuxExpr (mkFsPureAux opM smpM qryM) (maxOptE (cGsTL (.fst .v0)) (.snd .v0))).eval
      (Env.cons (t := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) .nat)) (s0, l0) ρ) ≤ qep' + 2 := by
    change (maxOptE (O' := O₂) (.fst (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero)))))))) (.snd (.var .zero))).eval
      (Env.cons (t := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) .nat)) (s0, l0) ρ) ≤ qep' + 2
    rw [OuterDFEnginePureSOK.eval_maxOptE]; simp only [Expr.eval, env_cons_get_zero]
    cases ht : s0.2.2.2.2.2.1 with
    | none => exact hl
    | some x => exact max_le (hs.tL_le x ht) hl
  simp only [cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
    compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, env_cons_get_zero]
  exact ⟨⟨hs.vpA, hs.vpB, hs.ep_le, hs.idx_le, (fun x hx => by injection hx with hx; subst hx; exact hm),
    hs.trans_len, hs.trans_ok, hs.chall_len, hs.maxAcc_le, Nat.succ_le_succ hs.leaks_len, hs.corrs_len.trans (Nat.le_succ _)⟩,
    trivial, trivial⟩

/-- `exprFitsW` for `cEpMgmtE 3 qep' s p bad` (abstract over `O₁, O₂`). -/
private theorem cEpMgmtE_fsAuth_fits {w qep' sIdxCap used maxAccCap : ℕ}
    (h2 : Fits w 2) (hQep : Fits w qep') (hEp1 : Fits w (qep' + 3)) (hEpDelta : Fits w (qep' + 5)) (hU1 : Fits w (used + 1))
    (sE : Expr O₁ Γ (FsAuthGsRawTy ℓ Pt)) (pE badE : Expr O₁ Γ .bool) (ρ₀ : Env (mapCtx (fSortCKA ℓ Pt) auxT Γ))
    (hsF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE) ρ₀)
    (hpF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (mkFsPureAux opM smpM qryM) pE) ρ₀)
    (hbF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (mkFsPureAux opM smpM qryM) badE) ρ₀)
    (hs : FsAuthGsInv sIdxCap qep' used used maxAccCap ((compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ₀)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (mkFsPureAux opM smpM qryM) (cEpMgmtE 3 qep' sE pE badE)) ρ₀ := by
  let M := mkFsPureAux opM smpM qryM
  have h1 : Fits w 1 := fits_mono (by omega) h2; have h0 : Fits w 0 := fits_mono (by omega) h2; have h3 : Fits w 3 := fits_mono (by omega) hEpDelta
  let s0 := (compilePureAuxExpr M sE).eval ρ₀; let p0 := (compilePureAuxExpr M pE).eval ρ₀; let bad0 := (compilePureAuxExpr M badE).eval ρ₀
  have hEpFit : Fits w ((if p0 then s0.2.2.2.1.2 else s0.2.2.2.1.1) + 1) :=
    fits_mono (Nat.succ_le_succ (by cases p0; exact hs.ep_le.1; exact hs.ep_le.2)) hEp1
  refine ⟨⟨hsF, hpF, hbF⟩, OuterDFEnginePureSOK.exprFitsW_sendsInE h2 trivial ⟨OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial, h1, hEpFit⟩, ?_⟩
  split_ifs with hsend
  · refine ⟨⟨hQep, OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial, h1, hEpFit⟩, ?_⟩
    split_ifs
    · exact trivial
    · let ρe : Env (mapCtx M.fSort auxT (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool .bool) :: Γ)) :=
        Env.cons (t := mapTy M.fSort (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool .bool))) (s0, p0, bad0) ρ₀
      let iteLeakE : Expr O₁ (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool .bool) :: Γ) (FsAuthGsRawTy ℓ Pt) :=
        .ite (.and (.snd (.snd .v0)) (.not (cSafeChE 3 (.fst .v0) (.fst (.snd .v0)))))
          (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))) (.fst .v0)
      have hIteF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M iteLeakE) ρe := by
        refine ⟨⟨trivial, ⟨⟨trivial, trivial⟩, OuterDFEnginePureSOK.exprFitsW_healedByE trivial
          (OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial)
          fun x hx => ⟨h3, fits_mono (Nat.add_le_add_right (hs.tL_le x hx) 3) hEpDelta⟩⟩⟩, ?_⟩
        split_ifs
        · exact OuterDFEnginePureSOK.exprFitsW_cLeakE M (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))
            ρe trivial ⟨OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial, h1, hEpFit⟩ (fits_mono (Nat.succ_le_succ hs.leaks_len) hU1)
        · exact trivial
      have heqEp : ((compilePureAuxExpr M iteLeakE).eval ρe).2.2.2.1 = s0.2.2.2.1 := by
        change (if (compilePureAuxExpr M (.and (.snd (.snd .v0)) (.not (cSafeChE 3 (.fst .v0) (.fst (.snd .v0)))) : Expr O₁ _ .bool)).eval ρe = true then
          (compilePureAuxExpr M (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))).eval ρe else s0).2.2.2.1 = s0.2.2.2.1
        split_ifs <;> rfl
      exact ⟨hIteF, exprFitsW_cGsMk M _ _ _ _ _ _ _ _ _ _ _ _ _ trivial trivial trivial
        (OuterDFEnginePureSOK.exprFitsW_pSet trivial trivial ⟨OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial, h1, by
          change Fits w ((if p0 then ((compilePureAuxExpr M iteLeakE).eval ρe).2.2.2.1.2 else ((compilePureAuxExpr M iteLeakE).eval ρe).2.2.2.1.1) + 1)
          rw [heqEp]; exact hEpFit⟩)
        (OuterDFEnginePureSOK.exprFitsW_pSet trivial trivial h0) trivial trivial trivial trivial trivial trivial trivial⟩
  · refine ⟨⟨hQep, OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial⟩, ?_⟩; split_ifs <;> exact trivial

/-- `FsAuthGsInv` preservation for `cEpMgmtE 3 qep' s p bad` (abstract over `O₁, O₂`). -/
private theorem cEpMgmtE_fsAuth_inv {qep' sIdxCap used maxAccCap : ℕ}
    (sE : Expr O₁ Γ (FsAuthGsRawTy ℓ Pt)) (pE badE : Expr O₁ Γ .bool) (ρ₀ : Env (mapCtx (fSortCKA ℓ Pt) auxT Γ))
    (hs : FsAuthGsInv sIdxCap qep' used used maxAccCap ((compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ₀))
    {g1 : (FsAuthGsTy ℓ Pt).denote}
    (hg1 : (compilePureAuxExpr (mkFsPureAux opM smpM qryM) (cEpMgmtE 3 qep' sE pE badE)).eval ρ₀ = some g1) :
    FsAuthGsInv sIdxCap qep' used (used + 1) maxAccCap g1 ∧
    (if (compilePureAuxExpr (mkFsPureAux opM smpM qryM) pE).eval ρ₀ then g1.2.2.2.1.2 else g1.2.2.2.1.1) ≤ qep' + 2 := by
  unfold cEpMgmtE at hg1
  rw [eval_letE_aux (mkFsPureAux opM smpM qryM), eval_pair_aux (mkFsPureAux opM smpM qryM),
    eval_pair_aux (mkFsPureAux opM smpM qryM)] at hg1
  generalize (compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ₀ = s0 at hs hg1
  generalize (compilePureAuxExpr (mkFsPureAux opM smpM qryM) pE).eval ρ₀ = p0 at hg1 ⊢
  generalize (compilePureAuxExpr (mkFsPureAux opM smpM qryM) badE).eval ρ₀ = bad0 at hg1
  have hepP : (if p0 then s0.2.2.2.1.2 else s0.2.2.2.1.1) ≤ qep' + 2 := by cases p0; exact hs.ep_le.1; exact hs.ep_le.2
  rw [eval_ite_aux (mkFsPureAux opM smpM qryM)] at hg1
  split_ifs at hg1 with hsend
  · rw [eval_ite_aux (mkFsPureAux opM smpM qryM)] at hg1
    split_ifs at hg1 with hlt1
    · exact nomatch hg1
    · have hepNextLe2 : (if p0 then s0.2.2.2.1.2 else s0.2.2.2.1.1) + 1 ≤ qep' + 2 :=
        (Nat.le_of_not_lt fun h => hlt1 (decide_eq_true h)).trans (Nat.le_add_right qep' 2)
      rw [eval_letE_aux (mkFsPureAux opM smpM qryM)] at hg1
      generalize hs1Eq : (compilePureAuxExpr (mkFsPureAux opM smpM qryM)
        (.ite (.and (.snd (.snd .v0)) (.not (cSafeChE 3 (.fst .v0) (.fst (.snd .v0)))))
          (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))) (.fst .v0))).eval
        (Env.cons (t := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool .bool))) (s0, p0, bad0) ρ₀) = s1 at hg1
      have ⟨hs1, hepEq⟩ : FsAuthGsInv sIdxCap qep' used (used + 1) maxAccCap s1 ∧ s1.2.2.2.1 = s0.2.2.2.1 := by
        rw [eval_ite_aux (mkFsPureAux opM smpM qryM)] at hs1Eq; split_ifs at hs1Eq
        · subst hs1Eq
          have hL := cLeakE_fsAuth_inv (opM := opM) (smpM := smpM) (qryM := qryM) (.fst .v0)
            (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))
            (Env.cons (t := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool .bool))) (s0, p0, bad0) ρ₀) hs
            (by simp only [cGsEpoch, pGet, compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, env_cons_get_zero]; exact hepNextLe2)
          exact ⟨hL.1, hL.2.1⟩
        · change s0 = s1 at hs1Eq; subst hs1Eq
          exact ⟨hs.monoLeak (Nat.le_succ _), rfl⟩
      rw [eval_some_aux (mkFsPureAux opM smpM qryM), eval_cGsMk (mkFsPureAux opM smpM qryM)] at hg1
      dsimp only [cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
        pSet, pGet, compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, Expr.eval] at hg1
      simp only [env_cons_get_zero, env_cons_get_succ] at hg1
      injection hg1 with hg1; subst hg1
      refine ⟨⟨hs1.vpA, hs1.vpB,
        (by cases p0; exact ⟨by dsimp only at hepNextLe2 ⊢; rw [hepEq]; exact hepNextLe2, hs1.ep_le.2⟩; exact ⟨hs1.ep_le.1, by dsimp only at hepNextLe2 ⊢; rw [hepEq]; exact hepNextLe2⟩),
        (by cases p0; exact ⟨Nat.zero_le _, hs1.idx_le.2⟩; exact ⟨hs1.idx_le.1, Nat.zero_le _⟩),
        hs1.tL_le, hs1.trans_len, hs1.trans_ok, hs1.chall_len, hs1.maxAcc_le, hs1.leaks_len, hs1.corrs_len⟩,
        by cases p0 <;> (dsimp only at hepNextLe2 ⊢; rw [hepEq]; exact hepNextLe2)⟩
  · rw [eval_ite_aux (mkFsPureAux opM smpM qryM)] at hg1
    split_ifs at hg1
    · exact nomatch hg1
    · simp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, env_cons_get_zero] at hg1
      injection hg1 with hg1; subst hg1
      exact ⟨hs.monoLeak (Nat.le_succ _), hepP⟩

/-- `exprFitsW` for `cRecordE (q + 1) 3 s1 p0 st' recE (.bool false)` (abstract over `O₁, O₂`). -/
private theorem cRecordE_fsAuth_fits {w q qep' sIdxCap used maxAccCap : ℕ}
    (hEpDelta : Fits w (qep' + 5)) (hU1 : Fits w (used + 1))
    (sE : Expr O₁ Γ (FsAuthGsRawTy ℓ Pt)) (pE : Expr O₁ Γ .bool) (stE : Expr O₁ Γ (FsAuthVpRawTy ℓ Pt)) (rE : Expr O₁ Γ (FsAuthRecRawTy ℓ Pt))
    (ρ₀ : Env (mapCtx (fSortCKA ℓ Pt) auxT Γ))
    (hsF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE) ρ₀)
    (hpF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (mkFsPureAux opM smpM qryM) pE) ρ₀)
    (hstF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (mkFsPureAux opM smpM qryM) stE) ρ₀)
    (hrF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (mkFsPureAux opM smpM qryM) rE) ρ₀)
    (hs : FsAuthGsInv sIdxCap qep' used (used + 1) maxAccCap ((compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ₀)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (mkFsPureAux opM smpM qryM) (cRecordE (q + 1) 3 sE pE stE rE (.bool false))) ρ₀ := by
  let M := mkFsPureAux opM smpM qryM
  refine ⟨⟨hsF, hpF, hstF, hrF, trivial⟩, exprFitsW_cGsMk M _ _ _ _ _ _ _ _ _ _ _ _ _
    (OuterDFEnginePureSOK.exprFitsW_pSet trivial trivial trivial) trivial trivial trivial
    (OuterDFEnginePureSOK.exprFitsW_pSet trivial trivial trivial) trivial
    ⟨trivial, trivial, fits_mono (Nat.succ_le_succ hs.trans_len) hU1⟩ ⟨trivial, trivial⟩
    ⟨⟨⟨trivial, trivial⟩, OuterDFEnginePureSOK.exprFitsW_healedByE trivial (OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial)
      fun x hx => ⟨fits_mono (by omega) hEpDelta, fits_mono (Nat.add_le_add_right (hs.tL_le x hx) 3) hEpDelta⟩⟩, ?_⟩
    trivial trivial trivial⟩
  split_ifs
  · exact trivial
  · exact OuterDFEnginePureSOK.exprFitsW_cCompSetE M _ _ _ _ trivial trivial trivial

/-- `FsAuthGsInv` preservation for `cRecordE (q + 1) 3 s1 p0 st' recE (.bool false)` (abstract over `O₁, O₂`). -/
private theorem cRecordE_fsAuth_inv {q qep' sIdxCap used maxAccCap : ℕ}
    (sE : Expr O₁ Γ (FsAuthGsRawTy ℓ Pt)) (pE : Expr O₁ Γ .bool) (stE : Expr O₁ Γ (FsAuthVpRawTy ℓ Pt)) (rE : Expr O₁ Γ (FsAuthRecRawTy ℓ Pt))
    (ρ₀ : Env (mapCtx (fSortCKA ℓ Pt) auxT Γ))
    (hs : FsAuthGsInv sIdxCap qep' used (used + 1) maxAccCap ((compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ₀))
    (hst : VpReachOK sIdxCap (used + 1) ((compilePureAuxExpr (mkFsPureAux opM smpM qryM) stE).eval ρ₀))
    (hrec : let r0 := (compilePureAuxExpr (mkFsPureAux opM smpM qryM) rE).eval ρ₀
      r0.1.2.1 ≤ qep' + 2 ∧ r0.1.2.2 ≤ used + 1 ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r0.2.1.1, r0.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
      (BitCodec.encode r0.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) :
    FsAuthGsInv sIdxCap qep' (used + 1) (used + 1) maxAccCap
      ((compilePureAuxExpr (mkFsPureAux opM smpM qryM) (cRecordE (q + 1) 3 sE pE stE rE (.bool false))).eval ρ₀) := by
  let M := mkFsPureAux opM smpM qryM
  let s0 := (compilePureAuxExpr M sE).eval ρ₀; let p0 := (compilePureAuxExpr M pE).eval ρ₀
  let st0 := (compilePureAuxExpr M stE).eval ρ₀; let r0 := (compilePureAuxExpr M rE).eval ρ₀
  let ρe : Env (mapCtx M.fSort auxT (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool (.prod (FsAuthVpRawTy ℓ Pt) (.prod (FsAuthRecRawTy ℓ Pt) .bool))) :: Γ)) :=
    Env.cons (t := mapTy M.fSort (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool (.prod (FsAuthVpRawTy ℓ Pt) (.prod (FsAuthRecRawTy ℓ Pt) .bool))))) (s0, p0, st0, r0, false) ρ₀
  let compOut := (compilePureAuxExpr M (.ite (cSafeChE 3 (.fst .v0) (.fst (.snd .v0))) (cGsComp (.fst .v0))
    (cCompInsertE (cGsComp (.fst .v0)) (cRecPos (.fst (.snd (.snd (.snd .v0)))))) : Expr O₁ _ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))).eval ρe
  change FsAuthGsInv sIdxCap qep' (used + 1) (used + 1) maxAccCap
    (if p0 then (s0.1.1, st0) else (st0, s0.1.2), s0.2.1, s0.2.2.1, s0.2.2.2.1,
     (if p0 then (s0.2.2.2.2.1.1, r0.1.2.2) else (r0.1.2.2, s0.2.2.2.2.1.2)),
     s0.2.2.2.2.2.1, r0 :: s0.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.1, compOut, s0.2.2.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.2.2.2)
  exact ⟨(by cases p0; exact hst; exact hs.vpA.mono (Nat.le_succ _)),
    (by cases p0; exact hs.vpB.mono (Nat.le_succ _); exact hst),
    hs.ep_le,
    (by cases p0; exact ⟨hrec.2.1, hs.idx_le.2.trans (Nat.le_succ _)⟩; exact ⟨hs.idx_le.1.trans (Nat.le_succ _), hrec.2.1⟩),
    hs.tL_le, Nat.succ_le_succ hs.trans_len,
    (fun rec hmem => by
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hrec
      · obtain ⟨a1, a2, a3, a4⟩ := hs.trans_ok rec htl; exact ⟨a1, a2.trans (Nat.le_succ _), a3, a4⟩),
    hs.chall_len.trans (Nat.le_succ _), hs.maxAcc_le, hs.leaks_len, hs.corrs_len⟩

end PureAuxEngine

private abbrev FsSendVpTup7RawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (FsMultiHsRawTy ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool (.prod (FsAuthVpRawTy ℓ Pt)
    (.prod (.base .msg) (.prod (.opt (.prod (.base .msg) (.base .msg))) (.opt (.base .ccoins)))))))

/-- Step 2 (`vSendStep1C`) helper for `vSendC_tr_ok`. -/
private theorem vSendStep1C_tr_ok {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin) Wd)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    {stage la gMain par : Bool} {sIdx qep' qR B0 : ℕ} {tL : Option ℕ} (wf : FsAuthWordFit ℓ w n q qep' tL)
    {used : ℕ} (huLe : used + 1 ≤ q) {Γ : List (Ty (FsMultiSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
    let BcSend := max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh)
    let Broot := BcSend + (qb.qExtractPrf + qb.qRootExpand) +
      max (qb.qSamplePt + 6 + (qb.qExtractPrf + qb.qRootExpand)) ((q + 1) * qb.qPtEq + 6)
    let Bstart := 6 + Broot + (3 * BcSend + 28 * (q + 1) * qb.qPtEq)
    let tup7V := FsSendVpTup7RawTy ℓ Pt
    let step1OutT : Ty (FsMultiSig ℓ Pt) := .prod (.opt (FsAuthVpRawTy ℓ Pt)) (FsMultiHsRawTy ℓ Pt)
    let env1 := liftEnvFst (a := mapTy M.fSort tup7V) (rStTy := routerStTy ℓ Pt) envMap
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := tup7V :: Γ) (t := step1OutT) env1 (.snd (.var .zero))
      (fun ρ1 => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 1) (used + 1) used (envHd ρ1).1.1 ∧
        VpReachOK sIdxCap used (envHd ρ1).1.2.2.2.1)
      (vSendStep1C (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la)
        (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))
      (fun ρ1 vs1 =>
        (∀ s1v, vs1.1.1 = some s1v → VpReachOK sIdxCap (used + 1) s1v ∧ (∀ ss, s1v.2.2.1 = some (.inl ss) → ss.2 ≤ used)) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 2) (used + 2) used vs1.1.2 ∧ vs1.2 = (envHd ρ1).2)
      Bstart := by
  intro hw0 M mapSamp qImpl sIdxCap BcSend Broot Bstart tup7V step1OutT env1
  have hU1Fit : Fits w (used + 1) := fits_mono (huLe.trans (Nat.le_succ q)) wf.fitL
  have hU2Fit : Fits w (used + 2) := fits_mono (by omega : used + 2 ≤ q + 2) wf.fitL1
  have henv1 : ∀ ⦃u⦄ v, isWireOnly (env1 (u := u) v) = true := isWireOnly_liftEnvFst henv
  let Γ1 := tup7V :: Γ
  let tup5T : Ty (FsMultiSig ℓ Pt) :=
    .prod (FsMultiHsRawTy ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool (.prod (FsAuthVpRawTy ℓ Pt) (.opt (.base .ccoins)))))
  let Γ5 := tup5T :: Γ1; let env5 := liftEnvFst (a := mapTy M.fSort tup5T) (rStTy := routerStTy ℓ Pt) env1
  have henvS5 := isWireOnly_liftEnvFst (a := mapTy M.fSort tup5T) (rStTy := routerStTy ℓ Pt) henv1
  let startOutT : Ty (FsMultiSig ℓ Pt) :=
    .prod (.opt (.prod (.base .γ) (.prod (.base .t) (.prod (.base .sig) (.sum (.base .ss) .nat))))) (FsMultiHsRawTy ℓ Pt)
  have henvStart := isWireOnly_liftEnvFst (a := mapTy M.fSort startOutT) (rStTy := routerStTy ℓ Pt) henvS5
  have henvStartS := isWireOnly_liftEnv1
    (a := mapTy M.fSort (.prod (.base .γ) (.prod (.base .t) (.prod (.base .sig) (.sum (.base .ss) .nat))))) henvStart
  refine sBind (M := M) (Bc := 0) (Bk := Bstart)
    (Qc := fun (ρ1 : Env (.prod (mapTy M.fSort tup7V) (routerStTy ℓ Pt) :: Δ)) (v5 : (mapTy M.fSort tup5T).denote × (routerStTy ℓ Pt).denote) =>
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 1) (used + 1) used v5.1.1 ∧
      VpReachOK sIdxCap used v5.1.2.2.2.1 ∧ v5.2 = (envHd ρ1).2)
    (sRet (M := M) henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩) fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨_, _⟩; dsimp only [env1]; rw [evalEnvMap_liftEnvFst]
      simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]; exact ⟨hp1.1, hp1.2, rfl⟩)
    ?_ (Nat.zero_add _).le
  refine sIte (M := M) (Bc := Bstart) (Bd := 0) henvS5 rfl
    (fun ρ5 hp5 _ => by
      rcases ρ5 with _ | ⟨⟨t5, _⟩, _⟩; simp only [evalEnvMap_liftEnvFst]
      exact OuterDFEnginePureSOK.exprFitsW_sendsInE wf.fit2 trivial ⟨trivial, wf.fit1, fits_mono (Nat.succ_le_succ hp5.2.2.1.1) hU1Fit⟩)
    ?_
    (sRet (M := M) henvS5 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ5 ⟨⟨_, hp5⟩, _⟩ => by
      rcases ρ5 with _ | ⟨⟨t5, _⟩, _ | ⟨_, _⟩⟩; dsimp only [env5]; rw [evalEnvMap_liftEnvFst]
      simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]
      exact ⟨(fun _ h => by injection h with h; subst h; exact ⟨hp5.2.1.mono (Nat.le_succ _), hp5.2.1.2.1⟩),
        hp5.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp5.2.2⟩)
    (Nat.max_zero _).le
  have hCallStart := fsMultiBucketAuthStartSendC_ok (Ans := Ans) (Wd := Wd) hWin.1 hPt qb hWs
    stage la gMain par sIdx q qep' qR B0 tL wf.fitL wf.fitL1 (fits_mono (by omega) wf.fitQep2) wf.fit3
    (fun x hx => fits_mono (by omega) (wf.fitTL x hx)) wf.fitTH
    (sIdxCap := sIdxCap) (tblCap := used + 1) (sessCap := used + 1) (bkCap := used) le_rfl wf.fitSIdx hU2Fit
    (Γ := Γ5) env5 (.snd (.var .zero)) henvS5 rfl
    (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))
    (vpΓ (.fst (.snd (.snd (.snd .v0))))) (vpRoot (.fst (.snd (.snd (.snd .v0))))) (.snd (.snd (.snd (.snd .v0))))
    rfl rfl rfl rfl rfl rfl
    (P := fun ρ5 => (MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 1) (used + 1) used (envHd ρ5).1.1 ∧
      VpReachOK sIdxCap used (envHd ρ5).1.2.2.2.1 ∧ (envHd ρ5).2 = (envHd (envTl ρ5)).2))
    (fun ρ5 hp5 _ => by
      rcases ρ5 with _ | ⟨⟨t5, _⟩, _⟩; dsimp only [env5]; rw [evalEnvMap_liftEnvFst]
      exact ⟨trivial, trivial, ⟨trivial, wf.fit1, fits_mono (Nat.succ_le_succ hp5.2.1.1) hU1Fit⟩, trivial, trivial, trivial⟩)
    (fun ρ5 hp5 => by
      rcases ρ5 with _ | ⟨⟨t5, _⟩, _⟩; dsimp only [env5]; rw [evalEnvMap_liftEnvFst]
      simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]; exact hp5.1)
  refine sBind (M := M) (Bc := Bstart) (Bk := 0)
    (Qc := fun (ρ5 : Env (.prod (mapTy M.fSort tup5T) (routerStTy ℓ Pt) :: .prod (mapTy M.fSort tup7V) (routerStTy ℓ Pt) :: Δ))
        (v : (mapTy M.fSort startOutT).denote × (routerStTy ℓ Pt).denote) =>
      (∀ v1, v.1.1 = some v1 → (∀ ss, v1.2.2.2 = .inl ss → ss.2 = 0) ∧ (∀ sIdx', v1.2.2.2 = .inr sIdx' → sIdx' ≤ sIdxCap)) ∧
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 2) (used + 2) used v.1.2 ∧ v.2 = (envHd ρ5).2)
    (hCallStart.conseq (fun _ h => h.1.2) (fun ρ5 _ _ ⟨h1, h2, h3⟩ => by
      rcases ρ5 with _ | ⟨_, _⟩; simp only [Expr.eval, env_cons_get_zero] at h3; exact ⟨h1, h2, h3⟩) le_rfl)
    ?_ (Nat.add_zero _).le
  exact sCaseOpt (M := M) (Bn := 0) (Bs := 0) henvStart rfl (fun _ _ _ => trivial)
    (sRet (M := M) henvStart rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρS ⟨⟨⟨⟨_, hp5⟩, _⟩, _, hMb2, hrEq⟩, _⟩ => by
      rcases ρS with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; dsimp only [env5]; rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
      simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]; exact ⟨(fun _ h => nomatch h), hMb2, hrEq.trans hp5.2.2⟩)
    (sRet (M := M) henvStartS rfl rfl
      (fun ρSS ⟨⟨⟨⟨_, hp5⟩, _⟩, _⟩, _⟩ _ => by
        rcases ρSS with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
        exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, ⟨trivial, wf.fit1, fits_mono (Nat.succ_le_succ hp5.2.1.1) hU1Fit⟩⟩, trivial⟩)
      (fun ρSS ⟨⟨⟨⟨_, hp5⟩, _⟩, hOpt, hMb2, hrEq⟩, hSomeEq⟩ => by
        rcases ρSS with _ | ⟨⟨γ', T', σ', ssv⟩, _ | ⟨⟨stOpt, rS⟩, _ | ⟨⟨t5, _⟩, _ | ⟨_, _⟩⟩⟩⟩
        simp only [envTl_cons, envHd_cons] at hSomeEq; rw [evalEnvMap_liftEnvFst] at hSomeEq
        simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero] at hSomeEq
        have hs := hOpt _ hSomeEq; have hVp' := vpReachOK_step1 hp5.2.1 γ' T' σ' ssv hs
        dsimp only [env5, exprWk1, Expr.renameM]; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst, eval_pair_aux M, eval_some_aux M]
        dsimp only [vpMk, vpId, vpVR, vpTcurNat, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, mapVarAux]
        simp only [env_cons_get_zero, env_cons_get_succ]
        exact ⟨(fun _ h => by injection h with h; subst h; exact ⟨hVp', fun ss hs' => by injection hs' with hs'; rw [hs.1 ss hs']; exact Nat.zero_le _⟩),
          hMb2, hrEq.trans hp5.2.2⟩))
    le_rfl

/-- `SubstSrcOK` for `vSendC (hooksFSMultiBucketAuthC ...)` on `.tr` (`pairE = .none`). -/
theorem vSendC_tr_ok {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    (hAnsEq : Ans = fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (pos_of_ramWordWindow hWin) Wd)
    (pa : PrimAnsOk C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (pos_of_ramWordWindow hWin) Ans ((18 * ℓ + 2 ^ 14) / 9) ((18 * ℓ + 2 ^ 14) / 9))
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    {stage la gMain par : Bool} {sIdx qep' qR B0 : ℕ} {tL : Option ℕ}
    (wf : FsAuthWordFit ℓ w n q qep' tL)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf (pos_of_ramWordWindow hWin) Ans Wd stage la sIdx qR RInv QPre QPost qB)
    {used : ℕ} (huLe : used + 1 ≤ q) (h2qLt192 : 2 * q < 2 ^ 192)
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → QPre .cs u x)
    (hQPre_tr : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → x.2.1.1 < 2 ^ 192 →
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.2.1, x.2.2.2)).length ≤ sessSendMaxF8 ℓ →
      LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .tr x.2 → QPre .tr u x)
    (hQPost_tr : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) y1,
      QPost .tr u x y1 →
      (x.1 = sIdx ∧ fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .tr)) x.2 y1) ∨
      (x.1 ≠ sIdx ∧ LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .tr x.2 y1))
    {Γ : List (Ty (FsMultiSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄,
      Var (mapCtx
        (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort
        (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (hr : isWireOnly rExpr = true)
    (hE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsMultiHsRawTy ℓ Pt))
    (ctxE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthGsRawTy ℓ Pt))
    (pE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (sE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthVpRawTy ℓ Pt))
    (mE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (rE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .ccoins)))
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hmNo : noOpExpr mE = true) (hrENo : noOpExpr rE = true)
    {P : Env Δ → Prop}
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr M (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE (.pair
          (Expr.none (S := FsMultiSig ℓ Pt) (t := .prod (.base .msg) (.base .msg))) rE)))))))
        (evalEnvMap envMap ρ))
    (hPre : ∀ ρ, P ρ →
      let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
      let ρ₀ := evalEnvMap envMap ρ
      let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
      let h0 := (compilePureAuxExpr M hE).eval ρ₀
      let ctx0 := (compilePureAuxExpr M ctxE).eval ρ₀
      let s0 := (compilePureAuxExpr M sE).eval ρ₀
      let m0 := (compilePureAuxExpr M mE).eval ρ₀
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 1) (used + 1) used h0 ∧
      (∀ x, ctx0.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
      VpReachOK sIdxCap used s0 ∧
      m0.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧
      optBytesLen m0.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17 ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m0.1, m0.2)).length ≤ sessSendMaxF8 ℓ ∧
      Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) m0.1 ∧
      Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) m0.2 ∧
      (∃ u ≤ 2 * used, RInv u (rExpr.eval ρ))) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
    let BcSend := max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh)
    let Broot := BcSend + (qb.qExtractPrf + qb.qRootExpand) +
      max (qb.qSamplePt + 6 + (qb.qExtractPrf + qb.qRootExpand)) ((q + 1) * qb.qPtEq + 6)
    let Bstart := 6 + Broot + (3 * BcSend + 28 * (q + 1) * qb.qPtEq)
    let BfsSend := (2 * qb.qHmac1 + 20000) +
      (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
        (qb.qSigEncSlope * ((18 * ℓ + 2 ^ 14) / 9 + (4 * ℓ + 2 ^ 17) + (4 * ℓ + 2 ^ 17)) +
          qb.qSigEncBase) +
        1377 * (6 * (((18 * ℓ + 2 ^ 14) / 9) / 32)) + 260000)
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := Γ) envMap rExpr P
      (vSendC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) hE ctxE pE sE mE .none rE)
      (fun _ v =>
        (∀ res, v.1.1 = some res →
          VpReachOK sIdxCap (used + 1) res.1 ∧
          (BitCodec.encode res.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
          (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) res.2))).length ≤ 48 * ℓ + 2 ^ 26) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 2) (used + 2) (used + 1) v.1.2 ∧
        (∃ u' ≤ 2 * (used + 1), RInv u' v.2))
      (Bstart + max 65000 (max (2 * BfsSend) (qB .cs + qB .tr))) := by
  intro hw0 M mapSamp qImpl sIdxCap BcSend Broot Bstart BfsSend
  have hpow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hU1Fit : Fits w (used + 1) := fits_mono (huLe.trans (Nat.le_succ q)) wf.fitL
  let tup7V := FsSendVpTup7RawTy ℓ Pt
  let outVT : Ty (FsMultiSig ℓ Pt) := .prod (.opt (.prod (FsAuthVpRawTy ℓ Pt) (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))) (FsMultiHsRawTy ℓ Pt)
  let step1OutT : Ty (FsMultiSig ℓ Pt) := .prod (.opt (FsAuthVpRawTy ℓ Pt)) (FsMultiHsRawTy ℓ Pt)
  let fsSendOutT : Ty (FsMultiSig ℓ Pt) := .prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) (FsMultiHsRawTy ℓ Pt)
  have h7No : noOpExpr (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE (.pair (Expr.none (S := FsMultiSig ℓ Pt) (t := .prod (.base .msg) (.base .msg))) rE)))))) = true := by
    simp [noOpExpr, hhNo, hctxNo, hpNo, hsNo, hmNo, hrENo]
  let env1 := liftEnvFst (a := mapTy M.fSort tup7V) (rStTy := routerStTy ℓ Pt) envMap
  let env2 := liftEnvFst (a := mapTy M.fSort step1OutT) (rStTy := routerStTy ℓ Pt) env1
  let env2s := liftEnv1 (a := mapTy M.fSort (FsAuthVpRawTy ℓ Pt)) env2
  let env2SV := liftEnv1 (a := mapTy M.fSort (.sum (.base .ss) .nat)) env2s
  let envFsOut := liftEnvFst (a := mapTy M.fSort fsSendOutT) (rStTy := routerStTy ℓ Pt) env2SV
  have henv1 := isWireOnly_liftEnvFst (a := mapTy M.fSort tup7V) (rStTy := routerStTy ℓ Pt) henv
  have henv2 := isWireOnly_liftEnvFst (a := mapTy M.fSort step1OutT) (rStTy := routerStTy ℓ Pt) henv1
  have henv2s := isWireOnly_liftEnv1 (a := mapTy M.fSort (FsAuthVpRawTy ℓ Pt)) henv2
  have henv2sv := isWireOnly_liftEnv1 (a := mapTy M.fSort (.sum (.base .ss) .nat)) henv2s
  have henvFsOut := isWireOnly_liftEnvFst (a := mapTy M.fSort fsSendOutT) (rStTy := routerStTy ℓ Pt) henv2sv
  have henvFsOutS := isWireOnly_liftEnv1 (a := mapTy M.fSort (.prod (.sum (.base .ss) .nat) (.base .ct))) henvFsOut
  let P1 : Env [.prod (mapTy M.fSort tup7V) (routerStTy ℓ Pt)] → Prop := fun ρ1 =>
    let t7 := (envHd ρ1).1
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 1) (used + 1) used t7.1 ∧
    (∀ x, t7.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧ VpReachOK sIdxCap used t7.2.2.2.1 ∧
    t7.2.2.2.2.1.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen t7.2.2.2.2.1.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17 ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) t7.2.2.2.2.1.1, t7.2.2.2.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
    Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) t7.2.2.2.2.1.1 ∧
    Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) t7.2.2.2.2.1.2 ∧
    t7.2.2.2.2.2.1 = none ∧ (∃ u ≤ 2 * used, RInv u (envHd ρ1).2)
  refine sBind (M := M) (Bc := 0) (Bk := Bstart + max 65000 (max (2 * BfsSend) (qB .cs + qB .tr)))
    (Qc := fun _ v => P1 (.cons v .nil))
    (sRet (M := M) henv hr h7No hFit fun ρ hp => by
      have hp0 := hPre ρ hp; exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2.1, hp0.2.2.2.2.2.1,
        hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1, rfl, hp0.2.2.2.2.2.2.2.2⟩)
    ?_ (Nat.zero_add _).le
  refine sBind (M := M) (Bc := Bstart) (Bk := max 65000 (max (2 * BfsSend) (qB .cs + qB .tr)))
    (Qc := fun (ρ1 : Env (.prod (mapTy M.fSort tup7V) (routerStTy ℓ Pt) :: Δ))
      (vs1 : (mapTy M.fSort step1OutT).denote × (routerStTy ℓ Pt).denote) =>
      (∀ s1v, vs1.1.1 = some s1v → VpReachOK sIdxCap (used + 1) s1v ∧ (∀ ss, s1v.2.2.1 = some (.inl ss) → ss.2 ≤ used)) ∧
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 2) (used + 2) used vs1.1.2 ∧ vs1.2 = (envHd ρ1).2)
    ((vSendStep1C_tr_ok (Ans := Ans) (Wd := Wd) hWin hPt qb hWs
      (stage := stage) (la := la) (gMain := gMain) (par := par) (sIdx := sIdx) (qR := qR) (B0 := B0) wf huLe envMap henv).conseq
      (fun _ h => ⟨h.2.1, h.2.2.2.1⟩) (fun _ _ _ h => h) le_rfl)
    ?_ le_rfl
  refine sCaseOpt (M := M) (Bn := 0) (Bs := max 65000 (max (2 * BfsSend) (qB .cs + qB .tr))) henv2 rfl (fun _ _ _ => trivial)
    (sRet (M := M) henv2 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ2 ⟨⟨⟨_, hp1⟩, _, hMb2, hrEq⟩, _⟩ => by
      rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩; simp only [envHd_cons, envTl_cons] at hp1 hMb2 hrEq
      dsimp only [env2]; rw [evalEnvMap_liftEnvFst]; simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]
      obtain ⟨u, hu, hri⟩ := hp1.2.2.2.2.2.2.2.2.2
      exact ⟨(fun _ h => nomatch h), hMb2.mono le_rfl le_rfl (Nat.le_succ _), u, hu.trans (by omega), hrEq ▸ hri⟩)
    ?_ (Nat.zero_max _).le
  refine sCaseOpt (M := M) (Bn := 65000) (Bs := max (2 * BfsSend) (qB .cs + qB .tr)) henv2s rfl (fun _ _ _ => trivial) ?_ ?_ le_rfl
  · -- `vpVS s1 = none`: `defaultEExpr_ok` (65000 work)
    let Γ2S := FsAuthVpRawTy ℓ Pt :: step1OutT :: tup7V :: Γ
    let P0D : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ2S) → Prop := fun ρ₀ =>
      VpReachOK sIdxCap (used + 1) (envHd ρ₀) ∧ MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 2) (used + 2) used (envHd (envTl ρ₀)).2
    have hDefOp := (liftReE_pureAux_op (Ans := Ans) (Wd := Wd) (Γ := Γ2S) M CKAOp.defaultE (P := P0D)
      (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ e => e.1 = 0 ∧ e.2.1.1 = [])
      (sNoOp .unit rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (fun _ _ _ _ => trivial)
      (defaultEExpr_ok (A := Ans) hWin.1 qb _)).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, he⟩ => he) (Nat.zero_add _).le
    have hLeafD : SessOK w (aEnc ℓ Pt) Ans Wd P0D
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M (t := outVT)
          (.pair (.some (.pair .v0 (.pair (.pair (vpTcurNat .v0) (vpTcur .v0))
            (Expr.op (O := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.defaultE .unit)))) (.snd .v1))))
        (fun _ out => (∀ res, out.1 = some res → VpReachOK sIdxCap (used + 1) res.1 ∧
          (BitCodec.encode res.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
          (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) res.2))).length ≤ 48 * ℓ + 2 ^ 26) ∧
          MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 2) (used + 2) (used + 1) out.2) 65000 :=
      (liftReE_pair (liftReE_some (liftReE_pair
        (sNoOp (M := M) (A := Ans) (Wd := Wd) (Γ := Γ2S) .v0 rfl (P := P0D) (Q := fun ρ₀ s1v => s1v = envHd ρ₀) (fun _ _ _ => trivial) (fun ρ₀ _ _ => by rcases ρ₀ with _ | ⟨_, _⟩; rfl))
        (liftReE_pair
          (sNoOp (M := M) (A := Ans) (Wd := Wd) (Γ := Γ2S) (t := .prod .nat (.opt (.base .t))) (.pair (vpTcurNat .v0) (vpTcur .v0)) rfl
            (P := P0D) (Q := fun ρ₀ hdr => hdr.1 = (envHd ρ₀).2.2.2.2.2.2) (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ₀ _ _ => by rcases ρ₀ with _ | ⟨_, _⟩; rfl))
          hDefOp)))
        (sNoOp (M := M) (A := Ans) (Wd := Wd) (Γ := Γ2S) (.snd .v1) rfl (P := P0D)
          (Q := fun _ h => MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 2) (used + 2) (used + 1) h) (fun _ _ _ => trivial)
          (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp₀.2.mono le_rfl le_rfl (Nat.le_succ _)))).conseq
        (fun _ h => h)
        (fun ρ₀ _ hp₀ ⟨⟨_, ⟨hs1Eq, hhdrEq, hdef⟩, hSomeEq⟩, hh⟩ => by
          refine ⟨fun res hres => ?_, hh⟩; rw [hSomeEq] at hres; injection hres with hres
          have h1 := congrArg Prod.fst hres; have h21 := congrArg (fun x => x.2.1) hres; have h22 := congrArg (fun x => x.2.2) hres
          have hctB := encode_ct_bounds_of_local (hdr := res.2.1) (ct := res.2.2) hPt (by rw [← h21, hhdrEq]; exact lt_of_le_of_lt hp₀.1.1 (lt_of_lt_of_le hU1Fit hpow192))
            (by rw [← h22, hdef.1]; norm_num) (by rw [← h22, hdef.2]; simp)
          exact ⟨h1 ▸ hs1Eq ▸ hp₀.1, hctB.1, hctB.2⟩) (by omega)
    exact SubstSrcOK.ret_src henv2s rfl hLeafD
      (fun ρS ⟨⟨⟨⟨_, hp1⟩, hs1Opt, hMb2, _⟩, hs1Eq⟩, _⟩ => by
        rcases ρS with _ | ⟨s1v, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; simp only [envHd_cons, envTl_cons] at hs1Opt hMb2 hs1Eq
        rw [evalEnvMap_liftEnvFst] at hs1Eq; simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero] at hs1Eq
        exact ⟨(hs1Opt s1v hs1Eq).1, hMb2⟩)
      (fun ρS _ ⟨⟨⟨⟨_, hp1⟩, _, _, hrEq⟩, _⟩, _⟩ ⟨hOpt, hh⟩ => by
        rcases ρS with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; simp only [envHd_cons, envTl_cons] at hp1 hrEq
        obtain ⟨u, hu, hri⟩ := hp1.2.2.2.2.2.2.2.2.2; exact ⟨hOpt, hh, u, hu.trans (by omega), hrEq ▸ hri⟩)
  · -- `vpVS s1 = some v`: `fsMultiBucketAuthFsSendC_none_ok`
    let Γ2SV := .sum (.base .ss) .nat :: FsAuthVpRawTy ℓ Pt :: step1OutT :: tup7V :: Γ
    have hCallFsSend := fsMultiBucketAuthFsSendC_none_ok (la := la) hWin hℓ hPt hAnsEq qb pa hc
      (sIdxCap := sIdxCap) (tblCap := used + 2) (sessCap := used + 2) (used := used) (by omega) h2qLt192 hU1Fit wf.fitQep2
      hQPre_cs hQPre_tr hQPost_tr (Γ := Γ2SV) env2SV (exprWk1 (exprWk1 (.snd (.var .zero)))) henv2sv rfl
      (.snd .v2) (.fst (.snd .v3)) (.fst (.snd (.snd .v3))) (vpTcurNat .v1) .v0 (.pair (vpTcurNat .v1) (vpTcur .v1))
      (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3)))))) rfl rfl rfl rfl rfl rfl rfl
      (P := fun ρSV => P1 (.cons (envHd (envTl (envTl (envTl ρSV)))) .nil) ∧ VpReachOK sIdxCap (used + 1) (envHd (envTl ρSV)) ∧
        (∀ ss, (envHd (envTl ρSV)).2.2.1 = some (.inl ss) → ss.2 ≤ used) ∧ (envHd (envTl ρSV)).2.2.1 = some (envHd ρSV) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 2) (used + 2) used (envHd (envTl (envTl ρSV))).1.2 ∧
        (envHd (envTl (envTl ρSV))).2 = (envHd (envTl (envTl (envTl ρSV)))).2)
      (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial⟩)
      (fun ρSV ⟨hp1, hs1v, hssU, hvEq, hMb2, hrEq⟩ => by
        rcases ρSV with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; simp only [envHd_cons, envTl_cons] at hs1v hssU hvEq hMb2 hrEq hp1
        dsimp only [env2SV, env2s, env2, env1, exprWk1, Expr.renameM]
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
        simp only [vpTcurNat, vpTcur, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ]
        exact ⟨hp1.2.2.2.2.2.2.2.2.1, hMb2, hp1.2.1, fun ss hs => hssU ss (hs ▸ hvEq), fun sIdx' hs => hs1v.2.2.1 sIdx' (hs ▸ hvEq),
          fits_mono hs1v.1 hU1Fit, hp1.2.2.2.1, hp1.2.2.2.2.1, hp1.2.2.2.2.2.1, hp1.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.2.1, hrEq ▸ hp1.2.2.2.2.2.2.2.2.2⟩)
    refine sBind (M := M) (Bc := max (2 * BfsSend) (qB .cs + qB .tr)) (Bk := 0)
      (Qc := fun ρSV (v : (mapTy M.fSort fsSendOutT).denote × (routerStTy ℓ Pt).denote) =>
        let hdr0 := (compilePureAuxExpr M (.pair (vpTcurNat .v1) (vpTcur .v1) : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ2SV (.prod .nat (.opt (.base .t))))).eval (evalEnvMap env2SV ρSV)
        (∀ vpOut, v.1.1 = some vpOut → (∀ ss', vpOut.1 = .inl ss' → ss'.2 ≤ used + 1) ∧ (∀ sIdx', vpOut.1 = .inr sIdx' → sIdx' ≤ sIdxCap) ∧
          (BitCodec.encode vpOut.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧ (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr0, vpOut.2)))).length ≤ 48 * ℓ + 2 ^ 26) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 2) (used + 2) (used + 1) v.1.2 ∧ (∃ u' ≤ 2 * (used + 1), RInv u' v.2))
      (hCallFsSend.conseq (fun ρSV ⟨⟨⟨⟨_, hp1⟩, hs1Opt, hMb2, hrEq⟩, hs1Eq⟩, hvEq⟩ => by
        rcases ρSV with _ | ⟨_, _ | ⟨s1v, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; simp only [envHd_cons, envTl_cons] at hp1 hs1Opt hMb2 hrEq hs1Eq hvEq ⊢
        rw [evalEnvMap_liftEnvFst] at hs1Eq; rw [evalEnvMap_liftEnv1] at hvEq
        simp only [vpVS, compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero] at hs1Eq hvEq
        have hs1 := hs1Opt s1v hs1Eq; exact ⟨hp1, hs1.1, hs1.2, hvEq, hMb2, hrEq⟩) (fun _ _ _ h => h) le_rfl)
      ?_ (Nat.add_zero _).le
    exact sCaseOpt (M := M) (Bn := 0) (Bs := 0) henvFsOut rfl (fun _ _ _ => trivial)
      (sRet (M := M) henvFsOut rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρFO ⟨⟨_, _, hMb3, hR3⟩, _⟩ => by
        rcases ρFO with _ | ⟨⟨_, _⟩, _⟩; dsimp only [envFsOut]; rw [evalEnvMap_liftEnvFst]
        simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]; exact ⟨(fun _ h => nomatch h), hMb3, hR3⟩)
      (sRet (M := M) henvFsOutS rfl rfl
        (fun _ _ _ => ⟨⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩)
        (by
          intro ρFOS hpFOS
          rcases ρFOS with _ | ⟨⟨v', ct⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨s1v, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hs1Opt, _, _⟩, hs1Eq⟩, _⟩, hOpt, hMb3, hR3⟩, hSomeEq⟩ := hpFOS
          simp only [envTl_cons, envHd_cons] at hs1Opt hs1Eq hOpt hMb3 hR3 hSomeEq
          dsimp only [envFsOut, env2SV, env2s, env2, exprWk1, Expr.renameM] at hs1Eq hOpt hSomeEq ⊢
          rw [evalEnvMap_liftEnvFst] at hs1Eq hSomeEq; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1] at hOpt
          simp only [vpTcurNat, vpTcur, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, mapVarAux, env_cons_get_zero, env_cons_get_succ] at hs1Eq hOpt hSomeEq
          have hvct := hOpt (v', ct) hSomeEq; have hVpSet := vpReachOK_setVS (hs1Opt s1v hs1Eq).1 v' ⟨hvct.1, hvct.2.1⟩
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1,
            eval_pair_aux M, eval_some_aux M, eval_pair_aux M, eval_vpSetVS M, eval_pair_aux M]
          simp only [vpTcur, vpTcurNat, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ]
          exact ⟨(fun _ h => by injection h with h; subst h; exact ⟨hVpSet, hvct.2.2.1, hvct.2.2.2⟩), hMb3, hR3⟩))
      le_rfl

/-- `BcSend` sub-budget of `redFSAuthTrLocalB` at `fsQC` (`opCap`). -/
@[expose] def redFSAuthBcSend (w : ℕ) : ℕ :=
  let qPtBase := 3002 * 1024 + w + 13000
  let qPtDh := 3002 * 1024 + w + 112000
  max (qPtBase + 2 * qPtDh) (2 * qPtBase + qPtDh)

/-- `Broot` sub-budget of `redFSAuthTrLocalB` at `fsQC` (`opCap`). -/
@[expose] def redFSAuthBroot (w q : ℕ) : ℕ :=
  let qSamplePt := 149 * 1024 + w + 2000
  let qExtractPrf := 3002 * 1024 + w + 112000
  let qRootExpand := 3002 * 1024 + w + 38000
  let qPtEq := 3002 * 1024 + w + 162000
  redFSAuthBcSend w + (qExtractPrf + qRootExpand) +
    max (qSamplePt + 6 + (qExtractPrf + qRootExpand)) ((q + 1) * qPtEq + 6)

/-- `Bstart` sub-budget of `redFSAuthTrLocalB` at `fsQC` (`opCap`). -/
@[expose] def redFSAuthBstart (w q : ℕ) : ℕ :=
  6 + redFSAuthBroot w q + (3 * redFSAuthBcSend w + 28 * (q + 1) * (3002 * 1024 + w + 162000))

/-- `BfsSend` sub-budget of `redFSAuthTrLocalB` at `fsQC` (`opCap`). -/
@[expose] def redFSAuthBfsSend (ℓ w : ℕ) : ℕ :=
  let qPtEnc := 3002 * 1024 + w + 90000
  let qHmac1 := 3002 * 1024 + w + 40000
  let qDerive := 3002 * 1024 + w + 66000
  let qAesEnc := 776 * ℓ + 3002 * (18 * ℓ + 2 ^ 14) + w + 50000
  let qSigEncBase := 3002 * (18 * ℓ + 2 ^ 14) + w + 125000
  (2 * qHmac1 + 20000) +
    (qDerive + qAesEnc + max 160000 qPtEnc +
      (873 * ((18 * ℓ + 2 ^ 14) / 9 + (4 * ℓ + 2 ^ 17) + (4 * ℓ + 2 ^ 17)) + qSigEncBase) +
      1377 * (6 * (((18 * ℓ + 2 ^ 14) / 9) / 32)) + 260000)

/-- Exact local `.tr` budget at `fsQC` (`opCap`). -/
@[expose] def redFSAuthTrLocalB (ℓ w q : ℕ) : ℕ :=
  redFSAuthBstart w q + 65000 + 2 * redFSAuthBfsSend ℓ w


private abbrev TrPsRawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  @CryptoGames.CKA.ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev TrRSumRawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .sum (.sum (.sum (.sum
    (.opt (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))
    (.opt (.prod (.prod .nat (.opt (.base .t))) (.base .ct))))
    (.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))))
    (.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))))
    (.opt (TrPsRawT ℓ Pt))

private abbrev TrEsRawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  CryptoGames.SM.Engine.esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)

private abbrev TrRawHandleOutT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (TrRSumRawT ℓ Pt) (.prod (TrEsRawT ℓ Pt) (.opt .nat))

private abbrev TrQ0RawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))

private abbrev TrQ1RawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))

private abbrev TrQ2RawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct))

private abbrev TrQSumRawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .sum (.sum (.sum (.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)) (TrQ2RawT ℓ Pt)) (TrQ2RawT ℓ Pt)) .bool

private abbrev TrVSendOutT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (.opt (.prod (FsVpRaw ℓ Pt) (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))) (FsHsRaw ℓ Pt)

private abbrev TrVSendSomeT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (FsVpRaw ℓ Pt) (.prod (.prod .nat (.opt (.base .t))) (.base .ct))

private abbrev TrΓArm (ℓ : ℕ) (Pt : Type) : List (Ty (FsSig ℓ Pt)) :=
  [TrQ0RawT ℓ Pt, .sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt),
   .sum (.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)) (TrQ2RawT ℓ Pt),
   .sum (.sum (.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)) (TrQ2RawT ℓ Pt)) (TrQ2RawT ℓ Pt),
   .prod (TrEsRawT ℓ Pt) (.prod (.opt .nat) (TrQSumRawT ℓ Pt)),
   .prod (TrEsRawT ℓ Pt) (.opt .nat), TrQSumRawT ℓ Pt]

private abbrev TrEnvArm (ℓ : ℕ) (Pt : Type) (fSort : (FsSig ℓ Pt).Base → Ty (atomicSig ℓ Pt))
    (O₂ : Ops (atomicSig ℓ Pt)) :=
  liftEnv1 (a := mapTy fSort (TrQ0RawT ℓ Pt))
    (liftEnv1 (a := mapTy fSort (.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)))
      (liftEnv1 (a := mapTy fSort (.sum (.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)) (TrQ2RawT ℓ Pt)))
        (liftEnv1 (a := mapTy fSort (.sum (.sum (.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)) (TrQ2RawT ℓ Pt)) (TrQ2RawT ℓ Pt)))
          (liftEnvFst (a := mapTy fSort (.prod (TrEsRawT ℓ Pt) (.prod (.opt .nat) (TrQSumRawT ℓ Pt))))
            (rStTy := routerStTy ℓ Pt)
            (RedFSAuthReach.envTop3 (O := O₂)
              (a := mapTy fSort (.prod (TrEsRawT ℓ Pt) (.opt .nat)))
              (b := mapTy fSort (TrQSumRawT ℓ Pt))
              (d := .prod IdKey IdKey)
              (x := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey))
              (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))))))


private abbrev TrEnvTr0 (ℓ : ℕ) (Pt : Type) (fSort : (FsSig ℓ Pt).Base → Ty (atomicSig ℓ Pt)) (O₂ : Ops (atomicSig ℓ Pt)) :=
  liftEnvFst (a := mapTy fSort (TrQ0RawT ℓ Pt)) (rStTy := routerStTy ℓ Pt) (TrEnvArm ℓ Pt fSort O₂)
private abbrev TrEnvS1 (ℓ : ℕ) (Pt : Type) (fSort : (FsSig ℓ Pt).Base → Ty (atomicSig ℓ Pt)) (O₂ : Ops (atomicSig ℓ Pt)) :=
  liftEnv1 (a := mapTy fSort (FsAuthGsRawTy ℓ Pt)) (TrEnvTr0 ℓ Pt fSort O₂)
private abbrev TrEnvVS (ℓ : ℕ) (Pt : Type) (fSort : (FsSig ℓ Pt).Base → Ty (atomicSig ℓ Pt)) (O₂ : Ops (atomicSig ℓ Pt)) :=
  liftEnvFst (a := mapTy fSort (TrVSendOutT ℓ Pt)) (rStTy := routerStTy ℓ Pt) (TrEnvS1 ℓ Pt fSort O₂)
private abbrev TrEnvVSS (ℓ : ℕ) (Pt : Type) (fSort : (FsSig ℓ Pt).Base → Ty (atomicSig ℓ Pt)) (O₂ : Ops (atomicSig ℓ Pt)) :=
  liftEnv1 (a := mapTy fSort (TrVSendSomeT ℓ Pt)) (TrEnvVS ℓ Pt fSort O₂)
private abbrev TrΓTr0 (ℓ : ℕ) (Pt : Type) := TrQ0RawT ℓ Pt :: TrΓArm ℓ Pt
private abbrev TrΓS1 (ℓ : ℕ) (Pt : Type) := FsAuthGsRawTy ℓ Pt :: TrΓTr0 ℓ Pt
private abbrev TrΓVS (ℓ : ℕ) (Pt : Type) := TrVSendOutT ℓ Pt :: TrΓS1 ℓ Pt
private abbrev TrΓVSS (ℓ : ℕ) (Pt : Type) := TrVSendSomeT ℓ Pt :: TrΓVS ℓ Pt

private abbrev TrΔArm (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  [mapTy (fSortCKA ℓ Pt) (TrQ0RawT ℓ Pt),
   mapTy (fSortCKA ℓ Pt) ((TrQ0RawT ℓ Pt).sum (TrQ1RawT ℓ Pt)),
   mapTy (fSortCKA ℓ Pt) (((TrQ0RawT ℓ Pt).sum (TrQ1RawT ℓ Pt)).sum (TrQ2RawT ℓ Pt)),
   mapTy (fSortCKA ℓ Pt) ((((TrQ0RawT ℓ Pt).sum (TrQ1RawT ℓ Pt)).sum (TrQ2RawT ℓ Pt)).sum (TrQ2RawT ℓ Pt)),
   .prod (mapTy (fSortCKA ℓ Pt) ((TrEsRawT ℓ Pt).prod (Ty.nat.opt.prod (TrQSumRawT ℓ Pt)))) (routerStTy ℓ Pt),
   .prod (mapTy (fSortCKA ℓ Pt) (.prod (TrEsRawT ℓ Pt) (.opt .nat))) (routerStTy ℓ Pt),
   .prod (mapTy (fSortCKA ℓ Pt) (TrQSumRawT ℓ Pt)) (routerStTy ℓ Pt),
   .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
   .prod (.prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (routerStTy ℓ Pt),
   (fig8SmCodec ℓ Pt).Q]

private abbrev TrPTr0 {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (gMain la par : Bool) (tL : Option ℕ) (idOf : Party → IdentityKey) (k : ℕ)
    (xTr : Bool × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) × Option (BitVec 256)) :
    Env (.prod (mapTy (fSortCKA ℓ Pt) (TrQ0RawT ℓ Pt)) (routerStTy ℓ Pt) :: TrΔArm ℓ Pt) → Prop := fun ρT =>
  let ρ1 := envTl (envTl (envTl (envTl (envTl ρT))))
  FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
    ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), (idOf .A, idOf .B)), (envHd ρ1).2) ∧
  (envHd ρT).1 = xTr ∧ (envHd ρT).2 = (envHd ρ1).2

private abbrev TrPS1 {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (gMain la par : Bool) (tL : Option ℕ) (idOf : Party → IdentityKey) (k : ℕ)
    (xTr : Bool × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) × Option (BitVec 256)) :
    Env (mapTy (fSortCKA ℓ Pt) (FsAuthGsRawTy ℓ Pt) ::
      .prod (mapTy (fSortCKA ℓ Pt) (TrQ0RawT ℓ Pt)) (routerStTy ℓ Pt) :: TrΔArm ℓ Pt) → Prop := fun ρS1 =>
  let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
  let maxAccCap := max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
  let used := q - (k + 1)
  TrPTr0 (w := w) (q := q) (qep' := qep') gMain la par tL idOf k xTr (envTl ρS1) ∧
  FsAuthGsInv sIdxCap qep' used (used + 1) maxAccCap (envHd ρS1) ∧
  (if (envHd (envTl ρS1)).1.1 then (envHd ρS1).2.2.2.1.2 else (envHd ρS1).2.2.2.1.1) ≤ qep' + 2

private abbrev TrPVS {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (gMain la par : Bool) (tL : Option ℕ) (idOf : Party → IdentityKey)
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (k : ℕ)
    (xTr : Bool × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) × Option (BitVec 256)) :
    Env (.prod (mapTy (fSortCKA ℓ Pt) (TrVSendOutT ℓ Pt)) (routerStTy ℓ Pt) ::
      mapTy (fSortCKA ℓ Pt) (FsAuthGsRawTy ℓ Pt) ::
      .prod (mapTy (fSortCKA ℓ Pt) (TrQ0RawT ℓ Pt)) (routerStTy ℓ Pt) :: TrΔArm ℓ Pt) → Prop := fun ρVS =>
  let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
  let used := q - (k + 1)
  TrPS1 (w := w) (q := q) (qep' := qep') gMain la par tL idOf k xTr (envTl ρVS) ∧
  (∀ res, (envHd ρVS).1.1 = some res →
    VpReachOK sIdxCap (used + 1) res.1 ∧
    (BitCodec.encode res.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
    (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) res.2))).length ≤ 48 * ℓ + 2 ^ 26) ∧
  MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 2) (used + 2) (used + 1) (envHd ρVS).1.2 ∧
  (∃ u' ≤ 2 * (used + 1), RInv u' (envHd ρVS).2)

private abbrev TrQrawTr {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (sIdxCap maxAccCap k : ℕ) (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ)
    (rOpt : Option (BitVec 256))
    (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (FsAuthStTy ℓ Pt)) (routerStTy ℓ Pt)).denote) : Prop :=
  FsAuthGsInv sIdxCap qep' (q - k) (q - k) maxAccCap v.1.2.1.1 ∧
  MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (q - k + 1) (q - k + 1) (q - k) v.1.2.1.2.1 ∧
  (∃ u' ≤ 2 * (q - k), RouterStInv (fsAuthCapK ℓ) u' (maxWNat w) v.2) ∧
  SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
    (.inl (.inl (.inl (.inl (p, (pub, m), rOpt))))) v.1.1

private theorem isWireOnly_TrEnvArm {ℓ : ℕ} {Pt : Type}
    {fSort : (FsSig ℓ Pt).Base → Ty (atomicSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} :
    ∀ ⦃u⦄ (v : Var (mapCtx fSort (.prod IdKey IdKey) (TrΓArm ℓ Pt)) u),
      isWireOnly (TrEnvArm ℓ Pt fSort O₂ v) = true :=
  isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1
    (isWireOnly_liftEnvFst (RedFSAuthReach.isWireOnly_envTop3 (O := O₂))))))

private theorem max_tr_branch_le (a b c d : ℕ) : (a + max b (max c d)) + max 0 0 ≤ d + (a + b + c) := by omega

private abbrev TrRecordSomeExpr {ℓ : ℕ} {Pt : Type} {O₁ : Ops (FsMultiSig ℓ Pt)} (q : ℕ) :
    Expr O₁ (TrΓVSS ℓ Pt) (TrRawHandleOutT ℓ Pt) :=
  let v8 := Expr.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  let recE := Expr.pair (.pair (.fst .v3) (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
    (.pair (.fst (.snd .v3)) (.snd .v0))
  .pair (.inl (.inl (.inl (.inl (.some (.snd .v0)))))) (.pair (esMk (cRecordE (q + 1) 3 .v2 (.fst .v3) (.fst .v0) recE (.bool false)) (.snd .v1) (esAbort (.fst v8))) (.fst (.snd v8)))

private theorem redFSAuth_tr_recordSome_fits {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {O₁ : Ops (FsMultiSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsMultiSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {opM : (o : O₁.Op) → Expr O₂ [mapTy (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (O₁.cod o))}
    {smpM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {qryM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    {idOf : Party → IdentityKey} {gMain la par : Bool} {qep' : ℕ} {tL : Option ℕ}
    (wf : FsAuthWordFit ℓ w n q qep' tL) {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {k : ℕ} (hk : k < q) (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (rOpt : Option (BitVec 256)) :
    let M := mkFsPureAux opM smpM qryM
    let xTr := (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt))
    ∀ ρVSS, (TrPVS (w := w) (q := q) (qep' := qep') gMain la par tL idOf RInv k xTr (envTl ρVSS) ∧
        (compilePureAuxExpr M (.fst .v0 : Expr O₁ (TrΓVS ℓ Pt) (.opt (TrVSendSomeT ℓ Pt)))).eval (evalEnvMap (TrEnvVS ℓ Pt M.fSort O₂) (envTl ρVSS)) = some (envHd ρVSS)) →
      EnvFitsW w (aEnc ℓ Pt) ρVSS →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M (TrRecordSomeExpr (O₁ := O₁) q)) (evalEnvMap (TrEnvVSS ℓ Pt M.fSort O₂) ρVSS) := by
  intro M xTr ρVSS hpVSS _
  have hU1Fit : Fits w (q - (k + 1) + 1) := fits_mono (by omega : q - (k + 1) + 1 ≤ q + 1) wf.fitL
  rcases ρVSS with _ | ⟨⟨st', ct⟩, _ | ⟨⟨vs0, rV⟩, _ | ⟨s1v, _ | ⟨⟨x0, rT⟩, _ | ⟨x5, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨⟨⟨⟨_, _, _⟩, hs1Inv, _⟩, _, _, _⟩, _⟩ := hpVSS
  simp only [envTl_cons, envHd_cons] at hs1Inv
  dsimp only [TrEnvVSS, TrEnvVS, TrEnvS1, TrEnvTr0, TrEnvArm]
  rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst,
    evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
  have hIdxP : (if x0.1 then s1v.2.2.2.2.1.2 else s1v.2.2.2.2.1.1) ≤ q - (k + 1) := by cases x0.1; exact hs1Inv.idx_le.1; exact hs1Inv.idx_le.2
  exact ⟨trivial, ⟨cRecordE_fsAuth_fits (q := q) (Γ := TrΓVSS ℓ Pt) (opM := opM) (smpM := smpM) (qryM := qryM)
    wf.fitQep2 hU1Fit .v2 (.fst .v3) (.fst .v0)
    (.pair (.pair (.fst .v3) (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1)))) (.pair (.fst (.snd .v3)) (.snd .v0)))
    (.cons (st', ct) (.cons vs0 (.cons s1v (.cons x0 (.cons x5 (.cons x4 (.cons x3 (.cons x2 (.cons (es0, win0, q0)
      (evalEnvMap (RedFSAuthReach.envTop3 (O := O₂) (a := mapTy M.fSort (.prod (TrEsRawT ℓ Pt) (.opt .nat))) (b := mapTy M.fSort (TrQSumRawT ℓ Pt))
        (d := .prod IdKey IdKey) (x := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)) tail))))))))))
    trivial trivial trivial ⟨⟨trivial, OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial,
      ⟨OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial, wf.fit1, fits_mono (Nat.succ_le_succ hIdxP) hU1Fit⟩⟩, trivial, trivial⟩ hs1Inv,
    trivial, trivial⟩, trivial⟩

private theorem redFSAuth_tr_recordSome_post {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {O₁ : Ops (FsMultiSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsMultiSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {opM : (o : O₁.Op) → Expr O₂ [mapTy (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (O₁.cod o))}
    {smpM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {qryM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    {idOf : Party → IdentityKey} {gMain la par : Bool} {qep' : ℕ} {tL : Option ℕ}
    (wf : FsAuthWordFit ℓ w n q qep' tL) {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hRInv_to : ∀ u ≤ 2 * q, ∀ r, RInv u r → RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r)
    {k : ℕ} (hk : k < q) (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (rOpt : Option (BitVec 256))
    (hQin : fig8QinOf Pt ℓ w n (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) :
    let M := mkFsPureAux opM smpM qryM
    let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
    let maxAccCap := max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
    let xTr := (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt))
    ∀ (ρVSS : Env (mapTy M.fSort (TrVSendSomeT ℓ Pt) :: .prod (mapTy M.fSort (TrVSendOutT ℓ Pt)) (routerStTy ℓ Pt) ::
        mapTy M.fSort (FsAuthGsRawTy ℓ Pt) :: .prod (mapTy M.fSort (TrQ0RawT ℓ Pt)) (routerStTy ℓ Pt) :: TrΔArm ℓ Pt)),
      (TrPVS (w := w) (q := q) (qep' := qep') gMain la par tL idOf RInv k xTr (envTl ρVSS) ∧
        (compilePureAuxExpr M (.fst .v0 : Expr O₁ (TrΓVS ℓ Pt) (.opt (TrVSendSomeT ℓ Pt)))).eval (evalEnvMap (TrEnvVS ℓ Pt M.fSort O₂) (envTl ρVSS)) = some (envHd ρVSS)) →
      TrQrawTr (w := w) (n := n) (q := q) (qep' := qep') sIdxCap maxAccCap k p pub m rOpt
        ((compilePureAuxExpr M (TrRecordSomeExpr (O₁ := O₁) q)).eval (evalEnvMap (TrEnvVSS ℓ Pt M.fSort O₂) ρVSS),
         (exprWk1 (.snd (.var .zero)) : Expr O₂ _ (routerStTy ℓ Pt)).eval ρVSS) := by
  intro M sIdxCap maxAccCap xTr ρVSS hpVSS
  have hUnp := RedFSAuthReach.fig8Qin_tr_unpack wf.fitCapK p pub m rOpt hQin
  have huEq : q - k = q - (k + 1) + 1 := by omega
  rcases ρVSS with _ | ⟨⟨st', ct⟩, _ | ⟨⟨vs0, rV⟩, _ | ⟨s1v, _ | ⟨⟨x0, rT⟩, _ | ⟨x5, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨⟨⟨⟨_, hxEq, _⟩, hs1Inv, hepLe⟩, hOpt, hMb3, ⟨u', hu', hri'⟩⟩, hSomeEq⟩ := hpVSS
  simp only [envTl_cons, envHd_cons] at hxEq hepLe hSomeEq hs1Inv hOpt hMb3 hri'
  dsimp only [TrEnvVS] at hSomeEq; rw [evalEnvMap_liftEnvFst] at hSomeEq
  simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero] at hSomeEq
  obtain ⟨hst', hct25, hct26⟩ := hOpt (st', ct) hSomeEq
  dsimp only [TrEnvVSS, TrEnvVS, TrEnvS1, TrEnvTr0, TrEnvArm, exprWk1, Expr.renameM]
  rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst,
    evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
  have hIdxP : (if x0.1 then s1v.2.2.2.2.1.2 else s1v.2.2.2.2.1.1) ≤ q - (k + 1) := by cases x0.1; exact hs1Inv.idx_le.1; exact hs1Inv.idx_le.2
  have hmEq : x0.2.1 = (lpubV (ℓ := ℓ) (Pt := Pt) pub, m) := congrArg (Prod.fst ∘ Prod.snd) hxEq
  have hGs' := cRecordE_fsAuth_inv (q := q) (Γ := TrΓVSS ℓ Pt) (opM := opM) (smpM := smpM) (qryM := qryM)
    .v2 (.fst .v3) (.fst .v0)
    (.pair (.pair (.fst .v3) (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1)))) (.pair (.fst (.snd .v3)) (.snd .v0)))
    (.cons (st', ct) (.cons vs0 (.cons s1v (.cons x0 (.cons x5 (.cons x4 (.cons x3 (.cons x2 (.cons (es0, win0, q0)
      (evalEnvMap (RedFSAuthReach.envTop3 (O := O₂) (a := mapTy M.fSort (.prod (TrEsRawT ℓ Pt) (.opt .nat))) (b := mapTy M.fSort (TrQSumRawT ℓ Pt))
        (d := .prod IdKey IdKey) (x := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)) tail))))))))))
    hs1Inv hst' ⟨hepLe, Nat.succ_le_succ hIdxP, by change (BitCodec.encode (lpubOfV x0.2.1.1, x0.2.1.2)).length ≤ sessSendMaxF8 ℓ; rw [hmEq, lpubOfV_lpubV]; exact hUnp.1, hct25⟩
  rw [eval_pair_aux M]; dsimp only [esMk, esAbort, compilePureAuxExpr, Expr.eval]
  simp only [Expr.v0, Expr.v1, mapVarAux, env_cons_get_zero, env_cons_get_succ]
  exact ⟨huEq ▸ hGs', huEq ▸ hMb3, ⟨u', huEq ▸ hu', hRInv_to u' (hu'.trans (by omega)) rV hri'⟩, fun _ hcOut => by cases hcOut; exact hct26⟩

/-- `caseOpt` continuation after `vSendC` (`none` abort + `some` `cRecordE`) in the `.tr` arm. -/
private theorem redFSAuth_tr_record_ok {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey}
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {stage la gMain par : Bool} {sIdx qep' qR B0 : ℕ} {tL : Option ℕ} (wf : FsAuthWordFit ℓ w n q qep' tL)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hRInv_to : ∀ u ≤ 2 * q, ∀ r, RInv u r → RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r)
    {k : ℕ} (hk : k < q) (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (rOpt : Option (BitVec 256))
    (hQin : fig8QinOf Pt ℓ w n (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
    let maxAccCap := max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
    let xTr := (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := TrΓVS ℓ Pt) (t := TrRawHandleOutT ℓ Pt) (TrEnvVS ℓ Pt M.fSort (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (.snd (.var .zero))
      (TrPVS (w := w) (q := q) (qep' := qep') gMain la par tL idOf RInv k xTr)
      (.caseOpt (.fst .v0)
        (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (.pair (esMk (esG (.fst .v7)) (.snd .v0) (.bool true)) (.fst (.snd .v7)))))
        (.ret (TrRecordSomeExpr q)))
      (fun _ v => TrQrawTr (w := w) (n := n) (q := q) (qep' := qep') sIdxCap maxAccCap k p pub m rOpt v) 0 := by
  intro hw0 M sIdxCap maxAccCap xTr
  have huEq : q - k = q - (k + 1) + 1 := by omega
  have henvVS := isWireOnly_liftEnvFst (a := mapTy M.fSort (TrVSendOutT ℓ Pt)) (rStTy := routerStTy ℓ Pt)
    (isWireOnly_liftEnv1 (a := mapTy M.fSort (FsAuthGsRawTy ℓ Pt))
      (isWireOnly_liftEnvFst (a := mapTy M.fSort (TrQ0RawT ℓ Pt)) (rStTy := routerStTy ℓ Pt)
        (isWireOnly_TrEnvArm (fSort := M.fSort) (O₂ := atomicFig8Ops ℓ Pt C Dh encPt encT lam))))
  refine sCaseOpt (Bn := 0) (Bs := 0) henvVS rfl (fun _ _ _ => trivial) ?_ ?_
  · exact sRet henvVS rfl rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩) fun ρVS hpVS => by
      rcases ρVS with _ | ⟨⟨vs0, rV⟩, _ | ⟨s1v, _ | ⟨⟨x0, rT⟩, _ | ⟨x5, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩⟩⟩⟩⟩
      obtain ⟨⟨⟨⟨hReach, _, _⟩, _, _⟩, _, hMb3, ⟨u', hu', hri'⟩⟩, _⟩ := hpVS
      dsimp only [TrEnvVS, TrEnvS1, TrEnvTr0, TrEnvArm]
      rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1,
        evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      simp only [esMk, esG, compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]
      exact ⟨(hReach.mono_le (Nat.le_succ k)).toInv.1, huEq ▸ hMb3,
        ⟨u', huEq ▸ hu', hRInv_to u' (hu'.trans (by omega)) rV hri'⟩, fun _ h => nomatch h⟩
  · exact sRet (isWireOnly_liftEnv1 (a := mapTy M.fSort (TrVSendSomeT ℓ Pt)) henvVS) rfl rfl
      (redFSAuth_tr_recordSome_fits (opM := M.opMacro) (smpM := M.sampMacro) (qryM := M.queryMacro) wf (RInv := RInv) hk p pub m rOpt)
      (redFSAuth_tr_recordSome_post (opM := M.opMacro) (smpM := M.sampMacro) (qryM := M.queryMacro) wf hRInv_to hk p pub m rOpt hQin)

private theorem redFSAuth_tr_epInv_step {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {O₁ : Ops (FsMultiSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsMultiSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {opM : (o : O₁.Op) → Expr O₂ [mapTy (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (O₁.cod o))}
    {smpM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {qryM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    {idOf : Party → IdentityKey} {gMain la par : Bool} {qep' k : ℕ} {tL : Option ℕ}
    (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (rOpt : Option (BitVec 256)) :
    let M := mkFsPureAux opM smpM qryM
    let xTr := (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt))
    ∀ ρS1, ((TrPTr0 (w := w) (q := q) (qep' := qep') gMain la par tL idOf k xTr (envTl ρS1) ∧
          (compilePureAuxExpr M (orE (esAbort (.fst .v5)) (cGsWin (esG (.fst .v5))) : Expr O₁ (TrΓTr0 ℓ Pt) .bool)).eval (evalEnvMap (TrEnvTr0 ℓ Pt M.fSort O₂) (envTl ρS1)) = false) ∧
        (compilePureAuxExpr M (cEpMgmtE 3 qep' (esG (.fst .v5)) (.fst .v0) (isSomeE (.snd (.snd .v0))) : Expr O₁ (TrΓTr0 ℓ Pt) (.opt (FsAuthGsRawTy ℓ Pt)))).eval (evalEnvMap (TrEnvTr0 ℓ Pt M.fSort O₂) (envTl ρS1)) = some (envHd ρS1)) →
      TrPS1 (w := w) (q := q) (qep' := qep') gMain la par tL idOf k xTr ρS1 := by
  intro M xTr ρS1 hpS1
  rcases ρS1 with _ | ⟨s1v, _ | ⟨⟨x0, rT⟩, _ | ⟨x5, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨⟨hP0, _⟩, hs1Eq⟩ := hpS1
  simp only [envTl_cons, envHd_cons] at hs1Eq
  dsimp only [TrEnvTr0, TrEnvArm] at hs1Eq
  rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hs1Eq
  dsimp only [Prod.fst] at hs1Eq
  have hEp := cEpMgmtE_fsAuth_inv (qep' := qep') (Γ := TrΓTr0 ℓ Pt) (opM := opM) (smpM := smpM) (qryM := qryM)
    (esG (.fst .v5)) (.fst .v0) (isSomeE (.snd (.snd .v0)))
    (.cons x0 (.cons x5 (.cons x4 (.cons x3 (.cons x2 (.cons (es0, win0, q0)
      (evalEnvMap (RedFSAuthReach.envTop3 (O := O₂) (a := mapTy M.fSort (.prod (TrEsRawT ℓ Pt) (.opt .nat))) (b := mapTy M.fSort (TrQSumRawT ℓ Pt))
        (d := .prod IdKey IdKey) (x := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)) tail)))))))
    hP0.1.toInv.1 hs1Eq
  exact ⟨hP0, hEp.1, hEp.2⟩

private theorem redFSAuth_tr_vSendPre_step {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {O₁ : Ops (FsMultiSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsMultiSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {opM : (o : O₁.Op) → Expr O₂ [mapTy (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (O₁.cod o))}
    {smpM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {qryM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    {idOf : Party → IdentityKey} {gMain la par : Bool} {qep' : ℕ} {tL : Option ℕ}
    (wf : FsAuthWordFit ℓ w n q qep' tL) {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hRInv_of : ∀ u ≤ 2 * q, ∀ r, RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r → RInv u r)
    {k : ℕ} (hk : k < q) (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (rOpt : Option (BitVec 256))
    (hQin : fig8QinOf Pt ℓ w n (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) :
    let M := mkFsPureAux opM smpM qryM
    let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
    let used := q - (k + 1)
    let xTr := (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt))
    ∀ (ρS1 : Env (mapTy M.fSort (FsAuthGsRawTy ℓ Pt) :: .prod (mapTy M.fSort (TrQ0RawT ℓ Pt)) (routerStTy ℓ Pt) :: TrΔArm ℓ Pt)),
      TrPS1 (w := w) (q := q) (qep' := qep') gMain la par tL idOf k xTr ρS1 →
      let ρ₀ := evalEnvMap (TrEnvS1 ℓ Pt M.fSort O₂) ρS1
      let h0 := (compilePureAuxExpr M (esH (.fst .v6) : Expr O₁ (TrΓS1 ℓ Pt) _)).eval ρ₀
      let ctx0 := (compilePureAuxExpr M (.v0 : Expr O₁ (TrΓS1 ℓ Pt) _)).eval ρ₀
      let s0 := (compilePureAuxExpr M (pGet (cGsSt .v0) (.fst .v1) : Expr O₁ (TrΓS1 ℓ Pt) _)).eval ρ₀
      let m0 := (compilePureAuxExpr M (.fst (.snd .v1) : Expr O₁ (TrΓS1 ℓ Pt) _)).eval ρ₀
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 1) (used + 1) used h0 ∧
      (∀ x, ctx0.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧ VpReachOK sIdxCap used s0 ∧
      m0.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen m0.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17 ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m0.1, m0.2)).length ≤ sessSendMaxF8 ℓ ∧
      Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) m0.1 ∧
      Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) m0.2 ∧
      (∃ u ≤ 2 * used, RInv u ((exprWk1 (.snd (.var .zero)) : Expr O₂ _ (routerStTy ℓ Pt)).eval ρS1)) := by
  intro M sIdxCap used xTr ρS1 hpS1
  have hUnp := RedFSAuthReach.fig8Qin_tr_unpack wf.fitCapK p pub m rOpt hQin
  rcases ρS1 with _ | ⟨s1v, _ | ⟨⟨x0, rT⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨⟨hReach, hxEq, hrEq⟩, hs1Inv, _⟩ := hpS1
  simp only [envHd_cons, envTl_cons] at hxEq hrEq hs1Inv; subst hrEq
  dsimp only [TrEnvS1, TrEnvTr0, TrEnvArm, exprWk1, Expr.renameM]
  rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1,
    evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
  simp only [esH, cGsSt, pGet, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v6, mapVarAux, env_cons_get_zero, env_cons_get_succ]
  have hInv0 := hReach.toInv; obtain ⟨u, hu, hri0⟩ := hInv0.2.2
  have hmEq : x0.2.1 = (lpubV (ℓ := ℓ) (Pt := Pt) pub, m) := congrArg (Prod.fst ∘ Prod.snd) hxEq
  rw [hmEq]
  exact ⟨hInv0.2.1, hs1Inv.tL_le, by cases x0.1; exact hs1Inv.vpA; exact hs1Inv.vpB,
    hUnp.2.1, hUnp.2.2.1, by rw [lpubOfV_lpubV]; exact hUnp.1, hUnp.2.2.2.1, hUnp.2.2.2.2,
    u, hu, hRInv_of u (hu.trans (by omega)) rT hri0⟩

/-- Full `cTr` body `SubstSrcOK` under `TrQrawTr` with abstract `{Ans} {Wd}`. -/
private theorem redFSAuth_tr_body_ok {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey}
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    (hAnsEq : Ans = fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin) Wd)
    (pa : PrimAnsOk C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin) Ans ((18 * ℓ + 2 ^ 14) / 9) ((18 * ℓ + 2 ^ 14) / 9))
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    {stage la gMain par : Bool} {sIdx qep' qR B0 : ℕ} {tL : Option ℕ}
    (wf : FsAuthWordFit ℓ w n q qep' tL) (h2qLt192 : 2 * q < 2 ^ 192)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf (pos_of_ramWordWindow hWin) Ans Wd stage la sIdx qR RInv QPre QPost qB)
    (hRInv_of : ∀ u ≤ 2 * q, ∀ r, RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r → RInv u r)
    (hRInv_to : ∀ u ≤ 2 * q, ∀ r, RInv u r → RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r)
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit, x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → QPre .cs u x)
    (hQPre_tr : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → x.2.1.1 < 2 ^ 192 →
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.2.1, x.2.2.2)).length ≤ sessSendMaxF8 ℓ →
      LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .tr x.2 → QPre .tr u x)
    (hQPost_tr : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) y1, QPost .tr u x y1 →
      (x.1 = sIdx ∧ fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .tr)) x.2 y1) ∨
      (x.1 ≠ sIdx ∧ LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .tr x.2 y1))
    {xS : ℕ}
    (hxSTr :
      let BcSend := max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh)
      let Broot := BcSend + (qb.qExtractPrf + qb.qRootExpand) + max (qb.qSamplePt + 6 + (qb.qExtractPrf + qb.qRootExpand)) ((q + 1) * qb.qPtEq + 6)
      let Bstart := 6 + Broot + (3 * BcSend + 28 * (q + 1) * qb.qPtEq)
      let BfsSend := (2 * qb.qHmac1 + 20000) + (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
        (qb.qSigEncSlope * ((18 * ℓ + 2 ^ 14) / 9 + (4 * ℓ + 2 ^ 17) + (4 * ℓ + 2 ^ 17)) + qb.qSigEncBase) +
        1377 * (6 * (((18 * ℓ + 2 ^ 14) / 9) / 32)) + 260000)
      qB .cs + qB .tr + (Bstart + 65000 + 2 * BfsSend) ≤ xS)
    {k : ℕ} (hk : k < q) (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (rOpt : Option (BitVec 256))
    (hQin : fig8QinOf Pt ℓ w n (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
    let maxAccCap := max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
    let xTr := (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := TrΓArm ℓ Pt) (t := TrRawHandleOutT ℓ Pt)
      (TrEnvArm ℓ Pt (fSortCKA ℓ Pt) (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (exprWk1 (exprWk1 (exprWk1 (exprWk1 (.snd (.var .zero))))))
      (fun ρ5 =>
        let ρ1 := envTl (envTl (envTl (envTl ρ5)))
        FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
          ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), (idOf .A, idOf .B)), (envHd ρ1).2) ∧
        envHd ρ5 = xTr ∧ (envHd (envTl (envTl (envTl ρ1)))).1 = (idOf .A, idOf .B))
      (.bind (.ret .v0)
        (.ite (orE (esAbort (.fst .v5)) (cGsWin (esG (.fst .v5))))
          (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (.pair (.fst .v5) (.fst (.snd .v5)))))
          (.caseOpt (cEpMgmtE 3 qep' (esG (.fst .v5)) (.fst .v0) (isSomeE (.snd (.snd .v0))))
            (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (.pair (.fst .v5) (.fst (.snd .v5)))))
            (.bind (vSendC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la)
                (esH (.fst .v6)) .v0 (.fst .v1) (pGet (cGsSt .v0) (.fst .v1)) (.fst (.snd .v1)) .none (.snd (.snd .v1)))
              (.caseOpt (.fst .v0)
                (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (.pair (esMk (esG (.fst .v7)) (.snd .v0) (.bool true)) (.fst (.snd .v7)))))
                (.ret (TrRecordSomeExpr q)))))))
      (fun _ v => TrQrawTr (w := w) (n := n) (q := q) (qep' := qep') sIdxCap maxAccCap k p pub m rOpt v) xS := by
  intro hw0 M sIdxCap maxAccCap xTr
  let used : ℕ := q - (k + 1)
  have huLe : used + 1 ≤ q := by dsimp only [used]; omega
  have henvArm := isWireOnly_TrEnvArm (ℓ := ℓ) (Pt := Pt) (fSort := fSortCKA ℓ Pt) (O₂ := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
  have henvTr0 := isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (TrQ0RawT ℓ Pt)) (rStTy := routerStTy ℓ Pt) henvArm
  have henvS1 := isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (FsAuthGsRawTy ℓ Pt)) henvTr0
  have hUnchInv : ∀ (st0 : (FsAuthStTy ℓ Pt).denote) (r0 : (routerStTy ℓ Pt).denote),
      FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1) ((st0, (idOf .A, idOf .B)), r0) →
      TrQrawTr (w := w) (n := n) (q := q) (qep' := qep') sIdxCap maxAccCap k p pub m rOpt ((.inl (.inl (.inl (.inl none))), st0), r0) := fun st0 r0 hR0 =>
    let hM := (hR0.mono_le (Nat.le_succ k)).toInv; ⟨hM.1, hM.2.1, hM.2.2, fun _ h => nomatch h⟩
  refine sBind (Bc := 0) (Bk := xS)
    (sRet henvArm rfl rfl (fun _ _ _ => trivial)
      (Q := fun (ρ5 : Env (TrΔArm ℓ Pt)) vx => let ρ1 := envTl (envTl (envTl (envTl ρ5)))
        FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
          ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), (idOf .A, idOf .B)), (envHd ρ1).2) ∧ vx.1 = xTr ∧ vx.2 = (envHd ρ1).2)
      (fun ρ5 hp5 => by
        rcases ρ5 with _ | ⟨x5, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩⟩⟩⟩
        dsimp only [TrEnvArm, exprWk1, Expr.renameM, M, fsMultiBnd, fsMultiPureAuxBundle]; rw [evalEnvMap_liftEnv1]
        simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero, env_cons_get_succ]; exact ⟨hp5.1, hp5.2.1, rfl⟩))
    (SubstSrcOK.conseq (B' := xS) ?_ (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
  refine sIte (Bc := 0) (Bd := xS) henvTr0 rfl (fun _ _ _ => OuterDFEnginePureSOK.exprFitsW_orE trivial trivial)
    (sRet henvTr0 rfl rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) fun ρT hpT => by
      rcases ρT with _ | ⟨⟨_, rT⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩⟩⟩⟩⟩
      obtain ⟨⟨hReach, _, hrEq⟩, _⟩ := hpT; change rT = r0 at hrEq; subst hrEq
      dsimp only [TrEnvArm, M, fsMultiBnd, fsMultiPureAuxBundle]
      rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      simp only [compilePureAuxExpr, Expr.eval, Expr.v5, env_cons_get_zero]; exact hUnchInv (es0, win0) rT hReach) ?_
  refine sCaseOpt (Bn := 0) (Bs := xS) henvTr0 rfl ?_ ?_ ?_
  · intro ρT hpT _
    rcases ρT with _ | ⟨⟨x0, rT⟩, _ | ⟨x5, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩⟩⟩
    obtain ⟨⟨hReach, _, _⟩, _⟩ := hpT
    dsimp only [TrEnvArm, M, fsMultiBnd, fsMultiPureAuxBundle]
    rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
    exact cEpMgmtE_fsAuth_fits (qep' := qep') (Γ := TrΓTr0 ℓ Pt) (opM := M.opMacro) (smpM := M.sampMacro) (qryM := M.queryMacro)
      wf.fit2 (fits_mono (by omega) wf.fitQep2) (fits_mono (by omega) wf.fitQep2) wf.fitQep2 (fits_mono (huLe.trans (Nat.le_succ q)) wf.fitL)
      (esG (.fst .v5)) (.fst .v0) (isSomeE (.snd (.snd .v0)))
      (.cons x0 (.cons x5 (.cons x4 (.cons x3 (.cons x2 (.cons (es0, win0, q0)
        (evalEnvMap (RedFSAuthReach.envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (a := mapTy (fSortCKA ℓ Pt) (.prod (TrEsRawT ℓ Pt) (.opt .nat))) (b := mapTy (fSortCKA ℓ Pt) (TrQSumRawT ℓ Pt))
          (d := .prod IdKey IdKey) (x := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)) tail)))))))
      trivial trivial (OuterDFEnginePureSOK.exprFitsW_isSomeE trivial) hReach.toInv.1
  · exact sRet henvTr0 rfl rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) fun ρT hpT => by
      rcases ρT with _ | ⟨⟨_, rT⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩⟩⟩⟩⟩
      obtain ⟨⟨⟨hReach, _, hrEq⟩, _⟩, _⟩ := hpT; change rT = r0 at hrEq; subst hrEq
      dsimp only [TrEnvArm, M, fsMultiBnd, fsMultiPureAuxBundle]
      rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      simp only [compilePureAuxExpr, Expr.eval, Expr.v5, env_cons_get_zero]; exact hUnchInv (es0, win0) rT hReach
  · refine SubstSrcOK.conseq (P := TrPS1 (w := w) (q := q) (qep' := qep') gMain la par tL idOf k xTr) ?_
      (redFSAuth_tr_epInv_step (w := w) (q := q) (qep' := qep') (opM := M.opMacro) (smpM := M.sampMacro) (qryM := M.queryMacro)
        (gMain := gMain) (la := la) (par := par) (tL := tL) (idOf := idOf) (k := k) p pub m rOpt)
      (fun _ _ _ h => h) le_rfl
    refine sBind
      (vSendC_tr_ok (B0 := B0) hWin hℓ hPt hAnsEq qb pa hWs wf hc huLe h2qLt192 hQPre_cs hQPre_tr hQPost_tr
        (Γ := TrΓS1 ℓ Pt) (TrEnvS1 ℓ Pt M.fSort (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (exprWk1 (.snd (.var .zero))) henvS1 rfl
        (esH (.fst .v6)) .v0 (.fst .v1) (pGet (cGsSt .v0) (.fst .v1)) (.fst (.snd .v1)) (.snd (.snd .v1)) rfl rfl rfl rfl rfl rfl
        (P := TrPS1 (w := w) (q := q) (qep' := qep') gMain la par tL idOf k xTr)
        (fun _ _ _ => ⟨trivial, trivial, trivial, OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial, trivial, trivial, trivial⟩)
        (redFSAuth_tr_vSendPre_step (opM := M.opMacro) (smpM := M.sampMacro) (qryM := M.queryMacro) wf hRInv_of hk p pub m rOpt hQin))
      (redFSAuth_tr_record_ok (Ans := Ans) (Wd := Wd) (stage := stage) (la := la) (gMain := gMain) (par := par)
        (sIdx := sIdx) (qR := qR) (B0 := B0) hWin wf hRInv_to hk p pub m rOpt hQin)
      ((max_tr_branch_le _ 65000 _ (qB .cs + qB .tr)).trans hxSTr)

/-- Full **`.tr` (`arm 0`)** `SubstOK` discharge via `mkHandle5Arm_tr_substOK`. -/
theorem redFSAuth_tr_arm_ok {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert (idsOf idA idB) (pos_of_ramWordWindow hWin)
      (fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none
        (A := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
        (fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) (pos_of_ramWordWindow hWin) hLawfulPt
          C K Dh encPt encT decT lam)
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      stage la ((q + 1) * (t - healEpoch tL) + j) (min (2 * q) (q + 2))
      RInv QPre QPost qB)
    (hRInv_of : ∀ u ≤ 2 * q, ∀ r, RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r → RInv u r)
    (hRInv_to : ∀ u ≤ 2 * q, ∀ r, RInv u r → RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r)
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → QPre .cs u x)
    (hQPre_tr : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → x.2.1.1 < 2 ^ 192 →
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.2.1, x.2.2.2)).length ≤ sessSendMaxF8 ℓ →
      LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .tr x.2 → QPre .tr u x)
    (hQPost_tr : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) y1,
      QPost .tr u x y1 →
      (x.1 = (q + 1) * (t - healEpoch tL) + j ∧
        fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .tr)) x.2 y1) ∨
      (x.1 ≠ (q + 1) * (t - healEpoch tL) + j ∧
        LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .tr x.2 y1))
    {xS : ℕ} (hxSTr : qB .cs + qB .tr + redFSAuthTrLocalB ℓ w q ≤ xS)
    {k : ℕ} (hk : k < q) (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ)
    (rOpt : Option (BitVec 256))
    (hQin : fig8QinOf Pt ℓ w n (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    let idOf := idsOf idA idB
    let gMain := decide (j = 0)
    let par := decide (Party.senderOf t == .A)
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
            (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
      (fun ρ =>
        FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
          (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
          (.cons ((fig8SmCodec ℓ Pt).qenc (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) .nil) ∧
        (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
      (Comp.wkTop3 (compilePureAuxComp M R.handle))
      (fun _ v =>
        FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
          ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
        SrcROutOK (ℓ := ℓ) (Pt := Pt)
          (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
          (.inl (.inl (.inl (.inl (p, (pub, m), rOpt))))) v.1.1) xS := by
  intro hw0 Ans hfin qc Wd B0 sIdx qR idOf gMain par M R mapSamp qImpl env3
  have wf := fsAuthWordFit_of_bounds hWin.1 hℓ hW hqep' htL
  have h2qLt192 : 2 * q < 2 ^ 192 := by
    have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
    have hHead := sessionRAMTimeMax_fits_headroom64 hWin.1 hW; clear hW
    have h2q50 : 2 * q < 2 ^ 50 * (q + 2) :=
      lt_of_le_of_lt (show 2 * q ≤ 2 * (q + 2) by omega)
        (Nat.mul_lt_mul_of_pos_right (by norm_num : 2 < 2 ^ 50) (by omega))
    exact lt_of_lt_of_le (lt_of_lt_of_le h2q50 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) |>.trans hHead) hpow
  let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
  let maxAccCap := max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
  refine RedFSAuthReach.mkHandle5Arm_tr_substOK (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
    (adσ := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (bQ := (fig8SmCodec ℓ Pt).Q)
    (esT := TrEsRawT ℓ Pt) (q0T := TrQ0RawT ℓ Pt) (q1T := TrQ1RawT ℓ Pt) (q2T := TrQ2RawT ℓ Pt) (q3T := TrQ2RawT ℓ Pt) (q4T := .bool)
    (r0T := .opt (.prod (.prod .nat (.opt (.base .t))) (.base .ct))) (r1T := .prod (.prod .nat (.opt (.base .t))) (.base .ct))
    (r2T := .opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))) (r3T := .opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg))))))
    (r4T := .opt (TrPsRawT ℓ Pt)) M mapSamp qImpl _ _ _ _ (idOf .A, idOf .B) (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt))
    (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1))
    (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k)
    (SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
      (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) xS ?_
  apply sWithFitsConseq (Qraw := TrQrawTr (w := w) (n := n) (q := q) (qep' := qep') sIdxCap maxAccCap k p pub m rOpt)
  case hQ => intro v ⟨hGs, hMb, hR, hSrc⟩ ⟨⟨_, hFitS⟩, hFitR⟩; exact ⟨FsAuthReach.ofInv hFitS hFitR hGs hMb hR, hSrc⟩
  exact redFSAuth_tr_body_ok (B0 := B0) hWin hℓ hPt rfl
    (primQueryBnd_fsQC (ℓ := ℓ) (w := w) (n := n) (q := q) hWin hLawfulPt hPt C K Dh encPt encT decT lam)
    (primAnsOk_fsCertAns (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam)
    (le_of_eq (sessDynKit_ws_eq_6 hWin.1 hWin.2 hfin qc (UniformSamplerTag.base AtomicBaseUnif.bv256) ()))
    wf h2qLt192 hc hRInv_of hRInv_to hQPre_cs hQPre_tr hQPost_tr hxSTr hk p pub m rOpt hQin

/-! ### `.cr` Arm Helpers (`foldr_tset_eq_none_or`, `fsMultiBucketAuthRevealC_ok`, `redFSAuth_cr_arm_ok`) -/

private theorem foldr_tset_eq_none_or {α : Type} (f : ℕ → Option α) :
    ∀ (xs : List ℕ) (m : ℕ),
      (xs.foldr (fun t acc => Function.update acc t (f t)) (fun _ => none)) m = none ∨
      (xs.foldr (fun t acc => Function.update acc t (f t)) (fun _ => none)) m = f m
  | [], _ => Or.inl rfl
  | t :: xs, m => by
    dsimp only [List.foldr]
    by_cases h : m = t
    · subst h; exact Or.inr (Function.update_self _ _ _)
    · rw [Function.update_of_ne h]
      exact foldr_tset_eq_none_or f xs m

private theorem eval_realPartyE {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops (FsMultiSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsMultiSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (FsMultiSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsMultiSig ℓ Pt))}
    (vpE : Expr O₁ Γ (FsAuthVpRawTy ℓ Pt))
    (γE : Expr O₁ Γ (.base .γ)) (σE : Expr O₁ Γ (.base .sig))
    (vSE : Expr O₁ Γ (.opt (.base .ss)))
    (vRE : Expr O₁ Γ (.tbl (.opt (.base .rs))))
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (realPartyE vpE γE σE vSE vRE)).eval ρ =
      (let vp := (compilePureAuxExpr M vpE).eval ρ
       (vp.1, (compilePureAuxExpr M σE).eval ρ, (compilePureAuxExpr M vSE).eval ρ,
        (compilePureAuxExpr M vRE).eval ρ, (compilePureAuxExpr M γE).eval ρ,
        vp.2.2.2.2.2.1, vp.2.2.2.2.2.2)) := by
  dsimp only [realPartyE, vpMk, vpId, vpTcur, vpTcurNat, compilePureAuxExpr, Expr.eval,
    Expr.v0, mapVarAux]
  simp

private def unliftVRFn {α β : Type} (vR : ℕ → Option (α ⊕ β)) (t : ℕ) : Option α :=
  match vR t with
  | none => none
  | some (.inl rs) => some rs
  | some (.inr _) => none

private theorem eval_unliftMultiBucketVRE {ℓ B0 : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsMultiSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle (FsMultiSig ℓ Pt) (atomicSig ℓ Pt)
      (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsMultiSig ℓ Pt))} (L : ℕ)
    (vRE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list .nat))
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (unliftMultiBucketVRE L vRE rngE)).eval ρ =
      (((compilePureAuxExpr M rngE).eval ρ).take L).foldr
        (fun t acc => Function.update acc t (unliftVRFn ((compilePureAuxExpr M vRE).eval ρ) t))
        (fun _ => none) := by
  dsimp only [unliftMultiBucketVRE, unliftMultiBucketEntryE, compilePureAuxExpr, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, mapVarAux]
  simp only [env_cons_get_zero, env_cons_get_succ]
  refine congrFun (congrArg₂ List.foldr (funext fun t => funext fun acc => ?_) rfl) _
  funext j
  by_cases hj : j = t
  · subst hj
    simp only [ite_true, Function.update_self]
    dsimp only [unliftVRFn]
    cases ((compilePureAuxExpr M vRE).eval ρ) j with
    | none => rfl
    | some sv => cases sv <;> rfl
  · simp [hj]

private theorem sum_unlift_vR_le {α β : Type} (f : α → ℕ)
    (vR0 : ℕ → Option (α ⊕ β))
    (vR' : ℕ → Option α)
    (hvR' : ∀ m, vR' m = none ∨ vR' m = unliftVRFn vR0 m) :
    ∀ (ks : List ℕ),
      (ks.map fun m => match vR' m with | none => 0 | some rs => f rs).sum ≤
      (ks.map fun m => match vR0 m with | some (.inl rs) => f rs | _ => 0).sum
  | [] => le_rfl
  | m :: ks => by
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ (sum_unlift_vR_le f vR0 vR' hvR' ks)
    rcases hvR' m with hm | hm
    · rw [hm]; exact Nat.zero_le _
    · rw [hm]; dsimp only [unliftVRFn]
      cases vR0 m with
      | none => exact le_rfl
      | some sv => cases sv <;> exact le_rfl

/-- `exprFitsW` for `cAfterCorrE (q + 1) s0 p0` (abstract over `O₁, O₂`). -/
private theorem cAfterCorrE_fsAuth_fits {ℓ w q qep' sIdxCap used maxAccCap : ℕ} {Pt : Type}
    [BitCodec Pt]
    {O₁ : Ops (FsMultiSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsMultiSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    {opM : (o : O₁.Op) → Expr O₂ [mapTy (fSortCKA ℓ Pt) (O₁.dom o), auxT]
      (mapTy (fSortCKA ℓ Pt) (O₁.cod o))}
    {smpM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), auxT]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {qryM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), auxT]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    {Γ : List (Ty (FsMultiSig ℓ Pt))}
    (hL : Fits w (q + 1)) (hU1 : Fits w (used + 1))
    (sE : Expr O₁ Γ (FsAuthGsRawTy ℓ Pt)) (pE : Expr O₁ Γ .bool)
    (ρ₀ : Env (mapCtx (fSortCKA ℓ Pt) auxT Γ))
    (hsF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE) ρ₀)
    (hpF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (mkFsPureAux opM smpM qryM) pE) ρ₀)
    (hs : FsAuthGsInv sIdxCap qep' used used maxAccCap
      ((compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ₀)) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (mkFsPureAux opM smpM qryM) (cAfterCorrE (q + 1) sE pE)) ρ₀ := by
  let M := mkFsPureAux opM smpM qryM
  let s0 := (compilePureAuxExpr M sE).eval ρ₀
  let p0 := (compilePureAuxExpr M pE).eval ρ₀
  let ρe : Env (mapCtx M.fSort auxT (.prod (FsAuthGsRawTy ℓ Pt) .bool :: Γ)) :=
    Env.cons (t := mapTy M.fSort (.prod (FsAuthGsRawTy ℓ Pt) .bool)) (s0, p0) ρ₀
  have hcompF : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr M (.foldrB (q + 1) (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
        (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2)))
          (cCompInsertE .v1 (cRecPos .v0)) .v1) :
        Expr O₁ (.prod (FsAuthGsRawTy ℓ Pt) .bool :: Γ)
          (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))) ρe := by
    refine ⟨hL, trivial, trivial, fun _ _ _ => ⟨OuterDFEnginePureSOK.exprFitsW_boolEq trivial trivial, ?_⟩⟩
    split_ifs
    · exact OuterDFEnginePureSOK.exprFitsW_cCompSetE M _ _ _ _ trivial trivial trivial
    · exact trivial
  have hs1F : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr M (cGsMk (cGsSt (.fst .v0)) (cGsB (.fst .v0)) (cGsWin (.fst .v0))
        (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0))
        (cGsTrans (.fst .v0)) (cGsChall (.fst .v0))
        (.foldrB (q + 1) (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
          (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2)))
            (cCompInsertE .v1 (cRecPos .v0)) .v1))
        (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0)))) ρe :=
    exprFitsW_cGsMk M _ _ _ _ _ _ _ _ _ _ _ _ ρe
      trivial trivial trivial trivial trivial trivial trivial trivial hcompF trivial trivial trivial
  have hLeakF : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr M (cLeakE
        (cGsMk (cGsSt (.fst .v0)) (cGsB (.fst .v0)) (cGsWin (.fst .v0))
          (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0))
           (cGsTrans (.fst .v0)) (cGsChall (.fst .v0))
          (.foldrB (q + 1) (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
            (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2)))
              (cCompInsertE .v1 (cRecPos .v0)) .v1))
          (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0)))
        (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))))) ρe :=
    OuterDFEnginePureSOK.exprFitsW_cLeakE M _ _ ρe hs1F
      (OuterDFEnginePureSOK.exprFitsW_maxN trivial trivial)
      (fits_mono (Nat.succ_le_succ hs.leaks_len) hU1)
  exact ⟨⟨hsF, hpF⟩, exprFitsW_cGsMk M _ _ _ _ _ _ _ _ _ _ _ _ ρe
    hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF
    ⟨⟨trivial, OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial⟩, hLeakF,
      fits_mono (Nat.succ_le_succ hs.corrs_len) hU1⟩⟩

private theorem eval_cLeakE_tuple {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops (FsMultiSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsMultiSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    {opM : (o : O₁.Op) → Expr O₂ [mapTy (fSortCKA ℓ Pt) (O₁.dom o), auxT]
      (mapTy (fSortCKA ℓ Pt) (O₁.cod o))}
    {smpM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), auxT]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {qryM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), auxT]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    {Γ : List (Ty (FsMultiSig ℓ Pt))}
    (sE : Expr O₁ Γ (FsAuthGsRawTy ℓ Pt)) (lE : Expr O₁ Γ .nat)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) auxT Γ)) :
    (compilePureAuxExpr (mkFsPureAux opM smpM qryM) (cLeakE sE lE)).eval ρ =
      (let s := (compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ
       let l := (compilePureAuxExpr (mkFsPureAux opM smpM qryM) lE).eval ρ
       (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1,
        some (match s.2.2.2.2.2.1 with | none => l | some x => max x l),
        s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1,
        (match s.2.2.2.2.2.1 with | none => l | some x => max x l) :: s.2.2.2.2.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.2.2.2.2)) := by
  unfold cLeakE
  rw [eval_letE_aux (mkFsPureAux opM smpM qryM), eval_cGsMk (mkFsPureAux opM smpM qryM),
      eval_pair_aux (mkFsPureAux opM smpM qryM)]
  generalize (compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ = s
  generalize (compilePureAuxExpr (mkFsPureAux opM smpM qryM) lE).eval ρ = l
  rw [eval_some_aux (mkFsPureAux opM smpM qryM), eval_cons_aux (mkFsPureAux opM smpM qryM)]
  have hm :
      (compilePureAuxExpr (mkFsPureAux opM smpM qryM)
        (maxOptE (cGsTL (.fst .v0)) (.snd .v0))).eval
        (Env.cons (t := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) .nat)) (s, l) ρ) =
      (match s.2.2.2.2.2.1 with | none => l | some x => max x l) := by
    change (maxOptE (O' := O₂)
      (.fst (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero))))))))
      (.snd (.var .zero))).eval
      (Env.cons (t := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) .nat)) (s, l) ρ) =
      (match s.2.2.2.2.2.1 with | none => l | some x => max x l)
    rw [OuterDFEnginePureSOK.eval_maxOptE]
    simp only [Expr.eval, env_cons_get_zero]
    cases s.2.2.2.2.2.1 <;> rfl
  dsimp only [mkFsPureAux, Expr.v0] at hm ⊢
  rw [hm]
  dsimp only [cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTrans, cGsChall, cGsComp,
    cGsMaxAcc, cGsLeaks, cGsCorrs, compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval]
  simp only [env_cons_get_zero]

/-- `FsAuthGsInv` preservation for `cAfterCorrE (q + 1) s0 p0` (abstract over `O₁, O₂`),
using `eval_cLeakE_tuple` so `.foldrB (q + 1)` appears **once** (zero kernel duplication). -/
private theorem cAfterCorrE_fsAuth_inv {ℓ q qep' sIdxCap used maxAccCap : ℕ} {Pt : Type}
    [BitCodec Pt]
    {O₁ : Ops (FsMultiSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface (FsMultiSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    {opM : (o : O₁.Op) → Expr O₂ [mapTy (fSortCKA ℓ Pt) (O₁.dom o), auxT]
      (mapTy (fSortCKA ℓ Pt) (O₁.cod o))}
    {smpM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), auxT]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {qryM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), auxT]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    {Γ : List (Ty (FsMultiSig ℓ Pt))}
    (sE : Expr O₁ Γ (FsAuthGsRawTy ℓ Pt)) (pE : Expr O₁ Γ .bool)
    (ρ₀ : Env (mapCtx (fSortCKA ℓ Pt) auxT Γ))
    (hs : FsAuthGsInv sIdxCap qep' used used maxAccCap
      ((compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ₀)) :
    FsAuthGsInv sIdxCap qep' (used + 1) (used + 1) maxAccCap
      ((compilePureAuxExpr (mkFsPureAux opM smpM qryM) (cAfterCorrE (q + 1) sE pE)).eval ρ₀) := by
  unfold cAfterCorrE
  rw [eval_letE_aux (mkFsPureAux opM smpM qryM), eval_pair_aux (mkFsPureAux opM smpM qryM)]
  generalize (compilePureAuxExpr (mkFsPureAux opM smpM qryM) sE).eval ρ₀ = s0 at hs ⊢
  generalize (compilePureAuxExpr (mkFsPureAux opM smpM qryM) pE).eval ρ₀ = p0
  rw [eval_cGsMk_fields (mkFsPureAux opM smpM qryM),
      eval_cons_aux (mkFsPureAux opM smpM qryM),
      eval_cGsCorrs (mkFsPureAux opM smpM qryM),
      eval_cLeakE_tuple (opM := opM) (smpM := smpM) (qryM := qryM),
      eval_cGsMk (mkFsPureAux opM smpM qryM)]
  generalize
    (compilePureAuxExpr (mkFsPureAux opM smpM qryM)
      (.foldrB (q + 1) (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
        (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2)))
          (cCompInsertE .v1 (cRecPos .v0)) .v1))).eval
      (Env.cons (t := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) .bool)) (s0, p0) ρ₀) = comp1
  have hl0 :
      (compilePureAuxExpr (mkFsPureAux opM smpM qryM)
        (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0))))).eval
        (Env.cons (t := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) .bool)) (s0, p0) ρ₀) ≤
      qep' + 2 := by
    change (maxN (O' := O₂)
      (.fst (.fst (.snd (.snd (.snd (.fst (.var .zero)))))))
      (.snd (.fst (.snd (.snd (.snd (.fst (.var .zero)))))))).eval
      (Env.cons (t := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) .bool)) (s0, p0) ρ₀) ≤
      qep' + 2
    rw [OuterDFEnginePureSOK.eval_maxN]
    simp only [Expr.eval, env_cons_get_zero]
    exact max_le hs.ep_le.1 hs.ep_le.2
  generalize
    (compilePureAuxExpr (mkFsPureAux opM smpM qryM)
      (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0))))).eval
      (Env.cons (t := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) .bool)) (s0, p0) ρ₀) = l0
      at hl0 ⊢
  generalize
    (compilePureAuxExpr (mkFsPureAux opM smpM qryM)
      (.pair (.snd .v0) (pGet (cGsEpoch (.fst .v0)) (.snd .v0)))).eval
      (Env.cons (t := mapTy (fSortCKA ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) .bool)) (s0, p0) ρ₀) = corrHd
  dsimp only [cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
    cGsMaxAcc, cGsLeaks, cGsCorrs, compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval]
  simp only [env_cons_get_zero]
  exact
    { vpA := hs.vpA.mono (Nat.le_succ _)
      vpB := hs.vpB.mono (Nat.le_succ _)
      ep_le := hs.ep_le
      idx_le := ⟨hs.idx_le.1.trans (Nat.le_succ _), hs.idx_le.2.trans (Nat.le_succ _)⟩
      tL_le := fun x hx => by
        injection hx with hx
        subst hx
        cases ht : s0.2.2.2.2.2.1 with
        | none => exact hl0
        | some y => exact max_le (hs.tL_le y ht) hl0
      trans_len := hs.trans_len.trans (Nat.le_succ _)
      trans_ok := fun rec hmem => by
        obtain ⟨a1, a2, a3, a4⟩ := hs.trans_ok rec hmem
        exact ⟨a1, a2.trans (Nat.le_succ _), a3, a4⟩
      chall_len := hs.chall_len.trans (Nat.le_succ _)
      maxAcc_le := hs.maxAcc_le
      leaks_len := Nat.succ_le_succ hs.leaks_len
      corrs_len := Nat.succ_le_succ hs.corrs_len }

private theorem unliftVRFn_eq_none {α β : Type} {vR : ℕ → Option (α ⊕ β)} {m : ℕ}
    (h : vR m = none) : unliftVRFn vR m = none := by
  dsimp only [unliftVRFn]; rw [h]

private theorem unlift_foldr_map_eq_some {α β γ : Type} (g : α → γ)
    (vR0 : ℕ → Option (α ⊕ β)) (xs : List ℕ) (m : ℕ) (rs : γ)
    (h : ((xs.foldr (fun t acc => Function.update acc t (unliftVRFn vR0 t))
            (fun _ => none)) m).map g = some rs) :
    ∃ rv : α, vR0 m = some (.inl rv) ∧ g rv = rs := by
  rcases foldr_tset_eq_none_or (unliftVRFn vR0) xs m with hn | hf
  · rw [hn] at h; cases h
  · rw [hf] at h
    dsimp only [unliftVRFn] at h
    cases h0 : vR0 m with
    | none => rw [h0] at h; cases h
    | some sv =>
      rw [h0] at h
      cases sv with
      | inl rv => injection h with h; exact ⟨rv, rfl, h⟩
      | inr _ => cases h

private def RevealP1 {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (used : ℕ)
    (t3 : (mapTy (fSortCKA ℓ Pt) (FsMultiHsRawTy ℓ Pt)).denote ×
      (FsAuthGsTy ℓ Pt).denote × (FsAuthVpTy ℓ Pt).denote)
    (r0 : (routerStTy ℓ Pt).denote) : Prop :=
  let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
  MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 1) (used + 1) used t3.1 ∧
  VpReachOK sIdxCap used t3.2.2 ∧
  ValFitsW w (aEnc ℓ Pt) (FsAuthVpTy ℓ Pt) t3.2.2 ∧
  (∃ u ≤ 2 * used, RInv u r0)

private abbrev CrTup3T (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (FsMultiHsRawTy ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) (FsAuthVpRawTy ℓ Pt))
private abbrev CrSsOutT (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (.opt (.opt (.base .ss))) (FsMultiHsRawTy ℓ Pt)
private abbrev CrOutRevT (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (.opt (TrPsRawT ℓ Pt)) (FsMultiHsRawTy ℓ Pt)
private abbrev CrQSs {ℓ q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (used : ℕ)
    (vs : (Ty.prod (mapTy (fSortCKA ℓ Pt) (CrSsOutT ℓ Pt)) (routerStTy ℓ Pt)).denote) : Prop :=
  (∀ ssReal, vs.1.1 = some ssReal → (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 2 ^ 12) ∧
  MbHsInv (ℓ := ℓ) (Pt := Pt) ((q + 1) * (qep' + 2) + (q + 1) + 1) (used + 1) (used + 1) used vs.1.2 ∧
  (∃ u' ≤ 2 * (used + 1), RInv u' vs.2)
private abbrev CrQRev {ℓ n q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (used : ℕ) (p : Party)
    (v : (Ty.prod (mapTy (fSortCKA ℓ Pt) (CrOutRevT ℓ Pt)) (routerStTy ℓ Pt)).denote) : Prop :=
  SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
    (.inr p) (.inr v.1.1) ∧
  MbHsInv (ℓ := ℓ) (Pt := Pt) ((q + 1) * (qep' + 2) + (q + 1) + 1) (used + 1) (used + 1) used v.1.2 ∧
  (∃ u' ≤ 2 * (used + 1), RInv u' v.2)

private theorem fsMultiBucketAuthRevealC_ssStep_ok {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} (hWin : RAMWordWindow w)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {tL : Option ℕ} (wf : FsAuthWordFit ℓ w n q qep' tL)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf (pos_of_ramWordWindow hWin) Ans Wd stage la sIdx qR RInv QPre QPost qB)
    {used : ℕ} (huLe : used + 1 ≤ q)
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit, x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → QPre .cs u x)
    (hQPost_cs : ∀ u < 2 * q, ∀ (x : ℕ × Unit) y1, QPost .cs u x y1 →
      (x.1 = sIdx ∧ fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .cs)) () y1) ∨
      (x.1 ≠ sIdx ∧ LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .cs () y1))
    {Γ : List (Ty (FsMultiSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let env1 := liftEnvFst (a := mapTy M.fSort (CrTup3T ℓ Pt)) (rStTy := routerStTy ℓ Pt) envMap
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl
      (Γ := CrTup3T ℓ Pt :: Γ) (t := CrSsOutT ℓ Pt) env1 (.snd (.var .zero))
      (fun ρ1 => RevealP1 (w := w) (q := q) (qep' := qep') RInv used (envHd ρ1).1 (envHd ρ1).2)
      (.caseOpt (vpVS (.snd (.snd .v0))) (.ret (.pair (.some .none) (.fst .v0)))
        (.caseSum .v0 (.ret (.pair (.some (.some .v0)) (.fst .v2)))
          (.bind (.query FSHdrTag.cs (.pair .v0 .unit))
            (.caseOpt .v0 (.ret (.pair .none (.fst .v3)))
              (.ret (.pair (.some (.some .v0))
                (mbHsSetBookAt (.fst .v4) .v2 (.pair (.bool true) (.snd (mbHsGetBookAt (.fst .v4) .v2))))))))))
      (fun _ vs => CrQSs (q := q) (qep' := qep') RInv used vs) (qB .cs) := by
  intro hw0 M mapSamp qImpl env1
  have hpow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have henv1 := isWireOnly_liftEnvFst (a := mapTy M.fSort (CrTup3T ℓ Pt)) (rStTy := routerStTy ℓ Pt) henv
  have henv1S := isWireOnly_liftEnv1 (a := mapTy M.fSort (.sum (.base .ss) .nat)) henv1
  have henv1SL := isWireOnly_liftEnv1 (a := mapTy M.fSort (.base .ss)) henv1S
  have henv1SR := isWireOnly_liftEnv1 (a := mapTy M.fSort .nat) henv1S
  have hvSLen_of_lt : ∀ ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote, ss.2 < 2 ^ 192 →
      (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 2 ^ 12 := fun ss hlt => by
    rw [RedFSAuthPosts.encode_option_some_length, RedFSAuthPosts.encode_fsSendSt_length]
    have hi := RedFSAuthPosts.encode_nat_length_le_of_lt_pow hlt
    change 256 + (BitCodec.encode ss.2).length + 1 ≤ 2 ^ 12; omega
  let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
  let Γ1 := CrTup3T ℓ Pt :: Γ
  let ΓSR : List (Ty (FsMultiSig ℓ Pt)) := .nat :: .sum (.base .ss) .nat :: Γ1
  let envSR := liftEnv1 (a := mapTy M.fSort .nat) (liftEnv1 (a := mapTy M.fSort (.sum (.base .ss) .nat)) env1)
  have hCsInr : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl
      (Γ := ΓSR) (t := CrSsOutT ℓ Pt) envSR (exprWk1 (exprWk1 (.snd (.var .zero))))
      (fun ρSR => ∃ u, u ≤ 2 * used ∧ envHd ρSR ≤ sIdxCap ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 1) (used + 1) used (envHd (envTl (envTl ρSR))).1.1 ∧
        RInv u (envHd (envTl (envTl ρSR))).2)
      (.bind (.query FSHdrTag.cs (.pair .v0 .unit))
        (.caseOpt .v0 (.ret (.pair .none (.fst .v3)))
          (.ret (.pair (.some (.some .v0))
            (mbHsSetBookAt (.fst .v4) .v2 (.pair (.bool true) (.snd (mbHsGetBookAt (.fst .v4) .v2))))))))
      (fun _ vs => CrQSs (q := q) (qep' := qep') RInv used vs) (qB .cs) := by
    refine sExPre fun u => ?_
    by_cases hu : u ≤ 2 * used
    · have huLt2q : u < 2 * q := by omega
      have hQCs := SubstSrcOK.query_router_noOp hc .cs u (qep' := qep') (B0 := B0)
        (Γ := ΓSR) envSR (exprWk1 (exprWk1 (.snd (.var .zero)))) (.pair .v0 .unit)
        (P := fun ρSR => u ≤ 2 * used ∧ envHd ρSR ≤ sIdxCap ∧
          MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 1) (used + 1) used (envHd (envTl (envTl ρSR))).1.1 ∧
          RInv u (envHd (envTl (envTl ρSR))).2)
        (Q := fun ρSR y => QPost .cs u (envHd ρSR, ()) y.1 ∧ RInv (u + 1) y.2)
        (fun _ v => noOpExpr_of_isWireOnly _ (henv1SR v)) rfl rfl
        (fun _ _ => ⟨fun _ v => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (henv1SR v) _, ⟨trivial, trivial⟩, trivial⟩)
        (fun ρSR hpSR => by rcases ρSR with _ | ⟨sIdx', _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨hQPre_cs u huLt2q (sIdx', ()) hpSR.2.1, hpSR.2.2.2⟩)
        (fun ρSR _ _ hqp hri => by rcases ρSR with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hqp, hri⟩)
      have henvCs := isWireOnly_liftEnvFst (a := mapTy M.fSort (.opt (.base .ss))) (rStTy := routerStTy ℓ Pt) henv1SR
      have henvCsS := isWireOnly_liftEnv1 (a := mapTy M.fSort (.base .ss)) henvCs
      refine sBind (Bk := 0) hQCs (sCaseOpt (Bn := 0) (Bs := 0) henvCs rfl (fun _ _ _ => trivial) ?_ ?_)
      · exact sRet henvCs rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρC hpC => by
          rcases ρC with _ | ⟨⟨_, rC⟩, _ | ⟨sIdx', _ | ⟨_, _ | ⟨⟨t3, _⟩, ρ⟩⟩⟩⟩
          obtain ⟨⟨⟨_, _, hMb0, _⟩, _, hri⟩, _⟩ := hpC
          dsimp only [envSR, env1]; rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          simp only [compilePureAuxExpr, Expr.eval, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ]
          exact ⟨(fun _ h => nomatch h), hMb0, u + 1, by omega, hri⟩
      · exact sRet henvCsS rfl rfl
          (fun ρCS _ _ => by
            have hBkF := exprFitsW_mbHsGetBookAt M wf.fit0 (.fst .v4) .v2 (evalEnvMap (liftEnv1 (liftEnvFst envSR)) ρCS) trivial trivial
            exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial, ⟨trivial, hBkF⟩⟩, trivial⟩)
          (fun ρCS hpCS => by
            rcases ρCS with _ | ⟨ss, _ | ⟨⟨csOpt, rC⟩, _ | ⟨sIdx', _ | ⟨ssv, _ | ⟨⟨t3, _⟩, ρ⟩⟩⟩⟩⟩
            obtain ⟨⟨⟨_, _, hMb0, _⟩, hqp, hri⟩, hSomeEq⟩ := hpCS
            simp only [envTl_cons, envHd_cons] at hSomeEq
            dsimp only [envSR, env1] at hSomeEq ⊢; rw [evalEnvMap_liftEnvFst] at hSomeEq
            simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero] at hSomeEq; subst hSomeEq
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            have hvSLen : (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 2 ^ 12 := by
              rcases hQPost_cs u huLt2q (sIdx', ()) (some ss) hqp with ⟨_, hAns⟩ | ⟨_, hOut⟩
              · exact hAns.1
              · exact hvSLen_of_lt ss (lt_of_le_of_lt hOut.2 (lt_of_lt_of_le (RouterMacroCerts.fits_maxWNat hw0) hpow192))
            rw [eval_pair_aux M]; dsimp only [exprWk1, Expr.renameM]; rw [eval_mbHsSetBookAt M]
            let ρeval : Env (mapCtx M.fSort (.prod IdKey IdKey) (.base .ss :: .opt (.base .ss) :: ΓSR)) :=
              Env.cons ss (Env.cons (t := mapTy M.fSort (.opt (.base .ss))) (some ss) (.cons sIdx' (.cons ssv (.cons t3 (evalEnvMap envMap ρ)))))
            have hiEq : (compilePureAuxExpr M (.v2 : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) (.base .ss :: .opt (.base .ss) :: ΓSR) .nat)).eval ρeval = sIdx' := by
              simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v2, mapVarAux, env_cons_get_zero, env_cons_get_succ]
            have hhEq : (compilePureAuxExpr M (.fst .v4 : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) (.base .ss :: .opt (.base .ss) :: ΓSR) _)).eval ρeval = t3.1 := by
              simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v4, mapVarAux, env_cons_get_zero, env_cons_get_succ]
            rw [hiEq, hhEq]
            refine ⟨(fun ssReal h => by simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero] at h; cases h; exact hvSLen),
              mbHsInv_setBook hMb0 sIdx' _ ?_, u + 1, by omega, hri⟩
            rw [eval_pair_aux M]
            cases hbk : t3.1.2.2.2.1 sIdx' with
            | none =>
              have hNone := eval_mbHsGetBookAt_none M (.fst .v4) .v2 ρeval (by simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v2, Expr.v4, mapVarAux, env_cons_get_zero, env_cons_get_succ]; exact hbk)
              change MbHsBookEntryOK (Pt := Pt) ℓ used (_, ((compilePureAuxExpr M (mbHsGetBookAt (.fst .v4) .v2)).eval ρeval).2)
              rw [hNone]; exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => nomatch h⟩
            | some b =>
              have hSome := eval_mbHsGetBookAt_some M (.fst .v4) .v2 ρeval (by simp only [ρeval, compilePureAuxExpr, Expr.eval, Expr.v2, Expr.v4, mapVarAux, env_cons_get_zero, env_cons_get_succ]; exact hbk)
              change MbHsBookEntryOK (Pt := Pt) ℓ used (_, ((compilePureAuxExpr M (mbHsGetBookAt (.fst .v4) .v2)).eval ρeval).2)
              rw [hSome]; exact hMb0.2.2.2 sIdx' b hbk)
    · exact sFalse fun _ h => hu h.1
  refine sCaseOpt (Bn := 0) (Bs := qB .cs) henv1 rfl (fun _ _ _ => trivial) ?_ ?_
  · exact sRet henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨⟨t3, r0⟩, ρ⟩; dsimp only [env1]; rw [evalEnvMap_liftEnvFst]
      simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]
      obtain ⟨u, hu, hri⟩ := hp1.1.2.2.2
      exact ⟨(fun ssReal h => by cases h; change ([] : List Bool).length + 1 ≤ 2 ^ 12; norm_num), hp1.1.1, u, hu.trans (by omega), hri⟩
  · refine sCaseSum (Bl := 0) (Br := qB .cs) henv1S rfl (fun _ _ _ => trivial) ?_ ?_
    · exact sRet henv1SL rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρSL hpSL => by
        rcases ρSL with _ | ⟨ss, _ | ⟨ssv, _ | ⟨⟨t3, r0⟩, ρ⟩⟩⟩
        obtain ⟨⟨hp1, hvEq⟩, hInlEq⟩ := hpSL
        simp only [envTl_cons, envHd_cons] at hvEq hInlEq; dsimp only [env1] at hvEq hInlEq ⊢
        rw [evalEnvMap_liftEnvFst] at hvEq; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hInlEq
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        simp only [vpVS, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v2, mapVarAux, exprWk1, Expr.renameM, env_cons_get_zero, env_cons_get_succ] at hvEq hInlEq ⊢
        subst hInlEq; obtain ⟨u, hu, hri⟩ := hp1.2.2.2
        have hssLt : ss.2 < 2 ^ 192 := lt_of_le_of_lt ((hp1.2.1.2.1 ss hvEq).trans (Nat.le_succ _)) (lt_of_lt_of_le (fits_mono (huLe.trans (Nat.le_succ q)) wf.fitL) hpow192)
        exact ⟨(fun ssReal h => by cases h; exact hvSLen_of_lt ss hssLt), hp1.1, u, hu.trans (by omega), hri⟩
    · exact hCsInr.conseq (fun ρSR hpSR => by
        rcases ρSR with _ | ⟨sIdx', _ | ⟨ssv, _ | ⟨⟨t3, r0⟩, ρ⟩⟩⟩
        obtain ⟨⟨hp1, hvEq⟩, hInrEq⟩ := hpSR
        simp only [envTl_cons, envHd_cons] at hvEq hInrEq ⊢; dsimp only [env1] at hvEq hInrEq
        rw [evalEnvMap_liftEnvFst] at hvEq; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst] at hInrEq
        simp only [vpVS, compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero] at hvEq hInrEq; subst hInrEq
        obtain ⟨u, hu, hri⟩ := hp1.2.2.2; exact ⟨u, hu, hp1.2.1.2.2.1 sIdx' hvEq, hp1.1, hri⟩) (fun _ _ _ h => h) le_rfl

private theorem fsMultiBucketAuthRevealC_afterSs_ok {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {tL : Option ℕ} (wf : FsAuthWordFit ℓ w n q qep' tL)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {used : ℕ} (huLe : used + 1 ≤ q)
    {Γ : List (Ty (FsMultiSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (p : Party) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let env2 := liftEnvFst (a := mapTy M.fSort (CrSsOutT ℓ Pt)) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := mapTy M.fSort (CrTup3T ℓ Pt)) (rStTy := routerStTy ℓ Pt) envMap)
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl
      (Γ := CrSsOutT ℓ Pt :: CrTup3T ℓ Pt :: Γ) (t := CrOutRevT ℓ Pt) env2 (.snd (.var .zero))
      (fun ρ2 => RevealP1 (w := w) (q := q) (qep' := qep') RInv used (envHd (envTl ρ2)).1 (envHd (envTl ρ2)).2 ∧
        CrQSs (q := q) (qep' := qep') RInv used (envHd ρ2))
      (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0)))
        (.bind (rangeListBucketC (q + 1))
          (.ite (anyExtMultiBucketVRE (q + 1) (vpVR (.snd (.snd .v3))) .v0)
            (.ret (.pair .none (.snd .v2)))
            (.ret (.pair (.some (realPartyE (.snd (.snd .v3)) (vpΓ (.snd (.snd .v3)))
              (vpRoot (.snd (.snd .v3))) .v1 (unliftMultiBucketVRE (q + 1) (vpVR (.snd (.snd .v3))) .v0))) (.snd .v2))))))
      (fun _ v => CrQRev (n := n) (q := q) (qep' := qep') RInv used p v) 0 := by
  intro hw0 M mapSamp qImpl env2
  have hpow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have henv1 := isWireOnly_liftEnvFst (a := mapTy M.fSort (CrTup3T ℓ Pt)) (rStTy := routerStTy ℓ Pt) henv
  have henv2 := isWireOnly_liftEnvFst (a := mapTy M.fSort (CrSsOutT ℓ Pt)) (rStTy := routerStTy ℓ Pt) henv1
  have henv2S := isWireOnly_liftEnv1 (a := mapTy M.fSort (.opt (.base .ss))) henv2
  have henvRng := isWireOnly_liftEnvFst (a := .list .nat) (rStTy := routerStTy ℓ Pt) henv2S
  let Γ2 := CrSsOutT ℓ Pt :: CrTup3T ℓ Pt :: Γ
  let Γ2S : List (Ty (FsMultiSig ℓ Pt)) := .opt (.base .ss) :: Γ2
  let env2S := liftEnv1 (a := mapTy M.fSort (.opt (.base .ss))) env2
  have hNoneCr : SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2)) (.inr p) (.inr none) := fun _ h => nomatch h
  have hRng : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := Γ2S) (t := .list .nat) env2S (exprWk1 (.snd (.var .zero)))
      (fun _ => True) (rangeListBucketC (q + 1)) (fun ρS vr => vr.2 = (envHd (envTl ρS)).2) 0 :=
    .direct ((RedFSAuthBody.rangeListBucketC_substOK (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam)
      stage la sIdx qep' qR B0 (q + 1) wf.fitL (Γ' := Γ2S) env2S (exprWk1 (.snd (.var .zero))) rfl
      (fun _ _ => by simp [exprWk1, Expr.renameM, exprFitsW])).conseq (fun _ h => h) (fun ρS _ _ h => by rcases ρS with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.2.2) le_rfl)
  refine sCaseOpt (Bn := 0) (Bs := 0) henv2 rfl (fun _ _ _ => trivial) ?_ ?_
  · exact sRet henv2 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ2 hp2 => by
      rcases ρ2 with _ | ⟨⟨_, r1⟩, _⟩; obtain ⟨⟨_, _, hMb1, hR1⟩, _⟩ := hp2
      dsimp only [env2]; rw [evalEnvMap_liftEnvFst]; simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]
      exact ⟨hNoneCr, hMb1, hR1⟩
  · refine sBind (Bk := 0) (hRng.conseq (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl) (sIte (Bc := 0) (Bd := 0) henvRng rfl ?_ ?_ ?_)
    · intro _ _ _
      refine ⟨⟨trivial, trivial⟩, wf.fitL, trivial, trivial, fun _ _ _ => ⟨⟨⟨trivial, trivial⟩, ?_⟩, by split_ifs <;> trivial⟩⟩
      cases _ : ((compilePureAuxExpr M (.tget (.fst .v2) .v0 : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) _ _)).eval _) with
      | none => exact trivial
      | some _ => exact ⟨trivial, by cases _ : ((compilePureAuxExpr M _).eval _) <;> trivial⟩
    · exact sRet henvRng rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρRng hpRng => by
        rcases ρRng with _ | ⟨⟨_, rRng⟩, _ | ⟨_, _ | ⟨⟨_, r1⟩, _⟩⟩⟩
        obtain ⟨⟨⟨⟨_, _, hMb1, hR1⟩, _⟩, hrEq⟩, _⟩ := hpRng; have hrEq' : rRng = r1 := hrEq; subst hrEq'
        dsimp only [env2S, env2]; rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        simp only [compilePureAuxExpr, Expr.eval, Expr.v2, mapVarAux, env_cons_get_zero, env_cons_get_succ]; exact ⟨hNoneCr, hMb1, hR1⟩
    · exact sRet henvRng rfl rfl
        (fun _ _ _ => by
          refine ⟨⟨⟨trivial, trivial, trivial, trivial, ?_⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩
          refine ⟨⟨trivial, trivial⟩, wf.fitL, trivial, trivial, fun _ _ _ => ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, ?_⟩⟩⟩
          cases _ : ((compilePureAuxExpr M (.tget (.fst .v2) .v0 : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) _ _)).eval _) with
          | none => exact trivial
          | some _ => exact ⟨trivial, by cases _ : ((compilePureAuxExpr M _).eval _) <;> trivial⟩)
        (fun ρRng hpRng => by
          rcases ρRng with _ | ⟨⟨rng, rRng⟩, _ | ⟨ssReal, _ | ⟨⟨ssOut, r1⟩, _ | ⟨⟨t3, r0⟩, ρ⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨hp1, hvSOpt, hMb1, hR1⟩, hSomeEq⟩, hrEq⟩, _⟩ := hpRng; have hrEq' : rRng = r1 := hrEq; subst hrEq'
          simp only [envTl_cons, envHd_cons] at hp1 hSomeEq; dsimp only [env2] at hSomeEq; rw [evalEnvMap_liftEnvFst] at hSomeEq
          simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero] at hSomeEq
          have hvSLen := hvSOpt ssReal hSomeEq; have hVp := hp1.2.1; have hVpFit := hp1.2.2.1
          let vp0 := t3.2.2; let vR0c := vp0.2.2.2.1; let fUnl := unliftVRFn vR0c
          let vR' := (rng.take (q + 1)).foldr (fun t acc => Function.update acc t (fUnl t)) (fun _ => none)
          have hvR'_or : ∀ m, vR' m = none ∨ vR' m = fUnl m := foldr_tset_eq_none_or fUnl (rng.take (q + 1))
          rw [eval_pair_aux M]; dsimp only [env2S, env2]; rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
          have h2Eq : (compilePureAuxExpr M (.snd .v2 : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) (.list .nat :: Γ2S) _)).eval
              (.cons rng (.cons ssReal (.cons ssOut (.cons t3 (evalEnvMap envMap ρ))))) = ssOut.2 := by
            simp only [compilePureAuxExpr, Expr.eval, Expr.v2, mapVarAux, env_cons_get_zero, env_cons_get_succ]
          refine ⟨?_, h2Eq.symm ▸ hMb1, hR1⟩
          intro stOut hstOut
          change some ((compilePureAuxExpr M (realPartyE _ _ _ _ _)).eval _) = some stOut at hstOut
          rw [eval_realPartyE M, eval_unliftMultiBucketVRE M] at hstOut
          simp only [vpVR, vpΓ, vpRoot, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v3, mapVarAux, env_cons_get_zero, env_cons_get_succ] at hstOut
          cases hstOut
          have hU1Fit : Fits w (used + 1) := fits_mono (huLe.trans (Nat.le_succ q)) wf.fitL
          refine ⟨le_trans (RedFSAuthPosts.encode_opt_partyState_le_fig8CrCap_of_vSLen _ q hPt hvSLen
              (lt_of_le_of_lt (hVp.1.trans (Nat.le_succ _)) (lt_of_lt_of_le hU1Fit hpow192))
              (hVp.1.trans (by omega : used ≤ q + 10)) ?_ ?_ ?_) (Nat.le_add_left _ _),
            fun m hm => by change vR' m = none; rcases hvR'_or m with hn | hf; exact hn; rw [hf]; exact unliftVRFn_eq_none (hVp.2.2.2.1 m hm)⟩
          · intro m _ rs hrs
            obtain ⟨rv, hrvEq, rfl⟩ := unlift_foldr_map_eq_some ReductionDsl.fsRecvStOfV vR0c (rng.take (q + 1)) m rs hrs
            exact lt_of_lt_of_le (fits_mono (((hVp.2.2.2.2.2.1 m rv hrvEq).1.trans (Nat.mul_le_mul_right _ (by omega : used ≤ 2 * q + 1))).trans
              ((le_max_left _ fsCapNat).trans (Nat.le_trans (Nat.le_add_right _ maxForwardJumps) (Nat.le_add_right _ 2)))) wf.fitMaxAcc) hpow192
          · intro m hm rs hrs kp hkp
            obtain ⟨rv, hrvEq, rfl⟩ := unlift_foldr_map_eq_some ReductionDsl.fsRecvStOfV vR0c (rng.take (q + 1)) m rs hrs
            have hTblFit := hVpFit.2.2.2.1 m (fits_mono ((Nat.le_of_lt_succ hm).trans (hVp.1.trans (Nat.le_succ _))) hU1Fit)
            dsimp only [vR0c, vp0] at hrvEq; rw [hrvEq] at hTblFit; exact lt_of_lt_of_le (hTblFit.2.2.2 kp hkp).1 hpow192
          · change ((List.range (vp0.2.2.2.2.2.2 + 1)).map fun m => match (vR' m).map ReductionDsl.fsRecvStOfV with | none => 0 | some rs => rs.skippedKeys.length).sum ≤ (q + 2) * maxForwardJumps
            refine le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun m _ => by cases vR' m <;> rfl)))
              ((sum_unlift_vR_le (fun (rv : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rv.2.2.length) vR0c vR' hvR'_or _).trans
                (le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun m _ => by dsimp only [vR0c, vp0]; cases t3.2.2.2.2.2.1 m with | none => rfl | some s => cases s <;> rfl)))
                  (hVp.2.2.2.2.2.2.trans (Nat.mul_le_mul_right _ (by omega : used ≤ q + 2))))))

/-- `SubstSrcOK` for `fsMultiBucketAuthRevealC (q + 1) gMain la tL`:
runs at most 1 `.cs` router query (`qB .cs` total dynamic work!), `rangeListBucketC (q + 1)` (`0` work),
and `unliftMultiBucketVRE` (`0` work), establishing `SrcROutOK` on `.cr`! -/
theorem fsMultiBucketAuthRevealC_ok {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey}
    (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)}
    {stage la gMain : Bool} {sIdx qep' qR B0 : ℕ} {tL : Option ℕ}
    (wf : FsAuthWordFit ℓ w n q qep' tL)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf (pos_of_ramWordWindow hWin) Ans Wd stage la sIdx qR RInv QPre QPost qB)
    {used : ℕ} (huLe : used + 1 ≤ q)
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → QPre .cs u x)
    (hQPost_cs : ∀ u < 2 * q, ∀ (x : ℕ × Unit) y1,
      QPost .cs u x y1 →
      (x.1 = sIdx ∧ fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .cs)) () y1) ∨
      (x.1 ≠ sIdx ∧ LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .cs () y1))
    {Γ : List (Ty (FsMultiSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄,
      Var (mapCtx
        (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0).fSort
        (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (hr : isWireOnly rExpr = true)
    (hE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsMultiHsRawTy ℓ Pt))
    (ctxE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthGsRawTy ℓ Pt))
    (pE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (vpE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsAuthVpRawTy ℓ Pt))
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hvpNo : noOpExpr vpE = true)
    (p : Party)
    {P : Env Δ → Prop}
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr M (.pair hE (.pair ctxE vpE)))
        (evalEnvMap envMap ρ))
    (hPre : ∀ ρ, P ρ →
      let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
      let ρ₀ := evalEnvMap envMap ρ
      let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
      let h0 := (compilePureAuxExpr M hE).eval ρ₀
      let vp0 := (compilePureAuxExpr M vpE).eval ρ₀
      MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 1) (used + 1) used h0 ∧
      VpReachOK sIdxCap used vp0 ∧
      ValFitsW w (aEnc ℓ Pt) (FsAuthVpTy ℓ Pt) vp0 ∧
      (∃ u ≤ 2 * used, RInv u (rExpr.eval ρ))) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := Γ) envMap rExpr P
      (fsMultiBucketAuthRevealC (q + 1) gMain la tL hE ctxE pE vpE)
      (fun _ v =>
        SrcROutOK (ℓ := ℓ) (Pt := Pt)
          (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
          (.inr p) (.inr v.1.1) ∧
        MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (used + 1) (used + 1) used v.1.2 ∧
        (∃ u' ≤ 2 * (used + 1), RInv u' v.2))
      (qB .cs) := by
  intro hw0 M mapSamp qImpl sIdxCap
  have henv1 := isWireOnly_liftEnvFst (a := mapTy M.fSort (CrTup3T ℓ Pt)) (rStTy := routerStTy ℓ Pt) henv
  have hNoneCr : SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2)) (.inr p) (.inr none) := fun _ h => nomatch h
  refine sBind (Bc := 0) (Bk := qB .cs)
    (sRet henv hr (by simp [noOpExpr, hhNo, hctxNo, hvpNo]) hFit
      (fun ρ hp => by dsimp only [RevealP1]; rw [eval_pair_aux M, eval_pair_aux M]; exact hPre ρ hp)
      (Q := fun _ v => RevealP1 (w := w) (q := q) (qep' := qep') RInv used v.1 v.2))
    (SubstSrcOK.conseq (B' := qB .cs) ?_ (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
  refine sIte (Bc := 0) (Bd := qB .cs) henv1 rfl
    (fun _ _ _ => ⟨trivial, OuterDFEnginePureSOK.exprFitsW_orE ⟨trivial, wf.fitTH⟩ ⟨OuterDFEnginePureSOK.exprFitsW_maxN trivial trivial, wf.fitTH⟩⟩)
    (sRet henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨⟨t3, r0⟩, ρ⟩; rw [evalEnvMap_liftEnvFst]
      simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero]
      obtain ⟨u, hu, hri⟩ := hp1.1.2.2.2; exact ⟨hNoneCr, hp1.1.1, u, hu.trans (by omega), hri⟩)
    (sBind (Bk := 0)
      ((fsMultiBucketAuthRevealC_ssStep_ok (B0 := B0) hWin wf hc huLe hQPre_cs hQPost_cs envMap henv).conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      ((fsMultiBucketAuthRevealC_afterSs_ok (Ans := Ans) (Wd := Wd) (stage := stage) (la := la) (sIdx := sIdx) (qR := qR) (B0 := B0)
        hWin hPt wf (RInv := RInv) huLe envMap henv p).conseq (fun _ hp2 => ⟨hp2.1.1, hp2.2⟩) (fun _ _ _ h => h) le_rfl))

/-- Full **`.cr` (`arm 4`)** `SubstOK` discharge via `mkHandle5Arm_cr_substOK`. -/
theorem redFSAuth_cr_arm_ok {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert (idsOf idA idB) (pos_of_ramWordWindow hWin)
      (fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none
        (A := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
        (fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) (pos_of_ramWordWindow hWin) hLawfulPt
          C K Dh encPt encT decT lam)
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      stage la ((q + 1) * (t - healEpoch tL) + j) (min (2 * q) (q + 2))
      RInv QPre QPost qB)
    (hRInv_of : ∀ u ≤ 2 * q, ∀ r, RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r → RInv u r)
    (hRInv_to : ∀ u ≤ 2 * q, ∀ r, RInv u r → RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r)
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → QPre .cs u x)
    (hQPost_cs : ∀ u < 2 * q, ∀ (x : ℕ × Unit) y1,
      QPost .cs u x y1 →
      (x.1 = (q + 1) * (t - healEpoch tL) + j ∧
        fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .cs)) () y1) ∨
      (x.1 ≠ (q + 1) * (t - healEpoch tL) + j ∧
        LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .cs () y1))
    {xS : ℕ} (hxSCr : qB .cs ≤ xS)
    {k : ℕ} (hk : k < q) (p : Party) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    let idOf := idsOf idA idB
    let gMain := decide (j = 0)
    let par := decide (Party.senderOf t == .A)
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
            (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
      (fun ρ =>
        FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
          (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
          (.cons ((fig8SmCodec ℓ Pt).qenc (.inr p)) .nil) ∧
        (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
      (Comp.wkTop3 (compilePureAuxComp M R.handle))
      (fun _ v =>
        FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
          ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
        SrcROutOK (ℓ := ℓ) (Pt := Pt)
          (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
          (.inr p) v.1.1) xS := by
  intro hw0 Ans hfin qc Wd B0 sIdx qR idOf gMain par M R mapSamp qImpl env3
  have wf := fsAuthWordFit_of_bounds hWin.1 hℓ hW hqep' htL
  let used : ℕ := q - (k + 1)
  have huEq : q - k = used + 1 := by dsimp only [used]; omega
  have huLe : used + 1 ≤ q := by dsimp only [used]; omega
  have hU1Fit : Fits w (used + 1) := fits_mono (huLe.trans (Nat.le_succ q)) wf.fitL
  let sIdxCap : ℕ := (q + 1) * (qep' + 2) + (q + 1) + 1
  let maxAccCap : ℕ := max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
  let esRawT := TrEsRawT ℓ Pt; let qSumRawT := TrQSumRawT ℓ Pt; let psRawT := TrPsRawT ℓ Pt
  let r0RawT : Ty (FsMultiSig ℓ Pt) := .opt (.prod (.prod .nat (.opt (.base .t))) (.base .ct))
  let r2RawT : Ty (FsMultiSig ℓ Pt) := .opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))
  let rawHandleOutT : Ty (FsMultiSig ℓ Pt) :=
    .prod (.sum (.sum (.sum (.sum r0RawT r0RawT) r2RawT) r2RawT) (.opt psRawT)) (.prod esRawT (.opt .nat))
  refine RedFSAuthReach.mkHandle5Arm_cr_substOK (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
    (adσ := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (bQ := (fig8SmCodec ℓ Pt).Q)
    (esT := esRawT) (q0T := TrQ0RawT ℓ Pt) (q1T := TrQ1RawT ℓ Pt) (q2T := TrQ2RawT ℓ Pt) (q3T := TrQ2RawT ℓ Pt) (q4T := .bool)
    (r0T := r0RawT) (r1T := .prod (.prod .nat (.opt (.base .t))) (.base .ct))
    (r2T := r2RawT) (r3T := r2RawT) (r4T := .opt psRawT) M mapSamp qImpl _ _ _ _ (idOf .A, idOf .B) (partyToBool p)
    (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1))
    (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k)
    (SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2)) (.inr p)) xS ?_
  dsimp only
  let QrawCr := fun (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (FsAuthStTy ℓ Pt)) (routerStTy ℓ Pt)).denote) =>
    FsAuthGsInv sIdxCap qep' (q - k) (q - k) maxAccCap v.1.2.1.1 ∧
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (q - k + 1) (q - k + 1) (q - k) v.1.2.1.2.1 ∧
    (∃ u' ≤ 2 * (q - k), RouterStInv (fsAuthCapK ℓ) u' (maxWNat w) v.2) ∧
    SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2)) (.inr p) v.1.1
  apply sWithFitsConseq (Qraw := QrawCr)
  case hQ => intro v ⟨hGs, hMb, hR, hSrc⟩ ⟨⟨_, hFitS⟩, hFitR⟩; exact ⟨FsAuthReach.ofInv hFitS hFitR hGs hMb hR, hSrc⟩
  let top3 := RedFSAuthReach.envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    (a := mapTy M.fSort (.prod esRawT (.opt .nat))) (b := mapTy M.fSort qSumRawT)
    (d := .prod IdKey IdKey) (x := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)
  have henvArm := isWireOnly_liftEnv1 (a := mapTy M.fSort .bool)
    (isWireOnly_liftEnvFst (a := mapTy M.fSort (.prod esRawT (.prod (.opt .nat) qSumRawT))) (rStTy := routerStTy ℓ Pt)
      (RedFSAuthReach.isWireOnly_envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (a := mapTy M.fSort (.prod esRawT (.opt .nat))) (b := mapTy M.fSort qSumRawT)
        (d := .prod IdKey IdKey) (x := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)))
  have henvRev := isWireOnly_liftEnvFst (a := mapTy M.fSort (CrOutRevT ℓ Pt)) (rStTy := routerStTy ℓ Pt) henvArm
  have henvRevS := isWireOnly_liftEnv1 (a := mapTy M.fSort psRawT) henvRev
  have hNoneCr : SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2)) (.inr p) (.inr none) := fun _ h => nomatch h
  let ΓArmCr : List (Ty (FsMultiSig ℓ Pt)) := [.bool, .prod esRawT (.prod (.opt .nat) qSumRawT), .prod esRawT (.opt .nat), qSumRawT]
  let envArmCr := liftEnv1 (a := mapTy M.fSort .bool) (liftEnvFst (a := mapTy M.fSort (.prod esRawT (.prod (.opt .nat) qSumRawT))) (rStTy := routerStTy ℓ Pt) top3)
  let ΔArmCr : List (Ty (atomicSig ℓ Pt)) :=
    [mapTy M.fSort .bool, .prod (mapTy M.fSort (.prod esRawT (.prod (.opt .nat) qSumRawT))) (routerStTy ℓ Pt),
     .prod (mapTy M.fSort (.prod esRawT (.opt .nat))) (routerStTy ℓ Pt),
     .prod (mapTy M.fSort qSumRawT) (routerStTy ℓ Pt), .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
     .prod (.prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (routerStTy ℓ Pt), (fig8SmCodec ℓ Pt).Q]
  let rArmCr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) ΔArmCr (routerStTy ℓ Pt) := exprWk1 (.snd (.var .zero))
  have hRevCall := fsMultiBucketAuthRevealC_ok (la := la) (gMain := gMain) (B0 := B0)
    hWin hPt wf hc huLe hQPre_cs hQPost_cs (Γ := ΓArmCr) envArmCr rArmCr henvArm rfl
    (esH (.fst .v1)) (esG (.fst .v1)) .v0 (pGet (cGsSt (esG (.fst .v1))) .v0) rfl rfl rfl p
    (P := fun ρ2 => let ρ1 := envTl ρ2; FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
      ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), (idOf .A, idOf .B)), (envHd ρ1).2))
    (fun _ _ _ => ⟨trivial, trivial, OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial⟩)
    (fun ρ2 hReach => by
      rcases ρ2 with _ | ⟨p0, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩
      dsimp only [envArmCr, rArmCr, exprWk1, Expr.renameM]; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      simp only [esH, esG, cGsSt, pGet, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, mapVarAux, env_cons_get_zero, env_cons_get_succ]
      have hInv0 := hReach.toInv; obtain ⟨u, hu, hri0⟩ := hInv0.2.2
      exact ⟨hInv0.2.1, by cases p0; exact hInv0.1.vpA; exact hInv0.1.vpB,
        by cases p0; exact hReach.valFits_s.1.1.1.1; exact hReach.valFits_s.1.1.1.2, u, hu, hRInv_of u (hu.trans (by omega)) r0 hri0⟩)
  refine sIte (M := M) (Bc := 0) (Bd := qB .cs) henvArm rfl
    (fun _ _ _ => OuterDFEnginePureSOK.exprFitsW_orE trivial (OuterDFEnginePureSOK.exprFitsW_orE trivial
      ⟨⟨trivial, trivial⟩, ⟨wf.fitL, trivial, fun _ _ => OuterDFEnginePureSOK.exprFitsW_boolEq trivial trivial⟩,
       ⟨wf.fitL, trivial, fun _ _ => ⟨OuterDFEnginePureSOK.exprFitsW_boolEq trivial trivial, ⟨⟨trivial, trivial⟩, ⟨OuterDFEnginePureSOK.exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩⟩⟩⟩))
    (sRet (M := M) henvArm rfl rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) fun ρ2 hp2 => by
      rcases ρ2 with _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩; obtain ⟨⟨hReach, _, _⟩, _⟩ := hp2
      dsimp only [exprWk1, Expr.renameM]; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      simp only [compilePureAuxExpr, Expr.eval, Expr.v1, mapVarAux, env_cons_get_zero, env_cons_get_succ]
      have hM := (hReach.mono_le (Nat.le_succ k)).toInv; exact ⟨hM.1, hM.2.1, hM.2.2, hNoneCr⟩)
    ?_ (le_trans (Nat.zero_max _).le hxSCr)
  let ΓRev : List (Ty (FsMultiSig ℓ Pt)) := CrOutRevT ℓ Pt :: ΓArmCr
  let envRev := liftEnvFst (a := mapTy M.fSort (CrOutRevT ℓ Pt)) (rStTy := routerStTy ℓ Pt) envArmCr
  let ΓRevS : List (Ty (FsMultiSig ℓ Pt)) := psRawT :: ΓRev
  let envRevS := liftEnv1 (a := mapTy M.fSort psRawT) envRev
  refine sBind (M := M) (Bk := 0) (hRevCall.conseq (fun _ hp => hp.1.1) (fun _ _ _ h => h) le_rfl)
    (sCaseOpt (M := M) (Bn := 0) (Bs := 0) henvRev rfl (fun _ _ _ => trivial) ?_ ?_ le_rfl) (Nat.add_zero _).le
  · exact SubstSrcOK.ret_noOp (A := Ans) (Wd := Wd) (M := M) (mapSamp := mapSamp) (qImpl := qImpl)
      (Γ := ΓRev) (t := rawHandleOutT) (envMap := envRev) (rExpr := .snd (.var .zero))
      (e := .pair (.inr .none) (.pair (esMk (esG (.fst .v2)) (.snd .v0) (.bool true)) (.fst (.snd .v2))))
      henvRev rfl rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩) fun ρR hpR => by
      rcases ρR with _ | ⟨⟨_, rR⟩, _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩⟩
      obtain ⟨⟨⟨⟨hReach, _, _⟩, _⟩, _, hMb1, ⟨u', hu', hri'⟩⟩, _⟩ := hpR
      dsimp only [envRev, envArmCr]
      rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      simp only [esMk, esG, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v2, mapVarAux, env_cons_get_zero, env_cons_get_succ]
      exact ⟨(hReach.mono_le (Nat.le_succ k)).toInv.1,
        huEq ▸ hMb1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
        ⟨u', huEq ▸ hu', hRInv_to u' (hu'.trans (by omega)) rR hri'⟩, hNoneCr⟩
  · exact SubstSrcOK.ret_noOp (A := Ans) (Wd := Wd) (M := M) (mapSamp := mapSamp) (qImpl := qImpl)
      (Γ := ΓRevS) (t := rawHandleOutT) (envMap := envRevS) (rExpr := exprWk1 (.snd (.var .zero)))
      (e := .pair (.inr (.some .v0))
        (.pair (esMk (cAfterCorrE (q + 1) (esG (.fst .v3)) .v2) (.snd .v1) (esAbort (.fst .v3)))
          (.fst (.snd .v3))))
      henvRevS rfl rfl
      (fun ρRS hpRS _ => by
        rcases ρRS with _ | ⟨stOut, _ | ⟨⟨rv0, _⟩, _ | ⟨p0, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩
        obtain ⟨⟨⟨⟨hReach, _, _⟩, _⟩, _, _, _⟩, _⟩ := hpRS
        dsimp only [envRevS, envRev, envArmCr]
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        exact ⟨trivial, ⟨cAfterCorrE_fsAuth_fits (Γ := ΓRevS)
          (opM := M.opMacro) (smpM := M.sampMacro) (qryM := M.queryMacro) wf.fitL hU1Fit (esG (.fst .v3)) .v2
          (.cons stOut (.cons rv0 (.cons p0 (.cons (es0, win0, q0) (evalEnvMap top3 tail))))) trivial trivial hReach.toInv.1,
          trivial, trivial⟩, trivial⟩)
      (fun ρRS hpRS => by
        rcases ρRS with _ | ⟨stOut, _ | ⟨⟨⟨revOpt1, revH⟩, rR⟩, _ | ⟨p0, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩
        obtain ⟨⟨⟨⟨hReach, _, _⟩, _⟩, hSrc, hMb1, ⟨u', hu', hri'⟩⟩, hSomeEq⟩ := hpRS
        simp only [envTl_cons, envHd_cons] at hReach hSrc hMb1 hri' hSomeEq
        rw [evalEnvMap_liftEnvFst] at hSomeEq
        simp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, env_cons_get_zero] at hSomeEq; subst hSomeEq
        dsimp only [envRevS, envRev, envArmCr, exprWk1, Expr.renameM]; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        have hGs' := cAfterCorrE_fsAuth_inv (q := q) (Γ := ΓRevS)
          (opM := M.opMacro) (smpM := M.sampMacro) (qryM := M.queryMacro) (esG (.fst .v3)) .v2
          (.cons stOut (.cons (some stOut, revH) (.cons p0 (.cons (es0, win0, q0) (evalEnvMap top3 tail))))) hReach.toInv.1
        rw [eval_pair_aux M]; dsimp only [esMk, esAbort, compilePureAuxExpr, Expr.eval]
        simp only [Expr.v0, Expr.v1, Expr.v3, env_cons_get_zero, env_cons_get_succ]
        exact ⟨huEq ▸ hGs', huEq ▸ hMb1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
          ⟨u', huEq ▸ hu', hRInv_to u' (hu'.trans (by omega)) rR hri'⟩, hSrc⟩)

/-! ### Polymorphic + Concrete **`hTrCr`** Combiners & `Wd.q` Helpers -/

/-- Concrete `Wd.q` bound on `(sessDynKit … fsQC).W` for `.cs ()` (`≤ 68 * 2 ^ 12 + w + 6485`). -/
theorem fsAuth_wd_cs_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W.q (.inr (.inr .cs)) () ≤
      68 * 2 ^ 12 + w + 6485 := by
  intro hw0 Ans hfin qc
  exact fsQC_cs_XQ_le hw0 n q

/-- Concrete `Wd.q` bound on `(sessDynKit … fsQC).W` for `.tr x2` whenever `x2.1.1 < 2 ^ 192`
and `(BitCodec.encode (lpubOfV x2.2.1, x2.2.2)).length ≤ sessSendMaxF8 ℓ`. -/
theorem fsAuth_wd_tr_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote)
    (hhdr : x2.1.1 < 2 ^ 192)
    (hpm : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x2.2.1, x2.2.2)).length ≤
      sessSendMaxF8 ℓ) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W.q (.inr (.inr .tr)) x2 ≤
      6756 * ℓ + w + 2 ^ 32 := by
  intro hw0 Ans hfin qc
  have htr := fsQC_tr_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 n q x2
  have hH1 := RedFSAuthPosts.encode_nat_length_le_of_lt_pow hhdr
  have hH2 : (BitCodec.encode x2.1.2).length ≤ 768 + 1 :=
    RedFSAuthPosts.encode_option_length_le x2.1.2 fun p _ => hPt p
  have hDomLen :
      (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .tr x2) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
      6 + (BitCodec.encode x2.1.1).length + (BitCodec.encode x2.1.2).length + sessSendMaxF8 ℓ := by
    rw [encode_sum_inr, List.length_cons]
    change (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (x2.1, (lpubOfV x2.2.1, x2.2.2)))))) : (FsG Pt ℓ).Domain)).length + 1 ≤ _
    rw [encode_sum_inl, List.length_cons, encode_sum_inl, List.length_cons,
      encode_sum_inl, List.length_cons, encode_sum_inl, List.length_cons,
      encode_sum_inl, List.length_cons, encode_prod_length]
    dsimp only
    rw [encode_prod_length]
    omega
  dsimp only [sessSendMaxF8] at hDomLen
  have : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  exact htr.trans (by omega)

/-- Polymorphic **`hTrCr`** combiner over arbitrary `(RInv, QPre, QPost, qB)` satisfying 1-line
bridges to `(RouterRInv, LocalRouterIn, LocalRouterOut)`. -/
theorem redFSAuth_hTrCr_of_router {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert (idsOf idA idB) (pos_of_ramWordWindow hWin)
      (fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none
        (A := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
        (fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) (pos_of_ramWordWindow hWin) hLawfulPt
          C K Dh encPt encT decT lam)
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      stage la ((q + 1) * (t - healEpoch tL) + j) (min (2 * q) (q + 2))
      RInv QPre QPost qB)
    (hRInv_of : ∀ u ≤ 2 * q, ∀ r, RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r → RInv u r)
    (hRInv_to : ∀ u ≤ 2 * q, ∀ r, RInv u r → RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r)
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → QPre .cs u x)
    (hQPre_tr : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → x.2.1.1 < 2 ^ 192 →
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.2.1, x.2.2.2)).length ≤ sessSendMaxF8 ℓ →
      LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .tr x.2 → QPre .tr u x)
    (hQPost_cs : ∀ u < 2 * q, ∀ (x : ℕ × Unit) y1,
      QPost .cs u x y1 →
      (x.1 = (q + 1) * (t - healEpoch tL) + j ∧
        fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .cs)) () y1) ∨
      (x.1 ≠ (q + 1) * (t - healEpoch tL) + j ∧
        LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .cs () y1))
    (hQPost_tr : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) y1,
      QPost .tr u x y1 →
      (x.1 = (q + 1) * (t - healEpoch tL) + j ∧
        fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .tr)) x.2 y1) ∨
      (x.1 ≠ (q + 1) * (t - healEpoch tL) + j ∧
        LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .tr x.2 y1))
    {xS : ℕ} (hxS : qB .cs + qB .tr + redFSAuthTrLocalB ℓ w q ≤ xS) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    let idOf := idsOf idA idB
    let gMain := decide (j = 0)
    let par := decide (Party.senderOf t == .A)
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
            (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
    ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
      ((∃ p m rOpt, tq = .inl (.inl (.inl (.inl (p, m, rOpt))))) ∨
       (∃ p, tq = .inr p)) →
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
        (fun ρ =>
          FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
            (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
            (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        (Comp.wkTop3 (compilePureAuxComp M R.handle))
        (fun _ v =>
          FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
            ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
          SrcROutOK (ℓ := ℓ) (Pt := Pt)
            (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
            tq v.1.1) xS := by
  intro hw0 Ans hfin qc Wd B0 sIdx qR idOf gMain par M R mapSamp qImpl env3 k hk tq hQin hArm
  rcases hArm with ⟨p, ⟨pub, m⟩, rOpt, rfl⟩ | ⟨p, rfl⟩
  · exact redFSAuth_tr_arm_ok hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
      stage la j qep' tL t hqep' htL hc hRInv_of hRInv_to hQPre_cs hQPre_tr hQPost_tr hxS
      hk p pub m rOpt hQin
  · exact redFSAuth_cr_arm_ok hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
      stage la j qep' tL t hqep' htL hc hRInv_of hRInv_to hQPre_cs hQPost_cs (by omega) hk p

/-- Concrete external-session `Wd.q` budget map for `FsAuthQPre`. -/
@[expose] def FsAuthBext (ℓ w n q : ℕ) : FSHdrTag → ℕ
  | .cs => 68 * 2 ^ 12 + w + 6485
  | .tr | .ch => 6756 * ℓ + w + 2 ^ 32
  | .cr => 2 ^ 36 * (q + 2)
  | .dl | .ij => 400 * n + 10000 * ℓ + w + 2 ^ 32

/-- Concrete `QPre` matching KIT's `RouterQuerySessOK` + C7B's `RedFSAuthDlIj`. -/
@[expose] def FsAuthQPre {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    (Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0)
    (sIdx : ℕ) (g : FSHdrTag) (u : ℕ)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote) : Prop :=
  u < 2 * q ∧
  (x.1 = sIdx → Wd.q (.inr (.inr (toFsTag g))) x.2 ≤ FsAuthBext ℓ w n q g) ∧
  (x.1 ≠ sIdx → LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) g x.2)

/-- Concrete `QPost` matching KIT's `RouterQuerySessOK` + C7B's `RedFSAuthDlIj`. -/
@[expose] def FsAuthQPost {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (sIdx : ℕ) (g : FSHdrTag) (u : ℕ)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote)
    (y1 : ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) y1 ∧
  ((x.1 = sIdx ∧ fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr (toFsTag g))) x.2 y1) ∨
   (x.1 ≠ sIdx ∧ LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u g x.2 y1))


end TrCrDischarge

end Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr
