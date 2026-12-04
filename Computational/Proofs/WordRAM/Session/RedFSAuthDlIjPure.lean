/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly, noOpExpr, and RedFSAuth4ArmCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthReach  -- proof-setup: allow-public-import FsAuthReach and RouterQueryCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstSrcOK and liftReE appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompFitsVal  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Compile.Fits  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Native.SessAnsBridge  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthFsRecvLift  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK  -- proof-setup: allow-public-import helper types and defs appear in shard theorem signatures

public import Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire  -- proof-setup: allow-public-import sibling shard of RedFSAuthDlIj; shared definitions appear in shard theorem signatures
public import Computational.Proofs.WordRAM.Session.AutoSessRestRedFs  -- proof-setup: allow-public-import shared FsSig/FsHsRaw/mkFsBundle/multi-bucket certs

/-!
# `#47 redFSAuth` Receive-Side Invariants & Pure `SessOK` Helpers (`Session/RedFSAuthDlIjPure`, C7C)

**Not trusted.** §3a `FsAuthStepBudget`, `VpInv`/`MbHsInv`/`GsInv`/`MsgOutOK`, and pure `fsMultiPureAuxBundle` `SessOK` certificates (Shard 2/5 of `RedFSAuthDlIj`, ≤3000 lines, 0 raises).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey)
open CryptoGames.SM (RecvResult admissibleLastLeakGuesses boolEq healedByE isSomeE leN ltOptE
  maxAccGet maxAccSet maxN minN orE otherE pGet pSet posEpoch posEq posIdx posSender posTy
  senderOfE sendsInE validGuessE)
open CryptoGames.SM.Construction (Header bucketAuthCfgEC healEpoch)
open CryptoGames.SM.Engine (cAcceptE cChallContainsE cDeleteE cGsEpoch cGsMaxAcc cGsSetStP
  cGsSetWin cGsSt cGsTL cGsTrans cGsTy cGsWin cInTransitE cMustBeCorrectE cRecCt cRecMsg cRecPos
  cRecTy cTrivialE commitEC deliverEC esAbort esG esH esMk esSetG esSetH esTy hdrCtEqE injectEC
  optNatLit optTEqE vRecvC vRecvStep1C vpId vpMk vpRoot vpSetVR vpTblTy vpTcur vpTcurNat vpVR
  vpVS vpΓ)
open CryptoVerification.E2E (Bytes idsOf vecU8)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicGroupOp AtomicPtEncOp AtomicPureOp AtomicSymOp B BV128
  BV256 Comp Env Expr IdKey Iface Ops PK PlainT PtT Sig Ty U32 U64 U8 UniformSamplerTag Var
  atomicFig8Ops atomicPureOps atomicSessionOps atomicSig ckaStT fig8CtV fig8HdrT fig8SmCodec
  fsRecvStT fsRrDec fsRrT fsSendStT fsaeadHeaderIface lctT lctV liftRen lpubOfV lpubT lpubV
  partyToBool toLEBytes wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthDlIjPure

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsMultiBucketAuthCommitC
  fsMultiBucketAuthFsRecvC fsMultiBucketAuthStartRecvC fsMultiBucketHsTy fsMultiBucketRedEsTy
  fsMultiBucketSessBookTy fsMultiBucketTransEntryTy fsMultiBucketVpTy fsTransFilterBucketE
  fsTransFindBucketE hooksFSMultiBucketAuthC isHonestHdrMultiBucketE lookupMultiBucketFC mbHsBook
  mbHsCache mbHsGetBookAt mbHsLfWin mbHsMk mbHsSessionsTbl mbHsSetBookAt mbHsSetLfWin
  mbHsSetSessionsAt mbHsSetTableAt mbHsTableTbl pbaTableEntryTy pbaTableLookupE postLeakBucketE
  redFSAuthMultiBucketProg regSessMultiBucketE sessionsAppendOneBucketE sessionsIdxOfBucketE
  sessionsLenBucketE sessionsMemBucketE validGuessBucketParAuthE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl encode_sum_inr encode_unit_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (ckaRecvExpr eqEExpr eqMExpr eqPtExpr
  fsInitRecvExpr fsRecvExpr prngUpExpr)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 envId1 evalEnvMap
  evalEnvMap_liftEnv1 evalEnvMap_liftEnv2 evalEnvMap_liftEnvFst exprWk1 fsMultiPureAuxBundle
  fsaeadMultiAtomicIface liftEnv1 liftEnv2 liftEnvFold liftEnvFst routerQueryMacro routerStTy
  substExpr substExpr_eval toFsTag)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length
  encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.RedFSAuthFsRecvLift (fsRecvExpr_fits_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsCertAns_sat_ofCapAndNat fsQC_dl_XQ_le
  fsQC_ij_XQ_le fsQC_prim_XQ_le_opCap fsQC_samplePt_XQ_le_opCap)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length optPtBitsLe ptEncTag
  pureOpSite symTag valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessBaseWireBij sessPtIface sessReSampFn
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree SessOK.liftRe_ret liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8XS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsChalQC_tight mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (eval_maxAccSet_fst
  eval_maxAccSet_snd eval_maxN eval_pSet exprFitsW_boolEq exprFitsW_cAcceptE
  exprFitsW_cDeleteE exprFitsW_healedByE exprFitsW_isSomeE exprFitsW_leN
  exprFitsW_ltOptE exprFitsW_maxAccGet exprFitsW_minN exprFitsW_orE exprFitsW_pGet exprFitsW_pSet
  exprFitsW_posEq exprFitsW_sendsInE exprFitsW_validGuessE foldr_filter_length_le foldr_filter_mem)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_add liftReE_and liftReE_bool
  liftReE_callPureMacroAux liftReE_caseOpt liftReE_cons liftReE_eqN liftReE_findB liftReE_fst
  liftReE_inl liftReE_inr liftReE_ite liftReE_letE liftReE_lt liftReE_mulK liftReE_nat liftReE_nil
  liftReE_none liftReE_not liftReE_pair liftReE_snd liftReE_some liftReE_sub liftReE_tget
  liftReE_tset liftReE_var qFree_extract)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimQueryBnd aEnc_bv_len_bv256
  aEnc_bv_len_u32 aEnc_plain_len ckaRecvExpr_ok encode_idKey_length encode_opt_bv_length
  encode_opt_bytes_le eqEExpr_ok eqMExpr_ok eqPtExpr_ok fitsBytesHead_bytes fitsBytesHead_io
  fitsBytesHead_plain fits_mono fsInitRecvExpr_ok prngUpExpr_ok sessOpTag_len_grp
  sessOpTag_len_ptEnc sessOpTag_len_sym_hmac1 sessOpTag_len_sym_nonHmac valFitsW_pt)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (exprOps_false_compilePureAuxExpr
  liftReE_foldrB liftReE_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fig8QinVal_of_slice
  fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (SubstOK.of_false env_get_succ env_get_zero
  exprFitsW_of_isWireOnly exprFitsW_substExpr exprWork_of_noOpExpr isWireOnly
  isWireOnly_envFst2 isWireOnly_liftEnv1 isWireOnly_liftEnvFst isWireOnly_renameM
  liftQFree_of_noOpExpr mkHandle5Arm noOpExpr noOpExpr_compilePureAuxExpr noOpExpr_of_isWireOnly
  sessDynKit_ws_eq_6)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (FsMultiCkaRed RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (SrcROutOK encode_nat_length_le_of_lt_pow
  encode_option_length_le encode_option_some_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (FsAuthReach FsAuthStTy LocalRouterIn
  LocalRouterOut RouterRInv SubstSrcOK.query_router_noOp SubstSrcOK.sample_bv256_fsMulti envTop3
  fig8Ct_in_unpack fsAuthCapIn fsAuthCapK fsMultiCodEq fsMultiDomEq isWireOnly_envTop3
  lPubOfExpr_eval_bytes_sum_le localRouterOut_dl_idx_le localRouterOut_ij_idx_le
  mkHandle5Arm_dl_substOK mkHandle5Arm_ij_substOK trans_msg_bytes_le)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterStInv RouterStInv.mono
  le_maxWNat_of_fits lpubShp maxWNat ofCaps wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair SubstSrcOK)
open Computational.Proofs.WordRAM.Session.AutoSessRestRedFs (FsAnsPred FsBookEntRaw
  FsCacheEntRaw FsGsRaw FsHsRaw FsOO FsRecRaw FsRecvTupRaw FsSig FsSiteD FsTblEntRaw
  FsTransEntRaw FsVpRaw liftReE_pureAux_op pbaTableLookupE_ok sNoOp
  sessionsAppendOneBucketE_ok sessionsIdxOfBucketE_ok sessionsLenBucketE_ok
  sessionsMemBucketE_ok)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fs_gsuppFiniteAll_opCap)

open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire (fsRecvExpr_of_primQueryBnd)
attribute [local irreducible]
  Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro

/-! ## §3. Receive-Side Step Budget, Invariants, Pure `SessOK` & `vRecvStep1C` Certificates -/

section DlIjHelpers

/-- Consolidated arithmetic word-width & byte-headroom bundle for `.dl` and `.ij` of
`redFSAuthMultiBucketProg`. -/
structure FsAuthStepBudget (w ℓ n q qep' : ℕ) (tL : Option ℕ) : Prop where
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hℓ : ℓ < 10 ^ 6
  fit2 : Fits w 2
  fitL1 : Fits w (q + 3)
  fitQep : Fits w (qep' + 6)
  fitTL : ∀ x, tL = some x → Fits w (x + 6)
  fitTH : Fits w (healEpoch tL + 6)
  fitB0 : Fits w ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps + 2)
  fitSIdx : Fits w ((q + 1) * (qep' + 2) + (q + 1) + 2)
  fitMaxAcc : Fits w (max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat + maxForwardJumps + 2)
  fitCapK : Fits w (fsAuthCapK ℓ)
  fitCapIn : Fits w (fsAuthCapIn ℓ n)
  headRec : FitsBytesHead w ℓ (2 * 2 ^ 24)
  headMsg : FitsBytesHead w ℓ (2 * (n + 6 * ℓ + 2 ^ 22))
  headBig : FitsBytesHead w ℓ (2 * (n + 6 * ℓ + 2 ^ 24))
  headWire : FitsBytesHead w ℓ (2 * ((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 80)

/-- Derives `FsAuthStepBudget` directly from the `#47 redFSAuth` `Fig8` slice hypotheses
(`RAMWordWindow w`, `ℓ < 10 ^ 6`, `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`,
`qep' ≤ q + 5`, and `tL ∈ admissibleLastLeakGuesses 3 (qep' + 1)`). -/
theorem fsAuthStepBudget_of_fig8 {w ℓ n qep q qep' : ℕ} {tL : Option ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1)) :
    FsAuthStepBudget w ℓ n q qep' tL := by
  have hHead64 := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
  have h2pow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hJ : maxForwardJumps = 25000 := rfl
  have htL_le : ∀ x, tL = some x → x ≤ qep' + 1 := by
    intro x hx
    subst hx
    simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      reduceCtorEq, false_or] at htL
    obtain ⟨m, hm, hmeq⟩ := htL
    cases hmeq
    omega
  have htH_le : healEpoch tL ≤ qep' + 4 := by
    cases h : tL with
    | none => simp [healEpoch]
    | some x =>
      have hx := htL_le x h
      simp only [healEpoch]
      omega
  have hHead' : 1125899906842624 * (q + 2) + 281474976710656 * (q + 2) ^ 2 +
      2048 * (w + 1) * (q + 3) * (n + 1) < 2 ^ w := hHead64
  have h2pow64' : 18446744073709551616 ≤ 2 ^ w := h2pow64
  have hℓ6 : ℓ < 1000000 := hℓ
  clear hHead64 h2pow64 hW htL hℓ
  have hw64 := hWin.1
  have hw192 := hWin.2
  have hwn : 6144 * (w * n) ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
    calc 6144 * (w * n) = 2048 * w * 3 * n := by ring
      _ ≤ 2048 * (w + 1) * (q + 3) * (n + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 2048 (Nat.le_succ w)) (by omega)) (Nat.le_succ n)
  have hn64 : 64 * n ≤ w * n := Nat.mul_le_mul_right n hw64
  have hq2 : 2251799813685248 ≤ 1125899906842624 * (q + 2) := by omega
  have hwℓ : w * ℓ ≤ 192 * 1000000 := Nat.mul_le_mul hw192 (by omega)
  have hwℓ32 : w * (ℓ / 32) ≤ 192 * 31250 := Nat.mul_le_mul hw192 (by omega)
  refine
    { hw64 := hWin.1
      hw192 := hWin.2
      hℓ := hℓ6
      fit2 := by unfold Fits; omega
      fitL1 := by unfold Fits; omega
      fitQep := by unfold Fits; omega
      fitTL := fun x hx => by have := htL_le x hx; unfold Fits; omega
      fitTH := by unfold Fits; omega
      fitB0 := by
        unfold Fits
        rw [hJ]
        calc (q + 1) * (25000 + 1) + 25000 + 2
            = 25001 * q + 50003 := by ring
          _ ≤ 1125899906842624 * q + 2251799813685248 :=
              Nat.add_le_add (Nat.mul_le_mul_right q (by norm_num)) (by norm_num)
          _ = 1125899906842624 * (q + 2) := by ring
          _ < 2 ^ w :=
              Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
                (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hHead')
      fitSIdx := by
        unfold Fits
        have hs1 : (q + 1) * (qep' + 2) + (q + 1) + 2 ≤ (q + 2) * (q + 7) + (q + 2) + 2 :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega))
            (by norm_num)
        have hs2 : (q + 2) * (q + 7) + (q + 2) + 2 = 6 * (q + 2) + 2 + 1 * (q + 2) ^ 2 := by ring
        rw [hs2] at hs1
        have hs3 : 6 * (q + 2) + 2 + 1 * (q + 2) ^ 2 ≤
            1125899906842624 * (q + 2) + 281474976710656 * (q + 2) ^ 2 := by
          have h1 : 6 * (q + 2) + 2 ≤ 1125899906842624 * (q + 2) := by
            calc 6 * (q + 2) + 2 = 6 * q + 14 := by ring
              _ ≤ 1125899906842624 * q + 2251799813685248 :=
                  Nat.add_le_add (Nat.mul_le_mul_right q (by norm_num)) (by norm_num)
              _ = 1125899906842624 * (q + 2) := by ring
          exact Nat.add_le_add h1 (Nat.mul_le_mul_right ((q + 2) ^ 2) (by norm_num))
        exact Nat.lt_of_le_of_lt (hs1.trans hs3) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hHead')
      fitMaxAcc := by
        unfold Fits
        have hc58 : fsCapNat = 288230376151711743 := rfl
        rw [hJ, hc58]
        by_cases hmx : (2 * q + 1) * (25000 + 1) ≤ 288230376151711743
        · rw [Nat.max_eq_right hmx]
          exact Nat.lt_of_lt_of_le (by norm_num) h2pow64'
        · rw [Nat.max_eq_left (Nat.le_of_not_ge hmx)]
          calc (2 * q + 1) * (25000 + 1) + 25000 + 2
              = 50002 * q + 50003 := by ring
            _ ≤ 1125899906842624 * q + 2251799813685248 :=
                Nat.add_le_add (Nat.mul_le_mul_right q (by norm_num)) (by norm_num)
            _ = 1125899906842624 * (q + 2) := by ring
            _ < 2 ^ w :=
                Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
                  (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hHead')
      fitCapK := by
        unfold Fits fsAuthCapK
        have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
        rw [hc23]
        have h1 : 36 * ℓ + 8388608 ≤ 36 * 1000000 + 8388608 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 36 hℓ6.le) 8388608
        exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (by norm_num) h2pow64')
      fitCapIn := by
        unfold Fits fsAuthCapIn
        have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
        rw [hc23]
        have hn2 : 2 * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
          calc 2 * n ≤ 64 * n := Nat.mul_le_mul_right n (by norm_num)
            _ ≤ w * n := hn64
            _ ≤ 6144 * (w * n) := Nat.le_mul_of_pos_left _ (by norm_num)
            _ ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := hwn
        have hℓ2 : 36 * ℓ + 8388608 ≤ 1125899906842624 * (q + 2) := by
          have h1 : 36 * ℓ + 8388608 ≤ 44388608 := by omega
          exact h1.trans ((by norm_num : 44388608 ≤ 2251799813685248).trans hq2)
        have hsum : 2 * n + 36 * ℓ + 8388608 ≤
            1125899906842624 * (q + 2) + 281474976710656 * (q + 2) ^ 2 +
            2048 * (w + 1) * (q + 3) * (n + 1) := by
          calc 2 * n + 36 * ℓ + 8388608
              = (36 * ℓ + 8388608) + 2 * n := by ring
            _ ≤ 1125899906842624 * (q + 2) + 2048 * (w + 1) * (q + 3) * (n + 1) :=
                Nat.add_le_add hℓ2 hn2
            _ ≤ (1125899906842624 * (q + 2) + 281474976710656 * (q + 2) ^ 2) +
                2048 * (w + 1) * (q + 3) * (n + 1) :=
                Nat.add_le_add_right (Nat.le_add_right _ _) _
        exact Nat.lt_of_le_of_lt hsum hHead'
      headRec := by
        unfold FitsBytesHead Fits
        have hc24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
        rw [hc24]
        have hexp : 16 * w * (2 * 16777216 + 2 * (ℓ / 32) + 256) =
            536875008 * w + 32 * (w * (ℓ / 32)) := by ring
        omega
      headMsg := by
        unfold FitsBytesHead Fits
        have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
        rw [hc22]
        have hexp : 16 * w * (2 * (n + 6 * ℓ + 4194304) + 2 * (ℓ / 32) + 256) =
            32 * (w * n) + 192 * (w * ℓ) + 32 * (w * (ℓ / 32)) + 134221824 * w := by ring
        omega
      headBig := by
        unfold FitsBytesHead Fits
        have hc24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
        rw [hc24]
        have hexp : 16 * w * (2 * (n + 6 * ℓ + 16777216) + 2 * (ℓ / 32) + 256) =
            32 * (w * n) + 192 * (w * ℓ) + 32 * (w * (ℓ / 32)) + 536875008 * w := by ring
        omega
      headWire := by
        unfold FitsBytesHead Fits
        have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
        rw [hc22]
        have hdiv : (2 * n + 36 * ℓ + 4194304) / 9 ≤ 2 * n + 4 * ℓ + 466034 := by omega
        have hwdiv : w * ((2 * n + 36 * ℓ + 4194304) / 9) ≤ w * (2 * n + 4 * ℓ + 466034) :=
          Nat.mul_le_mul_left w hdiv
        have hexp1 : 16 * w * (2 * ((2 * n + 36 * ℓ + 4194304) / 9) + 80 + 2 * (ℓ / 32) + 256) =
            32 * (w * ((2 * n + 36 * ℓ + 4194304) / 9)) + 32 * (w * (ℓ / 32)) + 5376 * w := by ring
        have hexp2 : w * (2 * n + 4 * ℓ + 466034) = 2 * (w * n) + 4 * (w * ℓ) + 466034 * w := by ring
        omega }

/-- Type abbreviations matching `fSortCKA ℓ Pt` on `BucketPRNGAuthDefs` types. -/
abbrev FsVpTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (fSortCKA ℓ Pt)
    (FsVpRaw ℓ Pt)

abbrev FsHsTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (fSortCKA ℓ Pt)
    (FsHsRaw ℓ Pt)

abbrev FsGsTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (fSortCKA ℓ Pt)
    (FsGsRaw ℓ Pt)

/-- Per-party `vp_ok` invariant from `FsAuthReach` decoupled into epoch ceiling `uEp` and
ratchet-skip ceiling `uSkip` (`VpInv` has `uEp = uSkip = used`; `VpMidInv` after `vRecvStep1C`
has `uEp = used + 1` and `uSkip = used`). -/
@[expose] def VpInv {ℓ : ℕ} {Pt : Type} (q qep' uEp uSkip : ℕ)
    (vp : (FsVpTy ℓ Pt).denote) : Prop :=
  vp.2.2.2.2.2.2 ≤ uEp ∧
  (∀ ss, vp.2.2.1 = some (.inl ss) → ss.2 ≤ uEp) ∧
  (∀ sIdx, vp.2.2.1 = some (.inr sIdx) → sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
  (∀ e > vp.2.2.2.2.2.2, vp.2.2.2.1 e = none) ∧
  (∀ e sIdx, vp.2.2.2.1 e = some (.inr sIdx) → sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
  (∀ e rs, vp.2.2.2.1 e = some (.inl rs) →
    rs.2.1 ≤ uSkip * (maxForwardJumps + 1) ∧
    rs.2.2.length ≤ uSkip * maxForwardJumps) ∧
  ((List.range (vp.2.2.2.2.2.2 + 1)).map fun e =>
    match vp.2.2.2.1 e with | some (.inl rs) => rs.2.2.length | _ => 0).sum ≤
    uSkip * maxForwardJumps

theorem VpInv.mono {ℓ : ℕ} {Pt : Type} {q qep' uEp₁ uEp₂ uSkip₁ uSkip₂ : ℕ}
    (hEp : uEp₁ ≤ uEp₂) (hSk : uSkip₁ ≤ uSkip₂) {vp : (FsVpTy ℓ Pt).denote}
    (h : VpInv q qep' uEp₁ uSkip₁ vp) : VpInv q qep' uEp₂ uSkip₂ vp := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hm1 := Nat.mul_le_mul_right (maxForwardJumps + 1) hSk
  have hm0 := Nat.mul_le_mul_right maxForwardJumps hSk
  exact ⟨h1.trans hEp, fun ss hs => (h2 ss hs).trans hEp, h3, h4, h5,
    fun e rs hrs => ⟨(h6 e rs hrs).1.trans hm1, (h6 e rs hrs).2.trans hm0⟩,
    h7.trans hm0⟩

/-- Single-point `List.Nodup` map-sum update bound: updating at most one index `t0` by `+ δ`
increases `(xs.map g).sum` by at most `+ δ`. -/
theorem nodup_map_sum_update_le : ∀ (xs : List ℕ) (_hnd : xs.Nodup)
    (f g : ℕ → ℕ) (t0 δ : ℕ) (_heq : ∀ e, e ≠ t0 → g e ≤ f e) (_ht0 : g t0 ≤ f t0 + δ),
    (xs.map g).sum ≤ (xs.map f).sum + δ
  | [], _, _, _, _, _, _, _ => Nat.zero_le _
  | x :: tl, hnd, f, g, t0, δ, heq, ht0 => by
    obtain ⟨hx_not_mem, hnd_tl⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hxt : x = t0
    · subst hxt
      have htl_le : ∀ ys : List ℕ, x ∉ ys → (ys.map g).sum ≤ (ys.map f).sum := by
        intro ys
        induction ys with
        | nil => intro _; exact le_rfl
        | cons y ys ih =>
          intro hnot
          have hne : y ≠ x := fun hyx => hnot (hyx ▸ List.mem_cons_self ..)
          have hys := ih (fun hz => hnot (List.mem_cons_of_mem y hz))
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (heq y hne) hys
      have hsum := htl_le tl hx_not_mem
      omega
    · have hih := nodup_map_sum_update_le tl hnd_tl f g t0 δ heq ht0
      have hx_le := heq x hxt
      omega

/-- Hook-state invariant `MbHsInv` decoupled into table list ceiling `uTbl`, session list ceiling
`uSess`, session-book ceiling `uBk`, and `ValFitsW`. -/
structure MbHsInv {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (q qep' uTbl uSess uBk : ℕ) (h : (FsHsTy ℓ Pt).denote) : Prop where
  fits : ValFitsW w (aEnc ℓ Pt) (FsHsTy ℓ Pt) h
  cache_ok : ∀ e ce sIdx, h.1 e = some ce → ce.2.2.2 = some sIdx →
    sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1
  tbl_len : ∀ e, (h.2.1 e).length ≤ uTbl + 1
  sess_len : ∀ e, (h.2.2.1 e).length ≤ uSess + 1
  book_ok : ∀ sIdx bk, h.2.2.2.1 sIdx = some bk →
    bk.2.1 ≤ uBk ∧ bk.2.2.length ≤ uBk ∧
    ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25

theorem MbHsInv.mono {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {q qep' uT₁ uT₂ uS₁ uS₂ uB₁ uB₂ : ℕ} (hT : uT₁ ≤ uT₂) (hS : uS₁ ≤ uS₂) (hB : uB₁ ≤ uB₂)
    {h : (FsHsTy ℓ Pt).denote} (hh : MbHsInv (w := w) q qep' uT₁ uS₁ uB₁ h) :
    MbHsInv (w := w) q qep' uT₂ uS₂ uB₂ h where
  fits := hh.fits
  cache_ok := hh.cache_ok
  tbl_len e := (hh.tbl_len e).trans (Nat.add_le_add_right hT 1)
  sess_len e := (hh.sess_len e).trans (Nat.add_le_add_right hS 1)
  book_ok sIdx bk hbk := by
    obtain ⟨b1, b2, b3⟩ := hh.book_ok sIdx bk hbk
    exact ⟨b1.trans hB, b2.trans hB, b3⟩

/-- Engine game-state invariant `GsInv` matching `FsAuthReach`'s `g`-projection. -/
structure GsInv {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (q qep' used : ℕ) (g : (FsGsTy ℓ Pt).denote) : Prop where
  fits : ValFitsW w (aEnc ℓ Pt) (FsGsTy ℓ Pt) g
  vp_ok : ∀ vp, (vp = g.1.1 ∨ vp = g.1.2) → VpInv q qep' used used vp
  ep_le : g.2.2.2.1.1 ≤ qep' + 2 ∧ g.2.2.2.1.2 ≤ qep' + 2
  idx_le : g.2.2.2.2.1.1 ≤ used ∧ g.2.2.2.2.1.2 ≤ used
  tL_le : ∀ x, g.2.2.2.2.2.1 = some x → x ≤ qep' + 2
  trans_len : g.2.2.2.2.2.2.1.length ≤ used
  trans_ok : ∀ rec ∈ g.2.2.2.2.2.2.1,
    rec.1.2.1 ≤ qep' + 2 ∧
    rec.1.2.2 ≤ used ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤
      sessSendMaxF8 ℓ ∧
    (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25
  chall_len : g.2.2.2.2.2.2.2.1.length ≤ used
  maxAcc_le : ∀ e,
    g.2.2.2.2.2.2.2.2.2.1.1 e ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
    g.2.2.2.2.2.2.2.2.2.1.2 e ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
  leaks_len : g.2.2.2.2.2.2.2.2.2.2.1.length ≤ used
  corrs_len : g.2.2.2.2.2.2.2.2.2.2.2.length ≤ used

theorem GsInv.mono {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {q qep' u₁ u₂ : ℕ} (hu : u₁ ≤ u₂) {g : (FsGsTy ℓ Pt).denote}
    (hg : GsInv (w := w) q qep' u₁ g) : GsInv (w := w) q qep' u₂ g where
  fits := hg.fits
  vp_ok vp hvp := (hg.vp_ok vp hvp).mono hu hu
  ep_le := hg.ep_le
  idx_le := ⟨hg.idx_le.1.trans hu, hg.idx_le.2.trans hu⟩
  tL_le := hg.tL_le
  trans_len := hg.trans_len.trans hu
  trans_ok rec hrec := by
    obtain ⟨r1, r2, r3, r4⟩ := hg.trans_ok rec hrec
    exact ⟨r1, r2.trans hu, r3, r4⟩
  chall_len := hg.chall_len.trans hu
  maxAcc_le := hg.maxAcc_le
  leaks_len := hg.leaks_len.trans hu
  corrs_len := hg.corrs_len.trans hu

/-- Unified output message bound across all 4 receive message sources (`cRecMsg r1`, local
`fsRecvExpr`, simulated `LocalRouterOut`, and external `fsCertAns`). -/
@[expose] def MsgOutOK (ℓ n : ℕ) (Pt : Type) [BitCodec Pt]
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25

theorem msgOutOK_bytes_le {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ}
    (hm : MsgOutOK ℓ n Pt m) :
    m.1.2.1.length ≤ n + 6 * ℓ + 2 ^ 22 ∧ optBytesLen m.1.2.2.2 ≤ n + 6 * ℓ + 2 ^ 22 := by
  rcases m with ⟨⟨pn, pq, sv, addrs⟩, pl⟩
  unfold MsgOutOK at hm
  dsimp only at hm ⊢
  rw [encode_prod_length] at hm
  dsimp only at hm
  have hpubEq : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (sv, addrs))))).length =
      (BitCodec.encode pn).length + (BitCodec.encode pq).length +
      (BitCodec.encode (ReductionDsl.salt32OfV sv)).length + (BitCodec.encode addrs).length := by
    change (BitCodec.encode (pn, pq, ReductionDsl.salt32OfV sv, addrs)).length = _
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    omega
  rw [hpubEq] at hm
  have hpqEnc : (BitCodec.encode pq).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by omega
  have hadEnc : (BitCodec.encode addrs).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by omega
  have hc25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  refine ⟨by rw [bv8List_encode_length, hc25] at hpqEnc; rw [hc22]; omega, ?_⟩
  cases hAd : addrs with
  | none => simp [optBytesLen]
  | some a =>
    rw [hAd, encode_option_some_length, bv8List_encode_length, hc25] at hadEnc
    dsimp only [optBytesLen] at hadEnc ⊢
    rw [hc22]
    omega

theorem msgOutOK_of_bytes_sum {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote} {pl : Plain ℓ} {wLen : ℕ}
    (hsum : pv.2.1.length + optBytesLen pv.2.2.2 ≤ wLen + 8)
    (hwLen : 9 * wLen ≤ 2 * n + 36 * ℓ + 2 ^ 22) :
    MsgOutOK ℓ n Pt (pv, pl) := by
  rcases pv with ⟨pn, pq, sv, addrs⟩
  unfold MsgOutOK
  dsimp only at hsum ⊢
  rw [encode_prod_length]
  have hpl : (BitCodec.encode pl).length = 8 * ℓ := aEnc_plain_len (Pt := Pt) pl
  have hpn : (BitCodec.encode pn).length = 32 := aEnc_bv_len_u32 (ℓ := ℓ) (Pt := Pt) pn
  have hsv : (BitCodec.encode (ReductionDsl.salt32OfV sv)).length = 256 := by
    rw [encode_salt32OfV]
    exact aEnc_bv_len_bv256 (ℓ := ℓ) (Pt := Pt) sv
  have hpq : (BitCodec.encode pq).length = 9 * pq.length + 1 := bv8List_encode_length pq
  have had : (BitCodec.encode addrs).length ≤ 9 * optBytesLen addrs + 2 :=
    encode_opt_bytes_le addrs
  have hpubEq : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (sv, addrs))))).length =
      (BitCodec.encode pn).length + (BitCodec.encode pq).length +
      (BitCodec.encode (ReductionDsl.salt32OfV sv)).length + (BitCodec.encode addrs).length := by
    change (BitCodec.encode (pn, pq, ReductionDsl.salt32OfV sv, addrs)).length = _
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    omega
  rw [hpubEq, hpn, hpq, hsv, hpl]
  omega

theorem msgOutOK_of_trans {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ}
    (hpm : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ sessSendMaxF8 ℓ) :
    MsgOutOK ℓ n Pt m := by
  unfold MsgOutOK
  dsimp only [sessSendMaxF8] at hpm
  omega

/-! ### Pure `SessOK` helpers on `fsMultiPureAuxBundle` -/

abbrev fsBnd {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {idOf : Party → IdentityKey} (qep' qR B0 : ℕ) :
    PureAuxBundle
      (CryptoGames.PRFPRNG.prngSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (fsaeadMultiAtomicIface ℓ Pt qep' qR B0)
      (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).opMacro
  sampMacro := (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).sampMacro
  queryMacro := (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).queryMacro

section PureBundleCerts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
  {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}

abbrev SrcSig (ℓ : ℕ) (Pt : Type) : Sig := FsSig ℓ Pt
abbrev SrcOO (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) := FsOO ℓ Pt C Dh encPt encT idOf lam B0

/-- `I₂`-polymorphic op-free `compilePureAuxExpr` `SessOK` rule (works directly on `fsMultiPureAuxBundle`). -/
theorem fsPureAux_of_noOps {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (e : Expr O₁ Γ t) {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    (hno : ExprOps (fun _ => False) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr M e))
      Q 0 :=
  liftReE_of_noOps (compilePureAuxExpr M e) (exprOps_false_compilePureAuxExpr M e hno) hfit hpost

abbrev mkFsBundle := @Computational.Proofs.WordRAM.Session.AutoSessRestRedFs.mkFsBundle

theorem env_var0 {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl

theorem env_var1 {S : Sig} {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: Γ)) :
    ρ.get (.succ .zero) = envHd (envTl ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl

/-- `I₂`-polymorphic `hdrCtEqE c₁ c₂` `SessOK` rule on `mkFsBundle`. -/
theorem fsHdrCtEqE_ok {B0 : ℕ} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {c₁ c₂ : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.prod (.prod .nat (.opt (.base .t))) (.base .ct))}
    {Q₁ Q₂ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) →
      (mapTy (fSortCKA ℓ Pt)
        (.prod (.prod .nat (.opt (.base .t))) (.base .ct) : Ty (SrcSig ℓ Pt))).denote → Prop}
    {B_eqT B_eqE : ℕ}
    {EqEPre : (lctT (ℓ := ℓ) (Pt := Pt)).denote → (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    (h₁ : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) c₁))
      Q₁ 0)
    (h₂ : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) c₂))
      Q₂ 0)
    (hpreE : ∀ ρ a b, P ρ → Q₁ ρ a → Q₂ ρ b → EqEPre a.2 b.2)
    (heqT : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun _ : Env [.prod PtT PtT, .prod IdKey IdKey] => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (eqPtExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) B_eqT)
    (heqE : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ : Env [.prod lctT lctT, .prod IdKey IdKey] => EqEPre (envHd ρ).1 (envHd ρ).2)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (eqEExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) B_eqE) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (hdrCtEqE c₁ c₂)))
      (fun _ _ => True) (B_eqT + B_eqE) := by
  intro M
  let hct : Ty (SrcSig ℓ Pt) := .prod (.prod .nat (.opt (.base .t))) (.base .ct)
  let Γ₁ := mapCtx M.fSort (.prod IdKey IdKey) (.prod hct hct :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧ (Q₁ (envTl ρ') (envHd ρ').1 ∧ Q₂ (envTl ρ') (envHd ρ').2)
  refine (liftReE_letE (Qb := fun _ _ => True) (liftReE_pair h₁ h₂) ?_).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hEqN : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.eqN (.fst (.fst (.fst (.var .zero)))) (.fst (.fst (.snd (.var .zero))))))
      (fun _ _ => True) 0 :=
    (liftReE_eqN
      (liftReE_fst (liftReE_fst (liftReE_fst (liftReE_var P₁ .zero))))
      (liftReE_fst (liftReE_fst (liftReE_snd (liftReE_var P₁ .zero))))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  let Γ₂ := mapCtx M.fSort (.prod IdKey IdKey)
    (.prod (.opt (.base .t)) (.opt (.base .t)) :: .prod hct hct :: Γ)
  let P₂ : Env Γ₂ → Prop := fun _ => True
  have hNone : SessOK w (aEnc ℓ Pt) Ans Wd (fun ρ2 : Env Γ₂ => P₂ ρ2 ∧ True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.caseOpt (.snd (.var .zero)) (.bool true) (.bool false)))
      (fun _ _ => True) B_eqT :=
    (liftReE_caseOpt (liftReE_snd (liftReE_var _ .zero))
      (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_bool _ true).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_bool _ false).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)
  let Γ₃ := mapCtx M.fSort (.prod IdKey IdKey)
    (.base .t :: .prod (.opt (.base .t)) (.opt (.base .t)) :: .prod hct hct :: Γ)
  let Γ₄ := mapCtx M.fSort (.prod IdKey IdKey)
    (.base .t :: .base .t :: .prod (.opt (.base .t)) (.opt (.base .t)) :: .prod hct hct :: Γ)
  have hOpT : SessOK w (aEnc ℓ Pt) Ans Wd (fun _ : Env Γ₄ => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M
          (Expr.op (O := SrcOO ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.eqT
            (.pair (.var (.succ .zero)) (.var .zero)))))
      (fun _ _ => True) B_eqT :=
    (liftReE_pureAux_op M CKAOp.eqT
      (liftReE_pair (liftReE_var _ (.succ .zero)) (liftReE_var _ .zero))
      (Pop := fun _ => True)
      (fun _ _ _ _ => trivial) heqT).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hSome : SessOK w (aEnc ℓ Pt) Ans Wd (fun _ : Env Γ₃ => True ∧ True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.caseOpt (.snd (.var (.succ .zero))) (.bool false)
          (compilePureAuxExpr M
            (Expr.op (O := SrcOO ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.eqT
              (.pair (.var (.succ .zero)) (.var .zero))))))
      (fun _ _ => True) B_eqT :=
    (liftReE_caseOpt (liftReE_snd (liftReE_var _ (.succ .zero)))
      (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_bool _ false).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le _))
      (hOpT.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hOptT : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M
          (optTEqE (.snd (.fst (.fst .v0))) (.snd (.fst (.snd .v0))) :
            Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (.prod hct hct :: Γ) .bool)))
      (fun _ _ => True) B_eqT := by
    have hPairOpt : SessOK w (aEnc ℓ Pt) Ans Wd P₁
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (.pair (.snd (.fst (.fst (.var .zero)))) (.snd (.fst (.snd (.var .zero))))))
        (fun _ _ => True) 0 :=
      (liftReE_pair
        (liftReE_snd (liftReE_fst (liftReE_fst (liftReE_var P₁ .zero))))
        (liftReE_snd (liftReE_fst (liftReE_snd (liftReE_var P₁ .zero))))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
    exact (liftReE_letE (Qb := fun _ _ => True) hPairOpt
      ((liftReE_caseOpt
        ((liftReE_fst (liftReE_var P₂ .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
        (hNone.conseq (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ => trivial) le_rfl)
        (hSome.conseq (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hPairE : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.pair (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))))
      (fun ρ' p => p = ((envHd ρ').1.2, (envHd ρ').2.2)) 0 :=
    (liftReE_pair
      (liftReE_snd (liftReE_fst (liftReE_var P₁ .zero)))
      (liftReE_snd (liftReE_snd (liftReE_var P₁ .zero)))).conseq
      (fun _ h => h)
      (fun ρ' p _ h => by
        rcases h with ⟨⟨_, ⟨p0, hp0, hf⟩, h1⟩, ⟨_, ⟨q0, hq0, hs⟩, h2⟩⟩
        have hp0' : p0 = envHd ρ' := by rw [env_var0] at hp0; exact hp0
        have hq0' : q0 = envHd ρ' := by rw [env_var0] at hq0; exact hq0
        subst hp0' hq0' hf hs
        exact Prod.ext h1 h2) le_rfl
  have hE := (liftReE_pureAux_op M CKAOp.eqE (P := P₁)
    (a := (.pair (.snd (.fst .v0)) (.snd (.snd .v0)) :
      Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (.prod hct hct :: Γ)
        (.prod (.base .ct) (.base .ct))))
    hPairE
    (Pop := fun ρe => EqEPre (envHd ρe).1 (envHd ρe).2)
    (fun ρ' p hp hpe => by
      rcases ρ' with _ | ⟨⟨a, b⟩, ρ⟩
      rw [hpe]
      exact hpreE ρ a b hp.1 hp.2.1 hp.2.2)
    heqE).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  exact (liftReE_and (liftReE_and hEqN hOptT) hE).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- `regSessMultiBucketE (q + 1) gMain tL hE tE ikE` on `mkFsBundle`: charges
`2 * ((q + 1) * qb.qPtEq)` and returns `(sIdx, h')` with `sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1`
and `MbHsInv q qep' uTbl (uSess + 1) uBk h'` (preserving `uTbl` unchanged!). -/
theorem regSessMultiBucketE_ok {n q qep' B0 uTbl uSess uBk Bik : ℕ} {gMain : Bool}
    {tL : Option ℕ} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsHsRaw ℓ Pt))
    (tE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ikE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    (hh : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) hE))
      (fun _ hv => MbHsInv (w := w) q qep' uTbl uSess uBk hv) 0)
    (ht : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) tE))
      (fun _ tv => tv ≤ qep' + 1) 0)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) ikE))
      (fun _ _ => True) Bik) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (regSessMultiBucketE (q + 1) gMain tL hE tE ikE)))
      (fun _ (out : ℕ × (FsHsTy ℓ Pt).denote) =>
        out.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 ∧
        MbHsInv (w := w) q qep' uTbl (uSess + 1) uBk out.2)
      (Bik + 2 * ((q + 1) * qb.qPtEq)) := by
  intro M
  let hsSrcTy : Ty (SrcSig ℓ Pt) := FsHsRaw ℓ Pt
  let tupTy : Ty (SrcSig ℓ Pt) := .prod hsSrcTy (.prod .nat (.base .i))
  let Γ₁ := mapCtx M.fSort (.prod IdKey IdKey) (tupTy :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧ (MbHsInv (w := w) q qep' uTbl uSess uBk (envHd ρ').1 ∧
    ((envHd ρ').2.1 ≤ qep' + 1 ∧ True))
  have hL : Fits w (q + 1) := fits_mono (by omega) hb.fitL1
  have hL1 : Fits w (q + 2) := fits_mono (by omega) hb.fitL1
  have hTH : Fits w (healEpoch tL) := fits_mono (by omega) hb.fitTH
  let off : ℕ := if gMain then 0 else 1
  have hoff_le : off ≤ 1 := by dsimp only [off]; split_ifs <;> omega
  have hoffFit : Fits w off := fits_mono (by omega) hb.fit2
  let ses0E : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (tupTy :: Γ) (.list (.base .i)) :=
    .tget (mbHsSessionsTbl (.fst .v0)) (.fst (.snd .v0))
  let ik0E : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (tupTy :: Γ) (.base .i) :=
    .snd (.snd .v0)
  have hSes0 : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M ses0E))
      (fun ρ' v => v = (compilePureAuxExpr M ses0E).eval ρ') 0 :=
    fsPureAux_of_noOps M ses0E ⟨trivial, trivial⟩ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ => rfl)
  have hIk0 : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M ik0E))
      (fun _ _ => True) 0 :=
    fsPureAux_of_noOps M ik0E trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hMem := sessionsMemBucketE_ok hL qb ses0E ik0E
    (hSes0.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hIk0
  have hexpSIdx : (q + 1) * (qep' + 2) = (q + 1) * (qep' + 1) + (q + 1) := by ring
  have hBaseMul : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.mulK (q + 1) (.sub (.fst (.snd (.var .zero))) (.nat (healEpoch tL)))))
      (fun _ (v : ℕ) => v ≤ (q + 1) * (qep' + 1)) 0 :=
    (liftReE_mulK (q + 1) hL
      (liftReE_sub (liftReE_fst (liftReE_snd (liftReE_var P₁ .zero)))
        (liftReE_nat P₁ (healEpoch tL) hTH))
      (fun ρ' (x : ℕ) hp ⟨(a : ℕ), (b : ℕ), ha, _, hsub⟩ => by
        rcases ha with ⟨p1, ⟨p0, hv0, hp1⟩, ha'⟩
        rw [env_var0] at hv0
        have ht0_le : (p0.2.1 : ℕ) ≤ qep' + 1 := by rw [hv0]; exact hp.2.2.1
        subst hp1 ha'
        have hsub_le : Nat.sub p0.2.1 b ≤ qep' + 1 := (Nat.sub_le _ _).trans ht0_le
        have hmul_le : (q + 1) * Nat.sub p0.2.1 b ≤ (q + 1) * (qep' + 1) :=
          Nat.mul_le_mul_left (q + 1) hsub_le
        have hmul_le2 : (q + 1) * Nat.sub p0.2.1 b ≤ (q + 1) * (qep' + 2) + (q + 1) + 2 :=
          hmul_le.trans (by rw [hexpSIdx]; omega)
        rw [hsub]
        exact fits_mono hmul_le2 hb.fitSIdx)).conseq
      (fun _ h => h)
      (fun ρ' (v : ℕ) hp ⟨(d : ℕ), ⟨(a : ℕ), (b : ℕ), ha, _, hsub⟩, hv⟩ => by
        rcases ha with ⟨p1, ⟨p0, hv0, hp1⟩, ha'⟩
        rw [env_var0] at hv0
        have ht0_le : (p0.2.1 : ℕ) ≤ qep' + 1 := by rw [hv0]; exact hp.2.2.1
        subst hp1 ha' hv hsub
        exact Nat.mul_le_mul_left (q + 1) ((Nat.sub_le _ _).trans ht0_le)) le_rfl
  have hIdx := sessionsIdxOfBucketE_ok (sampM := sampM) (queryM := queryM) hL qb ses0E ik0E
    (hSes0.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hIk0
  have hSIdxT : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.add (.add (.mulK (q + 1) (.sub (.fst (.snd (.var .zero))) (.nat (healEpoch tL))))
          (compilePureAuxExpr M (sessionsIdxOfBucketE (q + 1) ses0E ik0E))) (.nat off)))
      (fun _ (v : ℕ) => v ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ((q + 1) * qb.qPtEq) := by
    have hAdd1 := liftReE_add hBaseMul hIdx
      (fun _ (x y : ℕ) _ h1 h2 => fits_mono (by rw [hexpSIdx]; omega) hb.fitSIdx)
    exact (liftReE_add hAdd1 (liftReE_nat P₁ off hoffFit)
      (fun _ (s1 o : ℕ) _ ⟨(a : ℕ), (b : ℕ), ha, hb', hsum⟩ ho => by
        subst ho hsum
        have : off ≤ 1 := hoff_le
        exact fits_mono (by rw [hexpSIdx]; omega) hb.fitSIdx)).conseq
      (fun _ h => h)
      (fun _ (v : ℕ) _ ⟨(s1 : ℕ), (o : ℕ), ⟨(a : ℕ), (b : ℕ), ha, hb', hs1⟩, ho, hv⟩ => by
        subst ho hs1 hv
        have : off ≤ 1 := hoff_le
        rw [hexpSIdx]; omega) (by omega)
  have hH0 : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.fst (.var .zero)))
      (fun _ hv => MbHsInv (w := w) q qep' uTbl (uSess + 1) uBk hv) 0 :=
    (liftReE_fst (liftReE_var P₁ .zero)).conseq (fun _ h => h)
      (fun ρ' hv hp ⟨p0, hv0, hveq⟩ => by
        rw [env_var0] at hv0
        subst hv0 hveq
        exact hp.2.1.mono le_rfl (Nat.le_succ uSess) le_rfl) le_rfl
  have hBranchT := (liftReE_pair hSIdxT hH0).conseq (fun _ h => h) (fun _ _ _ h => h)
    (Nat.add_zero _).le
  have hLen := sessionsLenBucketE_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (sampM := sampM) (queryM := queryM) hL1 (P := P₁) ses0E
    (hSes0.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
  have hSIdxF : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.add (.add (.mulK (q + 1) (.sub (.fst (.snd (.var .zero))) (.nat (healEpoch tL))))
          (compilePureAuxExpr M (sessionsLenBucketE (q + 1) ses0E))) (.nat off)))
      (fun _ (v : ℕ) => v ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) 0 := by
    have hAdd1 := liftReE_add hBaseMul hLen
      (fun _ (x y : ℕ) _ h1 h2 => fits_mono (by rw [hexpSIdx]; omega) hb.fitSIdx)
    exact (liftReE_add hAdd1 (liftReE_nat P₁ off hoffFit)
      (fun _ (s1 o : ℕ) _ ⟨(a : ℕ), (b : ℕ), ha, hb', hsum⟩ ho => by
        subst ho hsum
        have : off ≤ 1 := hoff_le
        exact fits_mono (by rw [hexpSIdx]; omega) hb.fitSIdx)).conseq
      (fun _ h => h)
      (fun _ (v : ℕ) _ ⟨(s1 : ℕ), (o : ℕ), ⟨(a : ℕ), (b : ℕ), ha, hb', hs1⟩, ho, hv⟩ => by
        subst ho hs1 hv
        have : off ≤ 1 := hoff_le
        rw [hexpSIdx]; omega) le_rfl
  have hApp := sessionsAppendOneBucketE_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans)
    (Wd := Wd) (L := q + 1) (sampM := sampM) (queryM := queryM) (fits_mono (by omega) hb.fitL1) (P := P₁)
    ses0E ik0E rfl rfl (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩)
  have hHUpd : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M
          (mbHsSetSessionsAt (.fst .v0) (.fst (.snd .v0))
            (sessionsAppendOneBucketE (q + 1) ses0E ik0E))))
      (fun _ hv => MbHsInv (w := w) q qep' uTbl (uSess + 1) uBk hv) 0 := by
    let setE := mbHsSetSessionsAt (.fst .v0) (.fst (.snd .v0))
      (sessionsAppendOneBucketE (q + 1) ses0E ik0E)
    have hAppFit : ∀ ρ', P₁ ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
        exprFitsW w (aEnc ℓ Pt)
          (compilePureAuxExpr M (sessionsAppendOneBucketE (q + 1) ses0E ik0E)) ρ' := by
      intro ρ' hp hρ'
      exact (qFree_extract rfl hApp hp hρ').1
    have hSetNo : ExprOps (fun _ => False) setE := by
      simp [setE, mbHsSetSessionsAt, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook,
        Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.mbHsLfWin,
        sessionsAppendOneBucketE, ses0E, ik0E, ExprOps, Expr.v0, Expr.v1]
    have hSetFit : ∀ ρ', P₁ ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M setE) ρ' :=
      fun ρ' hp hρ' =>
        ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial, hAppFit ρ' hp hρ'⟩, ⟨trivial, trivial⟩⟩⟩⟩
    refine fsPureAux_of_noOps M setE hSetNo hSetFit (fun ρ' hp hρ' => ?_)
    have hValFits := exprFitsW_val w (aEnc ℓ Pt) (compilePureAuxExpr M setE) ρ' hρ'
      (hSetFit ρ' hp hρ')
    have hAppLen : ((compilePureAuxExpr M (sessionsAppendOneBucketE (q + 1) ses0E ik0E)).eval ρ').length ≤
        ((envHd ρ').1.2.2.1 (envHd ρ').2.1).length + 1 := by
      have h1 := (qFree_extract rfl hApp hp hρ').2.1
      have h2 : ((compilePureAuxExpr M ses0E).eval ρ') = (envHd ρ').1.2.2.1 (envHd ρ').2.1 := by
        rcases ρ' with _ | ⟨_, _⟩; rfl
      rw [h2] at h1
      exact h1
    refine
      { fits := hValFits
        cache_ok := by
          rcases ρ' with _ | ⟨_, _⟩
          exact hp.2.1.cache_ok
        tbl_len := fun e => by
          rcases ρ' with _ | ⟨_, _⟩
          exact hp.2.1.tbl_len e
        sess_len := fun e => by
          rcases ρ' with _ | ⟨⟨h0, t0, ik0⟩, tl⟩
          change (if e = t0 then _ else h0.2.2.1 e).length ≤ uSess + 1 + 1
          split_ifs with he
          · exact hAppLen.trans (Nat.succ_le_succ (hp.2.1.sess_len t0))
          · exact (hp.2.1.sess_len e).trans (Nat.le_succ _)
        book_ok := by
          rcases ρ' with _ | ⟨_, _⟩
          exact hp.2.1.book_ok }
  have hBranchF := ((liftReE_pair hSIdxF hHUpd).conseq (fun _ h => h) (fun _ _ _ h => h)
    (Nat.zero_le ((q + 1) * qb.qPtEq)))
  exact (liftReE_letE
    (Qb := fun _ (out : ℕ × (FsHsTy ℓ Pt).denote) =>
      out.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 ∧
      MbHsInv (w := w) q qep' uTbl (uSess + 1) uBk out.2)
    (liftReE_pair hh (liftReE_pair ht hik))
    (liftReE_ite hMem hBranchT hBranchF)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `isHonestHdrMultiBucketE hE hdrE` on `mkFsBundle`: charges `qb.qPtEq`. -/
theorem isHonestHdrMultiBucketE_ok {B0 : ℕ} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsHsRaw ℓ Pt))
    (hdrE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .nat (.opt (.base .t))))
    (hh : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) hE))
      (fun _ _ => True) 0)
    (hhdr : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) hdrE))
      (fun _ _ => True) 0) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (isHonestHdrMultiBucketE hE hdrE)))
      (fun _ _ => True) qb.qPtEq := by
  intro M
  let hsSrcTy : Ty (SrcSig ℓ Pt) := FsHsRaw ℓ Pt
  let cEntTy : Ty (SrcSig ℓ Pt) :=
    FsCacheEntRaw ℓ Pt
  let tupTy : Ty (SrcSig ℓ Pt) := .prod hsSrcTy (.prod .nat (.opt (.base .t)))
  let Γ₁ := mapCtx M.fSort (.prod IdKey IdKey) (tupTy :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' => P (envTl ρ')
  let Γ₂ := mapCtx M.fSort (.prod IdKey IdKey) (.base .t :: tupTy :: Γ)
  let P₂ : Env Γ₂ → Prop := fun ρ'' => P₁ (envTl ρ'')
  let Γ₃ := mapCtx M.fSort (.prod IdKey IdKey) (cEntTy :: .base .t :: tupTy :: Γ)
  let P₃ : Env Γ₃ → Prop := fun ρ''' => P₂ (envTl ρ''')
  have hOp : SessOK w (aEnc ℓ Pt) Ans Wd P₃
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M
          (Expr.op (O := SrcOO ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.eqT (.pair (.fst .v0) .v1) :
            Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0)
              (cEntTy :: .base .t :: tupTy :: Γ) .bool)))
      (fun _ _ => True) qb.qPtEq := by
    have hPair : SessOK w (aEnc ℓ Pt) Ans Wd P₃
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (.pair (.fst (.var .zero)) (.var (.succ .zero))))
        (fun _ _ => True) 0 :=
      (liftReE_pair (liftReE_fst (liftReE_var P₃ .zero))
        (liftReE_var P₃ (.succ .zero))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
    exact (liftReE_pureAux_op M CKAOp.eqT
      (a := (.pair (.fst .v0) .v1 :
        Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0)
          (cEntTy :: .base .t :: tupTy :: Γ) (.prod (.base .t) (.base .t))))
      hPair (Pop := fun _ => True) (fun _ _ _ _ => trivial) (eqPtExpr_ok qb _)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hCacheLookup : SessOK w (aEnc ℓ Pt) Ans Wd P₂
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.tget (.fst (.fst (.var (.succ .zero)))) (.fst (.snd (.var (.succ .zero))))))
      (fun _ _ => True) 0 :=
    (liftReE_tget (liftReE_fst (liftReE_fst (liftReE_var P₂ (.succ .zero))))
      (liftReE_fst (liftReE_snd (liftReE_var P₂ (.succ .zero))))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have hSomeTn : SessOK w (aEnc ℓ Pt) Ans Wd P₂
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.caseOpt (.tget (.fst (.fst (.var (.succ .zero)))) (.fst (.snd (.var (.succ .zero)))))
          (.bool false)
          (compilePureAuxExpr M
            (Expr.op (O := SrcOO ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.eqT
              (.pair (.fst .v0) .v1) :
              Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0)
                (cEntTy :: .base .t :: tupTy :: Γ) .bool))))
      (fun _ _ => True) qb.qPtEq :=
    (liftReE_caseOpt hCacheLookup (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_bool _ false).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le _))
      (hOp.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  exact (liftReE_letE (Qb := fun _ _ => True) (liftReE_pair hh hhdr)
    ((liftReE_caseOpt
      ((liftReE_snd (liftReE_snd (liftReE_var P₁ .zero))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_bool _ false).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le _))
      (hSomeTn.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h.1) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le

/-- `fsTransFindBucketE (q + 1) trE hcE` under `ℓ < 10 ^ 6` (`mB := 2 ^ 24`): scans at most `uBk`
entries of `trs0`, charging `uBk * (qb.qPtEq + 370000000)`. -/
theorem fsTransFindBucketE_ok {n q qep' B0 uBk : ℕ} {tL : Option ℕ}
    {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (trE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.list (FsTransEntRaw ℓ Pt)))
    (hcE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))
    (htr : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) trE))
      (fun _ (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        l.length ≤ uBk ∧
        ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) 0)
    (hhc : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) hcE))
      (fun _ (hc : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        hc.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20) 0) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (fsTransFindBucketE (q + 1) trE hcE)))
      (fun _ _ => True) (uBk * (qb.qPtEq + 370000000)) := by
  intro M
  have hL : Fits w (q + 1) := fits_mono (by omega) hb.fitL1
  let trEntTy : Ty (SrcSig ℓ Pt) := FsTransEntRaw ℓ Pt
  let hctTy : Ty (SrcSig ℓ Pt) := .prod (.prod .nat (.opt (.base .t))) (.base .ct)
  let Γ₁ := mapCtx M.fSort (.prod IdKey IdKey) (.prod (.list trEntTy) hctTy :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧
    (((envHd ρ').1.length ≤ uBk ∧
      ∀ te ∈ (envHd ρ').1, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) ∧
    (envHd ρ').2.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20)
  let Elem : Env Γ₁ → (mapTy M.fSort trEntTy).denote → Prop :=
    fun _ te => (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25
  have hList : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.fst (.var .zero)))
      (fun ρ' l => (l.take (q + 1)).length ≤ uBk ∧ ∀ te ∈ l.take (q + 1), Elem ρ' te) 0 :=
    (liftReE_fst (liftReE_var P₁ .zero)).conseq (fun _ h => h)
      (fun ρ' l hp ⟨p, hv0, hl⟩ => by
        rw [env_var0] at hv0; subst hv0 hl
        exact ⟨by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hp.2.1.1,
          fun te hte => hp.2.1.2 te (List.mem_of_mem_take hte)⟩) le_rfl
  let P₂ : Env (mapCtx M.fSort (.prod IdKey IdKey) (trEntTy :: .prod (.list trEntTy) hctTy :: Γ)) →
      Prop := fun ρ'' => P₁ (envTl ρ'') ∧ Elem (envTl ρ'') (envHd ρ'')
  have hc1 : SessOK w (aEnc ℓ Pt) Ans Wd P₂
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.snd (.var .zero)))
      (fun ρ'' y => y = (envHd ρ'').2) 0 :=
    (liftReE_snd (liftReE_var P₂ .zero)).conseq (fun _ h => h)
      (fun ρ'' y _ ⟨p, hv0, hy⟩ => by rw [env_var0] at hv0; subst hv0 hy; rfl) le_rfl
  have hc2 : SessOK w (aEnc ℓ Pt) Ans Wd P₂
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.snd (.var (.succ .zero))))
      (fun ρ'' y => y = (envHd (envTl ρ'')).2) 0 :=
    (liftReE_snd (liftReE_var P₂ (.succ .zero))).conseq (fun _ h => h)
      (fun ρ'' y _ ⟨p, hv1, hy⟩ => by rw [env_var1] at hv1; subst hv1 hy; rfl) le_rfl
  have hEqE := (eqEExpr_ok (A := Ans) hb.hw64 qb
    (P := fun ρe : Env [.prod lctT lctT, .prod IdKey IdKey] =>
      (envHd ρe).1.2.1.1.length ≤ 2 ^ 24 ∧
      (envHd ρe).2.2.1.1.length ≤ n + 6 * ℓ + 2 ^ 24)
    (mB := 2 ^ 24) (hB := n + 6 * ℓ + 2 ^ 24)
    (fun ρe ⟨h1, h2⟩ => ⟨(Nat.min_le_left _ _).trans h1, by omega, h2⟩)
    hb.headBig).conseq
    (fun _ h => h) (fun _ _ _ h => h)
    (show 1377 * (2 ^ 24 / w) + 120000 ≤ 370000000 by
      have hd : 2 ^ 24 / w ≤ 2 ^ 24 / 64 := Nat.div_le_div_left hb.hw64 (by norm_num)
      have hc : (2 : ℕ) ^ 24 / 64 = 262144 := by norm_num
      rw [hc] at hd
      omega)
  have hPred := fsHdrCtEqE_ok (P := P₂)
    (c₁ := (.snd .v0 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0)
      (trEntTy :: .prod (.list trEntTy) hctTy :: Γ) hctTy))
    (c₂ := (.snd .v1 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0)
      (trEntTy :: .prod (.list trEntTy) hctTy :: Γ) hctTy))
    hc1 hc2
    (EqEPre := fun e1 e2 => e1.2.1.1.length ≤ 2 ^ 24 ∧ e2.2.1.1.length ≤ n + 6 * ℓ + 2 ^ 24)
    (fun ρ'' a b hp ha hb' => by
      subst ha hb'
      have hteEnc : (BitCodec.encode (envHd ρ'').2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 := hp.2
      rw [bv8List_encode_length] at hteEnc
      have hℓ := hb.hℓ
      have h2 := hp.1.2.2
      have hc25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
      have hc24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
      have hc20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      rw [hc25] at hteEnc
      rw [hc20] at h2
      rw [hc24]
      exact ⟨by omega, by omega⟩)
    (eqPtExpr_ok qb _) hEqE
  exact (liftReE_letE (Qb := fun _ _ => True) (liftReE_pair htr hhc)
    ((liftReE_findB (q + 1) uBk hL hList hPred).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le

/-- `cInTransitE (q + 1) sE qpE cE` under `GsInv` and `ℓ < 10 ^ 6`: scans at most `used` recorded
messages, charging `used * (qb.qPtEq + 370000000)` and returning `r1` with full `trans_ok` bounds. -/
theorem cInTransitE_fs_ok {n q qep' B0 used : ℕ} {tL : Option ℕ}
    {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsGsRaw ℓ Pt))
    (qpE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (cE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))
    (hs : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) sE))
      (fun _ g => GsInv (w := w) q qep' used g) 0)
    (hqp : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) qpE))
      (fun _ _ => True) 0)
    (hc : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) cE))
      (fun _ (cval : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        cval.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20) 0) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    let recSrcTy : Ty (SrcSig ℓ Pt) := FsRecRaw ℓ Pt
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (cInTransitE (q + 1) sE qpE cE)))
      (fun _ y => ∀ rec : (mapTy M.fSort recSrcTy).denote, y = some rec →
        rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤
          sessSendMaxF8 ℓ ∧
        (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
      (used * (qb.qPtEq + 370000000)) := by
  intro M recSrcTy
  have hL : Fits w (q + 1) := fits_mono (by omega) hb.fitL1
  let gsSrcTy : Ty (SrcSig ℓ Pt) := FsGsRaw ℓ Pt
  let hctTy : Ty (SrcSig ℓ Pt) := .prod (.prod .nat (.opt (.base .t))) (.base .ct)
  let QOut : (Option (mapTy M.fSort recSrcTy).denote) → Prop := fun y =>
    ∀ rec : (mapTy M.fSort recSrcTy).denote, y = some rec →
      rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤
        sessSendMaxF8 ℓ ∧
      (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25
  let Γ₁ := mapCtx M.fSort (.prod IdKey IdKey) (.prod gsSrcTy (.prod .bool hctTy) :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧ (GsInv (w := w) q qep' used (envHd ρ').1 ∧
    (True ∧ (envHd ρ').2.2.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20))
  let Elem : Env Γ₁ → (mapTy M.fSort recSrcTy).denote → Prop := fun _ rec =>
    rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤
      sessSendMaxF8 ℓ ∧
    (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25
  have hTrans : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero))))))))))
      (fun ρ' l => (l.take (q + 1)).length ≤ used ∧ ∀ rec ∈ l.take (q + 1), Elem ρ' rec) 0 :=
    (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
      (liftReE_fst (liftReE_var P₁ .zero))))))))).conseq
      (fun _ h => h)
      (fun ρ' l hp hl => by
        rcases hl with ⟨a7, ⟨a6, ⟨a5, ⟨a4, ⟨a3, ⟨a2, ⟨a1, ⟨p0, hp0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
        rw [env_var0] at hp0
        subst hp0 h1 h2 h3 h4 h5 h6 h7 h8
        exact ⟨by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hp.2.1.trans_len,
          fun rec hrec => hp.2.1.trans_ok rec (List.mem_of_mem_take hrec)⟩)
      le_rfl
  let P₂ : Env (mapCtx M.fSort (.prod IdKey IdKey)
      (recSrcTy :: .prod gsSrcTy (.prod .bool hctTy) :: Γ)) → Prop :=
    fun ρ'' => P₁ (envTl ρ'') ∧ Elem (envTl ρ'') (envHd ρ'')
  have hBool : SessOK w (aEnc ℓ Pt) Ans Wd P₂
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.ite (.fst (.fst (.var .zero))) (.fst (.snd (.var (.succ .zero))))
          (.not (.fst (.snd (.var (.succ .zero)))))))
      (fun _ _ => True) 0 :=
    (liftReE_ite (liftReE_fst (liftReE_fst (liftReE_var P₂ .zero)))
      ((liftReE_fst (liftReE_snd (liftReE_var P₂ (.succ .zero)))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_not (liftReE_fst (liftReE_snd (liftReE_var P₂ (.succ .zero))))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have hc1 : SessOK w (aEnc ℓ Pt) Ans Wd P₂
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.snd (.snd (.var .zero))))
      (fun ρ'' y => y = (envHd ρ'').2.2) 0 :=
    (liftReE_snd (liftReE_snd (liftReE_var P₂ .zero))).conseq (fun _ h => h)
      (fun ρ'' y _ ⟨p1, ⟨p0, hv0, h1⟩, hy⟩ => by rw [env_var0] at hv0; subst hv0 h1 hy; rfl) le_rfl
  have hc2 : SessOK w (aEnc ℓ Pt) Ans Wd P₂
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.snd (.snd (.var (.succ .zero)))))
      (fun ρ'' y => y = (envHd (envTl ρ'')).2.2) 0 :=
    (liftReE_snd (liftReE_snd (liftReE_var P₂ (.succ .zero)))).conseq (fun _ h => h)
      (fun ρ'' y _ ⟨p1, ⟨p0, hv1, h1⟩, hy⟩ => by rw [env_var1] at hv1; subst hv1 h1 hy; rfl) le_rfl
  have hEqE := (eqEExpr_ok (A := Ans) hb.hw64 qb
    (P := fun ρe : Env [.prod lctT lctT, .prod IdKey IdKey] =>
      (envHd ρe).1.2.1.1.length ≤ 2 ^ 24 ∧
      (envHd ρe).2.2.1.1.length ≤ n + 6 * ℓ + 2 ^ 24)
    (mB := 2 ^ 24) (hB := n + 6 * ℓ + 2 ^ 24)
    (fun ρe ⟨h1, h2⟩ => ⟨(Nat.min_le_left _ _).trans h1, by omega, h2⟩)
    hb.headBig).conseq
    (fun _ h => h) (fun _ _ _ h => h)
    (show 1377 * (2 ^ 24 / w) + 120000 ≤ 370000000 by
      have hd : 2 ^ 24 / w ≤ 2 ^ 24 / 64 := Nat.div_le_div_left hb.hw64 (by norm_num)
      have hc : (2 : ℕ) ^ 24 / 64 = 262144 := by norm_num
      rw [hc] at hd
      omega)
  have hCt := fsHdrCtEqE_ok (P := P₂)
    (c₁ := (cRecCt .v0 : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0)
      (recSrcTy :: .prod gsSrcTy (.prod .bool hctTy) :: Γ) hctTy))
    (c₂ := (.snd (.snd .v1) : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0)
      (recSrcTy :: .prod gsSrcTy (.prod .bool hctTy) :: Γ) hctTy))
    hc1 hc2
    (EqEPre := fun e1 e2 => e1.2.1.1.length ≤ 2 ^ 24 ∧ e2.2.1.1.length ≤ n + 6 * ℓ + 2 ^ 24)
    (fun ρ'' a b hp ha hb' => by
      subst ha hb'
      have hrecEnc : (BitCodec.encode (envHd ρ'').2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 :=
        hp.2.2.2.2
      rw [bv8List_encode_length] at hrecEnc
      have hℓ := hb.hℓ
      have h2 := hp.1.2.2.2
      have hc25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
      have hc24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
      have hc20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      rw [hc25] at hrecEnc
      rw [hc20] at h2
      rw [hc24]
      exact ⟨by omega, by omega⟩)
    (eqPtExpr_ok qb _) hEqE
  have hPred := (liftReE_and hBool hCt).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
    (by simp only [Nat.zero_add]; exact le_rfl)
  exact (liftReE_letE (Qb := fun _ y => QOut y) (liftReE_pair hs (liftReE_pair hqp hc))
    ((liftReE_findB (q + 1) used hL hTrans hPred).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- `CKAOp.ckaReceive` on `mkFsBundle`: charges `max qb.qPtBase qb.qPtDh`. -/
theorem ckaReceiveOp_ok {B0 : ℕ} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (γE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (tnE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t))
    (hγ : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) γE))
      (fun _ _ => True) 0)
    (htn : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) tnE))
      (fun _ _ => True) 0) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (.op CKAOp.ckaReceive (.pair γE tnE))))
      (fun _ _ => True) (max qb.qPtBase qb.qPtDh) := by
  intro M
  exact (liftReE_pureAux_op M CKAOp.ckaReceive (a := .pair γE tnE)
    ((liftReE_pair hγ htn).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (Pop := fun _ => True) (fun _ _ _ _ => trivial)
    (ckaRecvExpr_ok hw64 hPt qb _)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le

/-- `CKAOp.prngUp` on `mkFsBundle`: charges `Bik + (qb.qExtractPrf + qb.qRootExpand)`. -/
theorem prngUpOp_ok {B0 Bik : ℕ} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hw64 : 64 ≤ w)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (σE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (ikE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    (hσ : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) σE))
      (fun _ _ => True) 0)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) ikE))
      (fun _ _ => True) Bik) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (.op CKAOp.prngUp (.pair σE ikE))))
      (fun _ _ => True) (Bik + (qb.qExtractPrf + qb.qRootExpand)) := by
  intro M
  exact (liftReE_pureAux_op M CKAOp.prngUp (a := .pair σE ikE)
    ((liftReE_pair hσ hik).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)
    (Pop := fun _ => True) (fun _ _ _ _ => trivial)
    (prngUpExpr_ok hw64 qb _)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

/-- `CKAOp.fsInitReceiver` on `mkFsBundle`: charges `Bk` and returns `rs` with
`rs.2.1 = 0 ∧ rs.2.2 = []`. -/
theorem fsInitRecvOp_ok {B0 Bk : ℕ} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hw64 : 64 ≤ w)
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (kE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .k))
    (hk : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) kE))
      (fun _ _ => True) Bk) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (.op CKAOp.fsInitReceiver kE)))
      (fun _ (s : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => s.2.1 = 0 ∧ s.2.2 = []) Bk := by
  intro M
  exact (liftReE_pureAux_op M CKAOp.fsInitReceiver (a := kE) hk
    (Pop := fun _ => True) (fun _ _ _ _ => trivial)
    (fsInitRecvExpr_ok hw64 _)).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, hs⟩ => hs) (Nat.add_zero _).le

/-- `CKAOp.fsReceive B0` on `mkFsBundle` at `B0 := (q + 1) * (maxForwardJumps + 1)` and
`wLen := (2 * n + 36 * ℓ + 2 ^ 22) / 9`: returns `some (rs', (i', mOut))` with
`rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1)`, `rs'.2.2.length ≤ rs.2.2.length + maxForwardJumps`,
`i' ≤ B0`, and `MsgOutOK ℓ n Pt mOut`! -/
theorem fsReceiveOp_ok {n q qep' B0 used : ℕ} {tL : Option ℕ}
    {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (hB0Eq : B0 = (q + 1) * (maxForwardJumps + 1))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (rsE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .rs))
    (hdrE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .nat (.opt (.base .t))))
    (eE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (hrs : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) rsE))
      (fun ρ (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
        rs = (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) rsE).eval ρ ∧
        rs.2.1 ≤ used * (maxForwardJumps + 1)) 0)
    (hhdr : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) hdrE))
      (fun _ _ => True) 0)
    (he : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) eE))
      (fun _ (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        ct.2.1.1.length ≤ (2 * n + 36 * ℓ + 2 ^ 22) / 9) 0) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (.op (CKAOp.fsReceive B0) (.pair rsE (.pair hdrE eE)))))
      (fun ρ (res : Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ×
          (ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)))) =>
        ∀ rs' i' mOut, res = some (rs', (i', mOut)) →
          rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
          rs'.2.2.length ≤ ((compilePureAuxExpr M rsE).eval ρ).2.2.length + maxForwardJumps ∧
          i' ≤ B0 ∧
          MsgOutOK ℓ n Pt mOut)
      (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (((2 * n + 36 * ℓ + 2 ^ 22) / 9) / 32)) +
        1377 * ((((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 8) / w) +
        (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 8) +
        25001 * (2 * qb.qHmac1 + 20000) +
        qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 650000) := by
  intro M
  let wLen := (2 * n + 36 * ℓ + 2 ^ 22) / 9
  have hB0 : Fits w B0 := fits_mono (by rw [hB0Eq]; omega) hb.fitB0
  have hB01 : Fits w (B0 + 1) := fits_mono (by rw [hB0Eq]; omega) hb.fitB0
  have hB0Skip : Fits w (B0 + maxForwardJumps) := fits_mono (by rw [hB0Eq]; omega) hb.fitB0
  have hArg := (liftReE_pair hrs (liftReE_pair hhdr he)).conseq (B' := 0) (fun _ h => h)
    (fun _ _ _ h => h) (by omega)
  have hOp := fsRecvExpr_of_primQueryBnd (A := Ans) hb.hw64 hb.hw192 qb B0 B0 wLen
    hB0 hB01 hB0 hb.headWire
  exact (liftReE_pureAux_op M (CKAOp.fsReceive B0) (a := .pair rsE (.pair hdrE eE)) hArg
    (Pop := fun ρe =>
      let (rs, hdr, (_, wsc)) := envHd ρe
      Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
      wsc.1.1.length ≤ wLen ∧ optPtBitsLe 768 hdr.2)
    (fun ρ ⟨rs, hdr, ct⟩ _ ⟨⟨_, hrsLe⟩, _, hctLe⟩ => by
      refine ⟨fits_mono ?_ hb.fitB0, hB0Skip, hctLe, ?_⟩
      · have h1 : rs.2.1 + maxForwardJumps + 1 ≤ (used + 1) * (maxForwardJumps + 1) := by
          calc rs.2.1 + maxForwardJumps + 1
              = rs.2.1 + (maxForwardJumps + 1) := by ring
            _ ≤ used * (maxForwardJumps + 1) + (maxForwardJumps + 1) := Nat.add_le_add_right hrsLe _
            _ = (used + 1) * (maxForwardJumps + 1) := by ring
        have h2 : (used + 1) * (maxForwardJumps + 1) ≤ (q + 1) * (maxForwardJumps + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        exact h1.trans (h2.trans ((Nat.le_add_right _ maxForwardJumps).trans (Nat.le_add_right _ 2)))
      · exact match hdr.2 with
        | none => trivial
        | some p => hPt p)
    hOp).conseq (fun _ h => h)
    (fun ρ res _ ⟨⟨rs, hdr, ct⟩, ⟨⟨hrsEq, hrsLe⟩, _, hctLe⟩, hpost⟩ rs' i' ⟨pub, m⟩ hres => by
      obtain ⟨h1, h2, h3, h4⟩ := hpost rs' i' pub m hres
      change rs'.2.1 ≤ rs.2.1 + maxForwardJumps + 1 at h1
      change rs'.2.2.length ≤ min B0 rs.2.2.length + maxForwardJumps at h2
      change pub.2.1.length + optBytesLen pub.2.2.2 ≤ ct.2.1.1.length + 8 at h4
      refine ⟨?_, ?_, h3, msgOutOK_of_bytes_sum (wLen := wLen) (h4.trans (Nat.add_le_add_right hctLe 8))
        (Nat.mul_div_le _ 9)⟩
      · calc rs'.2.1 ≤ rs.2.1 + (maxForwardJumps + 1) := by omega
          _ ≤ used * (maxForwardJumps + 1) + (maxForwardJumps + 1) := Nat.add_le_add_right hrsLe _
          _ = (used + 1) * (maxForwardJumps + 1) := by ring
      · rw [← hrsEq]
        exact h2.trans (Nat.add_le_add_right (Nat.min_le_right B0 rs.2.2.length) maxForwardJumps))
    (Nat.zero_add _).le

/-- `fsTransFilterBucketE (q + 1) trE dropE` on `mkFsBundle`: `0` cost, preserves `length ≤ uBk`
and elementwise bit-length bound. -/
theorem fsTransFilterBucketE_ok {n q qep' B0 uBk Bdrop : ℕ} {tL : Option ℕ}
    {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (trE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (.list (FsTransEntRaw ℓ Pt)))
    (dropE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (htr : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) trE))
      (fun _ (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        l.length ≤ uBk ∧
        ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) 0)
    (hdrop : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) dropE))
      (fun _ _ => True) Bdrop) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (fsTransFilterBucketE (q + 1) trE dropE)))
      (fun _ (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        l.length ≤ uBk ∧
        ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) Bdrop := by
  intro M
  have hL : Fits w (q + 1) := fits_mono (by omega) hb.fitL1
  let trEntTy : Ty (SrcSig ℓ Pt) := FsTransEntRaw ℓ Pt
  let tupTy : Ty (SrcSig ℓ Pt) := .prod (.list trEntTy) .nat
  let Γ₁ := mapCtx M.fSort (.prod IdKey IdKey) (tupTy :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧
    (((envHd ρ').1.length ≤ uBk ∧
      ∀ te ∈ (envHd ρ').1, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) ∧ True)
  have hBody : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M
          (Expr.foldrB (q + 1) (.fst .v0) .nil
            (.ite (.not (.eqN (.fst .v0) (.snd .v2))) (.cons .v0 .v1) .v1) :
            Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) (tupTy :: Γ) (.list trEntTy))))
      (fun _ (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        l.length ≤ uBk ∧
        ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) 0 := by
    refine fsPureAux_of_noOps M _
      (by simp [ExprOps, Expr.v0, Expr.v1, Expr.v2])
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨⟨trs0, drop0⟩, _⟩
        refine ⟨hL, trivial, trivial, fun j _ _ => ?_⟩
        refine ⟨⟨trivial, trivial⟩, ?_⟩
        split_ifs
        · refine ⟨trivial, trivial, fits_mono ?_ hb.fitL1⟩
          let pred : (mapTy M.fSort trEntTy).denote →
              List (mapTy M.fSort trEntTy).denote → Bool := fun x _ =>
            !decide (x.1 = drop0)
          have h1 := foldr_filter_length_le pred
            (List.drop (j + 1) (trs0.take (q + 1)))
          have h2 : (List.drop (j + 1) (trs0.take (q + 1))).length ≤ q + 1 := by
            simp only [List.length_drop, List.length_take]; omega
          exact (Nat.succ_le_succ (h1.trans h2)).trans (Nat.le_succ _)
        · exact trivial)
      (fun ρ' hp _ => by
        rcases ρ' with _ | ⟨⟨trs0, drop0⟩, _⟩
        let pred : (mapTy M.fSort trEntTy).denote →
            List (mapTy M.fSort trEntTy).denote → Bool := fun x _ => !decide (x.1 = drop0)
        have h1 := foldr_filter_length_le pred (trs0.take (q + 1))
        have h2 : (trs0.take (q + 1)).length ≤ uBk := by
          rw [List.length_take]; exact (Nat.min_le_right _ _).trans hp.2.1.1
        refine ⟨h1.trans h2, fun te hte => ?_⟩
        exact hp.2.1.2 te (List.mem_of_mem_take (foldr_filter_mem pred (trs0.take (q + 1)) hte)))
  exact (liftReE_letE
    (Qb := fun _ (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
      l.length ≤ uBk ∧ ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
    (liftReE_pair htr hdrop) hBody).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `honest` cache lookup in `fsMultiBucketAuthStartRecvC` (`qb.qPtEq` cost): preserves `cache_ok`
bound `sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1`. -/
theorem startRecv_honest_ok {q qep' B0 uTbl uSess uBk : ℕ}
    {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (FsHsRaw ℓ Pt))
    (tE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (tnE : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t))
    (hh : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) hE))
      (fun _ hv => MbHsInv (w := w) q qep' uTbl uSess uBk hv) 0)
    (ht : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) tE))
      (fun _ _ => True) 0)
    (htnWire : isWireOnly tnE = true) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    let _cEntTy : Ty (SrcSig ℓ Pt) :=
      FsCacheEntRaw ℓ Pt
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M
          (.caseOpt (.tget (mbHsCache hE) tE) .none
            (.ite
              (.op (O := SrcOO ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.eqT
                (.pair (.fst .v0) (tnE.renameM (fun _ v => Var.succ v))))
              (.some (.snd .v0)) .none))))
      (fun _ (optEnt : Option (BitVec 256 × BitVec 256 × Option ℕ)) =>
        ∀ ent sIdx, optEnt = some ent → ent.2.2 = some sIdx →
          sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
      qb.qPtEq := by
  intro M cEntTy
  have hLookup : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (.tget (mbHsCache hE) tE)))
      (fun _ (ce? : Option (Pt × BitVec 256 × BitVec 256 × Option ℕ)) =>
        ∀ ce sIdx, ce? = some ce → ce.2.2.2 = some sIdx →
          sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) 0 :=
    (liftReE_tget (liftReE_fst hh) ht).conseq (fun _ h => h)
      (fun _ ce? _ ⟨tbl, tv, ⟨hv, hhInv, htbl⟩, _, hce⟩ ce sIdx h1 h2 => by
        subst htbl
        rw [hce] at h1
        exact hhInv.cache_ok tv ce sIdx h1 h2) le_rfl
  let Γ₁ := mapCtx M.fSort (.prod IdKey IdKey) (cEntTy :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧ ∀ sIdx, (envHd ρ').2.2.2 = some sIdx →
      sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1
  have hTnWkWire : isWireOnly (tnE.renameM (Δ := cEntTy :: Γ) (fun _ v => Var.succ v)) = true :=
    (isWireOnly_renameM _ tnE).trans htnWire
  have hTnWkNo : noOpExpr
      (compilePureAuxExpr M (tnE.renameM (Δ := cEntTy :: Γ) (fun _ v => Var.succ v))) = true :=
    noOpExpr_compilePureAuxExpr M _ (noOpExpr_of_isWireOnly _ hTnWkWire)
  have hTnWkFit : ∀ ρ' : Env Γ₁, exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr M (tnE.renameM (Δ := cEntTy :: Γ) (fun _ v => Var.succ v))) ρ' := by
    have hWireC : ∀ {Δ' t'} (x : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Δ' t'),
        isWireOnly x = true → isWireOnly (compilePureAuxExpr M x) = true := by
      intro Δ' t' x hx
      induction x with
      | var _ | unit | none | bool _ => rfl
      | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | not a ih => exact ih hx
      | pair a b iha ihb | and a b iha ihb | letE a b iha ihb =>
        dsimp only [compilePureAuxExpr, isWireOnly] at hx ⊢
        rw [Bool.and_eq_true] at hx ⊢
        exact ⟨iha hx.1, ihb hx.2⟩
      | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc =>
        dsimp only [compilePureAuxExpr, isWireOnly] at hx ⊢
        rw [Bool.and_eq_true, Bool.and_eq_true] at hx ⊢
        exact ⟨⟨iha hx.1.1, ihb hx.1.2⟩, ihc hx.2⟩
      | _ => exact nomatch hx
    exact fun ρ' => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (hWireC _ hTnWkWire) ρ'
  have hTnWk : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (tnE.renameM (Δ := cEntTy :: Γ) (fun _ v => Var.succ v))))
      (fun _ _ => True) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hTnWkNo)
      (fun ρ' _ _ => hTnWkFit ρ') (fun _ _ _ => trivial)
      (fun ρ' _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hTnWkNo ρ'))
  have hEqT : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M
          (.op CKAOp.eqT (.pair (.fst .v0) (tnE.renameM (fun _ v => Var.succ v))))))
      (fun _ _ => True) qb.qPtEq :=
    (liftReE_pureAux_op M CKAOp.eqT (a := .pair (.fst .v0) (tnE.renameM (fun _ v => Var.succ v)))
      ((liftReE_pair (liftReE_fst (liftReE_var P₁ .zero)) hTnWk).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (Pop := fun _ => True) (fun _ _ _ _ => trivial) (eqPtExpr_ok qb _)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hSomeEnt : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.some (.snd (.var .zero))))
      (fun _ (optEnt : Option (BitVec 256 × BitVec 256 × Option ℕ)) =>
        ∀ ent sIdx, optEnt = some ent → ent.2.2 = some sIdx →
          sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) 0 :=
    (liftReE_some (liftReE_snd (liftReE_var _ .zero))).conseq (fun _ h => h)
      (fun ρ' _ hp ⟨ent0, ⟨ce0, hv0, hent⟩, hsome⟩ ent sIdx h1 h2 => by
        rw [env_var0] at hv0
        subst hv0 hent hsome
        cases h1
        exact hp.2 sIdx h2) le_rfl
  have hNoneEnt : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.none (t := .prod BV256 (.prod BV256 (.opt .nat)))))
      (fun _ (optEnt : Option (BitVec 256 × BitVec 256 × Option ℕ)) =>
        ∀ ent sIdx, optEnt = some ent → ent.2.2 = some sIdx →
          sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) 0 :=
    (liftReE_none (t := .prod BV256 (.prod BV256 (.opt .nat))) _).conseq (fun _ h => h)
      (fun _ y _ hnone _ _ h1 => by rw [hnone] at h1; cases h1) le_rfl
  exact (liftReE_caseOpt hLookup
    (Qa := fun _ (ce : Pt × BitVec 256 × BitVec 256 × Option ℕ) =>
      ∀ sIdx, ce.2.2.2 = some sIdx → sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
    (fun _ ce _ hce sIdx hs => hce ce sIdx rfl hs)
    ((liftReE_none (t := .prod BV256 (.prod BV256 (.opt .nat))) _).conseq (fun _ h => h)
      (fun _ y _ hnone _ _ h1 => by rw [hnone] at h1; cases h1) (Nat.zero_le _))
    ((liftReE_ite hEqT hSomeEnt hNoneEnt).conseq (fun _ h => h) (fun _ _ _ h => h)
      (Nat.add_zero _).le)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- `CKAOp.eqM` on `mkFsBundle` for `deliverEC`'s final `eqOut` check: charges
`1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000` (`min`-gated by the recorded
message's `4 * ℓ + 2 ^ 17` byte bound!). -/
theorem eqMOp_deliver_ok {n q qep' B0 : ℕ} {tL : Option ℕ}
    {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (SrcSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (m1E m2E : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (hm1 : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) m1E))
      (fun _ (m1 : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) => MsgOutOK ℓ n Pt m1) 0)
    (hm2 : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) m2E))
      (fun _ (m2 : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) =>
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m2.1, m2.2)).length ≤ sessSendMaxF8 ℓ) 0) :
    let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr M (.op CKAOp.eqM (.pair m1E m2E))))
      (fun _ _ => True)
      (1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000) := by
  intro M
  have hOp := eqMExpr_ok (A := Ans) hb.hw64 qb
    (P := fun ρe : Env [.prod (.prod lpubT PlainT) (.prod lpubT PlainT), .prod IdKey IdKey] =>
      MsgOutOK ℓ n Pt (envHd ρe).1 ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (envHd ρe).2.1, (envHd ρe).2.2)).length ≤
        sessSendMaxF8 ℓ)
    (mB := 8 * ℓ + 2 ^ 18) (hB := n + 6 * ℓ + 2 ^ 22)
    (fun ρe ⟨h1, h2⟩ => by
      obtain ⟨h1pq, h1ad⟩ := msgOutOK_bytes_le h1
      obtain ⟨h2pq, h2ad⟩ := trans_msg_bytes_le h2
      have mpq : min (envHd ρe).1.1.2.1.length (envHd ρe).2.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 :=
        (Nat.min_le_right _ _).trans h2pq
      have mad : min (optBytesLen (envHd ρe).1.1.2.2.2) (optBytesLen (envHd ρe).2.1.2.2.2) ≤
          4 * ℓ + 2 ^ 17 :=
        (Nat.min_le_right _ _).trans h2ad
      have ho1 : OuterDFPrngOps.optBytesLen (envHd ρe).1.1.2.2.2 =
          optBytesLen (envHd ρe).1.1.2.2.2 := by cases (envHd ρe).1.1.2.2.2 <;> rfl
      have ho2 : OuterDFPrngOps.optBytesLen (envHd ρe).2.1.2.2.2 =
          optBytesLen (envHd ρe).2.1.2.2.2 := by cases (envHd ρe).2.1.2.2.2 <;> rfl
      dsimp only
      have hc17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
      have hc18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
      have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
      rw [hc17] at mpq mad h2pq h2ad
      rw [hc22] at h1pq h1ad ⊢
      rw [hc18, ho1, ho2]
      exact ⟨by omega, h1pq, by omega, h1ad, by omega⟩)
    hb.headMsg
  exact (liftReE_pureAux_op M CKAOp.eqM (a := .pair m1E m2E)
    ((liftReE_pair hm1 hm2).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl)
    (Pop := fun ρe =>
      MsgOutOK ℓ n Pt (envHd ρe).1 ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (envHd ρe).2.1, (envHd ρe).2.2)).length ≤
        sessSendMaxF8 ℓ)
    (fun _ _ _ h => h) hOp).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le

/-- Instantaneously converts any `SessOK` goal on `fsMultiPureAuxBundle` into a `SessOK` goal on
`mkFsBundle ... sampM queryM` with opaque `sampM` and `queryM` free variables (`rfl`, `< 10`
heartbeats!). -/
theorem on_mkFsBundle {qep' qR B0 : ℕ} {Γ : List (Ty (SrcSig ℓ Pt))} {t : Ty (SrcSig ℓ Pt)}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Q : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    {B : ℕ} (e : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    (h : ∀ {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
        {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
        (sampM : (s : I₁.smp.Samp) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
            [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
        (queryM : (g : I₁.Tag) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
            [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.cod g))),
      SessOK w (aEnc ℓ Pt) Ans Wd P
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) e)) Q B) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr
          (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) e))
      Q B :=
  h _ _

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem on_mkFsBundle_expr {qep' qR B0 : ℕ}
    {Γ : List (Ty (SrcSig ℓ Pt))} {t : Ty (SrcSig ℓ Pt)}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (e : Expr (SrcOO ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    (Pr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)
      (mapTy (fSortCKA ℓ Pt) t) → Prop)
    (h : ∀ {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
        {I₁ : Iface (SrcSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
        (sampM : (s : I₁.smp.Samp) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
            [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
        (queryM : (g : I₁.Tag) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
            [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.cod g))),
      Pr (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) e)) :
    Pr (compilePureAuxExpr
        (fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) qep' qR B0) e) :=
  h _ _

end PureBundleCerts

end DlIjHelpers

end Computational.Proofs.WordRAM.Session.RedFSAuthDlIjPure
