/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK  -- proof-setup: allow-public-import FsVpInv, FsRecOK, FsSendMsgOK, FsSendCtOK, FsRecvMsgOK, FsMultiOpCerts, FsOuterQPre, FsOuterQPost, and SubstSrcOK appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import fsMultiDFBucketPaperFsRecvC, fsMultiDFBucketForgedHdrRevealC, and fsMultiDFBucketModeRevealC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import DFPkgFs appears in dummyFig8SmDFRed_dfPkgFs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.RedFSAuthPosts
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK

/-!
# Shared Multi-Session FS-AEAD Hook `SubstSrcOK` Certificates (`OuterDFFsHooksSOK`)

**Not trusted.** Proves shared `SubstSrcOK` certificates for the multi-session FS-AEAD hooks
consumed by both `#56` (`SESS-ODF-6`, `B_fs` via `hooksFSMultiC` over `fsMultiHsTy`) and
`#59` (`SESS-ODF-9`, `B_fs_u` via `hooksFSMultiDFBucketPaperModeC` over `fsMultiDFBucketHsTy`):

1. **§1 Strengthened Book & Step Hook Invariants (`FsBookStrongOK`, `FsHookStepInv`)**:
   * Polymorphic over any hook-state prefix `(t1, t2, t3)` sharing the `(book, lfWin)` tail
     (`.prod (.tbl (.opt mBookTyAt)) .bool`), covering both `fsMultiHsTy` and `fsMultiDFBucketHsTy`
     with zero duplication, and parametric in `RInv : ℕ → (routerStTy ℓ Pt).denote → Prop`.
2. **§2 Challenger Answer & `FsOuterQPost` Unpackers (`FsChalAnsOK`, `fsChalAnsOK_opCap`)**:
   * Unpacks target-session (`x.1 = sIdx`) `fsChalAnsA_opCap` replies and non-target-session
     (`x.1 ≠ sIdx`) `LocalRouterOut` replies on `.tr`, `.ch`, `.dl`, `.ij`, and `.cs` into
     `FsSendCtOK`, `FsRecvMsgOK`, and `Fig8DFROutBound` arm-2 sender-state length bounds.
3. **§3–§5 Hook `SubstSrcOK` Certificates (`fsSend`, `fsRecv`, `reveal`) & `dummyFig8SmDFRed`**:
   * `fsMultiFsSendC_substSrcOK` and `fsMultiDFBucketFsSendC_substSrcOK`
   * `fsMultiFsRecvC_substSrcOK` and `fsMultiDFBucketPaperFsRecvC_substSrcOK`
   * `fsMultiRevealC_substSrcOK`, `fsMultiDFBucketRevealC_substSrcOK`,
     `fsMultiDFBucketForgedHdrRevealC_substSrcOK`, and `fsMultiDFBucketModeRevealC_substSrcOK`
   * `dummyFig8SmDFRed_dfPkgFs`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (healedByE maxN orE pGet)
open CryptoGames.SM.Construction (Mode anyExtMultiDFVRE fsMultiDFBucketForgedHdrRevealC
  fsMultiDFBucketFsSendC fsMultiDFBucketHsBook fsMultiDFBucketHsCache fsMultiDFBucketHsGetBookAt
  fsMultiDFBucketHsLfWin fsMultiDFBucketHsMk fsMultiDFBucketHsSessionsTbl fsMultiDFBucketHsSetBookAt
  fsMultiDFBucketHsSetLfWin fsMultiDFBucketHsTableTbl fsMultiDFBucketHsTy fsMultiDFBucketModeRevealC
  fsMultiDFBucketPaperFsRecvC fsMultiDFBucketRevealC fsMultiDFSessBookTy fsMultiFsRecvC
  fsMultiFsSendC fsMultiHsBook fsMultiHsCache fsMultiHsGetBookAt fsMultiHsLfWin fsMultiHsMk
  fsMultiHsSessions fsMultiHsSetBookAt fsMultiHsSetLfWin fsMultiHsTable fsMultiHsTy
  fsMultiRevealC fsMultiVpTy fsTransEntryTy fsTransFilterE fsTransFindE fsaeadMultiHeaderAdIface
  healEpoch rangeListC unliftMultiDFVRE unliftMultiVRE)
open CryptoGames.SM.Engine (cGsEpoch cGsTL cGsTy cRecMsg cRecTy cSafeChE realPartyE vpId vpMk
  vpRoot vpTcur vpTcurNat vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp Env Expr FSAEADTag IdKey Iface Ops PlainT Sig Ty Var atomicFig8Ops
  atomicSessionOps atomicSig ckaStT fig8HdrT fig8SmCodecDF fsRecvStT fsRrDec fsSendStOfV fsSendStT
  fsaeadHeaderIface lctOfV lctT lpubOfV lpubT)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst exprWk1 exprWk1_eval fsMultiPureAuxBundle liftEnv1 liftEnvFst
  routerQueryMacro routerStTy toFsTag)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fsAnsCap sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_fsSendStOfV_len_eq
  encode_nat_len_le_of_lt_pow sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound
  dummyFig8SmDFRed_dfSimPkg fig8DFROutBound_inr_inr_none valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK exprFitsW_healedByE
  exprFitsW_maxN exprFitsW_orE exprFitsW_pGet)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiOpCerts
  SubstSrcOK.query_router_noOp SubstSrcOK.withValFitsW envFitsW_evalEnvMap_wire
  outerDFQinOf_valFitsW prngSigAt toFsMultiCod toFsMultiDom)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsOuterQPost
  FsOuterQPre FsRecOK FsRecvMsgOK FsSendCtOK FsSendMsgOK FsVpInv SubstSrcOK.caseOpt_fsPure
  SubstSrcOK.caseOpt_noOp_fs SubstSrcOK.caseSum_noOp_fs SubstSrcOK.ite_fsPure
  SubstSrcOK.ite_noOp_fs SubstSrcOK.of_false SubstSrcOK.pointwise SubstSrcOK.ret_fsPure
  compilePureAuxExpr_fsMulti_eq_fsPure exprFitsW_anyExtMultiDFVRE exprFitsW_unliftMultiDFVRE
  fig8DFROutBound_arm2_fs fsRecvByteCap fsRecvMsgOK_of_bytes_sum fsRecvMsgOK_of_send fsSendByteCap
  fsTransFilterE_sessOK fsTransFindE_sessOK rangeListC_substSrcOK unliftMultiDFVRE_eval_props
  unliftMultiVRE_eq_df)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool liftReE_caseOpt
  liftReE_fst liftReE_inl liftReE_inr liftReE_ite liftReE_none liftReE_not liftReE_pair liftReE_snd
  liftReE_some liftReE_tget liftReE_tset liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (sessOpByteCap shiftedBfsRecvOpCap
  shiftedBfsSendOpCap shiftedFsRecvPost shiftedFsRecvPre shiftedFsSendPost shiftedFsSendPre)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_op)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgFs outerDFQinOf)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerPrimCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (exprWork_of_noOpExpr isWireOnly
  isWireOnly_liftEnv1 isWireOnly_liftEnvFst isWireOnly_renameM liftQFree_of_noOpExpr noOpExpr
  noOpExpr_compilePureAuxExpr)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (encode_opt_lct_length_eq)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn LocalRouterOut fsAuthCapIn
  fsAuthCapK lPubOfExpr_eval_bytes_sum_le localRouterOut_dl_idx_le localRouterOut_ij_idx_le
  sessSendMaxF8_le_fsAuthCapK trans_msg_bytes_le)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (le_maxWNat_of_fits lpubShp maxWNat
  ofCaps sat_bv256 sat_plain sat_u32)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (sat_pt_of_len valFitsW_bytes_of_len)

/-! ## §1. Strengthened Book & Step Hook Invariants (`FsBookStrongOK`, `FsHookStepInv`) -/

section BookAndStepInv

/-- Concrete `fsMultiDFSessBookTy` at `(ℓ, Pt)`. -/
abbrev mBookTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiDFSessBookTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Concrete `fsaeadMultiHeaderAdIface` at `(ℓ, Pt)`. -/
abbrev fsMultiHdrIface (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :=
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

/-- Concrete `fsMultiVpTy` at `(ℓ, Pt)`. -/
abbrev mVpTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Concrete `fsMultiHsTy` at `(ℓ, Pt)` (`#56`). -/
abbrev mHsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Concrete `fsMultiDFBucketHsTy` at `(ℓ, Pt)` (`#59`). -/
abbrev mbHsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiDFBucketHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Polymorphic 5-tuple hook state type `t1 × t2 × t3 × (.tbl (.opt mBookTyAt)) × .bool`,
unifying `mHsTyAt` (`#56`) and `mbHsTyAt` (`#59`). -/
@[expose, reducible] def hsBookTailTy {ℓ : ℕ} {Pt : Type}
    (t1 t2 t3 : Ty (prngSigAt ℓ Pt)) : Ty (prngSigAt ℓ Pt) :=
  .prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool)))

/-- Strengthened per-session `book` entry invariant: bounds full list length `bk.2.2.length ≤ cntCap`
so both `.cons` `exprFitsW` (`fsSend`) and `FsBookEntryOK ℓ L` (`fsTransFindE` / `fsTransFilterE`)
follow immediately. -/
@[expose] def FsBookStrongOK (ℓ cntCap : ℕ) (Pt : Type) [BitCodec Pt]
    (bk : (mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)).denote) : Prop :=
  bk.2.1 ≤ cntCap ∧
  bk.2.2.length ≤ cntCap ∧
  ∀ e ∈ bk.2.2, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23

theorem FsBookStrongOK.mono {ℓ c1 c2 : ℕ} {Pt : Type} [BitCodec Pt] (hc : c1 ≤ c2)
    {bk : (mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)).denote} (h : FsBookStrongOK ℓ c1 Pt bk) :
    FsBookStrongOK ℓ c2 Pt bk :=
  ⟨h.1.trans hc, h.2.1.trans hc, h.2.2⟩

/-- Strengthened `book` table invariant across all session indices `s : ℕ`. -/
@[expose] def FsBookStrongTblOK (ℓ cntCap : ℕ) (Pt : Type) [BitCodec Pt]
    (book : ℕ → Option ((mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)).denote)) : Prop :=
  ∀ s bk, book s = some bk → FsBookStrongOK ℓ cntCap Pt bk

theorem fsBookStrongTblOK_mono {ℓ c1 c2 : ℕ} {Pt : Type} [BitCodec Pt] (hc : c1 ≤ c2)
    {book} (h : FsBookStrongTblOK ℓ c1 Pt book) : FsBookStrongTblOK ℓ c2 Pt book :=
  fun s bk hs => (h s bk hs).mono hc

theorem fsBookStrongTblOK_set {ℓ cntCap : ℕ} {Pt : Type} [BitCodec Pt]
    {book} (h : FsBookStrongTblOK ℓ cntCap Pt book) (s0 : ℕ) {bk0} (hbk0 : FsBookStrongOK ℓ cntCap Pt bk0) :
    FsBookStrongTblOK ℓ cntCap Pt (fun s => if s = s0 then some bk0 else book s) := by
  intro s bk hs
  by_cases heq : s = s0
  · subst heq; simp only [↓reduceIte, Option.some.injEq] at hs; subst hs; exact hbk0
  · simp only [heq, ↓reduceIte] at hs; exact h s bk hs

/-- Unified hook + router step invariant for `HR0` / `HR1` / `HR2` in `FsHooksSubstSOK`,
polymorphic over prefix types `(t1, t2, t3)`, prefix predicate `HPrefix`, and router invariant `RInv`. -/
@[expose] def FsHookStepInv {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} (HPrefix : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote ×
      (mapTy (fSortCKA ℓ Pt) t3).denote → Prop)
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (cntCap u : ℕ)
    (h : (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote) (r : (routerStTy ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)) h ∧
  HPrefix (h.1, h.2.1, h.2.2.1) ∧
  FsBookStrongTblOK ℓ cntCap Pt h.2.2.2.1 ∧
  RInv u r

theorem fsHookStepInv_hr01 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix0 HPrefix1 : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote ×
      (mapTy (fSortCKA ℓ Pt) t3).denote → Prop}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {cntCap u : ℕ} (hPref : ∀ p, HPrefix0 p → HPrefix1 p)
    (h : (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote) (r : (routerStTy ℓ Pt).denote)
    (h0 : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntCap u h r) :
    FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntCap u h r :=
  ⟨h0.1, hPref _ h0.2.1, h0.2.2.1, h0.2.2.2⟩

theorem fsHookStepInv_hr12 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix1 : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote ×
      (mapTy (fSortCKA ℓ Pt) t3).denote → Prop}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {cntPre cntPost u0 u2 uMax : ℕ}
    (hCnt : cntPre ≤ cntPost) (hu : u0 ≤ u2) (huMax : u2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    (h : (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote) (r : (routerStTy ℓ Pt).denote)
    (h1 : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 h r) :
    FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost u2 h r :=
  ⟨h1.1, h1.2.1, fsBookStrongTblOK_mono hCnt h1.2.2.1, hRMono hu huMax h1.2.2.2⟩

end BookAndStepInv

/-! ## §2. Challenger Answer & `FsOuterQPost` Unpackers (`FsChalAnsOK`, `fsChalAnsOK_opCap`) -/

section ChalAnsUnpack

/-- Challenger answer invariant bundle on `.inr (.inr g)` needed by `fsSend`, `fsRecv`, and `reveal`. -/
structure FsChalAnsOK (ℓ w n q : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (hw0 : 0 < w)
    (Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) hw0)) : Prop where
  tr_ok : ∀ x ct, Ans (.inr (.inr .tr)) x (some ct) → FsSendCtOK ℓ q n Pt ct
  ch_ok : ∀ x ct, Ans (.inr (.inr .ch)) x (some ct) → FsSendCtOK ℓ q n Pt ct
  dl_ok : ∀ x idx mo, Ans (.inr (.inr .dl)) x (some (.inr (idx, mo))) →
    idx ≤ fsCapNat ∧ idx < 2 ^ 192 ∧ (∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
  ij_ok : ∀ x idx mo, Ans (.inr (.inr .ij)) x (some (.inr (idx, mo))) →
    idx ≤ fsCapNat ∧ idx < 2 ^ 192 ∧ (∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
  cs_ok : ∀ x ss, Ans (.inr (.inr .cs)) x (some ss) →
    (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096

/-- Zero-residual instantiation of `FsChalAnsOK` on `fsChalAnsA_opCap`. -/
theorem fsChalAnsOK_opCap {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (hw0 : 0 < w) :
    FsChalAnsOK ℓ w n q hw0
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat) where
  tr_ok _ ct h := by
    have hlen : (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ fsAnsCap ℓ q n .tr := h.1
    have hlen' := hlen
    rw [encode_opt_lct_length_eq (ℓ := ℓ) (Pt := Pt) ct] at hlen'
    dsimp only [fsAnsCap] at hlen'
    have hc25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
    have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
    exact ⟨by rw [hc25] at hlen'; rw [hc23]; omega, Or.inr hlen⟩
  ch_ok _ ct h := by
    have hlen : (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ fsAnsCap ℓ q n .ch := h.1
    have hlen' := hlen
    rw [encode_opt_lct_length_eq (ℓ := ℓ) (Pt := Pt) ct] at hlen'
    dsimp only [fsAnsCap] at hlen'
    have hc25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
    have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
    exact ⟨by rw [hc25] at hlen'; rw [hc23]; omega, Or.inr hlen⟩
  dl_ok _ idx mo h := by
    have hlen : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
          (fun p => (lpubOfV p.1, p.2)) (.inr (idx, mo))))).length ≤
        fsAnsCap ℓ q n .dl := h.1
    have hnl : NatLeavesLt (fsCapNat + 1) ((fsaeadHeaderIface ℓ Pt).cod .dl) (some (.inr (idx, mo))) := h.2.2
    have hidx : idx < fsCapNat + 1 := hnl.1
    have hcap192 : fsCapNat < 2 ^ 192 := by dsimp only [fsCapNat]; norm_num
    refine ⟨Nat.le_of_lt_succ hidx, lt_of_le_of_lt (Nat.le_of_lt_succ hidx) hcap192, fun m hm => ?_⟩
    subst hm
    have henc : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
          (fun p => (lpubOfV p.1, p.2)) (.inr (idx, some m))))).length =
        2 + (BitCodec.encode idx).length + 1 +
          (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length := by
      change (true :: true :: (BitCodec.encode idx ++ (true :: BitCodec.encode (lpubOfV m.1, m.2)))).length = _
      simp only [List.length_cons, List.length_append]; omega
    rw [henc] at hlen
    dsimp only [fsAnsCap] at hlen
    unfold FsRecvMsgOK
    omega
  ij_ok _ idx mo h := by
    have hlen : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
          (fun p => (lpubOfV p.1, p.2)) (.inr (idx, mo))))).length ≤
        fsAnsCap ℓ q n .ij := h.1
    have hnl : NatLeavesLt (fsCapNat + 1) ((fsaeadHeaderIface ℓ Pt).cod .ij) (some (.inr (idx, mo))) := h.2.2
    have hidx : idx < fsCapNat + 1 := hnl.1
    have hcap192 : fsCapNat < 2 ^ 192 := by dsimp only [fsCapNat]; norm_num
    refine ⟨Nat.le_of_lt_succ hidx, lt_of_le_of_lt (Nat.le_of_lt_succ hidx) hcap192, fun m hm => ?_⟩
    subst hm
    have henc : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
          (fun p => (lpubOfV p.1, p.2)) (.inr (idx, some m))))).length =
        2 + (BitCodec.encode idx).length + 1 +
          (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length := by
      change (true :: true :: (BitCodec.encode idx ++ (true :: BitCodec.encode (lpubOfV m.1, m.2)))).length = _
      simp only [List.length_cons, List.length_append]; omega
    rw [henc] at hlen
    dsimp only [fsAnsCap] at hlen
    unfold FsRecvMsgOK
    omega
  cs_ok _ ss h := by
    have hlen : (BitCodec.encode (some (fsSendStOfV ss))).length ≤ fsAnsCap ℓ q n .cs := h.1
    dsimp only [fsAnsCap] at hlen
    have hc12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
    omega

/-- Unpacks `FsOuterQPost` on `.tr` (`y1 = some ct`) into `FsSendCtOK ℓ q n Pt ct`. -/
theorem fsSendCtOK_of_qPost_tr {ℓ w n q sIdx u : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hu60 : u + 1 < 2 ^ 60)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag .tr))).denote)
    (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (hq : FsOuterQPost ℓ w n sIdx Pt C encT Ans .tr u x (some ct)) : FsSendCtOK ℓ q n Pt ct := by
  unfold FsOuterQPost at hq
  split_ifs at hq with heq
  · exact hAns.tr_ok x.2 ct hq
  · dsimp only [LocalRouterOut, Sat] at hq
    have hidx : ct.1 ≤ u + 1 := hq.1
    have hserEnc : (BitCodec.encode ct.2.1.1).length ≤ fsAuthCapK ℓ := hq.2.1.1.2
    rw [bv8List_encode_length] at hserEnc
    dsimp only [fsAuthCapK] at hserEnc
    have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
    have hc20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    have hlen20 : ct.2.1.1.length ≤ 4 * ℓ + 2 ^ 20 := by rw [hc23] at hserEnc; rw [hc20]; omega
    exact ⟨by rw [hc20] at hlen20; rw [hc23]; omega, Or.inl ⟨lt_of_le_of_lt hidx hu60, hlen20⟩⟩

/-- Unpacks `FsOuterQPost` on `.dl` (`y1 = some (.inr (idx, mo))`). -/
theorem fsRecvOut_of_qPost_dl {ℓ w n q sIdx u maxAccCap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hCapAcc : fsCapNat ≤ maxAccCap)
    (huAcc : (u + 1) * (maxForwardJumps + 1) ≤ maxAccCap) (hAcc192 : maxAccCap < 2 ^ 192)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag .dl))).denote)
    (hct : x.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (idx : ℕ) (mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))
    (hq : FsOuterQPost ℓ w n sIdx Pt C encT Ans .dl u x (some (.inr (idx, mo)))) :
    idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ (∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m) := by
  unfold FsOuterQPost at hq
  split_ifs at hq with heq
  · obtain ⟨h1, h2, h3⟩ := hAns.dl_ok x.2 idx mo hq
    exact ⟨h1.trans hCapAcc, h2, h3⟩
  · have hidx : idx ≤ (u + 1) * (maxForwardJumps + 1) := localRouterOut_dl_idx_le hq rfl
    have hidxAcc : idx ≤ maxAccCap := hidx.trans huAcc
    refine ⟨hidxAcc, lt_of_le_of_lt hidxAcc hAcc192, fun ⟨pv, pl⟩ hm => ?_⟩
    have hsum := lPubOfExpr_eval_bytes_sum_le C encT x.2.2.2 (hq.2 idx pv pl (hm ▸ rfl))
    exact fsRecvMsgOK_of_bytes_sum (Nat.add_le_add_right hct 8 |>.trans' hsum)

/-- Unpacks `FsOuterQPost` on `.ij` (`y1 = some (.inr (idx, mo))`). -/
theorem fsRecvOut_of_qPost_ij {ℓ w n q sIdx u maxAccCap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hCapAcc : fsCapNat ≤ maxAccCap)
    (huAcc : (u + 1) * (maxForwardJumps + 1) ≤ maxAccCap) (hAcc192 : maxAccCap < 2 ^ 192)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag .ij))).denote)
    (hct : x.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (idx : ℕ) (mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))
    (hq : FsOuterQPost ℓ w n sIdx Pt C encT Ans .ij u x (some (.inr (idx, mo)))) :
    idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ (∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m) := by
  unfold FsOuterQPost at hq
  split_ifs at hq with heq
  · obtain ⟨h1, h2, h3⟩ := hAns.ij_ok x.2 idx mo hq
    exact ⟨h1.trans hCapAcc, h2, h3⟩
  · have hidx : idx ≤ (u + 1) * (maxForwardJumps + 1) := localRouterOut_ij_idx_le hq rfl
    have hidxAcc : idx ≤ maxAccCap := hidx.trans huAcc
    refine ⟨hidxAcc, lt_of_le_of_lt hidxAcc hAcc192, fun ⟨pv, pl⟩ hm => ?_⟩
    have hsum := lPubOfExpr_eval_bytes_sum_le C encT x.2.2.2 (hq.2 idx pv pl (hm ▸ rfl))
    exact fsRecvMsgOK_of_bytes_sum (Nat.add_le_add_right hct 8 |>.trans' hsum)

/-- Unpacks `FsOuterQPost` on `.cs` (`y1 = some ss`) into `(BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096`. -/
theorem vsLen_of_qPost_cs {ℓ w n q sIdx u : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} (hw192 : w ≤ 192) {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) hw0)}
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag .cs))).denote)
    (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote)
    (hq : FsOuterQPost ℓ w n sIdx Pt C encT Ans .cs u x (some ss)) :
    (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096 := by
  unfold FsOuterQPost at hq
  split_ifs at hq with heq
  · exact hAns.cs_ok x.2 ss hq
  · dsimp only [LocalRouterOut, Sat] at hq
    have hss : ss.2 ≤ maxWNat w := hq.2
    have hltW : ss.2 < 2 ^ w := Nat.lt_of_le_pred (Nat.two_pow_pos w) hss
    have hlt192 : ss.2 < 2 ^ 192 := lt_of_lt_of_le hltW (Nat.pow_le_pow_right (by decide : 0 < 2) hw192)
    rw [encode_option_some_len, encode_fsSendStOfV_len_eq]
    have hnat := encode_nat_len_le_of_lt_pow hlt192
    omega

/-- `LocalRouterIn .tr` from `FsSendMsgOK`, `Fits w hdr.1`, `Fits w (fsAuthCapK ℓ)`, and `hPt`. -/
theorem localRouterIn_tr_of_sendMsgOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hK : Fits w (fsAuthCapK ℓ)) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hdr : ℕ × Option Pt)
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)
    (hEpW : Fits w hdr.1) (hm : FsSendMsgOK ℓ Pt m) :
    LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .tr (hdr, m) := by
  have hhdrSat : Sat (aEnc ℓ Pt) fig8HdrT (ofCaps (fsAuthCapK ℓ) 0 (maxWNat w) fig8HdrT) hdr := by
    refine ⟨le_maxWNat_of_fits hEpW, ?_⟩
    dsimp only [ofCaps, fig8HdrT]
    cases hdr.2 with
    | none => exact trivial
    | some p0 =>
      exact sat_pt_of_len (fun p => (hPt p).trans (by dsimp only [fsAuthCapK]; omega)) p0
  rcases m with ⟨⟨pn, pq, sv, addrs⟩, pl⟩
  unfold FsSendMsgOK at hm
  rw [encode_prod_length] at hm; dsimp only at hm
  have hpubEq : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (sv, addrs))))).length =
      (BitCodec.encode pn).length + (BitCodec.encode pq).length +
      (BitCodec.encode (ReductionDsl.salt32OfV sv)).length + (BitCodec.encode addrs).length := by
    change (BitCodec.encode (pn, pq, ReductionDsl.salt32OfV sv, addrs)).length = _
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    rw [encode_prod_length]; dsimp only
    omega
  rw [hpubEq] at hm
  have hCapK := sessSendMaxF8_le_fsAuthCapK ℓ
  have hpqEnc : (BitCodec.encode pq).length ≤ sessSendMaxF8 ℓ := by omega
  have hadEnc : (BitCodec.encode addrs).length ≤ sessSendMaxF8 ℓ := by omega
  have hpqSat := (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 pq (hpqEnc.trans hCapK)).2
  have hadSat : Sat (aEnc ℓ Pt) (.opt (ReductionDsl.B 32)) (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) addrs := by
    cases hAd : addrs with
    | none => exact trivial
    | some a =>
      rw [hAd, encode_option_some_len] at hadEnc
      exact (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 a (by omega)).2
  exact ⟨hhdrSat, ⟨sat_u32 (by dsimp only [fsAuthCapK]; omega) pn, hpqSat,
    sat_bv256 (by dsimp only [fsAuthCapK]; omega) sv, hadSat⟩,
    sat_plain (by dsimp only [fsAuthCapK]; omega) pl⟩

end ChalAnsUnpack

/-! ## §3. Local `SubstSrcOK` Helpers & Polymorphic `fsSend` Certificates -/

private def isAutoFitsZero {S : Sig} {O : Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat n => n == 0
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => isAutoFitsZero a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      isAutoFitsZero a && isAutoFitsZero b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      isAutoFitsZero c && isAutoFitsZero a && isAutoFitsZero b
  | _, _, _ => false

private theorem isAutoFitsZero_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      isAutoFitsZero e = true → isAutoFitsZero (compilePureAuxExpr M e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .nat _, h => h
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      isAutoFitsZero_compilePureAuxExpr M a h
  | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .take a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [isAutoFitsZero, compilePureAuxExpr, Bool.and_eq_true] at h ⊢
      exact ⟨isAutoFitsZero_compilePureAuxExpr M a h.1, isAutoFitsZero_compilePureAuxExpr M b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h => by
      simp only [isAutoFitsZero, compilePureAuxExpr, Bool.and_eq_true] at h ⊢
      exact ⟨⟨isAutoFitsZero_compilePureAuxExpr M c h.1.1, isAutoFitsZero_compilePureAuxExpr M a h.1.2⟩,
        isAutoFitsZero_compilePureAuxExpr M b h.2⟩
  | _, _, .add _ _, h | _, _, .mulK _ _, h | _, _, .divK _ _, h
  | _, _, .modK _ _, h | _, _, .op _ _, h | _, _, .cons _ _, h | _, _, .appendL _ _ _, h
  | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h | _, _, .mapB _ _ _, h
  | _, _, .foldrB _ _ _ _, h => nomatch h

private theorem exprFitsW_of_isAutoFitsZero {S : Sig} {O : Ops S}
    {w : ℕ} (h0Fit : Fits w 0) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      isAutoFitsZero e = true → ∀ (ρ : Env Γ), exprFitsW w enc e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .nat n, h, _ => by
      have hn : n = 0 := beq_iff_eq.mp h
      subst hn; exact h0Fit
  | _, _, .not a, h, ρ | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ
  | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ | _, _, .some a, h, ρ
  | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      exprFitsW_of_isAutoFitsZero h0Fit enc a h ρ
  | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .take a b, h, ρ
  | _, _, .tget a b, h, ρ => by
      simp only [isAutoFitsZero, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_isAutoFitsZero h0Fit enc a h.1 ρ, exprFitsW_of_isAutoFitsZero h0Fit enc b h.2 ρ⟩
  | _, _, .letE a b, h, ρ => by
      simp only [isAutoFitsZero, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_isAutoFitsZero h0Fit enc a h.1 ρ,
        exprFitsW_of_isAutoFitsZero h0Fit enc b h.2 (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, h, ρ => by
      simp only [isAutoFitsZero, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_isAutoFitsZero h0Fit enc c h.1.1 ρ, ?_⟩
      cases c.eval ρ
      · exact exprFitsW_of_isAutoFitsZero h0Fit enc b h.2 ρ
      · exact exprFitsW_of_isAutoFitsZero h0Fit enc a h.1.2 ρ
  | _, _, .caseOpt c a b, h, ρ => by
      simp only [isAutoFitsZero, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_isAutoFitsZero h0Fit enc c h.1.1 ρ, ?_⟩
      cases c.eval ρ with
      | none => exact exprFitsW_of_isAutoFitsZero h0Fit enc a h.1.2 ρ
      | some x => exact exprFitsW_of_isAutoFitsZero h0Fit enc b h.2 (.cons x ρ)
  | _, _, .caseSum c a b, h, ρ => by
      simp only [isAutoFitsZero, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_isAutoFitsZero h0Fit enc c h.1.1 ρ, ?_⟩
      cases c.eval ρ with
      | inl x => exact exprFitsW_of_isAutoFitsZero h0Fit enc a h.1.2 (.cons x ρ)
      | inr y => exact exprFitsW_of_isAutoFitsZero h0Fit enc b h.2 (.cons y ρ)
  | _, _, .tset c a b, h, ρ => by
      simp only [isAutoFitsZero, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_isAutoFitsZero h0Fit enc c h.1.1 ρ, exprFitsW_of_isAutoFitsZero h0Fit enc a h.1.2 ρ,
        exprFitsW_of_isAutoFitsZero h0Fit enc b h.2 ρ⟩
  | _, _, .add _ _, h, _ | _, _, .mulK _ _, h, _ | _, _, .divK _ _, h, _
  | _, _, .modK _ _, h, _ | _, _, .op _ _, h, _ | _, _, .cons _ _, h, _
  | _, _, .appendL _ _ _, h, _ | _, _, .findB _ _ _, h, _ | _, _, .anyB _ _ _, h, _
  | _, _, .mapB _ _ _, h, _ | _, _, .foldrB _ _ _ _, h, _ => nomatch h


local macro "fs_prep" : tactic =>
  `(tactic| ((try rw [compilePureAuxExpr_fsMulti_eq_fsPure]); (try dsimp only [fsMultiPureAuxBundle])))

local macro "fs_unlift" : tactic =>
  `(tactic| (repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]))

local macro "fs_dunlift" : tactic =>
  `(tactic| ((try dsimp only [envTl_cons, envHd_cons] at *); (repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst])))

section SendHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "ckaHdrT" => ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation "ckaHdrCtT" => ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation "fsMultiHdrI" => fsaeadMultiHeaderAdIface (BitVec 256)
  (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private abbrev fsSendTupTy (t1 t2 t3 : Ty (prngSigAt ℓ Pt)) : Ty (prngSigAt ℓ Pt) :=
  .prod (hsBookTailTy t1 t2 t3) (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod .bool (.prod (.sum (.base .ss) .nat) (.prod
      ckaHdrT
      (.prod (.base .msg) (.opt (.prod (.base .msg) (.base .msg))))))))

private theorem SubstSrcOK.ret_noOp_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P : Env Δ → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
        (evalEnvMap envMap ρ))
    (hPost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
        (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.ret e) Q 0 := by
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e
  exact OuterDFFsAdapters.SubstSrcOK.ret_noOp _ hwEnv hwR e heNo (fun ρ hp hρ => hEq.symm ▸ heFit ρ hp hρ)
    (fun ρ hp hρ => by rw [hEq]; exact hPost ρ hp hρ)

private theorem SubstSrcOK.le_work {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)} {P : Env Δ → Prop}
    {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {B B' : ℕ} (hB : B ≤ B')
    (h : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P c Q B) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P c Q B' :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB

omit [SampleableType Pt] in
/-- Helper: `ValFitsW` and `FsBookStrongTblOK` preservation on `setBookAt`. -/
private theorem hsSetBook_stepInv {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} (HPrefix : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote ×
      (mapTy (fSortCKA ℓ Pt) t3).denote → Prop)
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) {cntCap u : ℕ}
    {h : (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote} {r : (routerStTy ℓ Pt).denote}
    (hhFit : ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)) h)
    (hPref : HPrefix (h.1, h.2.1, h.2.2.1)) (hBkTbl : FsBookStrongTblOK ℓ cntCap Pt h.2.2.2.1) (hR : RInv u r)
    (sIdx0 : ℕ) (bkNew : (mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)).denote)
    (hbkFit : ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)) bkNew)
    (hbkOK : FsBookStrongOK ℓ cntCap Pt bkNew) : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix RInv cntCap u
      (h.1, (h.2.1, (h.2.2.1,
        ((fun s => if s = sIdx0 then some bkNew else h.2.2.2.1 s), h.2.2.2.2)))) r := by
  refine ⟨⟨hhFit.1, hhFit.2.1, hhFit.2.2.1, fun s hsFit => ?_, hhFit.2.2.2.2⟩,
    hPref, fsBookStrongTblOK_set hBkTbl sIdx0 hbkOK, hR⟩
  dsimp only [ValFitsW]
  by_cases hs : s = sIdx0
  · subst hs; simp only [↓reduceIte]; exact hbkFit
  · simp only [hs, ↓reduceIte]; exact hhFit.2.2.2.1 s hsFit

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Helper: extracting `bk = match h.2.2.2.1 sIdx0 with | none => (false, (0, [])) | some b => b`. -/
private theorem getBookAt_props {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {cntCap : ℕ}
    {h : (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote}
    (hhFit : ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)) h)
    (hBkTbl : FsBookStrongTblOK ℓ cntCap Pt h.2.2.2.1) (sIdx0 : ℕ) (hsFit : Fits w sIdx0) :
    let bk : (mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)).denote :=
      match h.2.2.2.1 sIdx0 with
      | none => (false, (0, []))
      | some b => b
    ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)) bk ∧
    FsBookStrongOK ℓ cntCap Pt bk := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  rcases hget : h.2.2.2.1 sIdx0 with _ | b
  · exact ⟨⟨trivial, h0Fit, h0Fit, fun _ hm => nomatch hm⟩, ⟨Nat.zero_le _, Nat.zero_le _, fun _ hm => nomatch hm⟩⟩
  · have hbFit : ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)) b := by
      have ht := hhFit.2.2.2.1 sIdx0 hsFit
      rw [hget] at ht
      exact ht
    exact ⟨hbFit, hBkTbl sIdx0 b hget⟩

/-- Shared `.inl ss` local `CKAOp.fsSend` arm (`2 × shiftedBfsSendOpCap`). -/
private theorem fsSendInl_substSrcOK
    {n q : ℕ} {stage la : Bool} {sIdx qep' qR B0 B scPre scPost cntPre cntPost u0 uMax : ℕ}
    {serB mEqE hEqE mEqM hEqM : ℕ} (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      serB mEqE hEqE mEqM hEqM)
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix1 : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote ×
      (mapTy (fSortCKA ℓ Pt) t3).denote → Prop}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} (hSc : scPre + 1 ≤ scPost) (hSc60 : scPost < 2 ^ 60)
    (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (ssE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ss))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (h0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (hsBookTailTy t1 t2 t3)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hssNo : noOpExpr ssE = true) (hhdrNo : noOpExpr hdrE = true)
    (hmNo : noOpExpr mE = true) (hh0No : noOpExpr h0E = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ssE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP mE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP h0E) ρM ∧
      ((compilePureAuxExpr MP ssE).eval ρM).2 ≤ scPre ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0
        ((compilePureAuxExpr MP h0E).eval ρM) (rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P
      (t := .prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) (hsBookTailTy t1 t2 t3))
      (.ret (.pair (.some (.pair
        (.inl (u := .nat) (.fst (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))
        (.snd (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))) h0E))
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' ct, yr.1.1 = some (v', ct) →
          (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
      (2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop := fun ρM =>
    ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B) ∧
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ssE) ρM ∧
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP mE) ρM ∧
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP h0E) ρM ∧
    ((compilePureAuxExpr MP ssE).eval ρM).2 ≤ scPre ∧ FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM)
  have hNoOpSess : ∀ {t : Ty (prngSigAt ℓ Pt)} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t),
      noOpExpr e = true →
      (∀ ρM, P₀ ρM → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP e) ρM) →
      SessOK w (aEnc ℓ Pt) Ans Wd P₀
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP e))
        (fun ρM v => v = (compilePureAuxExpr MP e).eval ρM) 0 := fun e heNo heFit =>
    Fig8LiftReSOK.SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ (noOpExpr_compilePureAuxExpr MP e heNo))
      (fun ρM hp _ => heFit ρM hp)
      (fun _ _ _ => rfl)
      (fun ρM _ _ => le_of_eq (exprWork_of_noOpExpr _ _ (noOpExpr_compilePureAuxExpr MP e heNo) ρM))
  have hArg : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.pair ssE (.pair hdrE mE))))
      (fun ρM v => v = ((compilePureAuxExpr MP ssE).eval ρM,
        (compilePureAuxExpr MP hdrE).eval ρM, (compilePureAuxExpr MP mE).eval ρM)) 0 :=
    (liftReE_pair (hNoOpSess ssE hssNo fun _ h => h.2.1) (liftReE_pair (hNoOpSess hdrE hhdrNo fun _ h => h.2.2.1)
        (hNoOpSess mE hmNo fun _ h => h.2.2.2.1))).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨h1, h2, h3⟩ => Prod.ext h1 (Prod.ext h2 h3))
      (by omega)
  have hOp : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))
      (fun ρM res => shiftedFsSendPost (sessOpByteCap ℓ) ((compilePureAuxExpr MP ssE).eval ρM,
          (compilePureAuxExpr MP hdrE).eval ρM, (compilePureAuxExpr MP mE).eval ρM) res)
      (shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) :=
    (pureAux_op (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt)
      MP CKAOp.fsSend (P := P₀)
      (Pop := fun ρ => shiftedFsSendPre (fsSendByteCap ℓ) (fsSendByteCap ℓ) (envHd ρ) ∧
        envHd (envTl ρ) = (idOf .A, idOf .B))
      (Qop := fun ρ res => shiftedFsSendPost (sessOpByteCap ℓ) (envHd ρ) res)
      (a := .pair ssE (.pair hdrE mE))
      hArg
      (fun _ x hp hEq => by
        dsimp only [envTl_cons, envHd_cons, shiftedFsSendPre]
        rw [hEq]
        obtain ⟨hpq, had⟩ := trans_msg_bytes_le hp.2.2.2.2.2.2
        exact ⟨⟨lt_of_le_of_lt ((Nat.add_le_add_right hp.2.2.2.2.2.1 1).trans hSc) hSc60,
          hpq.trans (by dsimp only [fsSendByteCap]; omega),
          had.trans (by dsimp only [fsSendByteCap]; omega)⟩, hp.1⟩)
      hOps.fsSend).conseq (fun _ h => h)
      (fun _ _ _ ⟨_, hEq, hPost⟩ => by
        dsimp only [MP, fsPureAuxBundle] at *
        dsimp only [envTl_cons, envHd_cons] at hPost
        rw [← hEq]; exact hPost)
      (Nat.zero_add _).le
  have hFull := (liftReE_pair
    (liftReE_some (liftReE_pair (liftReE_inl (b := .nat) (liftReE_fst hOp)) (liftReE_snd hOp)))
    (hNoOpSess h0E hh0No fun _ h => h.2.2.2.2.1)).conseq (fun _ h => h)
    (fun ρM (y : Option (Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ × (lctT (ℓ := ℓ) (Pt := Pt)).denote) ×
        (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote) _ h => by
      rcases h with ⟨⟨⟨w1, w2⟩, ⟨⟨v1, ⟨o1, ho1, rfl⟩, hw1⟩, ⟨o2, ho2, hw2⟩⟩, hy1⟩, hh⟩
      dsimp only at hw1 hw2
      exact And.intro
        (Exists.intro o1 (Exists.intro o2 (And.intro
          (hy1.trans (congrArg some (congrArg₂ Prod.mk hw1 hw2))) (And.intro ho1 ho2))))
        hh)
    (by
      omega : ((shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ) +
      shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) + 0) ≤
      2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ))
  exact SubstSrcOK.ret_fsPure hwEnv hrWire hFull
    (fun ρ hp hρ => by
      obtain ⟨f1, f2, f3, f4, hsc0, hm0, _⟩ := hPre ρ hp hρ
      exact ⟨hAux ρ hp, f1, f2, f3, f4, hsc0, hm0⟩)
    (fun ρ y hp hρ ⟨⟨o1, o2, hEq1, ho1, ho2⟩, hhEq⟩ => by
      obtain ⟨_, _, _, _, hsc0, _, hH1⟩ := hPre ρ hp hρ
      refine ⟨hhEq ▸ fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ hH1, ?_⟩
      intro v' ct hSome
      rw [hEq1] at hSome
      injection hSome with hPair
      injection hPair with hvEq hctEq
      subst hvEq; subst hctEq
      have hbc := OuterDFPrngOpsOpCap.sessOpByteCap_eq ℓ
      have hc20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
      have hlen : o2.2.2.1.1.length ≤ 2 * ℓ + 1820 := by rw [← hbc]; exact ho2.2.2
      exact ⟨fun x hx => by
          injection hx with hx'; subst hx'
          exact (le_trans (le_of_eq ho1.1) (Nat.add_le_add_right hsc0 1)).trans hSc,
        ⟨by rw [hc23]; omega,
         Or.inl ⟨lt_of_le_of_lt ((le_trans (le_of_eq ho2.2.1) (Nat.add_le_add_right hsc0 1)).trans hSc) hSc60,
           by rw [hc20]; omega⟩⟩⟩)

/-- Helper: `exprFitsW` of `!(cSafeChE (2 + Δcka) ctx0 p0) && !sCorr` under `GsOK` + `Fits w (epCap + (2 + Δcka))`. -/
private theorem exprFitsW_notSafeChAndNotCorr {B0 Δcka epCap idxCap maxAccCap used : ℕ} {VpOK RecOK}
    (hEpDelta : Fits w (epCap + (2 + Δcka))) {Γ : List (Ty (prngSigAt ℓ Pt))}
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE sCorrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) (hctx : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ctxE) ρ)
    (hp : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) pE) ρ)
    (hsCorr : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sCorrE) ρ)
    (hGs : GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ctxE).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        (.and (.not (cSafeChE (2 + Δcka) ctxE pE)) (.not sCorrE))) ρ := by
  have hΔ : Fits w (2 + Δcka) := fits_mono (by omega) hEpDelta
  exact ⟨⟨⟨hctx, hp⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
    fun x hx => ⟨hΔ, fits_mono (Nat.add_le_add_right (hGs.tL_le x hx) (2 + Δcka)) hEpDelta⟩⟩,
    hsCorr⟩

/-- Polymorphic lazy-`.cs` `fsSend` body (`la = false` branch of `fsMultiFsSendC`, and full body
of `fsMultiDFBucketFsSendC` for any `la : Bool`). -/
private theorem fsSendLazyCs_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 B Δcka epCap idxCap maxAccCap used tcPre scPre scPost skPre cntPre cntPost u0 : ℕ}
    {serB mEqE hEqE mEqM hEqM : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ) serB mEqE hEqE mEqM hEqM)
    (hK : Fits w (fsAuthCapK ℓ)) (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hSc : scPre + 1 ≤ scPost) (hSc60 : scPost < 2 ^ 60)
    (hCntStep : cntPre + 1 ≤ cntPost) (hCntFit : Fits w cntPost) (hu2 : u0 + 2 ≤ uMax) (hu60 : u0 + 2 < 2 ^ 60)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix1 : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote ×
      (mapTy (fSortCKA ℓ Pt) t3).denote → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (hsBookTailTy t1 t2 t3))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .ss) .nat))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (_htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP mE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pairE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2 ≤ scPre) ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
      (compilePureAuxExpr MP pairE).eval ρM = none) :
    let getBk := fun {Γ'}
        (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (hsBookTailTy t1 t2 t3))
        (sX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) =>
      Expr.caseOpt (.tget (.fst (.snd (.snd (.snd hX)))) sX) (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
    let setBk := fun {Γ'}
        (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (hsBookTailTy t1 t2 t3))
        (sX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
        (entX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mBookTyAt ℓ Pt)) =>
      Expr.pair (.fst hX) (.pair (.fst (.snd hX)) (.pair (.fst (.snd (.snd hX)))
        (.pair (.tset (.fst (.snd (.snd (.snd hX)))) sX (.some entX)) (.snd (.snd (.snd (.snd hX)))))))
    let cBody : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) fsMultiHdrI Γ
        (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) (hsBookTailTy t1 t2 t3)) :=
      .bind (.ret (.pair hE (.pair ctxE (.pair pE (.pair vE (.pair hdrE (.pair mE pairE)))))))
        (.caseSum (.fst (.snd (.snd (.snd .v0)))) (.ret (.pair (.some (.pair
            (.inl (u := .nat) (.fst (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
              CKAOp.fsSend (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))))
            (.snd (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsSend (.pair .v0 (.pair
                (.fst (.snd (.snd (.snd (.snd .v1)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))))))
            (.fst .v1)))
          (.bind (.ite (.and (.not (cSafeChE (2 + Δcka) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))
                (.not (.fst (getBk (.fst .v1) .v0))))
              (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit)) (.caseOpt .v0
                  (.ret (.pair (.bool false) (.fst .v2)))
                  (.ret (.pair (.bool true) (setBk (.fst .v3) .v2 (.pair (.bool true)
                        (.pair (.fst (.snd (getBk (.fst .v3) .v2))) (.snd (.snd (getBk (.fst .v3) .v2))))))))))
              (.ret (.pair (.bool true) (.fst .v1))))
            (.ite (.not (.fst .v0)) (.ret (.pair .none (.snd .v0))) (.bind
                (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))
                  (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.tr (.pair .v1
                    (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))))
                  (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ch (.pair .v2
                    (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) .v0))))
                (.caseOpt .v0 (.ret (.pair .none (.snd .v1))) (.ret (.pair (.some (.pair (.inr .v3) .v0))
                    (setBk (.snd .v2) .v3 (.pair (.fst (getBk (.snd .v2) .v3))
                        (.pair (.add (.fst (.snd (getBk (.snd .v2) .v3))) (.nat 1))
                          (.cons (.pair (.add (.fst (.snd (getBk (.snd .v2) .v3))) (.nat 1))
                            (.pair (.fst (.snd (.snd (.snd (.snd .v4))))) .v0))
                            (.snd (.snd (getBk (.snd .v2) .v3))))))))))))))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P cBody
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' ct, yr.1.1 = some (v', ct) →
          (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
      (qB .cs + max (qB .tr) (qB .ch) +
        2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) := by
  intro getBk setBk cBody
  have h1Fit : Fits w 1 := fits_mono (by omega) hCntFit
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, fctx, fp, _, fv, fhdr, fm, fpair, hInv0, hGs0, hvInl, hmOK, hpairNone⟩ := hPre ρ₀ hp₀ hρ₀
  dsimp only [cBody]
  refine SubstSrcOK.le_work
    (B := 0 + max (2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ))
      (max (qB .cs + max 0 0) 0 + max 0 (max (qB .tr) (qB .ch) + max 0 0)))
    (by omega) ?_
  refine SubstSrcOK.bind
    (Qa := fun _ tup =>
      tup.1 = ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP ctxE).eval ρM₀,
        (compilePureAuxExpr MP pE).eval ρM₀,
        (compilePureAuxExpr MP vE).eval ρM₀,
        (compilePureAuxExpr MP hdrE).eval ρM₀,
        (compilePureAuxExpr MP mE).eval ρM₀,
        (compilePureAuxExpr MP pairE).eval ρM₀) ∧
      tup.2 = rExpr.eval ρ₀)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, hpNo, hvNo, hhdrNo, hmNo, hpairNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, fp, fv, fhdr, fm, fpair⟩)
      (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩))
    ?_
  refine SubstSrcOK.caseSum_noOp_fs (isWireOnly_liftEnvFst hwEnv)
    (.fst (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial) ?_ ?_
  · -- `.inl ss` arm
    refine fsSendInl_substSrcOK (Γ := .base .ss :: fsSendTupTy t1 t2 t3 :: Γ) hOps hSc hSc60 (Nat.le_of_succ_le hCntStep) hu2 hRMono
      (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
      .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) (.fst .v1)
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl rfl
      (by
        fs_prep
        rintro ρ2 ⟨⟨hEq, _⟩, _⟩
        rcases ρ2 with _ | ⟨ss, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ
        fs_unlift; exact hAux ρ₀ hp₀)
      (by
        fs_prep
        rintro ρ2 ⟨⟨hEq, htupEq, hrEq⟩, hInl⟩ _
        rcases ρ2 with _ | ⟨ss, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ; subst hrEq
        (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl); (repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst])
        dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero,
          Env.get_cons_succ] at hInl ⊢
        rw [htupEq] at hInl ⊢
        exact ⟨trivial, trivial, trivial, trivial, hvInl ss hInl, hmOK, hInv0⟩)
  · -- `.inr sIdx'` arm
    refine SubstSrcOK.bind
      (Qa := fun _ okh =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh.1.2 okh.2)
      ?_ ?_
    · -- `(ok, h1) ← if !(cSafeChE ...) && !sCorr then ... else return (true, h0)`
      refine SubstSrcOK.ite_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) _
        rfl
        (by
          fs_prep
          rintro ρ2 ⟨⟨hEq, htupEq, _⟩, _⟩ _
          rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ
          fs_unlift
          have hGs' : GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
              (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.2.1 := by
            rw [htupEq]; try dsimp only; exact hGs0
          refine exprFitsW_notSafeChAndNotCorr hEpDelta _ _ _ _ trivial trivial ?_ hGs'
          exact exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
        ?_ ?_
      · -- Lazy `.cs` query branch
        refine SubstSrcOK.bind (Qa := fun _ qcs => RInv (u0 + 1) qcs.2)
          (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0)
            (Γ := .nat :: fsSendTupTy t1 t2 t3 :: Γ) hc .cs u0
            (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) (.pair .v0 .unit)
            (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl
            (fun _ _ => by try rw [compilePureAuxExpr_fsMulti_eq_fsPure]; try dsimp only [fsMultiPureAuxBundle]; exact ⟨trivial, trivial⟩)
            (by
              fs_prep
              rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, hInr⟩, _⟩
              rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ; subst hrEq
              rw [evalEnvMap_liftEnvFst] at hInr
              dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hInr
              rw [htupEq] at hInr; dsimp only at hInr
              have hsIdxVal : Fits w sIdx' := by
                have hvVf := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fv
                rw [hInr] at hvVf; exact hvVf
              rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
              exact ⟨⟨by omega, hsIdxFit, hsIdxVal, trivial⟩, hInv0.2.2.2⟩)
            (fun _ _ _ _ hri => hri))
          ?_
        refine SubstSrcOK.caseOpt_noOp_fs
          (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
          .v0 rfl (fun _ _ _ => trivial) ?_ ?_
        · exact SubstSrcOK.ret_noOp_fs
            (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl
            (fun _ _ _ => ⟨trivial, trivial⟩)
            (by
              fs_prep
              rintro ρ3 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR1⟩, _⟩ _
              rcases ρ3 with _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              fs_unlift
              dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v2, Expr.eval]
              rw [htupEq]; try dsimp only
              exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1, hR1⟩)
        · exact SubstSrcOK.ret_noOp_fs
            (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))) rfl _
            (by simp [setBk, getBk, noOpExpr, Expr.v0, Expr.v2, Expr.v3])
            (by
              fs_prep
              rintro ρ4 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, _⟩, _⟩ _
              rcases ρ4 with _ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              fs_unlift
              exact exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
            (by
              fs_prep
              rintro ρ4 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR1⟩, _⟩ hρ4
              rcases ρ4 with _ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ; subst tup
              fs_unlift
              have hBkProps := getBookAt_props hInv0.1 hInv0.2.2.1 sIdx' hρ4.2.2.1
              dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, setBk, getBk, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, Expr.eval]
              cases hget : ((compilePureAuxExpr MP hE).eval ρM₀).2.2.2.1 sIdx' with
              | none =>
                dsimp only at hBkProps
                rw [hget] at hBkProps
                exact hsSetBook_stepInv HPrefix1 RInv hInv0.1 hInv0.2.1 hInv0.2.2.1 hR1 sIdx'
                  (true, (0, [])) ⟨trivial, h0Fit, h0Fit, fun _ hm => nomatch hm⟩
                  ⟨Nat.zero_le _, Nat.zero_le _, fun _ hm => nomatch hm⟩
              | some b =>
                dsimp only at hBkProps
                rw [hget] at hBkProps
                exact hsSetBook_stepInv HPrefix1 RInv hInv0.1 hInv0.2.1 hInv0.2.2.1 hR1 sIdx'
                  (true, (b.2.1, b.2.2)) ⟨trivial, hBkProps.1.2.1, hBkProps.1.2.2⟩
                  ⟨hBkProps.2.1, hBkProps.2.2.1, hBkProps.2.2.2⟩)
      · -- Safe / already-corrupted branch (`return (true, h0)`)
        exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩)
          (by
            fs_prep
            rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _
            rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
            try dsimp only [envTl_cons, envHd_cons] at *
            subst ρ; subst hrEq
            fs_unlift
            dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.eval]
            rw [htupEq]; try dsimp only
            exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1, hRMono (by omega) (by omega) hInv0.2.2.2⟩)
    · -- Continuation after `(ok, h1)`: `if !ok then return (none, h1) else ...`
      refine SubstSrcOK.ite_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
        (.not (.fst .v0)) rfl (fun _ _ _ => trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs
          (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩)
          (by
            fs_prep
            rintro ρ3 ⟨⟨_, hInv1⟩, _⟩ _
            rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _⟩
            fs_dunlift
            exact ⟨fsHookStepInv_hr12 (Nat.le_of_succ_le hCntStep) (Nat.add_le_add_left (by decide : 1 ≤ 2) u0) hu2 hRMono _ _ hInv1,
              fun _ _ h => nomatch h⟩)
      · refine SubstSrcOK.bind
          (Qa := fun _ qtr =>
            RInv (u0 + 2) qtr.2 ∧
            ValFitsW w (aEnc ℓ Pt) (.opt (lctT (ℓ := ℓ) (Pt := Pt))) qtr.1 ∧
            ∀ ct, qtr.1 = some ct → FsSendCtOK ℓ q n Pt ct)
          ?_ ?_
        · refine SubstSrcOK.caseOpt_noOp_fs
            (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
            (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))) rfl (fun _ _ _ => trivial) ?_ ?_
          · refine (SubstSrcOK.withValFitsW (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0)
                (Γ := .prod .bool (hsBookTailTy t1 t2 t3) :: .nat :: fsSendTupTy t1 t2 t3 :: Γ) hc .tr (u0 + 1)
                (liftEnvFst (liftEnv1 (liftEnvFst envMap))) (.snd (.var .zero))
                (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2)))))
                  (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))))
                (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
                rfl rfl
                (fun _ _ => by
                  try rw [compilePureAuxExpr_fsMulti_eq_fsPure]; try dsimp only [fsMultiPureAuxBundle]
                  dsimp only [Expr.v1, Expr.v2, compilePureAuxExpr, exprFitsW]
                  exact ⟨trivial, trivial, trivial⟩)
                (by
                  fs_prep
                  rintro ρ3 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, hInr⟩, hInv1⟩, _⟩, _⟩
                  rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
                  try dsimp only [envTl_cons, envHd_cons] at *
                  subst ρ
                  rw [evalEnvMap_liftEnvFst] at hInr
                  dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hInr
                  rw [htupEq] at hInr; dsimp only at hInr
                  have hsIdxVal : Fits w sIdx' := by
                    have hvVf := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fv
                    rw [hInr] at hvVf; exact hvVf
                  have hhdrVal := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fhdr
                  rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                  dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_succ,
                    Env.get_cons_zero]
                  rw [htupEq]; try dsimp only
                  exact ⟨⟨hu2, hsIdxFit, hsIdxVal,
                    localRouterIn_tr_of_sendMsgOK hK hPt _ _ hhdrVal.1 hmOK⟩, hInv1.2.2.2⟩)
                (fun _ y _ hqp hri =>
                  And.intro hri (fun ct hct => fsSendCtOK_of_qPost_tr hAns hu60 _ ct (hct ▸ hqp))))).conseq
              (fun _ h => h) (fun _ _ _ ⟨⟨hri, hct⟩, hvf⟩ => And.intro hri (And.intro hvf.1 hct)) le_rfl
          · exact SubstSrcOK.of_false _ <| by
              fs_prep
              rintro ρ4 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, _⟩, hSome⟩
              rcases ρ4 with _ | ⟨mp, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              (repeat first | rw [evalEnvMap_liftEnv1] at hSome | rw [evalEnvMap_liftEnvFst] at hSome)
              dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v2, Expr.eval] at hSome
              rw [htupEq, hpairNone] at hSome; cases hSome
        · refine SubstSrcOK.caseOpt_noOp_fs
            (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))))
            .v0 rfl (fun _ _ _ => trivial) ?_ ?_
          · exact SubstSrcOK.ret_noOp_fs
              (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst
                (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))) rfl _ rfl
              (fun _ _ _ => ⟨trivial, trivial⟩)
              (by
                fs_prep
                rintro ρ4 ⟨⟨⟨⟨_, hInv1⟩, _⟩, hR2, _, _⟩, _⟩ _
                rcases ρ4 with _ | ⟨⟨qtr1, r2⟩, _ | ⟨⟨okh1, r1⟩, _⟩⟩
                fs_dunlift
                exact ⟨⟨hInv1.1, hInv1.2.1, fsBookStrongTblOK_mono (Nat.le_of_succ_le hCntStep) hInv1.2.2.1, hR2⟩,
                  fun _ _ h => nomatch h⟩)
          · exact SubstSrcOK.ret_noOp_fs
              (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst
                (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))))) rfl _
              (by simp [setBk, getBk, noOpExpr, Expr.v0, Expr.v2, Expr.v3, Expr.v4])
              (by
                fs_prep
                rintro ρ5 ⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, hInv1⟩, _⟩, _, _, _⟩, _⟩ hρ5
                rcases ρ5 with _ | ⟨ct, _ | ⟨⟨qtr1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
                try dsimp only [envTl_cons, envHd_cons] at *
                subst ρ
                fs_unlift
                have hBkProps := getBookAt_props hInv1.1 hInv1.2.2.1 sIdx' hρ5.2.2.2.1
                dsimp only at hBkProps
                dsimp only [setBk, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v2, Expr.v3, Expr.v4]
                refine ⟨⟨trivial, trivial⟩, trivial, trivial, trivial, ⟨trivial, trivial,
                    exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _,
                    ⟨⟨exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _, h1Fit, ?_⟩,
                     ⟨⟨exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _, h1Fit, ?_⟩, ⟨trivial, trivial⟩⟩,
                     exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _, ?_⟩⟩, trivial⟩
                · dsimp only [getBk, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, Expr.eval]
                  rcases hget : okh1.2.2.2.2.1 sIdx' with _ | b <;>
                    (rw [hget] at hBkProps; exact fits_mono ((Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep) hCntFit)
                · dsimp only [getBk, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, Expr.eval]
                  rcases hget : okh1.2.2.2.2.1 sIdx' with _ | b <;>
                    (rw [hget] at hBkProps; exact fits_mono ((Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep) hCntFit)
                · dsimp only [getBk, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, Expr.eval]
                  rcases hget : okh1.2.2.2.2.1 sIdx' with _ | b <;>
                    (rw [hget] at hBkProps; exact fits_mono ((Nat.add_le_add_right hBkProps.2.2.1 1).trans hCntStep) hCntFit))
              (by
                fs_prep
                rintro ρ5 ⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, hInv1⟩, _⟩, hR2, hvfOpt, hCtPost⟩, hSome⟩ hρ5
                rcases ρ5 with _ | ⟨ct, _ | ⟨⟨qtr1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
                try dsimp only [envTl_cons, envHd_cons] at *
                subst ρ
                (repeat first | rw [evalEnvMap_liftEnv1] at hSome | rw [evalEnvMap_liftEnvFst] at hSome)
                dsimp only [exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ] at hSome
                have hctOK : FsSendCtOK ℓ q n Pt ct := hCtPost ct hSome
                have hctVf : ValFitsW w (aEnc ℓ Pt) (lctT (ℓ := ℓ) (Pt := Pt)) ct := by
                  rw [hSome] at hvfOpt; exact hvfOpt
                have hhdrVf := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fhdr
                have hBkProps := getBookAt_props hInv1.1 hInv1.2.2.1 sIdx' hρ5.2.2.2.1
                dsimp only at hBkProps
                have htupHdr : tup.2.2.2.2.1 = (compilePureAuxExpr MP hdrE).eval ρM₀ :=
                  congrArg (fun x => x.2.2.2.2.1) htupEq
                have hEnv5 : evalEnvMap (liftEnv1 (liftEnvFst (liftEnvFst (liftEnv1 (liftEnvFst envMap)))))
                    (Env.cons ct (Env.cons (qtr1, r2) (Env.cons (okh1, r1) (Env.cons sIdx' (Env.cons (tup, r0) ρ₀))))) =
                    Env.cons ct (Env.cons qtr1 (Env.cons okh1 (Env.cons sIdx' (Env.cons tup ρM₀)))) := by
                  rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst,
                    evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                refine ⟨?_, fun v' ct' hOutEq => ?_⟩
                · rw [hEnv5]
                  dsimp only [exprWk1, Expr.renameM, setBk, getBk, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, Expr.v4, Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
                  rw [htupHdr]
                  rcases hget : okh1.2.2.2.2.1 sIdx' with _ | b
                  · rw [hget] at hBkProps
                    have hCnt1Fit := fits_mono ((Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep) hCntFit
                    have hLen1Fit := fits_mono ((Nat.add_le_add_right hBkProps.2.2.1 1).trans hCntStep) hCntFit
                    refine hsSetBook_stepInv HPrefix1 RInv hInv1.1 hInv1.2.1
                      (fsBookStrongTblOK_mono (Nat.le_of_succ_le hCntStep) hInv1.2.2.1) hR2 sIdx'
                      (false, (0 + 1, [(0 + 1, ((compilePureAuxExpr MP hdrE).eval ρM₀, ct))]))
                      ⟨trivial, hCnt1Fit, hLen1Fit, fun e he => ?_⟩
                      ⟨(Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep,
                       (Nat.add_le_add_right hBkProps.2.2.1 1).trans hCntStep,
                       fun e he => ?_⟩
                    · rcases List.mem_cons.mp he with rfl | hm
                      · exact ⟨hCnt1Fit, hhdrVf, hctVf⟩
                      · exact hBkProps.1.2.2.2 e hm
                    · rcases List.mem_cons.mp he with rfl | hm
                      · exact hctOK.1
                      · exact hBkProps.2.2.2 e hm
                  · rw [hget] at hBkProps
                    have hCnt1Fit := fits_mono ((Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep) hCntFit
                    have hLen1Fit := fits_mono ((Nat.add_le_add_right hBkProps.2.2.1 1).trans hCntStep) hCntFit
                    refine hsSetBook_stepInv HPrefix1 RInv hInv1.1 hInv1.2.1
                      (fsBookStrongTblOK_mono (Nat.le_of_succ_le hCntStep) hInv1.2.2.1) hR2 sIdx'
                      (b.1, (b.2.1 + 1, (b.2.1 + 1, ((compilePureAuxExpr MP hdrE).eval ρM₀, ct)) :: b.2.2))
                      ⟨trivial, hCnt1Fit, hLen1Fit, fun e he => ?_⟩
                      ⟨(Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep,
                       (Nat.add_le_add_right hBkProps.2.2.1 1).trans hCntStep,
                       fun e he => ?_⟩
                    · rcases List.mem_cons.mp he with rfl | hm
                      · exact ⟨hCnt1Fit, hhdrVf, hctVf⟩
                      · exact hBkProps.1.2.2.2 e hm
                    · rcases List.mem_cons.mp he with rfl | hm
                      · exact hctOK.1
                      · exact hBkProps.2.2.2 e hm
                · rw [hEnv5] at hOutEq
                  dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v3, Expr.eval] at hOutEq
                  injection hOutEq with hPair
                  injection hPair with hvEq hctEq
                  rw [← hvEq, ← hctEq]
                  exact ⟨(fun _ hx => nomatch hx), hctOK⟩)

/-- Polymorphic no-`.cs` `fsSend` body (`la = true` branch of `fsMultiFsSendC`). -/
private theorem fsSendNoCs_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 B Δcka epCap idxCap maxAccCap used tcPre scPre scPost skPre cntPre cntPost u0 : ℕ}
    {serB mEqE hEqE mEqM hEqM : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ) serB mEqE hEqE mEqM hEqM)
    (hK : Fits w (fsAuthCapK ℓ)) (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hSc : scPre + 1 ≤ scPost) (hSc60 : scPost < 2 ^ 60)
    (hCntStep : cntPre + 1 ≤ cntPost) (hCntFit : Fits w cntPost) (hu2 : u0 + 2 ≤ uMax) (hu60 : u0 + 2 < 2 ^ 60)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix1 : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote ×
      (mapTy (fSortCKA ℓ Pt) t3).denote → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (hsBookTailTy t1 t2 t3))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .ss) .nat))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (_htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP mE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pairE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2 ≤ scPre) ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
      (compilePureAuxExpr MP pairE).eval ρM = none) :
    let getBk := fun {Γ'}
        (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (hsBookTailTy t1 t2 t3))
        (sX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) =>
      Expr.caseOpt (.tget (.fst (.snd (.snd (.snd hX)))) sX) (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
    let setBk := fun {Γ'}
        (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (hsBookTailTy t1 t2 t3))
        (sX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
        (entX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mBookTyAt ℓ Pt)) =>
      Expr.pair (.fst hX) (.pair (.fst (.snd hX)) (.pair (.fst (.snd (.snd hX)))
        (.pair (.tset (.fst (.snd (.snd (.snd hX)))) sX (.some entX)) (.snd (.snd (.snd (.snd hX)))))))
    let cBody : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) fsMultiHdrI Γ
        (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) (hsBookTailTy t1 t2 t3)) :=
      .bind (.ret (.pair hE (.pair ctxE (.pair pE (.pair vE (.pair hdrE (.pair mE pairE)))))))
        (.caseSum (.fst (.snd (.snd (.snd .v0)))) (.ret (.pair (.some (.pair
            (.inl (u := .nat) (.fst (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
              CKAOp.fsSend (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))))
            (.snd (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsSend (.pair .v0 (.pair
                (.fst (.snd (.snd (.snd (.snd .v1)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))))))
            (.fst .v1)))
          (.ite (.and (.not (cSafeChE (2 + Δcka) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))
              (.not (.fst (getBk (.fst .v1) .v0))))
            (.ret (.pair .none (.fst .v1)))
            (.bind (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))
                (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.tr (.pair .v0
                  (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))
                (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ch (.pair .v1
                  (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) .v0))))
              (.caseOpt .v0 (.ret (.pair .none (.fst .v2))) (.ret (.pair (.some (.pair (.inr .v2) .v0))
                  (setBk (.fst .v3) .v2 (.pair (.fst (getBk (.fst .v3) .v2))
                      (.pair (.add (.fst (.snd (getBk (.fst .v3) .v2))) (.nat 1))
                        (.cons (.pair (.add (.fst (.snd (getBk (.fst .v3) .v2))) (.nat 1))
                          (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) .v0))
                          (.snd (.snd (getBk (.fst .v3) .v2)))))))))))))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P cBody
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' ct, yr.1.1 = some (v', ct) →
          (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
      (qB .cs + max (qB .tr) (qB .ch) +
        2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) := by
  intro getBk setBk cBody
  have h1Fit : Fits w 1 := fits_mono (by omega) hCntFit
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, fctx, fp, _, fv, fhdr, fm, fpair, hInv0, hGs0, hvInl, hmOK, hpairNone⟩ := hPre ρ₀ hp₀ hρ₀
  dsimp only [cBody]
  refine SubstSrcOK.le_work
    (B := 0 + max (2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ))
      (max 0 (max (qB .tr) (qB .ch) + max 0 0)))
    (by omega) ?_
  refine SubstSrcOK.bind
    (Qa := fun _ tup =>
      tup.1 = ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP ctxE).eval ρM₀,
        (compilePureAuxExpr MP pE).eval ρM₀,
        (compilePureAuxExpr MP vE).eval ρM₀,
        (compilePureAuxExpr MP hdrE).eval ρM₀,
        (compilePureAuxExpr MP mE).eval ρM₀,
        (compilePureAuxExpr MP pairE).eval ρM₀) ∧
      tup.2 = rExpr.eval ρ₀)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, hpNo, hvNo, hhdrNo, hmNo, hpairNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, fp, fv, fhdr, fm, fpair⟩)
      (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩))
    ?_
  refine SubstSrcOK.caseSum_noOp_fs (isWireOnly_liftEnvFst hwEnv)
    (.fst (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial) ?_ ?_
  · exact fsSendInl_substSrcOK (Γ := .base .ss :: fsSendTupTy t1 t2 t3 :: Γ) hOps hSc hSc60 (Nat.le_of_succ_le hCntStep) hu2 hRMono
      (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
      .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) (.fst .v1)
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl rfl
      (by
        fs_prep
        rintro ρ2 ⟨⟨hEq, _⟩, _⟩
        rcases ρ2 with _ | ⟨ss, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ
        fs_unlift; exact hAux ρ₀ hp₀)
      (by
        fs_prep
        rintro ρ2 ⟨⟨hEq, htupEq, hrEq⟩, hInl⟩ _
        rcases ρ2 with _ | ⟨ss, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ; subst hrEq
        (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl); (repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst])
        dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero,
          Env.get_cons_succ] at hInl ⊢
        rw [htupEq] at hInl ⊢
        exact ⟨trivial, trivial, trivial, trivial, hvInl ss hInl, hmOK, hInv0⟩)
  · refine SubstSrcOK.ite_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) _
      rfl
      (by
        fs_prep
        rintro ρ2 ⟨⟨hEq, htupEq, _⟩, _⟩ _
        rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ
        fs_unlift
        have hGs' : GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.2.1 := by
          rw [htupEq]; try dsimp only; exact hGs0
        refine exprFitsW_notSafeChAndNotCorr hEpDelta _ _ _ _ trivial trivial ?_ hGs'
        exact exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
      ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (by
          fs_prep
          rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _
          rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ; subst hrEq
          fs_unlift
          dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.eval]
          rw [htupEq]; try dsimp only
          exact ⟨fsHookStepInv_hr12 (Nat.le_of_succ_le hCntStep) (Nat.le_add_right u0 2) hu2 hRMono _ _ hInv0,
            fun _ _ h => nomatch h⟩)
    · refine SubstSrcOK.bind
        (Qa := fun _ qtr =>
          RInv (u0 + 2) qtr.2 ∧
          ValFitsW w (aEnc ℓ Pt) (.opt (lctT (ℓ := ℓ) (Pt := Pt))) qtr.1 ∧
          ∀ ct, qtr.1 = some ct → FsSendCtOK ℓ q n Pt ct)
        ?_ ?_
      · refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))
          (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))) rfl (fun _ _ _ => trivial) ?_ ?_
        · refine (SubstSrcOK.withValFitsW (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0)
              (Γ := .nat :: fsSendTupTy t1 t2 t3 :: Γ) hc .tr u0
              (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
              (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
              (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))
              rfl rfl
              (fun _ _ => by
                try rw [compilePureAuxExpr_fsMulti_eq_fsPure]; try dsimp only [fsMultiPureAuxBundle]
                dsimp only [Expr.v0, Expr.v1, compilePureAuxExpr, exprFitsW]
                exact ⟨trivial, trivial, trivial⟩)
              (by
                fs_prep
                rintro ρ2 ⟨⟨⟨⟨hEq, htupEq, hrEq⟩, hInr⟩, _⟩, _⟩
                rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
                try dsimp only [envTl_cons, envHd_cons] at *
                subst ρ; subst hrEq
                rw [evalEnvMap_liftEnvFst] at hInr
                dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hInr
                rw [htupEq] at hInr; dsimp only at hInr
                have hsIdxVal : Fits w sIdx' := by
                  have hvVf := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fv
                  rw [hInr] at hvVf; exact hvVf
                have hhdrVal := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fhdr
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_succ,
                  Env.get_cons_zero]
                rw [htupEq]; try dsimp only
                exact ⟨⟨by omega, hsIdxFit, hsIdxVal,
                  localRouterIn_tr_of_sendMsgOK hK hPt _ _ hhdrVal.1 hmOK⟩, hInv0.2.2.2⟩)
              (fun _ y _ hqp hri =>
                And.intro (hRMono (by omega) hu2 hri)
                  (fun ct hct => fsSendCtOK_of_qPost_tr hAns (by omega) _ ct (hct ▸ hqp))))).conseq
            (fun _ h => h) (fun _ _ _ ⟨⟨hri, hct⟩, hvf⟩ => And.intro hri (And.intro hvf.1 hct)) le_rfl
        · exact SubstSrcOK.of_false _ <| by
            fs_prep
            rintro ρ3 ⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hSome⟩
            rcases ρ3 with _ | ⟨mp, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
            try dsimp only [envTl_cons, envHd_cons] at *
            subst ρ
            (repeat first | rw [evalEnvMap_liftEnv1] at hSome | rw [evalEnvMap_liftEnvFst] at hSome)
            dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.eval] at hSome
            rw [htupEq, hpairNone] at hSome; cases hSome
      · refine SubstSrcOK.caseOpt_noOp_fs
          (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
          .v0 rfl (fun _ _ _ => trivial) ?_ ?_
        · exact SubstSrcOK.ret_noOp_fs
            (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl
            (fun _ _ _ => ⟨trivial, trivial⟩)
            (by
              fs_prep
              rintro ρ3 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR2, _, _⟩, _⟩ _
              rcases ρ3 with _ | ⟨⟨qtr1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              fs_unlift
              dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v2, Expr.eval]
              rw [htupEq]; try dsimp only
              exact ⟨⟨hInv0.1, hInv0.2.1, fsBookStrongTblOK_mono (Nat.le_of_succ_le hCntStep) hInv0.2.2.1, hR2⟩,
                fun _ _ h => nomatch h⟩)
        · exact SubstSrcOK.ret_noOp_fs
            (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))) rfl _
            (by simp [setBk, getBk, noOpExpr, Expr.v0, Expr.v2, Expr.v3])
            (by
              fs_prep
              rintro ρ4 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, _, _, _⟩, _⟩ hρ4
              rcases ρ4 with _ | ⟨ct, _ | ⟨⟨qtr1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              fs_unlift
              have hBkProps := getBookAt_props hInv0.1 hInv0.2.2.1 sIdx' hρ4.2.2.1
              dsimp only at hBkProps
              have hBkFit : ∀ (eBk : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _),
                  eBk = getBk (.fst .v3) .v2 →
                  exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP eBk)
                    (Env.cons ct (Env.cons qtr1 (Env.cons sIdx' (Env.cons tup ρM₀)))) := by
                intro eBk rfl
                exact exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _
              dsimp only [setBk, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v2, Expr.v3]
              refine ⟨⟨trivial, trivial⟩, trivial, trivial, trivial, ⟨trivial, trivial, hBkFit _ rfl,
                  ⟨⟨hBkFit _ rfl, h1Fit, ?_⟩, ⟨⟨hBkFit _ rfl, h1Fit, ?_⟩, ⟨trivial, trivial⟩⟩,
                   hBkFit _ rfl, ?_⟩⟩, trivial⟩
              · subst tup
                dsimp only [getBk, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, Expr.eval]
                rcases hget : ((compilePureAuxExpr MP hE).eval ρM₀).2.2.2.1 sIdx' with _ | b <;>
                  (rw [hget] at hBkProps; exact fits_mono ((Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep) hCntFit)
              · subst tup
                dsimp only [getBk, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, Expr.eval]
                rcases hget : ((compilePureAuxExpr MP hE).eval ρM₀).2.2.2.1 sIdx' with _ | b <;>
                  (rw [hget] at hBkProps; exact fits_mono ((Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep) hCntFit)
              · subst tup
                dsimp only [getBk, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, Expr.eval]
                rcases hget : ((compilePureAuxExpr MP hE).eval ρM₀).2.2.2.1 sIdx' with _ | b <;>
                  (rw [hget] at hBkProps; exact fits_mono ((Nat.add_le_add_right hBkProps.2.2.1 1).trans hCntStep) hCntFit))
            (by
              fs_prep
              rintro ρ4 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR2, hvfOpt, hCtPost⟩, hSome⟩ hρ4
              rcases ρ4 with _ | ⟨ct, _ | ⟨⟨qtr1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              (repeat first | rw [evalEnvMap_liftEnv1] at hSome | rw [evalEnvMap_liftEnvFst] at hSome)
              dsimp only [exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ] at hSome
              have hctOK : FsSendCtOK ℓ q n Pt ct := hCtPost ct hSome
              have hctVf : ValFitsW w (aEnc ℓ Pt) (lctT (ℓ := ℓ) (Pt := Pt)) ct := by
                rw [hSome] at hvfOpt; exact hvfOpt
              have hhdrVf := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fhdr
              have hBkProps := getBookAt_props hInv0.1 hInv0.2.2.1 sIdx' hρ4.2.2.1
              dsimp only at hBkProps
              repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
              refine ⟨?_, fun v' ct' hOutEq => ?_⟩
              · subst tup
                dsimp only [exprWk1, Expr.renameM, setBk, getBk, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
                rcases hget : ((compilePureAuxExpr MP hE).eval ρM₀).2.2.2.1 sIdx' with _ | b <;>
                  (rw [hget] at hBkProps;
                   have hCnt1Fit := fits_mono ((Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep) hCntFit;
                   have hLen1Fit := fits_mono ((Nat.add_le_add_right hBkProps.2.2.1 1).trans hCntStep) hCntFit;
                   refine hsSetBook_stepInv HPrefix1 RInv hInv0.1 hInv0.2.1
                     (fsBookStrongTblOK_mono (Nat.le_of_succ_le hCntStep) hInv0.2.2.1) hR2 sIdx' _
                     ⟨trivial, hCnt1Fit, hLen1Fit, fun e he => ?_⟩
                     ⟨(Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep,
                      (Nat.add_le_add_right hBkProps.2.2.1 1).trans hCntStep,
                      fun e he => ?_⟩;
                   · rcases List.mem_cons.mp he with rfl | hm
                     · exact ⟨hCnt1Fit, hhdrVf, hctVf⟩
                     · exact hBkProps.1.2.2.2 e hm
                   · rcases List.mem_cons.mp he with rfl | hm
                     · exact hctOK.1
                     · exact hBkProps.2.2.2 e hm)
              · dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.eval] at hOutEq
                injection hOutEq with hPair
                injection hPair with hvEq hctEq
                rw [← hvEq, ← hctEq]
                exact ⟨(fun _ hx => nomatch hx), hctOK⟩)

/-- **`SubstSrcOK` for `fsMultiFsSendC Δcka la`** (`#56`, `mHsTyAt`, both `la = true` and `la = false`). -/
theorem fsMultiFsSendC_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 B Δcka epCap idxCap maxAccCap used tcPre scPre scPost skPre cntPre cntPost u0 : ℕ}
    {serB mEqE hEqE mEqM hEqM : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ) serB mEqE hEqE mEqM hEqM)
    (hK : Fits w (fsAuthCapK ℓ)) (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hSc : scPre + 1 ≤ scPost) (hSc60 : scPost < 2 ^ 60)
    (hCntStep : cntPre + 1 ≤ cntPost) (hCntFit : Fits w cntPost) (hu2 : u0 + 2 ≤ uMax) (hu60 : u0 + 2 < 2 ^ 60)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .ss) .nat))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP mE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pairE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2 ≤ scPre) ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
      (compilePureAuxExpr MP pairE).eval ρM = none) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (fsMultiFsSendC Δcka la hE ctxE pE tE vE hdrE mE pairE)
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' ct, yr.1.1 = some (v', ct) →
          (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
      (qB .cs + max (qB .tr) (qB .ch) +
        2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) := by
  cases la
  · exact fsSendLazyCs_substSrcOK hc hAns hOps hK hsIdxFit hEpDelta hPt hSc hSc60 hCntStep
      hCntFit hu2 hu60 hRMono envMap rExpr hE ctxE pE tE vE hdrE mE pairE hwEnv hrWire
      hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux hPre
  · exact fsSendNoCs_substSrcOK hc hAns hOps hK hsIdxFit hEpDelta hPt hSc hSc60 hCntStep
      hCntFit hu2 hu60 hRMono envMap rExpr hE ctxE pE tE vE hdrE mE pairE hwEnv hrWire
      hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux hPre

/-- **`SubstSrcOK` for `fsMultiDFBucketFsSendC Δcka laAux`** (`#59`, `mbHsTyAt`). -/
theorem fsMultiDFBucketFsSendC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 B Δcka epCap idxCap maxAccCap used tcPre scPre scPost skPre cntPre cntPost u0 : ℕ}
    {serB mEqE hEqE mEqM hEqM : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ) serB mEqE hEqE mEqM hEqM)
    (hK : Fits w (fsAuthCapK ℓ)) (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hSc : scPre + 1 ≤ scPost) (hSc60 : scPost < 2 ^ 60)
    (hCntStep : cntPre + 1 ≤ cntPost) (hCntFit : Fits w cntPost) (hu2 : u0 + 2 ≤ uMax) (hu60 : u0 + 2 < 2 ^ 60)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .ss) .nat))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP mE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pairE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2 ≤ scPre) ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
      (compilePureAuxExpr MP pairE).eval ρM = none) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (fsMultiDFBucketFsSendC Δcka laAux hE ctxE pE tE vE hdrE mE pairE)
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' ct, yr.1.1 = some (v', ct) →
          (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
      (qB .cs + max (qB .tr) (qB .ch) + 2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) :=
  fsSendLazyCs_substSrcOK hc hAns hOps hK hsIdxFit hEpDelta hPt hSc hSc60 hCntStep
    hCntFit hu2 hu60 hRMono envMap rExpr hE ctxE pE tE vE hdrE mE pairE hwEnv hrWire
    hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux hPre

end SendHooks

/-! ## §4. Polymorphic `fsRecv` Hook Certificates (`fsMultiFsRecvC`, `fsMultiDFBucketPaperFsRecvC`) -/

section RecvHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "ckaHdrT" => ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation "ckaHdrCtT" => ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation "fsMultiHdrI" => fsaeadMultiHeaderAdIface (BitVec 256)
  (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

omit [SampleableType Pt] in
/-- Helper: setting `lfWin := true` preserves `FsHookStepInv`. -/
private theorem hsSetLfWin_stepInv {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} (HPrefix : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote ×
      (mapTy (fSortCKA ℓ Pt) t3).denote → Prop)
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) {cntCap u : ℕ}
    {h : (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote} {r : (routerStTy ℓ Pt).denote}
    (hInv : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix RInv cntCap u h r) :
    FsHookStepInv (ℓ := ℓ) (w := w) HPrefix RInv cntCap u (h.1, (h.2.1, (h.2.2.1, (h.2.2.2.1, true)))) r :=
  ⟨⟨hInv.1.1, hInv.1.2.1, hInv.1.2.2.1, hInv.1.2.2.2.1, trivial⟩, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩

/-- Pure `SessOK` helper for `noOpExpr` expressions on `fsPureAuxBundle`. -/
private theorem sessOK_of_noOp_fs {B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t) (heNo : noOpExpr e = true)
    (heFit : ∀ ρM, P₀ ρM → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
        ρM) :
    SessOK w (aEnc ℓ Pt) Ans Wd P₀
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e))
      (fun ρM y => y = (compilePureAuxExpr
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval ρM) 0 := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  exact Fig8LiftReSOK.SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ (noOpExpr_compilePureAuxExpr MP e heNo))
    (fun ρM hp _ => heFit ρM hp) (fun _ _ _ => rfl)
    (fun ρM _ _ => le_of_eq (exprWork_of_noOpExpr _ _ (noOpExpr_compilePureAuxExpr MP e heNo) ρM))

/-- Shared `.inl rs` local `CKAOp.fsReceive B0` arm (`shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)`). -/
private theorem fsRecvInl_substSrcOK {n : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 maxAccCap cntPre cntPost u0 uMax : ℕ} {pqB addrB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n) mEqE hEqE mEqM hEqM)
    (hBAcc : B0 ≤ maxAccCap) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax) {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {HPrefix1 : (mapTy (fSortCKA ℓ Pt) t1).denote × (mapTy (fSortCKA ℓ Pt) t2).denote ×
      (mapTy (fSortCKA ℓ Pt) t3).denote → Prop}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (rsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .rs))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (ctE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (h0NoneE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (hsBookTailTy t1 t2 t3))
    (h0SomeE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (.prod (.base .rs) (.prod .nat (.base .msg)) :: Γ) (hsBookTailTy t1 t2 t3))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hrsNo : noOpExpr rsE = true) (hhdrNo : noOpExpr hdrE = true)
    (hctNo : noOpExpr ctE = true) (hh0NoneNo : noOpExpr h0NoneE = true) (hh0SomeNo : noOpExpr h0SomeE = true)
    (hh0SomeFit : ∀ x ρM, exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) h0NoneE) ρM →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) h0SomeE)
        (.cons x ρM))
    (hh0SomeEval : ∀ x ρM,
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) h0SomeE).eval
        (.cons x ρM) =
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) h0NoneE).eval ρM)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      let rsVal := (compilePureAuxExpr MP rsE).eval ρM
      let ctVal := (compilePureAuxExpr MP ctE).eval ρM
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP rsE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP h0NoneE) ρM ∧
      rsVal.2.1 < 2 ^ 60 ∧ (∀ p ∈ rsVal.2.2, p.1 < 2 ^ 60) ∧
      ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      ctVal.1 < 2 ^ 60 ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0
        ((compilePureAuxExpr MP h0NoneE).eval ρM) (rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P
      (t := .prod (.opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))) (hsBookTailTy t1 t2 t3))
      (.caseOpt (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (CKAOp.fsReceive B0)
          (.pair rsE (.pair hdrE ctE)))
        (.ret (.pair (.some .none) h0NoneE))
        (.ret (.pair (.some (.some (.pair (.inl (u := .nat) (.fst .v0)) (.snd .v0)))) h0SomeE)))
      (fun ρ yr =>
        let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
        let rs0 := (compilePureAuxExpr MP rsE).eval (evalEnvMap envMap ρ)
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤ rs0.2.2.length + maxForwardJumps)
      (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop := fun ρM =>
    ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B) ∧
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP rsE) ρM ∧
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧
    ((compilePureAuxExpr MP rsE).eval ρM).2.1 < 2 ^ 60 ∧
    (∀ p ∈ ((compilePureAuxExpr MP rsE).eval ρM).2.2, p.1 < 2 ^ 60) ∧
    ((compilePureAuxExpr MP ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
    ((compilePureAuxExpr MP ctE).eval ρM).1 < 2 ^ 60
  have hArg : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.pair rsE (.pair hdrE ctE))))
      (fun ρM y => y = ((compilePureAuxExpr MP rsE).eval ρM,
        (compilePureAuxExpr MP hdrE).eval ρM, (compilePureAuxExpr MP ctE).eval ρM)) 0 :=
    (liftReE_pair (sessOK_of_noOp_fs rsE hrsNo fun _ h => h.2.1)
      (liftReE_pair (sessOK_of_noOp_fs hdrE hhdrNo fun _ h => h.2.2.1)
        (sessOK_of_noOp_fs ctE hctNo fun _ h => h.2.2.2.1))).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨h1, h2, h3⟩ => Prod.ext h1 (Prod.ext h2 h3))
      (by omega)
  have hOp : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (CKAOp.fsReceive B0)
            (.pair rsE (.pair hdrE ctE)))))
      (fun ρM res => shiftedFsRecvPost B0 B0 (fsRecvByteCap ℓ n) ((compilePureAuxExpr MP rsE).eval ρM,
          (compilePureAuxExpr MP hdrE).eval ρM, (compilePureAuxExpr MP ctE).eval ρM) res)
      (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) :=
    (pureAux_op (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt)
      MP (CKAOp.fsReceive B0) (P := P₀)
      (Pop := fun ρ => shiftedFsRecvPre (fsRecvByteCap ℓ n) (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (Qop := fun ρ res => shiftedFsRecvPost B0 B0 (fsRecvByteCap ℓ n) (envHd ρ) res)
      (a := .pair rsE (.pair hdrE ctE))
      hArg
      (fun _ x hp hEq => by
        dsimp only [MP, fsPureAuxBundle] at *
        dsimp only [envTl_cons, envHd_cons]
        subst hEq
        obtain ⟨hAux0, _, _, _, hr1, hr2, hc1, hc2⟩ := hp
        exact ⟨⟨hc1, hc2, hr1, hr2⟩, hAux0⟩)
      hOps.fsReceive).conseq (fun _ h => h)
      (fun _ _ _ ⟨_, hEq, hPost⟩ => by
        dsimp only [MP, fsPureAuxBundle] at *
        dsimp only [envTl_cons, envHd_cons] at hPost
        rw [← hEq]; exact hPost)
      (Nat.zero_add _).le
  refine SubstSrcOK.le_work (B := shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n) + max 0 0) (by omega) ?_
  refine SubstSrcOK.caseOpt_fsPure hwEnv hOp
    (fun ρ hp hρ => by
      obtain ⟨f1, f2, f3, _, hr1, hr2, hc1, hc2, _⟩ := hPre ρ hp hρ
      exact ⟨hAux ρ hp, f1, f2, f3, hr1, hr2, hc1, hc2⟩)
    ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs hwEnv hrWire _
      (by simp [noOpExpr, hh0NoneNo])
      (fun ρ ⟨hp, _⟩ hρ => ⟨trivial, (hPre ρ hp hρ).2.2.2.1⟩)
      (fun ρ ⟨hp, _⟩ hρ =>
        ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ (hPre ρ hp hρ).2.2.2.2.2.2.2.2,
         fun _ _ _ h => nomatch h⟩)
  · exact SubstSrcOK.ret_noOp_fs (Γ := _ :: Γ) (isWireOnly_liftEnv1 hwEnv)
      ((isWireOnly_renameM _ _).trans hrWire) _
      (by simp [noOpExpr, Expr.v0, hh0SomeNo])
      (by
        fs_prep
        rintro ρ' ⟨hp, _⟩ hρ'
        rcases ρ' with _ | ⟨x, ρ⟩
        rw [evalEnvMap_liftEnv1]
        exact ⟨⟨trivial, trivial⟩, hh0SomeFit x _ (hPre ρ hp hρ'.2).2.2.2.1⟩)
      (by
        fs_prep
        rintro ρ' ⟨hp, hPost⟩ hρ'
        rcases ρ' with _ | ⟨⟨rs', idx', pub, pl⟩, ρ⟩
        have hPre0 := hPre ρ hp hρ'.2
        rw [evalEnvMap_liftEnv1]
        erw [exprWk1_eval]
        dsimp only [exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
        rw [hh0SomeEval]
        refine ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ hPre0.2.2.2.2.2.2.2.2, ?_⟩
        intro v' idx mOut hSome
        injection hSome with hSome1
        injection hSome1 with hSome2
        injection hSome2 with hvEq hRest
        injection hRest with hidxEq hmEq
        subst hvEq; subst hidxEq; subst hmEq
        dsimp only [shiftedFsRecvPost] at hPost
        have hc60 : (2 : ℕ) ^ 60 ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
        exact ⟨hPost.2.2.2.1.trans hBAcc, lt_of_lt_of_le hPost.2.2.2.2.1 hc60,
          fsRecvMsgOK_of_bytes_sum hPost.2.2.2.2.2,
          fun x hx => by injection hx with hx'; subst hx'; exact ⟨hPost.1, hPost.2.1⟩,
          hPost.2.2.1.trans (Nat.add_le_add_right (Nat.min_le_right _ _) _)⟩)

/-- Helper: `SessOK` for `fsTransFindE L (.snd (.snd (getBk hE sIdxE))) (.pair hdrE ctE)` (`cntPre * 375000000`). -/
private theorem matched_sessOK {B0 L n cntPre pqB addrB : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (hsBookTailTy t1 t2 t3))
    (sIdxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (ctE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (hhNo : noOpExpr hE = true) (hsNo : noOpExpr sIdxE = true)
    (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hAux : ∀ ρM, P₀ ρM → ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hProps : ∀ ρM, P₀ ρM →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP sIdxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧
      FsBookStrongTblOK ℓ cntPre Pt ((compilePureAuxExpr MP hE).eval ρM).2.2.2.1 ∧
      ((compilePureAuxExpr MP ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n) :
    let getBk := Expr.caseOpt (.tget (.fst (.snd (.snd (.snd hE)))) sIdxE)
      (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
    SessOK w (aEnc ℓ Pt) Ans Wd P₀
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (fsTransFindE L (.snd (.snd getBk)) (.pair hdrE ctE))))
      (fun _ _ => True) (cntPre * 375000000) := by
  intro getBk
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hTr : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.snd (.snd getBk))))
      (fun _ l => (List.take L l).length ≤ cntPre ∧ ∀ e ∈ List.take L l, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) 0 :=
    (sessOK_of_noOp_fs (.snd (.snd getBk)) (by
        simp [getBk, noOpExpr, Expr.v0, hhNo, hsNo]) (fun ρM hp => by
        obtain ⟨fh, fs, _, _, _, _⟩ := hProps ρM hp
        dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, getBk, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.eval]
        refine ⟨⟨fh, fs⟩, ?_⟩
        cases ((compilePureAuxExpr MP hE).eval ρM).2.2.2.1 ((compilePureAuxExpr MP sIdxE).eval ρM) with
        | none => exact ⟨trivial, h0Fit, trivial⟩
        | some _ => exact trivial)).conseq
      (fun _ h => h)
      (fun ρM l hp hEq => by
        subst hEq
        obtain ⟨_, _, _, _, hBkTbl, _⟩ := hProps ρM hp
        dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, getBk, compilePureAuxExpr, Expr.v0, Expr.eval]
        rcases hget : ((compilePureAuxExpr MP hE).eval ρM).2.2.2.1
            ((compilePureAuxExpr MP sIdxE).eval ρM) with _ | b
        · exact ⟨(List.length_take_le' L []).trans (Nat.zero_le _), fun _ hm => nomatch List.mem_of_mem_take hm⟩
        · have hb := hBkTbl _ b hget
          exact ⟨(List.length_take_le' L b.2.2).trans hb.2.1, fun e he => hb.2.2 e (List.mem_of_mem_take he)⟩)
      le_rfl
  have hHc : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.pair hdrE ctE)))
      (fun _ cval => cval.2.2.1.1.length ≤ fsRecvByteCap ℓ n) 0 :=
    (sessOK_of_noOp_fs (w := w) (.pair hdrE ctE) (by simp [noOpExpr, hhdrNo, hctNo])
      (fun ρM hp => by
        dsimp only [compilePureAuxExpr, exprFitsW]
        exact ⟨(hProps ρM hp).2.2.1, (hProps ρM hp).2.2.2.1⟩)).conseq
      (fun _ h => h)
      (fun ρM cval hp hEq => by subst hEq; exact (hProps ρM hp).2.2.2.2.2)
      le_rfl
  exact (fsTransFindE_sessOK hw64 hℓ hL hOps (.snd (.snd getBk)) (.pair hdrE ctE) hAux hTr hHc).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le

/-- Helper: `SessOK` for `h4 := setBk h1E sIdxE (sCorr1, (cnt1, fsTransFilterE L trs1 drop))`
(`cntPre * 375000000` work, returning `FsBookStrongTblOK` + `ValFitsW` via `SessOK.withValFitsW`). -/
private theorem filterSetBk_sessOK {B0 L n cntPre cntPost pqB addrB : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix1 : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote ×
      (mapTy (fSortCKA ℓ Pt) t3).denote → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (h0E h1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (hsBookTailTy t1 t2 t3))
    (sIdxE msgIdxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (ctE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (hh0No : noOpExpr h0E = true) (hh1No : noOpExpr h1E = true)
    (hsNo : noOpExpr sIdxE = true) (hmNo : noOpExpr msgIdxE = true)
    (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hAux : ∀ ρM, P₀ ρM → ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hProps : ∀ ρM, P₀ ρM →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP h0E) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP h1E) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP sIdxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP msgIdxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧
      ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3))
        ((compilePureAuxExpr MP h1E).eval ρM) ∧
      HPrefix1 (((compilePureAuxExpr MP h1E).eval ρM).1, ((compilePureAuxExpr MP h1E).eval ρM).2.1,
        ((compilePureAuxExpr MP h1E).eval ρM).2.2.1) ∧
      FsBookStrongTblOK ℓ cntPre Pt ((compilePureAuxExpr MP h0E).eval ρM).2.2.2.1 ∧
      FsBookStrongTblOK ℓ cntPre Pt ((compilePureAuxExpr MP h1E).eval ρM).2.2.2.1 ∧
      Fits w ((compilePureAuxExpr MP sIdxE).eval ρM) ∧
      ((compilePureAuxExpr MP ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n) :
    let getBk := fun (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
        (hsBookTailTy t1 t2 t3)) =>
      Expr.caseOpt (.tget (.fst (.snd (.snd (.snd hX)))) sIdxE) (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
    let matchedE := fsTransFindE L (.snd (.snd (getBk h0E))) (.pair hdrE ctE)
    let dropE := Expr.caseOpt matchedE msgIdxE (.fst .v0)
    let trs'E := fsTransFilterE L (.snd (.snd (getBk h1E))) dropE
    let h4E := Expr.pair (.fst h1E) (.pair (.fst (.snd h1E)) (.pair (.fst (.snd (.snd h1E)))
      (.pair (.tset (.fst (.snd (.snd (.snd h1E)))) sIdxE
        (.some (.pair (.fst (getBk h1E)) (.pair (.fst (.snd (getBk h1E))) trs'E))))
        (.snd (.snd (.snd (.snd h1E)))))))
    SessOK w (aEnc ℓ Pt) Ans Wd P₀
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) h4E))
      (fun _ (h4Val : (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote) =>
        ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)) h4Val ∧
        HPrefix1 (h4Val.1, h4Val.2.1, h4Val.2.2.1) ∧
        FsBookStrongTblOK ℓ cntPost Pt h4Val.2.2.2.1)
      (cntPre * 375000000) := by
  intro getBk matchedE dropE trs'E h4E
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hBk1Fit : ∀ ρM, P₀ ρM → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP (getBk h1E)) ρM := by
    intro ρM hp
    obtain ⟨_, fh1, fs, _, _, _, _⟩ := hProps ρM hp
    dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, getBk, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.eval]
    refine ⟨⟨fh1, fs⟩, ?_⟩
    cases ((compilePureAuxExpr MP h1E).eval ρM).2.2.2.1 ((compilePureAuxExpr MP sIdxE).eval ρM) with
    | none => exact ⟨trivial, h0Fit, trivial⟩
    | some _ => exact trivial
  have hMatch := matched_sessOK hw64 hℓ hL hOps h0E sIdxE hdrE ctE hh0No hsNo hhdrNo hctNo hAux
    fun ρM hp => by
      obtain ⟨fh0, _, fs, _, fhdr, fct, _, _, hBk0, _, _, hctLen⟩ := hProps ρM hp
      exact ⟨fh0, fs, fhdr, fct, hBk0, hctLen⟩
  have hDrop : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP dropE))
      (fun _ _ => True) (cntPre * 375000000) :=
    (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0) hMatch (fun _ _ _ _ => trivial)
      ((sessOK_of_noOp_fs (w := w) msgIdxE hmNo fun ρM ⟨hp, _⟩ => (hProps ρM hp).2.2.2.1).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((sessOK_of_noOp_fs (w := w) (.fst (.v0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _))
        rfl fun _ _ => by dsimp only [compilePureAuxExpr, Expr.v0, exprFitsW]).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le
  have hTr1 : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.snd (.snd (getBk h1E)))))
      (fun _ l => (List.take L l).length ≤ cntPre ∧ ∀ e ∈ List.take L l, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) 0 :=
    (sessOK_of_noOp_fs (.snd (.snd (getBk h1E))) (by simp [getBk, noOpExpr, Expr.v0, hh1No, hsNo])
      (fun ρM hp => hBk1Fit ρM hp)).conseq
      (fun _ h => h)
      (fun ρM l hp hEq => by
        subst hEq
        have hBk1 := (hProps ρM hp).2.2.2.2.2.2.2.2.2.1
        dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, getBk, compilePureAuxExpr, Expr.v0, Expr.eval]
        rcases hget : ((compilePureAuxExpr MP h1E).eval ρM).2.2.2.1
            ((compilePureAuxExpr MP sIdxE).eval ρM) with _ | b
        · exact ⟨(List.length_take_le' L []).trans (Nat.zero_le _), fun _ hm => nomatch List.mem_of_mem_take hm⟩
        · have hb := hBk1 _ b hget
          exact ⟨(List.length_take_le' L b.2.2).trans hb.2.1, fun e he => hb.2.2 e (List.mem_of_mem_take he)⟩)
      le_rfl
  have hTrs' := OuterDFFsAdapters.SessOK.withValFitsW
    (fsTransFilterE_sessOK hL (.snd (.snd (getBk h1E))) dropE hTr1 hDrop)
  have hF1 := sessOK_of_noOp_fs (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (.fst h1E) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1
  have hF2 := sessOK_of_noOp_fs (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (.fst (.snd h1E)) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1
  have hF3 := sessOK_of_noOp_fs (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (.fst (.snd (.snd h1E))) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1
  have hTbl1 := sessOK_of_noOp_fs (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (.fst (.snd (.snd (.snd h1E)))) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1
  have hLf1 := sessOK_of_noOp_fs (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (.snd (.snd (.snd (.snd h1E)))) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1
  have hSIdx := sessOK_of_noOp_fs (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    sIdxE hsNo fun ρM hp => (hProps ρM hp).2.2.1
  have hSCorr1 := sessOK_of_noOp_fs (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (.fst (getBk h1E)) (by simp [getBk, noOpExpr, Expr.v0, hh1No, hsNo]) hBk1Fit
  have hCnt1 := sessOK_of_noOp_fs (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (.fst (.snd (getBk h1E))) (by simp [getBk, noOpExpr, Expr.v0, hh1No, hsNo]) hBk1Fit
  have hNewBk := liftReE_some (liftReE_pair hSCorr1 (liftReE_pair hCnt1 hTrs'))
  have hTset := liftReE_tset hTbl1 hSIdx hNewBk
  exact (OuterDFFsAdapters.SessOK.withValFitsW
    (liftReE_pair hF1 (liftReE_pair hF2 (liftReE_pair hF3 (liftReE_pair hTset hLf1))))).conseq (fun _ h => h)
    (fun ρM h4Val hp ⟨⟨hEq1, hEq2, hEq3, ⟨t0, s0, bOpt, ht0, _,
        ⟨⟨scV, cntV, l'⟩, ⟨_, hcntEq, ⟨htkLen, htkMem⟩, _⟩, hbOptEq⟩, hTblEq⟩, _⟩, hh4Vf⟩ => by
      subst hbOptEq
      obtain ⟨_, _, _, _, _, _, hh1Vf, hPref1, _, hBk1, hsFit, _⟩ := hProps ρM hp
      dsimp only at hcntEq htkLen htkMem
      have hlLen : l'.length ≤ cntPre := by
        rw [List.length_take] at htkLen
        omega
      have htkEq : List.take L l' = l' := List.take_of_length_le (by omega)
      have hcntLe : cntV ≤ cntPre := by
        rw [hcntEq]
        have hBkP := getBookAt_props hh1Vf hBk1 _ hsFit
        dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, getBk, compilePureAuxExpr, Expr.v0, Expr.eval]
        cases hget : ((compilePureAuxExpr MP h1E).eval ρM).2.2.2.1
            ((compilePureAuxExpr MP sIdxE).eval ρM) with
        | none => exact Nat.zero_le _
        | some b =>
          dsimp only at hBkP; rw [hget] at hBkP; exact hBkP.2.1
      have hStrongNew : FsBookStrongOK ℓ cntPost Pt (scV, (cntV, l')) :=
        ⟨hcntLe.trans hCnt, hlLen.trans hCnt, fun e he => htkMem e (htkEq.symm ▸ he)⟩
      refine ⟨hh4Vf, ?_, ?_⟩
      · rw [hEq1, hEq2, hEq3]; exact hPref1
      · rw [hTblEq, ht0]
        intro s bk hs
        by_cases heq : s = s0
        · subst heq; rw [Function.update_self] at hs
          injection hs with hs'; subst hs'; exact hStrongNew
        · rw [Function.update_of_ne heq] at hs
          exact (hBk1 s bk hs).mono hCnt)
    (by omega)

/-- Shared `.ij` / `.dl` router query block after `matched` check (`cntPre * 375000000 + max (qB .dl) (qB .ij)`). -/
private theorem fsRecvIjDlQuery_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre u1 : ℕ} {pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {qB : FSHdrTag → ℕ} (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hsIdxFit : Fits w sIdx)
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) (hu1 : u1 + 1 ≤ uMax) {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (h0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (hsBookTailTy t1 t2 t3))
    (sIdxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (ctE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (sIdxWkE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (.prod .nat ckaHdrCtT :: Γ) .nat)
    (hdrWkE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (.prod .nat ckaHdrCtT :: Γ) ckaHdrT)
    (ctWkE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (.prod .nat ckaHdrCtT :: Γ) (.base .ct))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (hrWire : isWireOnly rExpr = true) (hh0No : noOpExpr h0E = true) (hsNo : noOpExpr sIdxE = true)
    (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hsWkNo : noOpExpr sIdxWkE = true) (hhdrWkNo : noOpExpr hdrWkE = true) (hctWkNo : noOpExpr ctWkE = true)
    (hsWkFit : ∀ x ρM,
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sIdxE) ρM →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sIdxWkE) (.cons x ρM))
    (hhdrWkFit : ∀ x ρM,
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrE) ρM →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrWkE) (.cons x ρM))
    (hctWkFit : ∀ x ρM,
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ctE) ρM →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ctWkE) (.cons x ρM))
    (hsWkEval : ∀ x ρM,
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sIdxWkE).eval (.cons x ρM) =
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) sIdxE).eval ρM)
    (hhdrWkEval : ∀ x ρM,
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrWkE).eval (.cons x ρM) =
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrE).eval ρM)
    (hctWkEval : ∀ x ρM,
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ctWkE).eval (.cons x ρM) =
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ctE).eval ρM)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    {hdr0 : (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) ckaHdrT).denote}
    {ct0 : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hLR0 : LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (hdr0, ct0))
    (hctLen0 : ct0.2.1.1.length ≤ fsRecvByteCap ℓ n) (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP h0E) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP sIdxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧
      Fits w ((compilePureAuxExpr MP sIdxE).eval ρM) ∧
      FsBookStrongTblOK ℓ cntPre Pt ((compilePureAuxExpr MP h0E).eval ρM).2.2.2.1 ∧
      (compilePureAuxExpr MP hdrE).eval ρM = hdr0 ∧
      (compilePureAuxExpr MP ctE).eval ρM = ct0 ∧
      RInv u1 (rExpr.eval ρ)) :
    let getBk := Expr.caseOpt (.tget (.fst (.snd (.snd (.snd h0E)))) sIdxE)
      (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
    let cQ : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
          (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
          (BitVec 256) (RatchetSenderState (BitVec 256))
          (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
          (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
          ($ᵗ Pt) ($ᵗ (BitVec 256))) Γ
        (.opt (.sum .unit (.prod .nat (.opt (.base .msg))))) :=
      .caseOpt (fsTransFindE L (.snd (.snd getBk)) (.pair hdrE ctE))
        (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ij (.pair sIdxE (.pair hdrE ctE)))
        (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.dl (.pair sIdxWkE (.pair hdrWkE ctWkE)))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P cQ
      (fun _ qres =>
        RInv (u1 + 1) qres.2 ∧
        ValFitsW w (aEnc ℓ Pt) (.opt (.sum .unit (.prod .nat (.opt (.prod lpubT PlainT))))) qres.1 ∧
        ∀ idx mo, qres.1 = some (.inr (idx, mo)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
      (cntPre * 375000000 + max (qB .dl) (qB .ij)) := by
  intro getBk cQ
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  obtain ⟨fh0, fs, fhdr, fct, hsFit, hBk0, hhdrEq, hctEq, hR1⟩ := hPre ρ₀ hp₀ hρ₀
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hctLen : ((compilePureAuxExpr MP ctE).eval (evalEnvMap envMap ρ₀)).2.1.1.length ≤
      fsRecvByteCap ℓ n := by rw [hctEq]; exact hctLen0
  let P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop := fun ρM => ρM = evalEnvMap envMap ρ₀
  have hMatch := matched_sessOK (P₀ := P₀) hw64 hℓ hL hOps h0E sIdxE hdrE ctE hh0No hsNo hhdrNo hctNo
    (fun _ hEq => by dsimp only [P₀] at hEq; subst hEq; exact hAux ρ₀ hp₀)
    (fun _ hEq => by dsimp only [P₀] at hEq; subst hEq; exact ⟨fh0, fs, fhdr, fct, hBk0, hctLen⟩)
  dsimp only [cQ]
  refine SubstSrcOK.le_work (B := cntPre * 375000000 + max (qB .ij) (qB .dl)) (by omega) ?_
  refine SubstSrcOK.caseOpt_fsPure hwEnv hMatch (fun _ hEq _ => by subst hEq; rfl) ?_ ?_
  · refine (SubstSrcOK.withValFitsW (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0) (Γ := Γ)
        (Q := fun _ y => RInv (u1 + 1) y.2 ∧ ∀ idx mo, y.1 = some (Sum.inr (idx, mo)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
        hc .ij u1 envMap rExpr
        (.pair sIdxE (.pair hdrE ctE))
        hwEnv (by simp [noOpExpr, hsNo, hhdrNo, hctNo]) hrWire
        (fun ρ ⟨hEq, _⟩ => by
          subst ρ; rw [compilePureAuxExpr_fsMulti_eq_fsPure]
          exact ⟨fs, fhdr, fct⟩)
        (fun ρ ⟨hEq, _⟩ => by
          subst ρ; rw [compilePureAuxExpr_fsMulti_eq_fsPure]
          dsimp only [fsMultiPureAuxBundle, fsPureAuxBundle, compilePureAuxExpr, Expr.eval]
          erw [hhdrEq, hctEq]
          exact ⟨⟨hu1, hsIdxFit, hsFit, hLR0⟩, hR1⟩)
        (fun ρ y ⟨hEq, _⟩ hqp hri =>
          And.intro hri (fun (idx : ℕ) (mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))
              (hy : y.1 = some (Sum.inr (idx, mo))) =>
            show idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m by
              subst ρ
              rw [compilePureAuxExpr_fsMulti_eq_fsPure] at hqp
              dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, toFsMultiDom, toFsMultiCod, compilePureAuxExpr, Expr.eval] at hqp
              rw [hy] at hqp
              exact fsRecvOut_of_qPost_ij hAns hCapAcc
                ((Nat.mul_le_mul_right _ hu1).trans huAcc) hAcc192 _ hctLen idx mo hqp)))).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨hri, hout⟩, hvf⟩ => And.intro hri (And.intro hvf.1 hout)) le_rfl
  · refine (SubstSrcOK.withValFitsW (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0)
        (Γ := .prod .nat ckaHdrCtT :: Γ)
        (Q := fun _ y => RInv (u1 + 1) y.2 ∧ ∀ idx mo, y.1 = some (Sum.inr (idx, mo)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
        hc .dl u1
        (liftEnv1 envMap) (exprWk1 rExpr)
        (.pair sIdxWkE (.pair hdrWkE ctWkE))
        (isWireOnly_liftEnv1 hwEnv) (by simp [noOpExpr, hsWkNo, hhdrWkNo, hctWkNo])
        ((isWireOnly_renameM _ _).trans hrWire)
        (by
          try rw [compilePureAuxExpr_fsMulti_eq_fsPure]
          dsimp only [fsMultiPureAuxBundle]
          rintro ρ' ⟨hEq, _⟩
          rcases ρ' with _ | ⟨x, ρ⟩
          try dsimp only [envTl_cons] at hEq
          subst ρ
          rw [evalEnvMap_liftEnv1]
          exact ⟨hsWkFit x _ fs, hhdrWkFit x _ fhdr, hctWkFit x _ fct⟩)
        (by
          try rw [compilePureAuxExpr_fsMulti_eq_fsPure]
          dsimp only [fsMultiPureAuxBundle]
          rintro ρ' ⟨hEq, _⟩
          rcases ρ' with _ | ⟨x, ρ⟩
          try dsimp only [envTl_cons] at hEq
          subst ρ
          rw [evalEnvMap_liftEnv1, exprWk1_eval]
          dsimp only [fsMultiPureAuxBundle, fsPureAuxBundle, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.eval]
          erw [hsWkEval, hhdrWkEval, hctWkEval, hhdrEq, hctEq]
          exact ⟨⟨hu1, hsIdxFit, hsFit, hLR0⟩, hR1⟩)
        (fun ρ' y ⟨hEq, _⟩ hqp hri =>
          And.intro hri (fun (idx : ℕ) (mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))
              (hy : y.1 = some (Sum.inr (idx, mo))) =>
            show idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m by
              rcases ρ' with _ | ⟨x, ρ⟩
              change ρ = ρ₀ at hEq
              subst ρ
              erw [compilePureAuxExpr_fsMulti_eq_fsPure, evalEnvMap_liftEnv1] at hqp
              dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, toFsMultiDom, toFsMultiCod, compilePureAuxExpr, Expr.eval] at hqp
              erw [hsWkEval, hhdrWkEval, hctWkEval, hy] at hqp
              exact fsRecvOut_of_qPost_dl hAns hCapAcc
                ((Nat.mul_le_mul_right _ hu1).trans huAcc) hAcc192 _ hctLen idx mo hqp)))).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨hri, hout⟩, hvf⟩ => And.intro hri (And.intro hvf.1 hout)) le_rfl

private abbrev fsRecvTupTy (hsTy : Ty (prngSigAt ℓ Pt)) : Ty (prngSigAt ℓ Pt) :=
  .prod hsTy (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod .nat (.prod (.sum (.base .rs) .nat) (.prod ckaHdrT
      (.prod (.base .ct) (.opt cRecTy))))))

private abbrev fsRecvQResTy : Ty (prngSigAt ℓ Pt) := .opt (.sum .unit (.prod .nat (.opt (.base .msg))))

private abbrev fsRecvSumTy : Ty (prngSigAt ℓ Pt) := .sum .unit (.prod .nat (.opt (.base .msg)))

private abbrev fsRecvIdxMoTy : Ty (prngSigAt ℓ Pt) := .prod .nat (.opt (.base .msg))

private abbrev fsRecvOutOptTy : Ty (prngSigAt ℓ Pt) :=
  .opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg)))

private theorem fsRecvOkGate_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre u0 pqB addrB : ℕ}
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka))) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get
      (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (tup0 : (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (hsBookTailTy t1 t2 t3))).denote)
    (hInv0 : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 tup0.1 (rExpr.eval ρ₀))
    (hGs0 : GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
      (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup0.2.1)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n) (hvVf : ValFitsW w (aEnc ℓ Pt)
      (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.sum (.base .rs) .nat)) tup0.2.2.2.1)
    {P2 : Env (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt)
        (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (routerStTy ℓ Pt) :: Δ) → Prop}
    (hP2 : ∀ sIdx' tup r0 ρ, P2 (.cons sIdx' (.cons (tup, r0) ρ)) →
      ρ = ρ₀ ∧ tup = tup0 ∧ r0 = rExpr.eval ρ₀ ∧ tup0.2.2.2.1 = .inr sIdx') :
    let env2 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
      (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt)
        (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (rStTy := routerStTy ℓ Pt) envMap)
    let getBk0 := Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v1))))) .v0)
      (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
    let getBk2 := Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v3))))) .v2)
      (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
    let setBk2 := Expr.pair (.fst (.fst .v3)) (.pair (.fst (.snd (.fst .v3)))
      (.pair (.fst (.snd (.snd (.fst .v3)))) (.pair (.tset (.fst (.snd (.snd (.snd (.fst .v3))))) .v2
          (.some (.pair (.bool true) (.snd getBk2))))
          (.snd (.snd (.snd (.snd (.fst .v3))))))))
    let cOk : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (fsMultiHdrIface ℓ Pt) (.nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
        (.prod .bool (hsBookTailTy t1 t2 t3)) :=
      .caseOpt (fsTransFindE L (.snd (.snd getBk0)) (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
        (.ite (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1)))))
            (.not (.fst getBk0)))
          (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit)) (.caseOpt .v0
              (.ret (.pair (.bool false) (.fst .v2)))
              (.ret (.pair (.bool true) setBk2))))
          (.ret (.pair (.bool true) (.fst .v1))))
        (.ret (.pair (.bool true) (.fst .v2)))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := .nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
      env2 (exprWk1 (.snd (.var .zero))) P2 cOk
      (fun _ okh => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh.1.2 okh.2)
      (cntPre * 375000000 + max (max (qB .cs + max 0 0) 0) 0) := by
  intro env2 getBk0 getBk2 setBk2 cOk
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  have hΔ : Fits w (2 + Δcka) := fits_mono (by omega) hEpDelta
  have hMatchGate := matched_sessOK (Γ := .nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
    (P₀ := fun ρM =>
      ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (.nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)) = (idOf .A, idOf .B) ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ .zero)).1.2.2.2.1 ∧
      (ρM.get (.succ .zero)).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    hw64 hℓ hL hOps (.fst .v1) .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
    (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) rfl rfl rfl rfl (fun _ h => h.1)
    (fun _ h => ⟨trivial, trivial, trivial, trivial, h.2.1, h.2.2⟩)
  refine SubstSrcOK.caseOpt_fsPure (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) hMatchGate
    (by
      intro ρ2 hp2 _
      rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
      obtain ⟨rfl, rfl, _, _⟩ := hP2 _ _ _ _ hp2
      refine ⟨?_, ?_, ?_⟩
      · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        exact hAux0
      · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
        exact hInv0.2.2.1
      · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
        exact hctLen)
    ?_ ?_
  · refine SubstSrcOK.ite_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) _
      rfl
      (by
        rintro ρ2 ⟨hp2, _⟩ _
        rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
        obtain ⟨rfl, rfl, _, _⟩ := hP2 _ _ _ _ hp2
        repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        refine ⟨exprFitsW_healedByE (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) trivial trivial ?_, ?_⟩
        · intro x hx
          exact ⟨hΔ, fits_mono (Nat.add_le_add_right (hGs0.tL_le x hx) (2 + Δcka)) hEpDelta⟩
        · exact exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
      ?_ ?_
    · refine SubstSrcOK.bind
        (Qa := fun _ qcs => RInv (u0 + 1) qcs.2)
        (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0)
          (Γ := .nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ) hc .cs u0
          (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) (.pair .v0 .unit)
          (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl
          (fun _ _ => by try rw [compilePureAuxExpr_fsMulti_eq_fsPure]; try dsimp only [fsMultiPureAuxBundle]; exact ⟨trivial, trivial⟩)
          (by
            fs_prep
            rintro ρ2 ⟨⟨hp2, _⟩, _⟩
            rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
            obtain ⟨rfl, rfl, rfl, hInr⟩ := hP2 _ _ _ _ hp2
            have hsIdxVal : Fits w sIdx' := by
              have hv := hvVf; rw [hInr] at hv; exact hv
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            exact ⟨⟨by omega, hsIdxFit, hsIdxVal, trivial⟩, hInv0.2.2.2⟩)
          (fun _ _ _ _ hri => hri))
        ?_
      refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
        .v0 rfl (fun _ _ _ => trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs
          (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩)
          (by
            fs_prep
            rintro ρ3 ⟨⟨⟨⟨hp2, _⟩, _⟩, hR1⟩, _⟩ _
            rcases ρ3 with _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
            try dsimp only [envTl_cons, envHd_cons] at *
            obtain ⟨rfl, rfl, _, _⟩ := hP2 _ _ _ _ hp2
            repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
            dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v2, Expr.eval]
            exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1, hR1⟩)
      · exact SubstSrcOK.ret_noOp_fs
          (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))) rfl _
          rfl
          (by
            fs_prep
            rintro ρ4 ⟨⟨⟨⟨hp2, _⟩, _⟩, _⟩, _⟩ _
            rcases ρ4 with _ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
            try dsimp only [envTl_cons, envHd_cons] at *
            obtain ⟨rfl, rfl, _, _⟩ := hP2 _ _ _ _ hp2
            repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
            exact exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
          (by
            fs_prep
            rintro ρ4 ⟨⟨⟨⟨hp2, _⟩, _⟩, hR1⟩, _⟩ hρ4
            rcases ρ4 with _ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
            try dsimp only [envTl_cons, envHd_cons] at *
            obtain ⟨rfl, rfl, _, _⟩ := hP2 _ _ _ _ hp2
            repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
            have hBkProps := getBookAt_props hInv0.1 hInv0.2.2.1 sIdx' hρ4.2.2.1
            dsimp only [setBk2, getBk2, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, Expr.eval]
            cases hget : tup.1.2.2.2.1 sIdx' with
            | none =>
              dsimp only at hBkProps; rw [hget] at hBkProps
              exact hsSetBook_stepInv HPrefix1 RInv hInv0.1 hInv0.2.1 hInv0.2.2.1 hR1 sIdx'
                (true, (0, [])) ⟨trivial, h0Fit, h0Fit, fun _ hm => nomatch hm⟩
                ⟨Nat.zero_le _, Nat.zero_le _, fun _ hm => nomatch hm⟩
            | some b =>
              dsimp only at hBkProps; rw [hget] at hBkProps
              exact hsSetBook_stepInv HPrefix1 RInv hInv0.1 hInv0.2.1 hInv0.2.2.1 hR1 sIdx'
                (true, b.2) ⟨trivial, hBkProps.1.2⟩ hBkProps.2)
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (by
          fs_prep
          rintro ρ2 ⟨⟨hp2, _⟩, _⟩ _
          rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          obtain ⟨rfl, rfl, rfl, _⟩ := hP2 _ _ _ _ hp2
          repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.eval]
          exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1, hRMono (by omega) (by omega) hInv0.2.2.2⟩)
  · exact SubstSrcOK.ret_noOp_fs
      (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (by
        fs_prep
        rintro ρ3 ⟨hp2, _⟩ _
        rcases ρ3 with _ | ⟨mEnt, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        obtain ⟨rfl, rfl, rfl, _⟩ := hP2 _ _ _ _ hp2
        repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v2, Expr.eval]
        exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1, hRMono (by omega) (by omega) hInv0.2.2.2⟩)

private abbrev mkH4Expr (B0 L : ℕ) {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (h0E h1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (hsBookTailTy t1 t2 t3))
    (sIdxE msgIdxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (ctE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct)) :
    Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (hsBookTailTy t1 t2 t3) :=
  let getBk := fun (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      (hsBookTailTy t1 t2 t3)) =>
    Expr.caseOpt (.tget (.fst (.snd (.snd (.snd hX)))) sIdxE) (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
  let matchedE := fsTransFindE L (.snd (.snd (getBk h0E))) (.pair hdrE ctE)
  let dropE := Expr.caseOpt matchedE msgIdxE (.fst .v0)
  let trs'E := fsTransFilterE L (.snd (.snd (getBk h1E))) dropE
  .pair (.fst h1E) (.pair (.fst (.snd h1E)) (.pair (.fst (.snd (.snd h1E)))
    (.pair (.tset (.fst (.snd (.snd (.snd h1E)))) sIdxE
      (.some (.pair (.fst (getBk h1E)) (.pair (.fst (.snd (getBk h1E))) trs'E))))
      (.snd (.snd (.snd (.snd h1E)))))))

private theorem mbInjCond_sessOK {n : ℕ} {laAux : Bool} {B0 L cntPre pqB addrB : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P₀6 : Env (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)) → Prop}
    (hP₀6 : ∀ ρM, P₀6 ρM → ρM.get (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) ::
          .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)) = (idOf .A, idOf .B) ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.2.2.1 ∧
      (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).2.2.2.2.2.1.2.1.1.length ≤
        fsRecvByteCap ℓ n) :
    SessOK w (aEnc ℓ Pt) Ans Wd P₀6
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (.and (.bool laAux) (.caseOpt (fsTransFindE L
                (.snd (.snd (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v5))))) .v4)
                  (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
                (.pair (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))
              (.and (.not (.fst (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.snd .v3))))) .v4)
                  (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
                (.lt (.fst (.snd (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.snd .v3))))) .v4)
                    (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
                  (.fst .v0)))
              (.bool false)))))
      (fun _ _ => True) (cntPre * 375000000) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hMatch6 := matched_sessOK (P₀ := P₀6) hw64 hℓ hL hOps (.fst .v5) .v4 (.fst (.snd (.snd (.snd (.snd .v5)))))
    (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))) rfl rfl rfl rfl (fun ρM h => (hP₀6 ρM h).1)
    (fun ρM h => ⟨trivial, trivial, trivial, trivial, (hP₀6 ρM h).2.1, (hP₀6 ρM h).2.2⟩)
  have hBk3Fit : ∀ ρM, P₀6 ρM → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP
          (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.snd .v3))))) .v4)
            (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)) ρM := fun _ _ =>
    exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _
  have hNoneArm := (sessOK_of_noOp_fs (w := w) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (Ans := Ans) (Wd := Wd) (B0 := B0)
    (P₀ := fun ρM => P₀6 ρM ∧ True)
    (.and (.not (.fst (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.snd .v3))))) .v4)
        (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
      (.lt (.fst (.snd (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.snd .v3))))) .v4)
          (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
        (.fst .v0)))
    (by simp [noOpExpr, Expr.v0, Expr.v3, Expr.v4])
    (fun ρM ⟨hp, _⟩ => ⟨hBk3Fit ρM hp, hBk3Fit ρM hp, trivial⟩)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  exact (liftReE_and (liftReE_bool P₀6 laAux)
    (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0)
      hMatch6 (fun _ _ _ _ => trivial) hNoneArm
      ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

private theorem bind_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)} {P : Env Δ → Prop}
    {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt) Γ a}
    {k : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt) (a :: Γ) t}
    {Q : Env Δ → (Ty.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
    {Bc Bk : ℕ} (Qa : Env Δ → (Ty.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a)
      (routerStTy ℓ Pt)).denote → Prop)
    (hc : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P c Qa Bc)
    (hk : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := a :: Γ)
      (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a) (rStTy := routerStTy ℓ Pt) envMap)
      (.snd (.var .zero))
      (fun ρ' : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a) (routerStTy ℓ Pt) :: Δ) =>
        P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      k (fun ρ' y => Q (envTl ρ') y) Bk) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.bind c k) Q (Bc + Bk) :=
  SubstSrcOK.bind Qa hc hk

private theorem caseOpt_noOp_fs_cka {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt a))
    {n : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt) Γ t}
    {s : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt) (a :: Γ) t}
    {Q : Env Δ → (Ty.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
    {Bn Bs : ℕ} (heNo : noOpExpr e = true) (heFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
        (evalEnvMap envMap ρ))
    (hn : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
        (evalEnvMap envMap ρ) = none) n Q Bn)
    (hs : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := a :: Γ)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a) envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a :: Δ) =>
        P (envTl ρ') ∧ (compilePureAuxExpr
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
          (evalEnvMap envMap (envTl ρ')) = some (envHd ρ'))
      s (fun ρ' y => Q (envTl ρ') y) Bs) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.caseOpt e n s) Q (max Bn Bs) :=
  SubstSrcOK.caseOpt_noOp_fs hwEnv e heNo heFit hn hs

private theorem caseSum_noOp_fs_cka {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum a b))
    {l : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt) (a :: Γ) t}
    {r : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt) (b :: Γ) t}
    {Q : Env Δ → (Ty.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
    {Bl Br : ℕ} (heNo : noOpExpr e = true) (heFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
        (evalEnvMap envMap ρ))
    (hl : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := a :: Γ)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a) envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a :: Δ) =>
        P (envTl ρ') ∧ (compilePureAuxExpr
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
          (evalEnvMap envMap (envTl ρ')) = .inl (envHd ρ'))
      l (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := b :: Γ)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) b) envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) b :: Δ) =>
        P (envTl ρ') ∧ (compilePureAuxExpr
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
          (evalEnvMap envMap (envTl ρ')) = .inr (envHd ρ'))
      r (fun ρ' y => Q (envTl ρ') y) Br) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.caseSum e l r) Q (max Bl Br) :=
  SubstSrcOK.caseSum_noOp_fs hwEnv e heNo heFit hl hr

private abbrev fsRecvOutExpr6 (B0 : ℕ) (hsTy : Ty (prngSigAt ℓ Pt))
    {Γ : List (Ty (prngSigAt ℓ Pt))} : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool hsTy :: .nat :: fsRecvTupTy hsTy :: Γ)
      (.opt fsRecvOutOptTy) :=
  .caseOpt (.snd .v0)
    (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v5)))))) .none
      (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) (cRecMsg .v0))))))
    (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) .v0))))

private theorem mbAccept_substSrcOK {n q : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre cntPost u0 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get
      (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (tup0 : (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mbHsTyAt ℓ Pt))).denote)
    (hBk0 : FsBookStrongTblOK ℓ cntPre Pt tup0.1.2.2.2.1)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hRec : ∀ r, tup0.2.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r)
    {P6 : Env (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy ::
      mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (routerStTy ℓ Pt) ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mbHsTyAt ℓ Pt))) (routerStTy ℓ Pt) ::
      mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mbHsTyAt ℓ Pt)))
        (routerStTy ℓ Pt) :: Δ) → Prop}
    (hP6 : ∀ msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ,
      P6 (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2)
        (.cons (okh1, r1) (.cons sIdx' (.cons (tup, r0) ρ)))))) →
      ρ = ρ₀ ∧ tup = tup0 ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh1.2 r1 ∧
      RInv (u0 + 2) r2 ∧ msgIdx ≤ maxAccCap ∧ msgIdx < 2 ^ 192 ∧
      (∀ m, mo' = some m → FsRecvMsgOK ℓ n Pt m)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy)
        (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy)
          (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mbHsTyAt ℓ Pt)))
              (rStTy := routerStTy ℓ Pt)
              (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
                (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mbHsTyAt ℓ Pt)))
                  (rStTy := routerStTy ℓ Pt) envMap))))))
      (exprWk1 (exprWk1 (.snd (.var .zero)))) P6
      (.ret (.pair (fsRecvOutExpr6 (idOf := idOf) B0 (mbHsTyAt ℓ Pt))
        (mkH4Expr B0 L (.fst .v5) (.snd .v3) .v4 (.fst .v0) (.fst (.snd (.snd (.snd (.snd .v5)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))))))
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' ≠ .inl x))
      (cntPre * 375000000) := by
  let env6 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy)
    (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy)
      (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mbHsTyAt ℓ Pt)))
          (rStTy := routerStTy ℓ Pt)
          (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
            (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mbHsTyAt ℓ Pt)))
              (rStTy := routerStTy ℓ Pt) envMap)))))
  have hw6 : ∀ ⦃u⦄ v, isWireOnly (env6 (u := u) v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))))
  let outExpr := fsRecvOutExpr6 (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (Γ := Γ) B0 (mbHsTyAt ℓ Pt)
  let P₀6 : Env (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
    ρM.get (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)) = (idOf .A, idOf .B) ∧
    FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.2.2.1 ∧
    FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ .zero)))).2.2.2.2.1 ∧
    Fits w (ρM.get (.succ (.succ (.succ (.succ .zero))))) ∧
    ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))
      (ρM.get (.succ (.succ (.succ .zero)))).2 ∧
    HPrefix1 ((ρM.get (.succ (.succ (.succ .zero)))).2.1, (ρM.get (.succ (.succ (.succ .zero)))).2.2.1,
      (ρM.get (.succ (.succ (.succ .zero)))).2.2.2.1) ∧
    (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
  have hH4 := filterSetBk_sessOK (P₀ := P₀6) (HPrefix1 := HPrefix1) hw64 hℓ hL hCntLtL hCnt hOps
    (.fst .v5) (.snd .v3) .v4 (.fst .v0) (.fst (.snd (.snd (.snd (.snd .v5)))))
    (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))
    rfl rfl rfl rfl rfl rfl
    (fun _ h => h.1) (fun _ h => ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩)
  have hOutSess := sessOK_of_noOp_fs (w := w) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf)
    (Ans := Ans) (Wd := Wd) (B0 := B0) (P₀ := P₀6) outExpr
    (by
      simp [outExpr, cRecMsg, noOpExpr, Expr.v0, Expr.v1, Expr.v5]) (fun ρM _ => by
      dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, outExpr,
        fsRecvOutExpr6, cRecMsg, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v5, Expr.eval]
      refine ⟨trivial, ?_⟩
      cases (ρM.get .zero).2 with
      | none =>
        refine ⟨trivial, ?_⟩
        cases (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).2.2.2.2.2.2 with
        | none => exact trivial
        | some _ => exact ⟨trivial, trivial, trivial⟩
      | some _ => exact ⟨trivial, trivial, trivial⟩)
  have hFull := (liftReE_pair hOutSess hH4).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  exact SubstSrcOK.ret_fsPure hw6
    rfl hFull
    (by
      fs_prep
      rintro ρ6 hp6 hρ6
      rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
      obtain ⟨rfl, rfl, hInv1, _, _, _, _⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6
      refine ⟨?_, ?_, hInv1.2.2.1, hρ6.2.2.2.2.1, hInv1.1, hInv1.2.1, ?_⟩
      · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        exact hAux0
      · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
        exact hBk0
      · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
        exact hctLen)
    (by
      fs_prep
      rintro ρ6 yr hp6 _ ⟨hOutEq, hh4Vf, hPref4, hBk4⟩
      rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
      obtain ⟨rfl, rfl, _, hR2, hIdxAcc, hIdx192, hMoOK⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6
      dsimp only [exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero]
      refine ⟨⟨hh4Vf, hPref4, hBk4, hR2⟩, fun v' idx mOut hYr => ?_⟩
      rw [hOutEq] at hYr
      (repeat first | rw [evalEnvMap_liftEnv1] at hYr | rw [evalEnvMap_liftEnvFst] at hYr)
      dsimp only [mapVarAux, exprWk1, Expr.renameM, outExpr, fsRecvOutExpr6, cRecMsg, compilePureAuxExpr, Expr.v0,
        Expr.v1, Expr.v5, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hYr
      cases hmo : mo' with
      | none =>
        rw [hmo] at hYr
        cases hrec : tup.2.2.2.2.2.2 with
        | none => rw [hrec] at hYr; cases hYr
        | some r =>
          rw [hrec] at hYr
          have hInj := Option.some.inj (Option.some.inj hYr)
          have hvEq : v' = .inr sIdx' := (congrArg Prod.fst hInj).symm
          have hidxEq : idx = msgIdx := (congrArg (fun p => p.2.1) hInj).symm
          have hmEq : mOut = r.2.1 := (congrArg (fun p => p.2.2) hInj).symm
          exact ⟨hidxEq ▸ hIdxAcc, hidxEq ▸ hIdx192, hmEq ▸ fsRecvMsgOK_of_send (hRec r hrec).1,
            fun _ hx => nomatch hvEq.symm.trans hx⟩
      | some m =>
        rw [hmo] at hYr
        have hInj := Option.some.inj (Option.some.inj hYr)
        have hvEq : v' = .inr sIdx' := (congrArg Prod.fst hInj).symm
        have hidxEq : idx = msgIdx := (congrArg (fun p => p.2.1) hInj).symm
        have hmEq : mOut = m := (congrArg (fun p => p.2.2) hInj).symm
        exact ⟨hidxEq ▸ hIdxAcc, hidxEq ▸ hIdx192, hmEq ▸ hMoOK m hmo, fun _ hx => nomatch hvEq.symm.trans hx⟩)

private theorem mbInrIdxMo_substSrcOK {n q : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre cntPost u0 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get
      (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (tup0 : (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mbHsTyAt ℓ Pt))).denote)
    (hBk0 : FsBookStrongTblOK ℓ cntPre Pt tup0.1.2.2.2.1)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hRec : ∀ r, tup0.2.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r)
    {P6 : Env (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy ::
      mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (routerStTy ℓ Pt) ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mbHsTyAt ℓ Pt))) (routerStTy ℓ Pt) ::
      mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mbHsTyAt ℓ Pt)))
        (routerStTy ℓ Pt) :: Δ) → Prop}
    (hP6 : ∀ msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ,
      P6 (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2)
        (.cons (okh1, r1) (.cons sIdx' (.cons (tup, r0) ρ)))))) →
      ρ = ρ₀ ∧ tup = tup0 ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh1.2 r1 ∧
      RInv (u0 + 2) r2 ∧ msgIdx ≤ maxAccCap ∧ msgIdx < 2 ^ 192 ∧
      (∀ m, mo' = some m → FsRecvMsgOK ℓ n Pt m)) :
    let condE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) ::
          .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ) .bool :=
      .and (.bool laAux)
        (.caseOpt (fsTransFindE L (.snd (.snd (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v5))))) .v4)
              (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
            (.pair (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))
          (.and (.not (.fst (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.snd .v3))))) .v4)
              (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
            (.lt (.fst (.snd (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.snd .v3))))) .v4)
                (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
              (.fst .v0)))
          (.bool false))
    let setLfE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) ::
          .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ) (mbHsTyAt ℓ Pt) :=
      .pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3))) (.pair (.fst (.snd (.snd (.snd .v3))))
          (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) (.bool true))))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy)
        (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy)
          (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mbHsTyAt ℓ Pt)))
              (rStTy := routerStTy ℓ Pt)
              (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
                (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mbHsTyAt ℓ Pt)))
                  (rStTy := routerStTy ℓ Pt) envMap))))))
      (exprWk1 (exprWk1 (.snd (.var .zero)))) P6
      (.ite condE (.ret (.pair .none setLfE)) (.ret (.pair (fsRecvOutExpr6 (idOf := idOf) B0 (mbHsTyAt ℓ Pt))
          (mkH4Expr B0 L (.fst .v5) (.snd .v3) .v4 (.fst .v0) (.fst (.snd (.snd (.snd (.snd .v5)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))))
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' ≠ .inl x))
      (cntPre * 375000000 + max 0 (cntPre * 375000000)) := by
  intro condE setLfE
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  let env6 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy)
    (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy)
      (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mbHsTyAt ℓ Pt)))
          (rStTy := routerStTy ℓ Pt)
          (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
            (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mbHsTyAt ℓ Pt)))
              (rStTy := routerStTy ℓ Pt) envMap)))))
  have hw6 : ∀ ⦃u⦄ v, isWireOnly (env6 (u := u) v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))))
  let P₀6 : Env (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
    ρM.get (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)) = (idOf .A, idOf .B) ∧
    FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.2.2.1 ∧
    FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ .zero)))).2.2.2.2.1 ∧
    Fits w (ρM.get (.succ (.succ (.succ (.succ .zero))))) ∧
    ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))
      (ρM.get (.succ (.succ (.succ .zero)))).2 ∧
    HPrefix1 ((ρM.get (.succ (.succ (.succ .zero)))).2.1, (ρM.get (.succ (.succ (.succ .zero)))).2.2.1,
      (ρM.get (.succ (.succ (.succ .zero)))).2.2.2.1) ∧
    (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
  have hLaCond := mbInjCond_sessOK (laAux := laAux) (P₀6 := P₀6) hOps hw64 hℓ hL
    (fun _ h => ⟨h.1, h.2.1, h.2.2.2.2.2.2⟩)
  refine SubstSrcOK.ite_fsPure hw6 hLaCond
    (by
      fs_prep
      rintro ρ6 hp6 hρ6
      rcases ρ6 with _ | ⟨idxMo, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
      obtain ⟨rfl, rfl, hInv1, _, _, _, _⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6
      refine ⟨?_, ?_, hInv1.2.2.1, hρ6.2.2.2.2.1, hInv1.1, hInv1.2.1, ?_⟩
      · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        exact hAux0
      · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
        exact hBk0
      · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
        exact hctLen)
    ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs hw6
      rfl _
      rfl
      (fun _ _ _ => exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
      (by
        fs_prep
        rintro ρ6 ⟨hp6, _⟩ _
        rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
        obtain ⟨_, _, hInv1, hR2, _, _, _⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6
        repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
        dsimp only [setLfE, mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v3, Expr.eval,
          Env.get_cons_succ, Env.get_cons_zero]
        exact ⟨hsSetLfWin_stepInv HPrefix1 RInv ⟨hInv1.1, hInv1.2.1, fsBookStrongTblOK_mono hCnt hInv1.2.2.1, hR2⟩,
          fun _ _ _ h => nomatch h⟩)
  · exact mbAccept_substSrcOK (stage := stage) (la := la) (sIdx := sIdx) (qep' := qep') (qR := qR)
      (maxAccCap := maxAccCap) (cntPost := cntPost) (u0 := u0) (RInv := RInv) (HPrefix1 := HPrefix1)
      hOps hw64 hℓ hL hCntLtL hCnt envMap hwEnv ρ₀ hAux0 tup0 hBk0 hctLen hRec
      (fun msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ ⟨hp6, _⟩ =>
        hP6 msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ hp6)

/-- **`SubstSrcOK` for `fsMultiDFBucketPaperFsRecvC L B0 laAux Δcka`** (`#59`, `mbHsTyAt`, any `laAux : Bool`). -/
theorem fsMultiDFBucketPaperFsRecvC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ} {pqB addrB : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka))) (hBAcc : B0 ≤ maxAccCap)
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .rs) .nat))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (ctE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt cRecTy)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM
      let ctVal := (compilePureAuxExpr MP ctE).eval ρM
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP recE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
      ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      ctVal.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (hdrVal, ctVal) ∧
      (∀ r, (compilePureAuxExpr MP recE).eval ρM = some r → FsRecOK ℓ q n Pt r)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (fsMultiDFBucketPaperFsRecvC L B0 laAux Δcka hE ctxE pE tE vE hdrE ctE recE)
      (fun ρ yr =>
        let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
        let v0 := (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ)
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
            (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps)
      (max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij))) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let ρM₀ := evalEnvMap envMap ρ₀
  let tup0 : (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mbHsTyAt ℓ Pt))).denote :=
    ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP ctxE).eval ρM₀,
      (compilePureAuxExpr MP tE).eval ρM₀,
      (compilePureAuxExpr MP vE).eval ρM₀,
      (compilePureAuxExpr MP hdrE).eval ρM₀,
      (compilePureAuxExpr MP ctE).eval ρM₀,
      (compilePureAuxExpr MP recE).eval ρM₀)
  obtain ⟨fh, fctx, _, ft, fv, fhdr, fct, frec, hInv0, hGs0, hvInl, hctLen, hct60, hLR, hRec⟩ := hPre ρ₀ hp₀ hρ₀
  dsimp only [fsMultiDFBucketPaperFsRecvC, fsMultiDFBucketHsGetBookAt, fsMultiDFBucketHsSetBookAt, fsMultiDFBucketHsSetLfWin,
    fsMultiDFBucketHsMk, fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl,
    fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin]
  refine SubstSrcOK.le_work
    (B := 0 + max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
      ((cntPre * 375000000 + max (max (qB .cs + max 0 0) 0) 0) +
        max 0 ((cntPre * 375000000 + max (qB .dl) (qB .ij)) +
          max 0 (max 0 (cntPre * 375000000 + max 0 (cntPre * 375000000))))))
    (by
      simp only [Nat.max_zero, Nat.zero_max, Nat.zero_add, Nat.add_zero]
      apply max_le_max le_rfl
      generalize max (qB .dl) (qB .ij) = qdlij
      omega) ?_
  refine bind_fs
    (Qa := fun _ tup =>
      tup.1 = ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP ctxE).eval ρM₀,
        (compilePureAuxExpr MP tE).eval ρM₀,
        (compilePureAuxExpr MP vE).eval ρM₀,
        (compilePureAuxExpr MP hdrE).eval ρM₀,
        (compilePureAuxExpr MP ctE).eval ρM₀,
        (compilePureAuxExpr MP recE).eval ρM₀) ∧
      tup.2 = rExpr.eval ρ₀)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, htNo, hvNo, hhdrNo, hctNo, hrecNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, ft, fv, fhdr, fct, frec⟩)
      (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩))
    ?_
  refine caseSum_noOp_fs_cka (isWireOnly_liftEnvFst hwEnv)
    (.fst (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial) ?_ ?_
  · -- `.inl rs` arm
    refine (fsRecvInl_substSrcOK (qep' := qep') (HPrefix1 := HPrefix1)
      (Γ := .base .rs :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ) hOps hBAcc hCnt hu2 hRMono
      (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
      .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
      (.fst .v1) (.fst .v2)
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl rfl rfl
      (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]) (fun _ _ => rfl)
      (by
        fs_prep
        rintro ρ2 ⟨⟨hEq, _⟩, _⟩
        rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ
        fs_unlift; exact hAux ρ₀ hp₀)
      (by
        fs_prep
        rintro ρ2 ⟨⟨hEq, htupEq, hrEq⟩, hInl⟩ _
        rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ; subst hrEq
        (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl); (repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst])
        dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero,
          Env.get_cons_succ] at hInl ⊢
        rw [htupEq] at hInl ⊢
        obtain ⟨hr1, hr2⟩ := hvInl rs hInl
        exact ⟨trivial, trivial, trivial, trivial, hr1, hr2, hctLen, hct60, hInv0⟩)).conseq
      (fun _ h => h)
      (by
        fs_prep
        rintro ρ2 yr ⟨⟨hEq, htupEq, _⟩, hInl⟩ ⟨hInv2, hOut⟩
        rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ
        (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl); (repeat first | rw [evalEnvMap_liftEnv1] at hOut | rw [evalEnvMap_liftEnvFst] at hOut)
        dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero,
          Env.get_cons_succ] at hInl hOut
        rw [congrArg (fun x => x.2.2.2.1) htupEq] at hInl
        refine ⟨hInv2, fun v' idx mOut hSome => ?_⟩
        obtain ⟨c1, c2, c3, c4, c5⟩ := hOut v' idx mOut hSome
        dsimp only [MP, ρM₀] at hInl
        exact ⟨c1, c2, c3, c4, by rw [hInl]; rcases v' with _ | _ <;> exact c5⟩)
      le_rfl
  · -- `.inr sIdx'` arm
    refine bind_fs
      (Qa := fun _ okh =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh.1.2 okh.2)
      ?_ ?_
    · -- `(ok, h1) ← match matched with ...`
      refine fsRecvOkGate_substSrcOK (qep' := qep') hc hOps hw64 hℓ hL hsIdxFit hEpDelta hu2 hRMono
        envMap rExpr hwEnv ρ₀ (hAux ρ₀ hp₀) tup0 hInv0 hGs0 hctLen
        (exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fv) ?_
      intro sIdx' tup r0 ρ ⟨⟨hEq, htupEq, hrEq⟩, hInr⟩
      dsimp only [fsMultiPureAuxBundle, envTl_cons, envHd_cons] at hEq htupEq hrEq hInr
      subst hEq
      rw [evalEnvMap_liftEnvFst] at hInr
      dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval,
        Env.get_cons_zero] at hInr
      rw [congrArg (fun x => x.2.2.2.1) htupEq] at hInr
      dsimp only at hInr
      exact ⟨rfl, htupEq, hrEq, hInr⟩
    · -- Continuation after `(ok, h1)`: `if !ok then return (none, h1) else ...`
      let env3 := liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mbHsTyAt ℓ Pt)))
        (rStTy := routerStTy ℓ Pt)
        (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
          (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mbHsTyAt ℓ Pt)))
            (rStTy := routerStTy ℓ Pt) envMap))
      have hw3 : ∀ ⦃u⦄ v, isWireOnly (env3 (u := u) v) = true :=
        isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))
      refine SubstSrcOK.ite_noOp_fs hw3 (.not (.fst .v0)) rfl (fun _ _ _ => trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs hw3 rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩)
          (by
            fs_prep
            rintro ρ3 ⟨⟨_, hInv1⟩, _⟩ _
            rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _⟩
            fs_dunlift
            exact ⟨fsHookStepInv_hr12 hCnt (Nat.add_le_add_left (by decide : 1 ≤ 2) u0) hu2 hRMono _ _ hInv1,
              fun _ _ _ h => nomatch h⟩)
      · refine bind_fs
          (Qa := fun _ qres =>
            RInv (u0 + 2) qres.2 ∧
            ValFitsW w (aEnc ℓ Pt) (.opt (.sum .unit (.prod .nat (.opt (.prod lpubT PlainT))))) qres.1 ∧
            ∀ idx mo, qres.1 = some (.inr (idx, mo)) →
              idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
          (fsRecvIjDlQuery_substSrcOK (qep' := qep')
            (Γ := .prod .bool (mbHsTyAt ℓ Pt) :: .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)
            hc hAns hOps hw64 hℓ hL hsIdxFit huAcc hCapAcc hAcc192 hu2
            env3 (.snd (.var .zero))
            (.fst .v2) .v1
            (.fst (.snd (.snd (.snd (.snd .v2)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
            .v2
            (.fst (.snd (.snd (.snd (.snd .v3)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))
            hw3
            rfl rfl rfl rfl rfl rfl rfl rfl
            (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW])
            (fun _ _ _ => by dsimp only [Expr.v3, compilePureAuxExpr, exprFitsW])
            (fun _ _ _ => by dsimp only [Expr.v3, compilePureAuxExpr, exprFitsW])
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (by
              fs_prep
              rintro ρ3 ⟨⟨⟨⟨hEq, _⟩, _⟩, _⟩, _⟩
              rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact hAux ρ₀ hp₀)
            hLR hctLen
            (by
              fs_prep
              rintro ρ3 ⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, hInv1⟩, _⟩ hρ3
              rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hInv1.2.2.2⟩
              · dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v1, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v1, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1]
                exact hρ3.2.1
              · dsimp only [Expr.v2, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                dsimp only [Env.get_cons_succ, Env.get_cons_zero]
                exact (congrArg (fun x => FsBookStrongTblOK ℓ cntPre Pt x.1.2.2.2.1) htupEq).mpr hInv0.2.2.1
              · dsimp only [Expr.v2, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                dsimp only [Env.get_cons_succ, Env.get_cons_zero]
                exact congrArg (fun x => x.2.2.2.2.1) htupEq
              · dsimp only [Expr.v2, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                dsimp only [Env.get_cons_succ, Env.get_cons_zero]
                exact congrArg (fun x => x.2.2.2.2.2.1) htupEq))
          ?_
        let env4 := liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy)
          (rStTy := routerStTy ℓ Pt) env3
        have hw4 : ∀ ⦃u⦄ v, isWireOnly (env4 (u := u) v) = true := isWireOnly_liftEnvFst hw3
        refine caseOpt_noOp_fs_cka hw4 .v0 rfl (fun _ _ _ => trivial) ?_ ?_
        · exact SubstSrcOK.ret_noOp_fs hw4 rfl _ rfl
            (fun _ _ _ => ⟨trivial, trivial⟩)
            (by
              fs_prep
              rintro ρ4 ⟨⟨⟨⟨_, hInv1⟩, _⟩, hR2, _, _⟩, _⟩ _
              rcases ρ4 with _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _⟩⟩
              fs_dunlift
              exact ⟨⟨hInv1.1, hInv1.2.1, fsBookStrongTblOK_mono hCnt hInv1.2.2.1, hR2⟩, fun _ _ _ h => nomatch h⟩)
        · let env5 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy) env4
          have hw5 : ∀ ⦃u⦄ v, isWireOnly (env5 (u := u) v) = true := isWireOnly_liftEnv1 hw4
          refine caseSum_noOp_fs_cka hw5 .v0 rfl (fun _ _ _ => trivial) ?_ ?_
          · -- `.inl ()`: decryption failure `return (some none, h1)`
            let env6l := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .unit) env5
            have hw6l : ∀ ⦃u⦄ v, isWireOnly (env6l (u := u) v) = true := isWireOnly_liftEnv1 hw5
            exact SubstSrcOK.ret_noOp_fs hw6l rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
              (by
                fs_prep
                rintro ρ6 ⟨⟨⟨⟨⟨_, hInv1⟩, hNotOk⟩, hR2, _, _⟩, hSomeQ⟩, hInlQ⟩ hρ6
                clear hNotOk hSomeQ hInlQ hρ6
                rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _⟩⟩⟩⟩
                fs_dunlift
                exact ⟨⟨hInv1.1, hInv1.2.1, fsBookStrongTblOK_mono hCnt hInv1.2.2.1, hR2⟩,
                  fun _ _ _ h => nomatch h⟩)
          · -- `.inr (msgIdx, mo')`: `if bool laAux && isLookaheadInj then ... else return (outE, h4)`
            refine (mbInrIdxMo_substSrcOK (stage := stage) (la := la) (laAux := laAux)
              (sIdx := sIdx) (qep' := qep') (qR := qR)
              (maxAccCap := maxAccCap) (cntPost := cntPost) (u0 := u0) (RInv := RInv) (HPrefix1 := HPrefix1)
              hOps hw64 hℓ hL hCntLtL hCnt envMap hwEnv ρ₀
              (hAux ρ₀ hp₀) tup0 hInv0.2.2.1 hctLen hRec ?_).conseq
              (fun _ h => h)
              (fun _ _ _ ⟨hInv2, hOut⟩ => ⟨hInv2, fun v' idx mOut hSome => by
                obtain ⟨c1, c2, c3, hNotInl⟩ := hOut v' idx mOut hSome
                exact ⟨c1, c2, c3, fun x hx => (hNotInl x hx).elim, by
                     rcases v' with x | _
                     · exact (hNotInl x rfl).elim
                     · exact Nat.zero_le _⟩⟩)
              le_rfl
            intro msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ
              ⟨⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, hInv1⟩, _⟩, hR2, _, hQPost⟩, hSomeQ⟩, hInrQ⟩
            dsimp only [fsMultiPureAuxBundle, envTl_cons, envHd_cons] at hEq htupEq hInv1 hR2 hQPost hSomeQ hInrQ
            subst hEq
            (repeat first | rw [evalEnvMap_liftEnv1] at hInrQ | rw [evalEnvMap_liftEnvFst] at hInrQ)
            dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval,
              Env.get_cons_zero] at hInrQ
            (repeat first | rw [evalEnvMap_liftEnv1] at hSomeQ | rw [evalEnvMap_liftEnvFst] at hSomeQ)
            dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval,
              Env.get_cons_zero] at hSomeQ
            have hIdxMo := hQPost msgIdx mo' (hSomeQ.trans (congrArg some hInrQ))
            exact ⟨rfl, htupEq, hInv1, hR2, hIdxMo.1, hIdxMo.2.1, hIdxMo.2.2⟩

private abbrev fsRecvCAcc6 (B0 L : ℕ) {Γ : List (Ty (prngSigAt ℓ Pt))} :
    Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
      (.prod (.opt fsRecvOutOptTy) (mHsTyAt ℓ Pt)) :=
  .caseOpt (fsRecvOutExpr6 (idOf := idOf) B0 (mHsTyAt ℓ Pt))
    (.ret (.pair .none (mkH4Expr B0 L (.fst .v5) (.snd .v3) .v4 (.fst .v0) (.fst (.snd (.snd (.snd (.snd .v5)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))))))
    (.ret (.pair (.some .v0) (mkH4Expr B0 L (.fst .v6) (.snd .v4) .v5 (.fst .v1)
      (.fst (.snd (.snd (.snd (.snd .v6)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v6)))))))))

private theorem laFalseAcceptSome_substSrcOK {n q : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre cntPost u0 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get
      (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (tup0 : (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt))).denote)
    (hBk0 : FsBookStrongTblOK ℓ cntPre Pt tup0.1.2.2.2.1)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hRec : ∀ r, tup0.2.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r)
    {P6 : Env (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy ::
      mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (routerStTy ℓ Pt) ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mHsTyAt ℓ Pt))) (routerStTy ℓ Pt) ::
      mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt)))
        (routerStTy ℓ Pt) :: Δ) → Prop}
    (hP6 : ∀ msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ,
      P6 (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2)
        (.cons (okh1, r1) (.cons sIdx' (.cons (tup, r0) ρ)))))) →
      ρ = ρ₀ ∧ tup = tup0 ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh1.2 r1 ∧
      RInv (u0 + 2) r2 ∧ msgIdx ≤ maxAccCap ∧ msgIdx < 2 ^ 192 ∧
      (∀ m, mo' = some m → FsRecvMsgOK ℓ n Pt m)) :
    let env6 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy)
        (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mHsTyAt ℓ Pt)))
            (rStTy := routerStTy ℓ Pt)
            (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
              (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt)))
                (rStTy := routerStTy ℓ Pt) envMap)))))
    let outExpr := fsRecvOutExpr6 (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (Γ := Γ) B0 (mHsTyAt ℓ Pt)
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := fsRecvOutOptTy :: fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvOutOptTy) env6)
      (exprWk1 (exprWk1 (exprWk1 (.snd (.var .zero)))))
      (fun ρ' : Env (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvOutOptTy :: _) =>
        P6 (envTl ρ') ∧ (compilePureAuxExpr
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) outExpr).eval
          (evalEnvMap env6 (envTl ρ')) = some (envHd ρ'))
      (.ret (.pair (.some .v0) (mkH4Expr B0 L (.fst .v6) (.snd .v4) .v5 (.fst .v1)
        (.fst (.snd (.snd (.snd (.snd .v6)))))
        (.fst (.snd (.snd (.snd (.snd (.snd .v6)))))))))
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' ≠ .inl x))
      (cntPre * 375000000) := by
  intro env6 outExpr
  have hw6 : ∀ ⦃u⦄ v, isWireOnly (env6 (u := u) v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))))
  let env7 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvOutOptTy) env6
  have hw7 : ∀ ⦃u⦄ v, isWireOnly (env7 (u := u) v) = true := isWireOnly_liftEnv1 hw6
  let P₀7' : Env (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (fsRecvOutOptTy :: fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
    ρM.get (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (fsRecvOutOptTy :: fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) = (idOf .A, idOf .B) ∧
    FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))).1.2.2.2.1 ∧
    FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ .zero))))).2.2.2.2.1 ∧
    Fits w (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))) ∧
    ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt))
      (ρM.get (.succ (.succ (.succ (.succ .zero))))).2 ∧
    HPrefix1 ((ρM.get (.succ (.succ (.succ (.succ .zero))))).2.1,
      (ρM.get (.succ (.succ (.succ (.succ .zero))))).2.2.1,
      (ρM.get (.succ (.succ (.succ (.succ .zero))))).2.2.2.1) ∧
    (ρM.get (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
  have hH4 := filterSetBk_sessOK (P₀ := P₀7') (HPrefix1 := HPrefix1) hw64 hℓ hL hCntLtL hCnt hOps
    (.fst .v6) (.snd .v4) .v5 (.fst .v1) (.fst (.snd (.snd (.snd (.snd .v6)))))
    (.fst (.snd (.snd (.snd (.snd (.snd .v6))))))
    rfl rfl rfl rfl rfl rfl
    (fun _ h => h.1) (fun _ h => ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩)
  have hSome0 := sessOK_of_noOp_fs (w := w) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf)
    (Ans := Ans) (Wd := Wd) (B0 := B0) (P₀ := P₀7') (t := .opt fsRecvOutOptTy)
    (.some .v0) rfl (fun _ _ => trivial)
  have hFull := (liftReE_pair hSome0 hH4).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  exact SubstSrcOK.ret_fsPure hw7
    rfl hFull
    (by
      fs_prep
      rintro ρ7 ⟨hp6, hOutSome⟩ hρ7
      clear hOutSome
      rcases ρ7 with _ | ⟨vOut, _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩⟩
      dsimp only [envTl_cons] at hp6
      obtain ⟨rfl, rfl, hInv1, _, _, _, _⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6
      have hEval7 : evalEnvMap env7 (.cons vOut (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2)
          (.cons (okh1, r1) (.cons sIdx' (.cons (tup, r0) ρ))))))) =
          .cons vOut (.cons (msgIdx, mo') (.cons resSum (.cons qres1
            (.cons okh1 (.cons sIdx' (.cons tup (evalEnvMap envMap ρ))))))) := by
        dsimp only [env7, env6]
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1,
          evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1,
          evalEnvMap_liftEnvFst]
      dsimp only [P₀7']
      rw [hEval7]
      dsimp only [auxVar, Env.get_cons_succ, Env.get_cons_zero]
      exact ⟨hAux0, hBk0, hInv1.2.2.1, hρ7.2.2.2.2.2.1, hInv1.1, hInv1.2.1, hctLen⟩)
    (by
      fs_prep
      rintro ρ7 yr ⟨hp6, hOutSome⟩ _ ⟨hSomeV, hh4Vf, hPref4, hBk4⟩
      rcases ρ7 with _ | ⟨vOut, _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩⟩
      dsimp only [envTl_cons, envHd_cons] at hp6 hOutSome
      obtain ⟨rfl, rfl, _, hR2, hIdxAcc, hIdx192, hMoOK⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6
      have hEval6 : evalEnvMap env6 (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2)
          (.cons (okh1, r1) (.cons sIdx' (.cons (tup, r0) ρ)))))) =
          .cons (msgIdx, mo') (.cons resSum (.cons qres1
            (.cons okh1 (.cons sIdx' (.cons tup (evalEnvMap envMap ρ)))))) := by
        dsimp only [env6]
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst,
          evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      have hEval7 : evalEnvMap env7 (.cons vOut (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2)
          (.cons (okh1, r1) (.cons sIdx' (.cons (tup, r0) ρ))))))) =
          .cons vOut (.cons (msgIdx, mo') (.cons resSum (.cons qres1
            (.cons okh1 (.cons sIdx' (.cons tup (evalEnvMap envMap ρ))))))) := by
        dsimp only [env7]
        rw [evalEnvMap_liftEnv1, hEval6]
      rw [hEval7] at hSomeV
      dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hSomeV
      rw [hEval6] at hOutSome
      dsimp only [mapVarAux, exprWk1, Expr.renameM, outExpr, fsRecvOutExpr6, cRecMsg, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v5,
        Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hOutSome
      dsimp only [exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero]
      refine ⟨⟨hh4Vf, hPref4, hBk4, hR2⟩, fun v' idx mOut hYr => ?_⟩
      have hYr' : some vOut = some (some (v', idx, mOut)) := hSomeV.symm.trans hYr
      rw [← hOutSome] at hYr'
      cases hmo : mo' with
      | none =>
        rw [hmo] at hYr'
        cases hrec : tup.2.2.2.2.2.2 with
        | none => rw [hrec] at hYr'; cases hYr'
        | some r =>
          rw [hrec] at hYr'
          have hInj := Option.some.inj (Option.some.inj hYr')
          have hvEq : v' = .inr sIdx' := (congrArg Prod.fst hInj).symm
          have hidxEq : idx = msgIdx := (congrArg (fun p => p.2.1) hInj).symm
          have hmEq : mOut = r.2.1 := (congrArg (fun p => p.2.2) hInj).symm
          exact ⟨hidxEq ▸ hIdxAcc, hidxEq ▸ hIdx192, hmEq ▸ fsRecvMsgOK_of_send (hRec r hrec).1,
            fun _ hx => nomatch hvEq.symm.trans hx⟩
      | some m =>
        rw [hmo] at hYr'
        have hInj := Option.some.inj (Option.some.inj hYr')
        have hvEq : v' = .inr sIdx' := (congrArg Prod.fst hInj).symm
        have hidxEq : idx = msgIdx := (congrArg (fun p => p.2.1) hInj).symm
        have hmEq : mOut = m := (congrArg (fun p => p.2.2) hInj).symm
        exact ⟨hidxEq ▸ hIdxAcc, hidxEq ▸ hIdx192, hmEq ▸ hMoOK m hmo, fun _ hx => nomatch hvEq.symm.trans hx⟩)

private theorem laFalseAccept_substSrcOK {n q : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre cntPost u0 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get
      (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (tup0 : (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt))).denote)
    (hBk0 : FsBookStrongTblOK ℓ cntPre Pt tup0.1.2.2.2.1)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hRec : ∀ r, tup0.2.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r)
    {P6 : Env (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy ::
      mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (routerStTy ℓ Pt) ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mHsTyAt ℓ Pt))) (routerStTy ℓ Pt) ::
      mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt)))
        (routerStTy ℓ Pt) :: Δ) → Prop}
    (hP6 : ∀ msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ,
      P6 (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2)
        (.cons (okh1, r1) (.cons sIdx' (.cons (tup, r0) ρ)))))) →
      ρ = ρ₀ ∧ tup = tup0 ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh1.2 r1 ∧
      RInv (u0 + 2) r2 ∧ msgIdx ≤ maxAccCap ∧ msgIdx < 2 ^ 192 ∧
      (∀ m, mo' = some m → FsRecvMsgOK ℓ n Pt m)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mHsTyAt ℓ Pt) ::
        .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy)
        (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy)
          (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mHsTyAt ℓ Pt)))
              (rStTy := routerStTy ℓ Pt)
              (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
                (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt)))
                  (rStTy := routerStTy ℓ Pt) envMap))))))
      (exprWk1 (exprWk1 (.snd (.var .zero)))) P6
      (fsRecvCAcc6 (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) B0 L)
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' ≠ .inl x))
      (max (cntPre * 375000000) (cntPre * 375000000)) := by
  let env6 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy)
    (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy)
      (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mHsTyAt ℓ Pt)))
          (rStTy := routerStTy ℓ Pt)
          (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
            (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt)))
              (rStTy := routerStTy ℓ Pt) envMap)))))
  have hw6 : ∀ ⦃u⦄ v, isWireOnly (env6 (u := u) v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))))
  let env7 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvOutOptTy) env6
  have hw7 : ∀ ⦃u⦄ v, isWireOnly (env7 (u := u) v) = true := isWireOnly_liftEnv1 hw6
  let outExpr := fsRecvOutExpr6 (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (Γ := Γ) B0 (mHsTyAt ℓ Pt)
  refine caseOpt_noOp_fs_cka hw6 outExpr (by simp [outExpr, cRecMsg, noOpExpr, Expr.v0, Expr.v1, Expr.v5])
    (fun ρ6 _ _ => by
      dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, outExpr, fsRecvOutExpr6, cRecMsg, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1,
        Expr.v5, Expr.eval]
      refine ⟨trivial, ?_⟩
      split
      · refine ⟨trivial, ?_⟩
        split
        · exact trivial
        · exact ⟨trivial, trivial, trivial⟩
      · exact ⟨trivial, trivial, trivial⟩)
    ?_ ?_
  · let P₀6 : Env (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mHsTyAt ℓ Pt) ::
          .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
      ρM.get (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mHsTyAt ℓ Pt) ::
          .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) = (idOf .A, idOf .B) ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.2.2.1 ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ .zero)))).2.2.2.2.1 ∧
      Fits w (ρM.get (.succ (.succ (.succ (.succ .zero))))) ∧
      ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt))
        (ρM.get (.succ (.succ (.succ .zero)))).2 ∧
      HPrefix1 ((ρM.get (.succ (.succ (.succ .zero)))).2.1, (ρM.get (.succ (.succ (.succ .zero)))).2.2.1,
        (ρM.get (.succ (.succ (.succ .zero)))).2.2.2.1) ∧
      (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
    have hH4 := filterSetBk_sessOK (P₀ := P₀6) (HPrefix1 := HPrefix1) hw64 hℓ hL hCntLtL hCnt hOps
      (.fst .v5) (.snd .v3) .v4 (.fst .v0)
      (.fst (.snd (.snd (.snd (.snd .v5)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))
      rfl rfl rfl rfl rfl rfl
      (fun _ h => h.1)
      (fun _ h => ⟨trivial, trivial, trivial, trivial, trivial, trivial,
        h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩)
    have hFull := (liftReE_pair
      (liftReE_none (t := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvOutOptTy) P₀6)
      hH4).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    exact SubstSrcOK.ret_fsPure hw6
      rfl hFull
      (by
        fs_prep
        rintro ρ6 ⟨hp6, hNoneOut⟩ hρ6
        clear hNoneOut
        rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
        obtain ⟨rfl, rfl, hInv1, _, _, _, _⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6
        refine ⟨?_, ?_, hInv1.2.2.1, hρ6.2.2.2.2.1, hInv1.1, hInv1.2.1, ?_⟩
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          exact hAux0
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
          exact hBk0
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
          exact hctLen)
      (by
        fs_prep
        rintro ρ6 yr ⟨hp6, hNoneOut⟩ _ ⟨hNoneEq, hh4Vf, hPref4, hBk4⟩
        clear hNoneOut
        rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
        obtain ⟨_, _, _, hR2, _, _, _⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6
        dsimp only [exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero]
        exact ⟨⟨hh4Vf, hPref4, hBk4, hR2⟩, fun _ _ _ hYr => by rw [hNoneEq] at hYr; cases hYr⟩)
  · exact laFalseAcceptSome_substSrcOK (stage := stage) (la := la) (sIdx := sIdx) (qep' := qep') (qR := qR)
      (maxAccCap := maxAccCap) (cntPost := cntPost) (u0 := u0) (RInv := RInv) (HPrefix1 := HPrefix1)
      hOps hw64 hℓ hL hCntLtL hCnt envMap hwEnv ρ₀ hAux0 tup0 hBk0 hctLen hRec hP6

private theorem fsMultiFsRecvC_laFalse_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ} {pqB addrB : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka))) (hBAcc : B0 ≤ maxAccCap)
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .rs) .nat))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (ctE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt cRecTy)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM
      let ctVal := (compilePureAuxExpr MP ctE).eval ρM
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP recE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
      ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      ctVal.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (hdrVal, ctVal) ∧
      (∀ r, (compilePureAuxExpr MP recE).eval ρM = some r → FsRecOK ℓ q n Pt r)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (fsMultiFsRecvC L B0 false Δcka hE ctxE pE tE vE hdrE ctE recE)
      (fun ρ yr =>
        let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
        let v0 := (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ)
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
            (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps)
      (max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij))) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let ρM₀ := evalEnvMap envMap ρ₀
  let tup0 : (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt))).denote :=
    ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP ctxE).eval ρM₀,
      (compilePureAuxExpr MP tE).eval ρM₀,
      (compilePureAuxExpr MP vE).eval ρM₀,
      (compilePureAuxExpr MP hdrE).eval ρM₀,
      (compilePureAuxExpr MP ctE).eval ρM₀,
      (compilePureAuxExpr MP recE).eval ρM₀)
  obtain ⟨fh, fctx, _, ft, fv, fhdr, fct, frec, hInv0, hGs0, hvInl, hctLen, hct60, hLR, hRec⟩ := hPre ρ₀ hp₀ hρ₀
  exact (by
    dsimp only [fsMultiFsRecvC, Bool.false_eq_true, ↓reduceIte, fsMultiHsGetBookAt, fsMultiHsSetBookAt,
      fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin]
    refine SubstSrcOK.le_work
      (B := 0 + max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        ((cntPre * 375000000 + max (max (qB .cs + max 0 0) 0) 0) +
          max 0 ((cntPre * 375000000 + max (qB .dl) (qB .ij)) +
            max 0 (max 0 (max (cntPre * 375000000) (cntPre * 375000000))))))
      (by
        simp only [Nat.max_zero, Nat.zero_max, Nat.zero_add, Nat.add_zero, Nat.max_self]
        apply max_le_max le_rfl
        generalize max (qB .dl) (qB .ij) = qdlij
        omega) ?_
    refine bind_fs
      (Qa := fun _ tup =>
        tup.1 = ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP ctxE).eval ρM₀,
          (compilePureAuxExpr MP tE).eval ρM₀,
          (compilePureAuxExpr MP vE).eval ρM₀,
          (compilePureAuxExpr MP hdrE).eval ρM₀,
          (compilePureAuxExpr MP ctE).eval ρM₀,
          (compilePureAuxExpr MP recE).eval ρM₀) ∧
        tup.2 = rExpr.eval ρ₀)
      (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, htNo, hvNo, hhdrNo, hctNo, hrecNo])
        (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, ft, fv, fhdr, fct, frec⟩)
        (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩))
      ?_
    refine caseSum_noOp_fs_cka (isWireOnly_liftEnvFst hwEnv)
      (.fst (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial) ?_ ?_
    · refine (fsRecvInl_substSrcOK (qep' := qep') (HPrefix1 := HPrefix1)
        (Γ := .base .rs :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ) hOps hBAcc hCnt hu2 hRMono
        (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
        .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
        (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
        (.fst .v1) (.fst .v2)
        (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl rfl rfl
        (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]) (fun _ _ => rfl)
        (by
          fs_prep
          rintro ρ2 ⟨⟨hEq, _⟩, _⟩
          rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ
          fs_unlift; exact hAux ρ₀ hp₀)
        (by
          fs_prep
          rintro ρ2 ⟨⟨hEq, htupEq, hrEq⟩, hInl⟩ _
          rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ; subst hrEq
          (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl); (repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst])
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero,
            Env.get_cons_succ] at hInl ⊢
          rw [htupEq] at hInl ⊢
          obtain ⟨hr1, hr2⟩ := hvInl rs hInl
          exact ⟨trivial, trivial, trivial, trivial, hr1, hr2, hctLen, hct60, hInv0⟩)).conseq
        (fun _ h => h)
        (by
          fs_prep
          rintro ρ2 yr ⟨⟨hEq, htupEq, _⟩, hInl⟩ ⟨hInv2, hOut⟩
          rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ
          (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl); (repeat first | rw [evalEnvMap_liftEnv1] at hOut | rw [evalEnvMap_liftEnvFst] at hOut)
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero,
            Env.get_cons_succ] at hInl hOut
          rw [congrArg (fun x => x.2.2.2.1) htupEq] at hInl
          refine ⟨hInv2, fun v' idx mOut hSome => ?_⟩
          obtain ⟨c1, c2, c3, c4, c5⟩ := hOut v' idx mOut hSome
          dsimp only [MP, ρM₀] at hInl
          exact ⟨c1, c2, c3, c4, by rw [hInl]; rcases v' with _ | _ <;> exact c5⟩)
        le_rfl
    · refine bind_fs
        (Qa := fun _ okh =>
          FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh.1.2 okh.2)
        (fsRecvOkGate_substSrcOK (qep' := qep') hc hOps hw64 hℓ hL hsIdxFit hEpDelta hu2 hRMono
          envMap rExpr hwEnv ρ₀ (hAux ρ₀ hp₀) tup0 hInv0 hGs0 hctLen
          (exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fv)
          (by
            intro sIdx' tup r0 ρ ⟨⟨hEq, htupEq, hrEq⟩, hInr⟩
            dsimp only [fsMultiPureAuxBundle, envTl_cons, envHd_cons] at hEq htupEq hrEq hInr
            subst hEq
            rw [evalEnvMap_liftEnvFst] at hInr
            dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval,
              Env.get_cons_zero] at hInr
            rw [congrArg (fun x => x.2.2.2.1) htupEq] at hInr
            dsimp only at hInr
            exact ⟨rfl, htupEq, hrEq, hInr⟩))
        ?_
      let env3 := liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .bool (mHsTyAt ℓ Pt)))
        (rStTy := routerStTy ℓ Pt)
        (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
          (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt)))
            (rStTy := routerStTy ℓ Pt) envMap))
      have hw3 : ∀ ⦃u⦄ v, isWireOnly (env3 (u := u) v) = true :=
        isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))
      refine SubstSrcOK.ite_noOp_fs hw3 (.not (.fst .v0)) rfl (fun _ _ _ => trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs hw3 rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩)
          (by
            fs_prep
            rintro ρ3 ⟨⟨_, hInv1⟩, _⟩ _
            rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _⟩
            fs_dunlift
            exact ⟨fsHookStepInv_hr12 hCnt (Nat.add_le_add_left (by decide : 1 ≤ 2) u0) hu2 hRMono _ _ hInv1,
              fun _ _ _ h => nomatch h⟩)
      · refine bind_fs
          (Qa := fun _ qres =>
            RInv (u0 + 2) qres.2 ∧
            ValFitsW w (aEnc ℓ Pt) (.opt (.sum .unit (.prod .nat (.opt (.prod lpubT PlainT))))) qres.1 ∧
            ∀ idx mo, qres.1 = some (.inr (idx, mo)) →
              idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
          (fsRecvIjDlQuery_substSrcOK (qep' := qep')
            (Γ := .prod .bool (mHsTyAt ℓ Pt) :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
            hc hAns hOps hw64 hℓ hL hsIdxFit huAcc hCapAcc hAcc192 hu2
            env3 (.snd (.var .zero))
            (.fst .v2) .v1
            (.fst (.snd (.snd (.snd (.snd .v2)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
            .v2
            (.fst (.snd (.snd (.snd (.snd .v3)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))
            hw3
            rfl rfl rfl rfl rfl rfl rfl rfl
            (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW])
            (fun _ _ _ => by dsimp only [Expr.v3, compilePureAuxExpr, exprFitsW])
            (fun _ _ _ => by dsimp only [Expr.v3, compilePureAuxExpr, exprFitsW])
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (by
              fs_prep
              rintro ρ3 ⟨⟨⟨⟨hEq, _⟩, _⟩, _⟩, _⟩
              rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact hAux ρ₀ hp₀)
            hLR hctLen
            (by
              fs_prep
              rintro ρ3 ⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, hInv1⟩, _⟩ hρ3
              rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hInv1.2.2.2⟩
              · dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v1, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v1, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1]
                exact hρ3.2.1
              · dsimp only [Expr.v2, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                dsimp only [Env.get_cons_succ, Env.get_cons_zero]
                exact (congrArg (fun x => FsBookStrongTblOK ℓ cntPre Pt x.1.2.2.2.1) htupEq).mpr hInv0.2.2.1
              · dsimp only [Expr.v2, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                dsimp only [Env.get_cons_succ, Env.get_cons_zero]
                exact congrArg (fun x => x.2.2.2.2.1) htupEq
              · dsimp only [Expr.v2, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                dsimp only [Env.get_cons_succ, Env.get_cons_zero]
                exact congrArg (fun x => x.2.2.2.2.2.1) htupEq))
          ?_
        let env4 := liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy)
          (rStTy := routerStTy ℓ Pt) env3
        have hw4 : ∀ ⦃u⦄ v, isWireOnly (env4 (u := u) v) = true := isWireOnly_liftEnvFst hw3
        refine caseOpt_noOp_fs_cka hw4 .v0 rfl (fun _ _ _ => trivial) ?_ ?_
        · exact SubstSrcOK.ret_noOp_fs hw4 rfl _ rfl
            (fun _ _ _ => ⟨trivial, trivial⟩)
            (by
              fs_prep
              rintro ρ4 ⟨⟨⟨⟨_, hInv1⟩, _⟩, hR2, _, _⟩, _⟩ _
              rcases ρ4 with _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _⟩⟩
              fs_dunlift
              exact ⟨⟨hInv1.1, hInv1.2.1, fsBookStrongTblOK_mono hCnt hInv1.2.2.1, hR2⟩, fun _ _ _ h => nomatch h⟩)
        · let env5 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy) env4
          have hw5 : ∀ ⦃u⦄ v, isWireOnly (env5 (u := u) v) = true := isWireOnly_liftEnv1 hw4
          refine caseSum_noOp_fs_cka hw5 .v0 rfl (fun _ _ _ => trivial) ?_ ?_
          · let env6l := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .unit) env5
            have hw6l : ∀ ⦃u⦄ v, isWireOnly (env6l (u := u) v) = true := isWireOnly_liftEnv1 hw5
            exact SubstSrcOK.ret_noOp_fs hw6l rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
              (by
                fs_prep
                rintro ρ6 ⟨⟨⟨⟨⟨_, hInv1⟩, hNotOk⟩, hR2, _, _⟩, hSomeQ⟩, hInlQ⟩ hρ6
                clear hNotOk hSomeQ hInlQ hρ6
                rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _⟩⟩⟩⟩
                fs_dunlift
                exact ⟨⟨hInv1.1, hInv1.2.1, fsBookStrongTblOK_mono hCnt hInv1.2.2.1, hR2⟩,
                  fun _ _ _ h => nomatch h⟩)
          · refine (laFalseAccept_substSrcOK (stage := stage) (la := la) (sIdx := sIdx) (qep' := qep') (qR := qR)
              (maxAccCap := maxAccCap) (cntPost := cntPost) (u0 := u0) (RInv := RInv) (HPrefix1 := HPrefix1)
              hOps hw64 hℓ hL hCntLtL hCnt envMap hwEnv ρ₀
              (hAux ρ₀ hp₀) tup0 hInv0.2.2.1 hctLen hRec ?_).conseq
              (fun _ h => h)
              (fun _ _ _ ⟨hInv2, hOut⟩ => ⟨hInv2, fun v' idx mOut hSome => by
                obtain ⟨c1, c2, c3, hNotInl⟩ := hOut v' idx mOut hSome
                exact ⟨c1, c2, c3, fun x hx => (hNotInl x hx).elim, by
                     rcases v' with x | _
                     · exact (hNotInl x rfl).elim
                     · exact Nat.zero_le _⟩⟩)
              le_rfl
            intro msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ
              ⟨⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, hInv1⟩, _⟩, hR2, _, hQPost⟩, hSomeQ⟩, hInrQ⟩
            dsimp only [fsMultiPureAuxBundle, envTl_cons, envHd_cons] at hEq htupEq hInv1 hR2 hQPost hSomeQ hInrQ
            subst hEq
            (repeat first | rw [evalEnvMap_liftEnv1] at hInrQ | rw [evalEnvMap_liftEnvFst] at hInrQ)
            dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval,
              Env.get_cons_zero] at hInrQ
            (repeat first | rw [evalEnvMap_liftEnv1] at hSomeQ | rw [evalEnvMap_liftEnvFst] at hSomeQ)
            dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval,
              Env.get_cons_zero] at hSomeQ
            have hIdxMo := hQPost msgIdx mo' (hSomeQ.trans (congrArg some hInrQ))
            exact ⟨rfl, htupEq, hInv1, hR2, hIdxMo.1, hIdxMo.2.1, hIdxMo.2.2⟩)

private theorem laTrueBlocked_sessOK
    {n q : ℕ} {B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre pqB addrB : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hEpDelta : Fits w (epCap + (2 + Δcka)))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P₀2 : Env (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (.nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) → Prop}
    (hP₀2 : ∀ ρM, P₀2 ρM → ρM.get (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (.nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) = (idOf .A, idOf .B) ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ .zero)).1.2.2.2.1 ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        (ρM.get (.succ .zero)).2.1 ∧
      (ρM.get (.succ .zero)).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n) :
    SessOK w (aEnc ℓ Pt) Ans Wd P₀2
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (.caseOpt
            (fsTransFindE L (.snd (.snd (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v1))))) .v0)
                (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
              (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
            (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1)))))
              (.not (.fst (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v1))))) .v0)
                (.pair (.bool false) (.pair (.nat 0) .nil)) .v0))))
            (.bool false))))
      (fun _ _ => True) (cntPre * 375000000) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  have hΔ : Fits w (2 + Δcka) := fits_mono (by omega) hEpDelta
  have hMatch2 := matched_sessOK (P₀ := P₀2) hw64 hℓ hL hOps (.fst .v1) .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
    (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) rfl rfl rfl rfl (fun ρM h => (hP₀2 ρM h).1)
    (fun ρM h => ⟨trivial, trivial, trivial, trivial, (hP₀2 ρM h).2.1, (hP₀2 ρM h).2.2.2⟩)
  have hNoneB := (sessOK_of_noOp_fs (w := w) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (Ans := Ans) (Wd := Wd) (B0 := B0)
    (P₀ := fun ρM => P₀2 ρM ∧ True)
    (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1)))))
      (.not (.fst (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v1))))) .v0)
        (.pair (.bool false) (.pair (.nat 0) .nil)) .v0))))
    rfl
    (fun ρM ⟨hp, _⟩ => by
      refine ⟨exprFitsW_healedByE (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) trivial trivial ?_, ?_⟩
      · intro x hx
        exact ⟨hΔ, fits_mono (Nat.add_le_add_right ((hP₀2 ρM hp).2.2.1.tL_le x hx) (2 + Δcka)) hEpDelta⟩
      · exact exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  exact (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0)
    hMatch2 (fun _ _ _ _ => trivial) hNoneB
    ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le

private theorem laTrueInjCond_sessOK {n : ℕ} {B0 L cntPre pqB addrB : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P₀5 : Env (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) → Prop}
    (hP₀5 : ∀ ρM, P₀5 ρM → ρM.get (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) =
        (idOf .A, idOf .B) ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.2.2.1 ∧
      (ρM.get (.succ (.succ (.succ (.succ .zero))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n) :
    SessOK w (aEnc ℓ Pt) Ans Wd P₀5
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (.caseOpt
            (fsTransFindE L (.snd (.snd (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v4))))) .v3)
                (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
              (.pair (.fst (.snd (.snd (.snd (.snd .v4))))) (.fst (.snd (.snd (.snd (.snd (.snd .v4))))))))
            (.and (.not (.fst (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v4))))) .v3)
                (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
              (.lt (.fst (.snd (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v4))))) .v3)
                  (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
                (.fst .v0)))
            (.bool false))))
      (fun _ _ => True) (cntPre * 375000000) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hMatch5 := matched_sessOK (P₀ := P₀5) hw64 hℓ hL hOps (.fst .v4) .v3 (.fst (.snd (.snd (.snd (.snd .v4)))))
    (.fst (.snd (.snd (.snd (.snd (.snd .v4)))))) rfl rfl rfl rfl (fun ρM h => (hP₀5 ρM h).1)
    (fun ρM h => ⟨trivial, trivial, trivial, trivial, (hP₀5 ρM h).2.1, (hP₀5 ρM h).2.2⟩)
  have hBk4Fit : ∀ ρM, P₀5 ρM → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP
          (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v4))))) .v3)
            (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)) ρM := fun _ _ =>
    exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _
  have hNoneArm := (sessOK_of_noOp_fs (w := w) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (Ans := Ans) (Wd := Wd) (B0 := B0)
    (P₀ := fun ρM => P₀5 ρM ∧ True)
    (.and (.not (.fst (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v4))))) .v3)
        (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
      (.lt (.fst (.snd (Expr.caseOpt (.tget (.fst (.snd (.snd (.snd (.fst .v4))))) .v3)
          (.pair (.bool false) (.pair (.nat 0) .nil)) .v0)))
        (.fst .v0)))
    (by simp [noOpExpr, Expr.v0, Expr.v3, Expr.v4])
    (fun ρM ⟨hp, _⟩ => ⟨hBk4Fit ρM hp, hBk4Fit ρM hp, trivial⟩)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  exact (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0)
    hMatch5 (fun _ _ _ _ => trivial) hNoneArm
    ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le

private abbrev fsRecvOutExpr5 (B0 : ℕ) {Γ : List (Ty (prngSigAt ℓ Pt))} :
    Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
      (.opt fsRecvOutOptTy) :=
  .caseOpt (.snd .v0)
    (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v4)))))) .none
      (.some (.some (.pair (.inr .v4) (.pair (.fst .v1) (cRecMsg .v0))))))
    (.some (.some (.pair (.inr .v4) (.pair (.fst .v1) .v0))))

private abbrev fsRecvCAcc5 (B0 L : ℕ) {Γ : List (Ty (prngSigAt ℓ Pt))} :
    Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
      (.prod (.opt fsRecvOutOptTy) (mHsTyAt ℓ Pt)) :=
  .caseOpt (fsRecvOutExpr5 (idOf := idOf) B0)
    (.ret (.pair .none (mkH4Expr B0 L (.fst .v4) (.fst .v4) .v3 (.fst .v0) (.fst (.snd (.snd (.snd (.snd .v4)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v4)))))))))
    (.ret (.pair (.some .v0) (mkH4Expr B0 L (.fst .v5) (.fst .v5) .v4 (.fst .v1)
      (.fst (.snd (.snd (.snd (.snd .v5)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))))))

private theorem laTrueAccept_substSrcOK {n q : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre cntPost u0 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get
      (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (tup0 : (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt))).denote)
    {r0_unused : (routerStTy ℓ Pt).denote}
    (hInv0 : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 tup0.1 r0_unused)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hRec : ∀ r, tup0.2.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r)
    {P5 : Env (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy ::
      mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (routerStTy ℓ Pt) ::
      mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt)))
        (routerStTy ℓ Pt) :: Δ) → Prop}
    (hP5 : ∀ msgIdx mo' resSum qres1 r2 sIdx' tup r0 ρ, P5 (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2)
        (.cons sIdx' (.cons (tup, r0) ρ))))) →
      ρ = ρ₀ ∧ tup = tup0 ∧
      RInv (u0 + 2) r2 ∧ msgIdx ≤ maxAccCap ∧ msgIdx < 2 ^ 192 ∧
      (∀ m, mo' = some m → FsRecvMsgOK ℓ n Pt m)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy)
        (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy)
          (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
            (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
              (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt)
                (fsRecvTupTy (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap)))))
      (exprWk1 (exprWk1 (.snd (.var .zero)))) P5
      (fsRecvCAcc5 (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) B0 L)
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' ≠ .inl x))
      (max (cntPre * 375000000) (cntPre * 375000000)) := by
  let env5 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy)
    (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy)
      (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
        (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
          (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt)
            (fsRecvTupTy (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap))))
  have hw5 : ∀ ⦃u⦄ v, isWireOnly (env5 (u := u) v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))))
  let env6' := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvOutOptTy) env5
  have hw6' : ∀ ⦃u⦄ v, isWireOnly (env6' (u := u) v) = true := isWireOnly_liftEnv1 hw5
  let outExpr5 := fsRecvOutExpr5 (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (Γ := Γ) B0
  refine caseOpt_noOp_fs_cka hw5 outExpr5 (by simp [outExpr5, cRecMsg, noOpExpr, Expr.v0, Expr.v1, Expr.v4])
    (fun ρ5 _ _ => by
      dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, outExpr5, fsRecvOutExpr5, cRecMsg, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1,
        Expr.v4, Expr.eval]
      refine ⟨trivial, ?_⟩
      split
      · refine ⟨trivial, ?_⟩
        split
        · exact trivial
        · exact ⟨trivial, trivial, trivial⟩
      · exact ⟨trivial, trivial, trivial⟩)
    ?_ ?_
  · let P₀5 : Env (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
      ρM.get (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) = (idOf .A, idOf .B) ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.2.2.1 ∧
      Fits w (ρM.get (.succ (.succ (.succ .zero)))) ∧
      ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt))
        (ρM.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
      HPrefix1 ((ρM.get (.succ (.succ (.succ (.succ .zero))))).1.1,
        (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.1,
        (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.2.1) ∧
      (ρM.get (.succ (.succ (.succ (.succ .zero))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
    have hH4 := filterSetBk_sessOK (P₀ := P₀5) (HPrefix1 := HPrefix1) hw64 hℓ hL hCntLtL hCnt hOps
      (.fst .v4) (.fst .v4) .v3 (.fst .v0)
      (.fst (.snd (.snd (.snd (.snd .v4)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v4))))))
      rfl rfl rfl rfl rfl rfl
      (fun _ h => h.1)
      (fun _ h => ⟨trivial, trivial, trivial, trivial, trivial, trivial,
        h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩)
    have hFull := (liftReE_pair
      (liftReE_none (t := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvOutOptTy) P₀5)
      hH4).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    exact SubstSrcOK.ret_fsPure hw5
      rfl hFull
      (by
        fs_prep
        rintro ρ5 ⟨hp5, hNoneOut⟩ hρ5
        clear hNoneOut
        rcases ρ5 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
        obtain ⟨rfl, rfl, _, _, _, _⟩ := hP5 _ _ _ _ _ _ _ _ _ hp5
        refine ⟨?_, ?_, hρ5.2.2.2.1, ?_, ?_, ?_⟩
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          exact hAux0
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
          exact hInv0.2.2.1
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
          exact hInv0.1
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
          exact hInv0.2.1
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
          exact hctLen)
      (by
        fs_prep
        rintro ρ5 yr ⟨hp5, hNoneOut⟩ _ ⟨hNoneEq, hh4Vf, hPref4, hBk4⟩
        clear hNoneOut
        rcases ρ5 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
        obtain ⟨_, _, hR2, _, _, _⟩ := hP5 _ _ _ _ _ _ _ _ _ hp5
        dsimp only [exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero]
        exact ⟨⟨hh4Vf, hPref4, hBk4, hR2⟩, fun _ _ _ hYr => by rw [hNoneEq] at hYr; cases hYr⟩)
  · let P₀6' : Env (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (fsRecvOutOptTy :: fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
      ρM.get (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (fsRecvOutOptTy :: fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) = (idOf .A, idOf .B) ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.2.2.1 ∧
      Fits w (ρM.get (.succ (.succ (.succ (.succ .zero))))) ∧
      ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt))
        (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1 ∧
      HPrefix1 ((ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.1,
        (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.1,
        (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.2.1) ∧
      (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
    have hH4 := filterSetBk_sessOK (P₀ := P₀6') (HPrefix1 := HPrefix1) hw64 hℓ hL hCntLtL hCnt hOps
      (.fst .v5) (.fst .v5) .v4 (.fst .v1)
      (.fst (.snd (.snd (.snd (.snd .v5)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))
      rfl rfl rfl rfl rfl rfl
      (fun _ h => h.1)
      (fun _ h => ⟨trivial, trivial, trivial, trivial, trivial, trivial,
        h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩)
    have hSome0 := sessOK_of_noOp_fs (w := w) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf)
      (Ans := Ans) (Wd := Wd) (B0 := B0) (P₀ := P₀6') (t := .opt fsRecvOutOptTy)
      (.some .v0) rfl (fun _ _ => trivial)
    have hFull := (liftReE_pair hSome0 hH4).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    exact SubstSrcOK.ret_fsPure hw6'
      rfl hFull
      (by
        fs_prep
        rintro ρ6 ⟨hp5, hOutSome⟩ hρ6
        clear hOutSome
        rcases ρ6 with _ | ⟨vOut, _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
        dsimp only [envTl_cons] at hp5
        obtain ⟨rfl, rfl, _, _, _, _⟩ := hP5 _ _ _ _ _ _ _ _ _ hp5
        refine ⟨?_, ?_, hρ6.2.2.2.2.1, ?_, ?_, ?_⟩
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          exact hAux0
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
          exact hInv0.2.2.1
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
          exact hInv0.1
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
          exact hInv0.2.1
        · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
          exact hctLen)
      (by
        fs_prep
        rintro ρ6 yr ⟨hp5, hOutSome⟩ _ ⟨hSomeV, hh4Vf, hPref4, hBk4⟩
        rcases ρ6 with _ | ⟨vOut, _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
        dsimp only [envTl_cons, envHd_cons] at hp5 hOutSome
        obtain ⟨rfl, rfl, hR2, hIdxAcc, hIdx192, hMoOK⟩ := hP5 _ _ _ _ _ _ _ _ _ hp5
        (repeat first | rw [evalEnvMap_liftEnv1] at hSomeV | rw [evalEnvMap_liftEnvFst] at hSomeV)
        dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hSomeV
        (repeat first | rw [evalEnvMap_liftEnv1] at hOutSome | rw [evalEnvMap_liftEnvFst] at hOutSome)
        dsimp only [mapVarAux, exprWk1, Expr.renameM, outExpr5, fsRecvOutExpr5, cRecMsg, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v4,
          Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hOutSome
        dsimp only [exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero]
        refine ⟨⟨hh4Vf, hPref4, hBk4, hR2⟩, fun v' idx mOut hYr => ?_⟩
        have hYr' : some vOut = some (some (v', idx, mOut)) := hSomeV.symm.trans hYr
        rw [← hOutSome] at hYr'
        cases hmo : mo' with
        | none =>
          rw [hmo] at hYr'
          cases hrec : tup.2.2.2.2.2.2 with
          | none => rw [hrec] at hYr'; cases hYr'
          | some r =>
            rw [hrec] at hYr'
            have hInj := Option.some.inj (Option.some.inj hYr')
            have hvEq : v' = .inr sIdx' := (congrArg Prod.fst hInj).symm
            have hidxEq : idx = msgIdx := (congrArg (fun p => p.2.1) hInj).symm
            have hmEq : mOut = r.2.1 := (congrArg (fun p => p.2.2) hInj).symm
            exact ⟨hidxEq ▸ hIdxAcc, hidxEq ▸ hIdx192, hmEq ▸ fsRecvMsgOK_of_send (hRec r hrec).1,
              fun _ hx => nomatch hvEq.symm.trans hx⟩
        | some m =>
          rw [hmo] at hYr'
          have hInj := Option.some.inj (Option.some.inj hYr')
          have hvEq : v' = .inr sIdx' := (congrArg Prod.fst hInj).symm
          have hidxEq : idx = msgIdx := (congrArg (fun p => p.2.1) hInj).symm
          have hmEq : mOut = m := (congrArg (fun p => p.2.2) hInj).symm
          exact ⟨hidxEq ▸ hIdxAcc, hidxEq ▸ hIdx192, hmEq ▸ hMoOK m hmo, fun _ hx => nomatch hvEq.symm.trans hx⟩)

private theorem fsMultiFsRecvC_laTrue_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ} {pqB addrB : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka))) (hBAcc : B0 ≤ maxAccCap)
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .rs) .nat))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (ctE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt cRecTy)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM
      let ctVal := (compilePureAuxExpr MP ctE).eval ρM
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP recE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
      ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      ctVal.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (hdrVal, ctVal) ∧
      (∀ r, (compilePureAuxExpr MP recE).eval ρM = some r → FsRecOK ℓ q n Pt r)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (fsMultiFsRecvC L B0 true Δcka hE ctxE pE tE vE hdrE ctE recE)
      (fun ρ yr =>
        let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
        let v0 := (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ)
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
            (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps)
      (max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij))) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let ρM₀ := evalEnvMap envMap ρ₀
  let tup0 : (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt))).denote :=
    ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP ctxE).eval ρM₀,
      (compilePureAuxExpr MP tE).eval ρM₀,
      (compilePureAuxExpr MP vE).eval ρM₀,
      (compilePureAuxExpr MP hdrE).eval ρM₀,
      (compilePureAuxExpr MP ctE).eval ρM₀,
      (compilePureAuxExpr MP recE).eval ρM₀)
  obtain ⟨fh, fctx, _, ft, fv, fhdr, fct, frec, hInv0, hGs0, hvInl, hctLen, hct60, hLR, hRec⟩ := hPre ρ₀ hp₀ hρ₀
  exact (by
    dsimp only [fsMultiFsRecvC, ↓reduceIte, fsMultiHsGetBookAt, fsMultiHsSetBookAt, fsMultiHsSetLfWin,
      fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin]
    refine SubstSrcOK.le_work
      (B := 0 + max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        (cntPre * 375000000 + max 0 ((cntPre * 375000000 + max (qB .dl) (qB .ij)) +
          max 0 (max 0 (cntPre * 375000000 + max 0 (max (cntPre * 375000000) (cntPre * 375000000)))))))
      (by
        simp only [Nat.zero_max, Nat.zero_add, Nat.max_self]
        apply max_le_max le_rfl
        generalize max (qB .dl) (qB .ij) = qdlij
        omega) ?_
    refine bind_fs
      (Qa := fun _ tup =>
        tup.1 = ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP ctxE).eval ρM₀,
          (compilePureAuxExpr MP tE).eval ρM₀,
          (compilePureAuxExpr MP vE).eval ρM₀,
          (compilePureAuxExpr MP hdrE).eval ρM₀,
          (compilePureAuxExpr MP ctE).eval ρM₀,
          (compilePureAuxExpr MP recE).eval ρM₀) ∧
        tup.2 = rExpr.eval ρ₀)
      (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, htNo, hvNo, hhdrNo, hctNo, hrecNo])
        (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, ft, fv, fhdr, fct, frec⟩)
        (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩))
      ?_
    refine caseSum_noOp_fs_cka (isWireOnly_liftEnvFst hwEnv)
      (.fst (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial) ?_ ?_
    · refine (fsRecvInl_substSrcOK (qep' := qep') (HPrefix1 := HPrefix1)
        (Γ := .base .rs :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ) hOps hBAcc hCnt hu2 hRMono
        (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
        .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
        (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
        (.fst .v1) (.fst .v2)
        (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl rfl rfl
        (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]) (fun _ _ => rfl)
        (by
          fs_prep
          rintro ρ2 ⟨⟨hEq, _⟩, _⟩
          rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ
          fs_unlift; exact hAux ρ₀ hp₀)
        (by
          fs_prep
          rintro ρ2 ⟨⟨hEq, htupEq, hrEq⟩, hInl⟩ _
          rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ; subst hrEq
          (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl); (repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst])
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero,
            Env.get_cons_succ] at hInl ⊢
          rw [htupEq] at hInl ⊢
          obtain ⟨hr1, hr2⟩ := hvInl rs hInl
          exact ⟨trivial, trivial, trivial, trivial, hr1, hr2, hctLen, hct60, hInv0⟩)).conseq
        (fun _ h => h)
        (by
          fs_prep
          rintro ρ2 yr ⟨⟨hEq, htupEq, _⟩, hInl⟩ ⟨hInv2, hOut⟩
          rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ
          (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl); (repeat first | rw [evalEnvMap_liftEnv1] at hOut | rw [evalEnvMap_liftEnvFst] at hOut)
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero,
            Env.get_cons_succ] at hInl hOut
          rw [congrArg (fun x => x.2.2.2.1) htupEq] at hInl
          refine ⟨hInv2, fun v' idx mOut hSome => ?_⟩
          obtain ⟨c1, c2, c3, c4, c5⟩ := hOut v' idx mOut hSome
          dsimp only [MP, ρM₀] at hInl
          exact ⟨c1, c2, c3, c4, by rw [hInl]; rcases v' with _ | _ <;> exact c5⟩)
        le_rfl
    · -- `if blocked then return (none, h0) else ...`
      let P₀2 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) = (idOf .A, idOf .B) ∧
        FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ .zero)).1.2.2.2.1 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
          (ρM.get (.succ .zero)).2.1 ∧
        (ρM.get (.succ .zero)).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
      have hBlockedSess := laTrueBlocked_sessOK (P₀2 := P₀2) hOps hw64 hℓ hL hEpDelta (fun _ h => h)
      refine SubstSrcOK.ite_fsPure (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) hBlockedSess
        (by
          fs_prep
          rintro ρ2 ⟨⟨hEq, htupEq, _⟩, _⟩ _
          rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ
          refine ⟨?_, ?_, ?_, ?_⟩
          · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]; exact hAux ρ₀ hp₀
          · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
            dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
            exact (congrArg (fun x => FsBookStrongTblOK ℓ cntPre Pt x.1.2.2.2.1) htupEq).mpr hInv0.2.2.1
          · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
            dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
            exact (congrArg (fun x => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) x.2.1) htupEq).mpr hGs0
          · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
            dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
            exact (congrArg (fun x => x.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n) htupEq).mpr hctLen)
        ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩)
          (by
            fs_prep
            rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _
            rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
            try dsimp only [envTl_cons, envHd_cons] at *
            subst ρ; subst hrEq
            fs_unlift
            dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.eval]; rw [congrArg Prod.fst htupEq]
            exact ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ hInv0, fun _ _ _ h => nomatch h⟩)
      · refine bind_fs
          (Qa := fun _ qres =>
            RInv (u0 + 2) qres.2 ∧
            ValFitsW w (aEnc ℓ Pt) (.opt (.sum .unit (.prod .nat (.opt (.prod lpubT PlainT))))) qres.1 ∧
            ∀ idx mo, qres.1 = some (.inr (idx, mo)) →
              idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
          ((fsRecvIjDlQuery_substSrcOK (qep' := qep')
            (Γ := .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ) hc hAns hOps hw64 hℓ hL hsIdxFit huAcc hCapAcc hAcc192
            (by omega : u0 + 1 ≤ uMax)
            (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
            (.fst .v1) .v0
            (.fst (.snd (.snd (.snd (.snd .v1)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
            .v1
            (.fst (.snd (.snd (.snd (.snd .v2)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
            (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))
            rfl rfl rfl rfl rfl rfl rfl rfl
            (fun _ _ _ => by dsimp only [Expr.v1, compilePureAuxExpr, exprFitsW])
            (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW])
            (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW])
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (by
              fs_prep
              rintro ρ2 ⟨⟨⟨hEq, _⟩, _⟩, _⟩
              rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact hAux ρ₀ hp₀)
            hLR hctLen
            (by
              fs_prep
              rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ hρ2
              rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ; subst hrEq
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hInv0.2.2.2⟩
              · dsimp only [Expr.v1, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v0, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v1, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v1, compilePureAuxExpr, exprFitsW]
              · dsimp only [Expr.v0, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnv1]
                exact hρ2.1
              · dsimp only [Expr.v1, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                dsimp only [Env.get_cons_succ, Env.get_cons_zero]
                exact (congrArg (fun x => FsBookStrongTblOK ℓ cntPre Pt x.1.2.2.2.1) htupEq).mpr hInv0.2.2.1
              · dsimp only [Expr.v1, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                dsimp only [Env.get_cons_succ, Env.get_cons_zero]
                exact congrArg (fun x => x.2.2.2.2.1) htupEq
              · dsimp only [Expr.v1, compilePureAuxExpr, Expr.eval, mapVarAux]
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                dsimp only [Env.get_cons_succ, Env.get_cons_zero]
                exact congrArg (fun x => x.2.2.2.2.2.1) htupEq)).conseq
            (fun _ h => h)
            (fun _ _ _ ⟨hri, hvf, hout⟩ =>
              And.intro (hRMono (by omega) hu2 hri) (And.intro hvf hout))
            le_rfl)
          ?_
        refine caseOpt_noOp_fs_cka (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
          .v0 rfl (fun _ _ _ => trivial) ?_ ?_
        · exact SubstSrcOK.ret_noOp_fs
            (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl
            (fun _ _ _ => ⟨trivial, trivial⟩)
            (by
              fs_prep
              rintro ρ3 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR2, _, _⟩, _⟩ _
              rcases ρ3 with _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              fs_unlift
              dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v2, Expr.eval]; rw [congrArg Prod.fst htupEq]
              exact ⟨⟨hInv0.1, hInv0.2.1, fsBookStrongTblOK_mono hCnt hInv0.2.2.1, hR2⟩, fun _ _ _ h => nomatch h⟩)
        · refine caseSum_noOp_fs_cka
            (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))))
            .v0 rfl (fun _ _ _ => trivial) ?_ ?_
          · exact SubstSrcOK.ret_noOp_fs
              (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst
                (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))))) rfl _ rfl
              (fun _ _ _ => ⟨trivial, trivial⟩)
              (by
                fs_prep
                rintro ρ5 ⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR2, _, _⟩, _⟩, _⟩ _
                rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
                try dsimp only [envTl_cons, envHd_cons] at *
                subst ρ
                fs_unlift
                dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v4, Expr.eval]; rw [congrArg Prod.fst htupEq]
                exact ⟨⟨hInv0.1, hInv0.2.1, fsBookStrongTblOK_mono hCnt hInv0.2.2.1, hR2⟩,
                  fun _ _ _ h => nomatch h⟩)
          · let env5 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvIdxMoTy)
              (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvSumTy)
                (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
                  (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) .nat)
                    (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (fsRecvTupTy (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap))))
            have hw5 : ∀ ⦃u⦄ v, isWireOnly (env5 (u := u) v) = true :=
              isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst
                (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))))
            let P₀5 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
              ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) = (idOf .A, idOf .B) ∧
              FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.2.2.1 ∧
              Fits w (ρM.get (.succ (.succ (.succ .zero)))) ∧
              ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt))
                (ρM.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
              HPrefix1 ((ρM.get (.succ (.succ (.succ (.succ .zero))))).1.1,
                (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.1,
                (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.2.1) ∧
              (ρM.get (.succ (.succ (.succ (.succ .zero))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
            have hLaCond5 := laTrueInjCond_sessOK (P₀5 := P₀5) hOps hw64 hℓ hL
              (fun _ h => ⟨h.1, h.2.1, h.2.2.2.2.2⟩)
            refine SubstSrcOK.ite_fsPure hw5 hLaCond5
              (by
                fs_prep
                rintro ρ5 ⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, _, _, _⟩, _⟩, _⟩ hρ5
                rcases ρ5 with _ | ⟨idxMo, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
                try dsimp only [envTl_cons, envHd_cons] at *
                subst ρ
                refine ⟨?_, ?_, hρ5.2.2.2.1, ?_, ?_, ?_⟩
                · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
                  exact hAux ρ₀ hp₀
                · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
                  dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
                  exact (congrArg (fun x => FsBookStrongTblOK ℓ cntPre Pt x.1.2.2.2.1) htupEq).mpr hInv0.2.2.1
                · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
                  dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
                  exact (congrArg (fun x => ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)) x.1) htupEq).mpr hInv0.1
                · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
                  dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
                  exact (congrArg (fun x => HPrefix1 (x.1.1, x.1.2.1, x.1.2.2.1)) htupEq).mpr hInv0.2.1
                · repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
                  dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_succ, Env.get_cons_zero]
                  exact (congrArg (fun x => x.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n) htupEq).mpr hctLen)
              ?_ ?_
            · exact SubstSrcOK.ret_noOp_fs hw5 rfl _
                rfl
                (fun _ _ _ => exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
                (by
                  fs_prep
                  rintro ρ5 ⟨⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR2, _, _⟩, _⟩, _⟩, _⟩ _
                  rcases ρ5 with _ | ⟨idxMo, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
                  try dsimp only [envTl_cons, envHd_cons] at *
                  subst ρ
                  fs_unlift
                  dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v4, Expr.eval, Env.get_cons_succ,
                    Env.get_cons_zero]
                  rw [congrArg Prod.fst htupEq]
                  exact ⟨hsSetLfWin_stepInv HPrefix1 RInv
                    ⟨hInv0.1, hInv0.2.1, fsBookStrongTblOK_mono hCnt hInv0.2.2.1, hR2⟩,
                    fun _ _ _ h => nomatch h⟩)
            · refine (laTrueAccept_substSrcOK (stage := stage) (la := la) (sIdx := sIdx) (qep' := qep') (qR := qR)
                (maxAccCap := maxAccCap) (cntPost := cntPost) (u0 := u0) (RInv := RInv) (HPrefix1 := HPrefix1)
                hOps hw64 hℓ hL hCntLtL hCnt envMap hwEnv ρ₀
                (hAux ρ₀ hp₀) tup0 hInv0 hctLen hRec ?_).conseq
                (fun _ h => h)
                (fun _ _ _ ⟨hInv2, hOut⟩ => ⟨hInv2, fun v' idx mOut hSome => by
                  obtain ⟨c1, c2, c3, hNotInl⟩ := hOut v' idx mOut hSome
                  exact ⟨c1, c2, c3, fun x hx => (hNotInl x hx).elim, by
                       rcases v' with x | _
                       · exact (hNotInl x rfl).elim
                       · exact Nat.zero_le _⟩⟩)
                le_rfl
              intro msgIdx mo' resSum qres1 r2 sIdx' tup r0 ρ
                ⟨⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR2, _, hQPost⟩, hSomeQ⟩, hInrQ⟩, _⟩
              dsimp only [fsMultiPureAuxBundle, envTl_cons, envHd_cons] at hEq htupEq hR2 hQPost hSomeQ hInrQ
              subst hEq
              (repeat first | rw [evalEnvMap_liftEnv1] at hInrQ | rw [evalEnvMap_liftEnvFst] at hInrQ)
              dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval,
                Env.get_cons_zero] at hInrQ
              (repeat first | rw [evalEnvMap_liftEnv1] at hSomeQ | rw [evalEnvMap_liftEnvFst] at hSomeQ)
              dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval,
                Env.get_cons_zero] at hSomeQ
              have hIdxMo := hQPost msgIdx mo' (hSomeQ.trans (congrArg some hInrQ))
              exact ⟨rfl, htupEq, hR2, hIdxMo.1, hIdxMo.2.1, hIdxMo.2.2⟩)

/-- **`SubstSrcOK` for `fsMultiFsRecvC L B0 laAux Δcka`** (`#56`, `mHsTyAt`, both `laAux = true` and `laAux = false`). -/
theorem fsMultiFsRecvC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ} {pqB addrB : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka))) (hBAcc : B0 ≤ maxAccCap)
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (vE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .rs) .nat))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHdrT)
    (ctE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt cRecTy)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM
      let ctVal := (compilePureAuxExpr MP ctE).eval ρM
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP recE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
      ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      ctVal.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (hdrVal, ctVal) ∧
      (∀ r, (compilePureAuxExpr MP recE).eval ρM = some r → FsRecOK ℓ q n Pt r)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (fsMultiFsRecvC L B0 laAux Δcka hE ctxE pE tE vE hdrE ctE recE)
      (fun ρ yr =>
        let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
        let v0 := (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ)
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
            (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps)
      (max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij))) := by
  cases laAux
  · exact fsMultiFsRecvC_laFalse_substSrcOK hc hAns hOps hw64 hℓ hL hsIdxFit hEpDelta hBAcc huAcc
      hCapAcc hAcc192 hCntLtL hCnt hu2 hRMono envMap rExpr hE ctxE pE tE vE hdrE ctE recE hwEnv
      hrWire hhNo hctxNo htNo hvNo hhdrNo hctNo hrecNo hAux hPre
  · exact fsMultiFsRecvC_laTrue_substSrcOK hc hAns hOps hw64 hℓ hL hsIdxFit hEpDelta hBAcc huAcc
      hCapAcc hAcc192 hCntLtL hCnt hu2 hRMono envMap rExpr hE ctxE pE tE vE hdrE ctE recE hwEnv
      hrWire hhNo hctxNo htNo hvNo hhdrNo hctNo hrecNo hAux hPre

end RecvHooks

/-! ## §5. Polymorphic `reveal` Hook Certificates & `dummyFig8SmDFRed_dfPkgFs` -/

section RevealHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "ckaHdrT" => ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation "ckaHdrCtT" => ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation "fsMultiHdrI" => fsaeadMultiHeaderAdIface (BitVec 256)
  (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem encode_vsOpt_none_le_4096 :
    (BitCodec.encode ((none : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote).map fsSendStOfV)).length ≤
      4096 := by
  dsimp only [Option.map]
  rw [encode_option_none_len]
  decide

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem encode_vsOpt_some_local_le_4096 {scPre : ℕ} (hsc60 : scPre < 2 ^ 60)
    (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) (hss : ss.2 ≤ scPre) :
    (BitCodec.encode ((some ss).map fsSendStOfV)).length ≤ 4096 := by
  dsimp only [Option.map]
  have hc60 : (2 : ℕ) ^ 60 ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
  have hlt192 : ss.2 < 2 ^ 192 := lt_of_le_of_lt hss (lt_of_lt_of_le hsc60 hc60)
  rw [encode_option_some_len, encode_fsSendStOfV_len_eq]
  have hnat := encode_nat_len_le_of_lt_pow hlt192
  omega

/-- Shared lazy-`.cs` sender-state unlift block at the start of `fsMultiRevealC` (`la = false`)
and `fsMultiDFBucketRevealC` (`qB .cs` work). -/
private theorem revealLazyCsGate_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 tcPre scPre skPre cntPre cntPost u0 : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {qB : FSHdrTag → ℕ} (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hw192 : w ≤ 192) (hsIdxFit : Fits w sIdx) (hsc60 : scPre < 2 ^ 60)
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix0 HPrefix1 : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote ×
      (mapTy (fSortCKA ℓ Pt) t3).denote → Prop}
    (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (.prod (hsBookTailTy t1 t2 t3) (mVpTyAt ℓ Pt) :: Γ)) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (hrWire : isWireOnly rExpr = true) (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let tup : (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote ×
        (mapTy (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)).denote := (evalEnvMap envMap ρ).get .zero
      ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)) tup.2 ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 tup.1 (rExpr.eval ρ) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre tup.2) :
    let getBk := fun {Γ'}
        (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (hsBookTailTy t1 t2 t3))
        (sX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) =>
      Expr.caseOpt (.tget (.fst (.snd (.snd (.snd hX)))) sX) (.pair (.bool false) (.pair (.nat 0) .nil)) .v0
    let setBk := fun {Γ'}
        (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (hsBookTailTy t1 t2 t3))
        (sX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
        (entX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mBookTyAt ℓ Pt)) =>
      Expr.pair (.fst hX) (.pair (.fst (.snd hX)) (.pair (.fst (.snd (.snd hX)))
        (.pair (.tset (.fst (.snd (.snd (.snd hX)))) sX (.some entX)) (.snd (.snd (.snd (.snd hX)))))))
    let cVs : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
          (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
          (BitVec 256) (RatchetSenderState (BitVec 256))
          (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
          (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
          ($ᵗ Pt) ($ᵗ (BitVec 256))) _
        (.prod (.opt (.opt (.base .ss))) (hsBookTailTy t1 t2 t3)) :=
      .caseOpt (vpVS (.snd .v0)) (.ret (.pair (.some .none) (.fst .v0)))
        (.caseSum .v0 (.ret (.pair (.some (.some .v0)) (.fst .v2)))
          (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit)) (.caseOpt .v0
              (.ret (.pair .none (.fst .v3)))
              (.ret (.pair (.some (.some .v0))
                (setBk (.fst .v4) .v2 (.pair (.bool true) (.snd (getBk (.fst .v4) .v2)))))))))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P cVs
      (fun _ yh =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yh.1.2 yh.2 ∧
        ∀ ssReal, yh.1.1 = some ssReal →
          (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
      (qB .cs) := by
  intro getBk setBk cVs
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  obtain ⟨hvpVf0, hInv0, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
  have hInv1_0 := fsHookStepInv_hr01 hPref _ _ hInv0
  dsimp only [cVs]
  refine SubstSrcOK.le_work (B := max 0 (max 0 (qB .cs + max 0 0))) (by omega) ?_
  refine SubstSrcOK.caseOpt_noOp_fs hwEnv (vpVS (.snd .v0)) (by simp [vpVS, noOpExpr, Expr.v0])
    (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs hwEnv hrWire _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ ⟨hEq, _⟩ _ => by
        subst ρ
        exact ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ hInv1_0,
          fun ssReal hSome => by
            injection hSome with hss; subst hss; exact encode_vsOpt_none_le_4096⟩)
  · refine SubstSrcOK.caseSum_noOp_fs (isWireOnly_liftEnv1 hwEnv) .v0 rfl
      (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (Γ := _ :: _ :: _ :: Γ)
        (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv))
        ((isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans hrWire)) _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (by
          fs_prep
          rintro ρ2 ⟨⟨hEq, hSome⟩, hInl⟩ _
          rcases ρ2 with _ | ⟨ss, _ | ⟨ssv, ρ⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ
          (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl)
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hInl
          dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, vpVS, compilePureAuxExpr, Expr.v0, Expr.eval] at hSome
          have hssLe := hVp0.2.1 ss (hSome.trans (congrArg some hInl))
          repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          erw [exprWk1_eval, exprWk1_eval]
          dsimp only [exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
          exact ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ hInv1_0,
            fun ssReal hOut => by
              injection hOut with hss; subst hss
              exact encode_vsOpt_some_local_le_4096 hsc60 ss hssLe⟩)
    · refine SubstSrcOK.bind
        (Qa := fun _ qcs =>
          RInv (u0 + 2) qcs.2 ∧
          ValFitsW w (aEnc ℓ Pt) (.opt fsSendStT) qcs.1 ∧
          ∀ ss, qcs.1 = some ss → (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096)
        ((SubstSrcOK.withValFitsW (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0)
            (Γ := .nat :: .sum (.base .ss) .nat :: .prod (hsBookTailTy t1 t2 t3) (mVpTyAt ℓ Pt) :: Γ)
            hc .cs u0
            (liftEnv1 (liftEnv1 envMap)) (exprWk1 (exprWk1 rExpr))
            (.pair .v0 .unit)
            (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv))
            rfl
            ((isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans hrWire))
            (fun _ _ => by try rw [compilePureAuxExpr_fsMulti_eq_fsPure]; try dsimp only [fsMultiPureAuxBundle]; exact ⟨trivial, trivial⟩)
            (by
              fs_prep
              rintro ρ2 ⟨⟨hEq, hSome⟩, hInr⟩
              rcases ρ2 with _ | ⟨sIdx', _ | ⟨ssv, ρ⟩⟩
              try dsimp only [envTl_cons, envHd_cons] at *
              subst ρ
              (repeat rw [evalEnvMap_liftEnv1] at hInr)
              dsimp only [exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ] at hInr
              dsimp only [exprWk1, Expr.renameM, vpVS, compilePureAuxExpr, Expr.v0, Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ] at hSome
              have hsIdxVal : Fits w sIdx' := by
                have hv := hvpVf0.2.2.1
                rw [hSome, hInr] at hv
                exact hv
              rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, exprWk1_eval, exprWk1_eval]
              exact ⟨⟨by omega, hsIdxFit, hsIdxVal, trivial⟩, hInv0.2.2.2⟩)
            (fun _ y _ hqp hri =>
              And.intro (hRMono (by omega) hu2 hri)
                (fun ss hss => vsLen_of_qPost_cs hw192 hAns _ ss (hss ▸ hqp))))).conseq
          (fun _ h => h) (fun _ _ _ ⟨⟨hri, hlen⟩, hvf⟩ => And.intro hri (And.intro hvf.1 hlen)) le_rfl)
        ?_
      refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv)))
        .v0 rfl (fun _ _ _ => trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs
          (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv))) rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩)
          (by
            fs_prep
            rintro ρ3 ⟨⟨⟨⟨hEq, _⟩, _⟩, hR2, _, _⟩, _⟩ _
            rcases ρ3 with _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨ssv, ρ⟩⟩⟩
            try dsimp only [envTl_cons, envHd_cons] at *
            subst ρ
            fs_unlift
            dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v3, Expr.eval, Env.get_cons_succ, Env.get_cons_zero]
            exact ⟨⟨hInv1_0.1, hInv1_0.2.1, fsBookStrongTblOK_mono hCnt hInv1_0.2.2.1, hR2⟩, fun _ h => nomatch h⟩)
      · exact SubstSrcOK.ret_noOp_fs
          (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv)))) rfl _
          (by simp [setBk, getBk, noOpExpr, Expr.v0, Expr.v2, Expr.v4])
          (by
            fs_prep
            rintro ρ4 _ _
            rcases ρ4 with _ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨ssv, ρ⟩⟩⟩⟩
            fs_dunlift
            exact exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
          (by
            fs_prep
            rintro ρ4 ⟨⟨⟨⟨hEq, _⟩, _⟩, hR2, _, hLenPost⟩, hSomeCs⟩ hρ4
            rcases ρ4 with _ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨ssv, ρ⟩⟩⟩⟩
            try dsimp only [envTl_cons, envHd_cons] at *
            subst ρ
            have hBkProps := getBookAt_props hInv1_0.1 hInv1_0.2.2.1 sIdx' hρ4.2.2.1
            repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
            dsimp only [mapVarAux, exprWk1, Expr.renameM, setBk, getBk, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v4, Expr.eval,
              Env.get_cons_zero, Env.get_cons_succ]
            refine ⟨?_, fun ssReal hOut => ?_⟩
            · cases hget : ((evalEnvMap envMap ρ₀).get .zero).1.2.2.2.1 sIdx' with
              | none =>
                dsimp only at hBkProps; rw [hget] at hBkProps
                exact hsSetBook_stepInv HPrefix1 RInv hInv1_0.1 hInv1_0.2.1
                  (fsBookStrongTblOK_mono hCnt hInv1_0.2.2.1) hR2 sIdx'
                  (true, (0, [])) ⟨trivial, h0Fit, h0Fit, fun _ hm => nomatch hm⟩
                  ⟨Nat.zero_le _, Nat.zero_le _, fun _ hm => nomatch hm⟩
              | some b =>
                dsimp only at hBkProps; rw [hget] at hBkProps
                exact hsSetBook_stepInv HPrefix1 RInv hInv1_0.1 hInv1_0.2.1
                  (fsBookStrongTblOK_mono hCnt hInv1_0.2.2.1) hR2 sIdx'
                  (true, b.2) ⟨trivial, hBkProps.1.2⟩ (hBkProps.2.mono hCnt)
            · injection hOut with hss; subst hss
              exact hLenPost ss hSomeCs)

/-- **`SubstSrcOK` for `fsMultiDFBucketRevealC L laAux`** (`#59`, `mbHsTyAt`, `qB .cs` work). -/
theorem fsMultiDFBucketRevealC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hw192 : w ≤ 192) (hL : Fits w L) (hsIdxFit : Fits w sIdx)
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512) (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000) {HPrefix0 HPrefix1 : _ → Prop}
    (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hhNo : noOpExpr hE = true) (_hctxNo : noOpExpr ctxE = true)
    (_hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (_hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (fsMultiDFBucketRevealC L laAux hE ctxE pE vpE)
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
        (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none))
      (qB .cs) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, _, _, fvp, hInv0, _, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
  have hvpVf := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fvp
  dsimp only [fsMultiDFBucketRevealC, fsMultiDFBucketHsGetBookAt, fsMultiDFBucketHsSetBookAt,
    fsMultiDFBucketHsMk, fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl,
    fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin]
  refine SubstSrcOK.le_work (B := 0 + (qB .cs + max 0 (0 + max 0 0))) (by omega) ?_
  refine SubstSrcOK.bind
    (Qa := fun _ tup =>
      tup.1 = ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP vpE).eval ρM₀) ∧
      tup.2 = rExpr.eval ρ₀)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hvpNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fvp⟩)
      (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩))
    ?_
  refine SubstSrcOK.bind
    (Qa := fun _ yh =>
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yh.1.2 yh.2 ∧
      ∀ ssReal, yh.1.1 = some ssReal →
        (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
    (revealLazyCsGate_substSrcOK hc hAns hw192 hsIdxFit hsc60 hPref hCnt hu2 hRMono
      (liftEnvFst envMap) (.snd (.var .zero)) (isWireOnly_liftEnvFst hwEnv) rfl
      (by
        fs_prep
        rintro ρ1 ⟨hEq, htupEq, hrEq⟩ _
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ; subst hrEq
        fs_unlift
        dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_zero]; rw [htupEq]
        exact ⟨hvpVf, hInv0, hVp0⟩))
    ?_
  refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))
    (.fst .v0) rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (by
        fs_prep
        rintro ρ2 ⟨⟨_, hInv2, _⟩, _⟩ _
        rcases ρ2 with _ | ⟨⟨yh1, r2⟩, _⟩
        fs_dunlift
        exact ⟨hInv2, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
  · refine SubstSrcOK.bind _
      (rangeListC_substSrcOK stage la sIdx qep' qR B0 L hL
        (Γ' := .opt (.base .ss) :: .prod (.opt (.opt (.base .ss))) (mbHsTyAt ℓ Pt) ::
          .prod (mbHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ)
        (liftEnv1 (liftEnvFst (liftEnvFst envMap))) (exprWk1 (.snd (.var .zero))) rfl)
      ?_
    let env4 := liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.list .nat)) (rStTy := routerStTy ℓ Pt)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.opt (.base CKASort.ss)))
        (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt (.opt (.base CKASort.ss))) (mbHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod (mbHsTyAt ℓ Pt) (mVpTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap)))
    have hw4 : ∀ ⦃u⦄ v, isWireOnly (env4 (u := u) v) = true :=
      isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)))
    refine SubstSrcOK.ite_noOp_fs hw4 (anyExtMultiDFVRE L (vpVR (.snd .v3)) .v0)
      (by
        simp [anyExtMultiDFVRE, CryptoGames.SM.Construction.isExtMultiDFEntryE, vpVR,
        noOpExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
      (fun ρ4 _ _ => exprFitsW_anyExtMultiDFVRE hL _ _ _ trivial trivial)
      ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs hw4 rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (by
          fs_prep
          rintro ρ4 ⟨⟨⟨⟨_, hInv2, _⟩, _⟩, _, _, hrEq⟩, _⟩ _
          rcases ρ4 with _ | ⟨⟨rng, r3⟩, _ | ⟨ssReal, _ | ⟨⟨yh1, r2⟩, _⟩⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero] at hrEq
          subst hrEq
          repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          exact ⟨hInv2, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
    · exact SubstSrcOK.ret_noOp_fs hw4 rfl _
        (by
          simp [realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, unliftMultiDFVRE,
          CryptoGames.SM.Construction.unliftMultiDFEntryE, vpVR, noOpExpr,
          Expr.v0, Expr.v1, Expr.v2, Expr.v3])
        (fun ρ4 _ _ => by
          have hUnlFit := exprFitsW_unliftMultiDFVRE hL
            (vpVR (.snd (.v3 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _)))
            .v0 (evalEnvMap env4 ρ4) trivial trivial
          exact ⟨⟨⟨trivial, trivial, trivial, trivial, hUnlFit⟩,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩)
        (by
          fs_prep
          rintro ρ4 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, hInv2, hLenSs⟩, hSomeSs⟩, _, _, hrEq⟩, _⟩ _
          rcases ρ4 with _ | ⟨⟨rng, r3⟩, _ | ⟨ssReal, _ | ⟨⟨yh1, r2⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero] at hrEq
          subst ρ; subst r3; subst tup
          (repeat first | rw [evalEnvMap_liftEnv1] at hSomeSs | rw [evalEnvMap_liftEnvFst] at hSomeSs)
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hSomeSs
          have hvsLen := hLenSs ssReal hSomeSs
          let vp0 : Bool × BitVec 256 × Option (Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) ×
              (ℕ → Option (Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ)) ×
              (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ :=
            (compilePureAuxExpr MP vpE).eval ρM₀
          have hVp0' : FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre vp0 := hVp0
          let ρM4 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
              (.list .nat :: .opt (.base CKASort.ss) :: .prod (.opt (.opt (.base CKASort.ss))) (mbHsTyAt ℓ Pt) ::
                .prod (mbHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ)) :=
            Env.cons rng (Env.cons ssReal (Env.cons yh1 (Env.cons ((compilePureAuxExpr MP hE).eval ρM₀, vp0) ρM₀)))
          have hUnlProps := unliftMultiDFVRE_eval_props (B0 := B0) (L := L)
            (tc := vp0.2.2.2.2.2.2) (skipCap := skPre)
            (vpVR (.snd (.v3 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _)))
            .v0 ρM4
            (by
              dsimp only [ρM4, mapVarAux, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, Expr.v3, Expr.eval,
                Env.get_cons_succ, Env.get_cons_zero]
              exact hVp0'.2.2.1)
            (by
              dsimp only [ρM4, mapVarAux, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, Expr.v3, Expr.eval,
                Env.get_cons_succ, Env.get_cons_zero]
              exact hVp0'.2.2.2.1)
            (by
              dsimp only [ρM4, mapVarAux, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, Expr.v3, Expr.eval,
                Env.get_cons_succ, Env.get_cons_zero]
              refine (le_of_eq (congrArg List.sum (List.map_congr_left fun e _ => ?_))).trans hVp0'.2.2.2.2; rcases vp0.2.2.2.1 e with _ | (_ | _) <;> rfl)
          let vrTbl0 : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote :=
            (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
              (unliftMultiDFVRE L (vpVR (.snd (.v3 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _))) .v0)).eval ρM4
          have hArm2 := fig8DFROutBound_arm2_fs (w := w) (n := n) (q := q)
            (p := vp0.1) (rk := vp0.2.1) (vrTbl := vrTbl0) (γv := vp0.2.2.2.2.1) (cur? := vp0.2.2.2.2.2.1)
            hPt hvsLen (hVp0'.1.trans htcBound) (lt_of_le_of_lt hVp0'.1 htc60)
            hUnlProps.2.1
            ((le_of_eq (congrArg List.sum (List.map_congr_left fun k _ => by
              rcases hvk : vrTbl0 k with _ | ⟨_, _, _⟩ <;> (dsimp only [vrTbl0] at hvk; rw [hvk])))).trans
              (hUnlProps.2.2.trans hskBound))
          try dsimp only [env4]
          repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
          dsimp only [vrTbl0, vp0, ρM4, mapVarAux, exprWk1, Expr.renameM, realPartyE, vpMk, vpId, vpΓ, vpRoot,
            vpTcur, vpTcurNat, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.eval,
            Env.get_cons_zero, Env.get_cons_succ] at hArm2 hUnlProps ⊢
          exact ⟨hInv2, hArm2, fun st hst => by
            injection hst with hst'; subst hst'; exact hUnlProps.1⟩)

/-- **`SubstSrcOK` for `fsMultiDFBucketForgedHdrRevealC L laAux tL`** (`#59`, `mbHsTyAt`, `qB .cs` work). -/
theorem fsMultiDFBucketForgedHdrRevealC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool} {tL : Option ℕ}
    {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hw192 : w ≤ 192) (hL : Fits w L) (hsIdxFit : Fits w sIdx)
    (htHFit : Fits w (healEpoch tL)) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000) {HPrefix0 HPrefix1 : _ → Prop}
    (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (fsMultiDFBucketForgedHdrRevealC L laAux tL hE ctxE pE vpE)
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
        (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none))
      (qB .cs) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, fctx, fp, fvp, hInv0, hGs0, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
  dsimp only [fsMultiDFBucketForgedHdrRevealC]
  refine SubstSrcOK.le_work (B := 0 + max 0 (qB .cs)) (by omega) ?_
  refine SubstSrcOK.bind
    (Qa := fun _ tup =>
      tup.1 = ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP ctxE).eval ρM₀,
        (compilePureAuxExpr MP pE).eval ρM₀,
        (compilePureAuxExpr MP vpE).eval ρM₀) ∧
      tup.2 = rExpr.eval ρ₀)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, hpNo, hvpNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, fp, fvp⟩)
      (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩))
    ?_
  refine SubstSrcOK.ite_noOp_fs (isWireOnly_liftEnvFst hwEnv) _
    (by
      simp [orE, maxN, CryptoGames.SM.leN, vpTcurNat, cGsEpoch, noOpExpr, Expr.v0]) (fun _ _ _ =>
      exprFitsW_orE (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) ⟨trivial, htHFit⟩
        ⟨exprFitsW_maxN (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) trivial trivial, htHFit⟩)
    ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (by
        fs_prep
        rintro ρ1 ⟨⟨hEq, htupEq, hrEq⟩, _⟩ _
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ; subst hrEq
        fs_unlift
        dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero]
        rw [htupEq]; try dsimp only
        exact ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ (fsHookStepInv_hr01 hPref _ _ hInv0),
          fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
  · exact fsMultiDFBucketRevealC_substSrcOK (laAux := laAux) (Γ := _ :: Γ)
      hc hAns hw192 hL hsIdxFit hPt htcBound htc60 hsc60
      hskBound hPref hCnt hu2 hRMono (liftEnvFst envMap) (.snd (.var .zero))
      (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
      (isWireOnly_liftEnvFst hwEnv) rfl rfl rfl rfl rfl
      (by
        fs_prep
        rintro ρ1 ⟨⟨hEq, _⟩, _⟩
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ
        fs_unlift; exact hAux ρ₀ hp₀)
      (by
        fs_prep
        rintro ρ1 ⟨⟨hEq, htupEq, hrEq⟩, _⟩ _
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
        try dsimp only [envTl_cons, envHd_cons] at *
        subst ρ; subst hrEq
        fs_unlift
        dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero]
        rw [htupEq]; try dsimp only
        exact ⟨trivial, trivial, trivial, trivial, hInv0, hGs0, hVp0⟩)

/-- **`SubstSrcOK` for `fsMultiDFBucketModeRevealC L gMain laAux tL`** (`#59`, `mbHsTyAt`, `qB .cs` work). -/
theorem fsMultiDFBucketModeRevealC_substSrcOK {n q uMax : ℕ} {stage la gMain laAux : Bool} {tL : Option ℕ}
    {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hw192 : w ≤ 192) (hL : Fits w L) (hsIdxFit : Fits w sIdx)
    (htHFit : Fits w (healEpoch tL)) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000) {HPrefix0 HPrefix1 : _ → Prop}
    (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (fsMultiDFBucketModeRevealC L gMain laAux tL hE ctxE pE vpE)
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
        (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none))
      (qB .cs) := by
  cases gMain
  · exact fsMultiDFBucketForgedHdrRevealC_substSrcOK hc hAns hw192 hL hsIdxFit htHFit hPt
      htcBound htc60 hsc60 hskBound hPref hCnt hu2 hRMono envMap rExpr hE ctxE pE vpE
      hwEnv hrWire hhNo hctxNo hpNo hvpNo hAux hPre
  · exact fsMultiDFBucketRevealC_substSrcOK (laAux := laAux) hc hAns hw192 hL hsIdxFit hPt
      htcBound htc60 hsc60 hskBound hPref hCnt hu2 hRMono envMap rExpr hE ctxE pE vpE
      hwEnv hrWire hhNo hctxNo hpNo hvpNo hAux hPre

/-- **`SubstSrcOK` for `fsMultiRevealC L mo laAux`** (`#56`, `mHsTyAt`, both `laAux = true` and `laAux = false`, `qB .cs` work). -/
theorem fsMultiRevealC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool} {mo : Mode}
    {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hw192 : w ≤ 192) (hL : Fits w L) (hsIdxFit : Fits w sIdx)
    (htStarFit : Fits w mo.tStar) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000) {HPrefix0 HPrefix1 : _ → Prop}
    (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hhNo : noOpExpr hE = true) (_hctxNo : noOpExpr ctxE = true)
    (_hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (_hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (fsMultiRevealC L mo laAux hE ctxE pE vpE)
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
        (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none))
      (qB .cs) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, _, _, fvp, hInv0, _, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
  have hvpVf := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fvp
  cases laAux
  · -- `laAux = false`
    dsimp only [fsMultiRevealC, Bool.false_eq_true, ↓reduceIte, fsMultiHsGetBookAt, fsMultiHsSetBookAt,
      fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin]
    refine SubstSrcOK.le_work (B := 0 + (qB .cs + max 0 (max 0 (0 + 0)))) (by omega) ?_
    refine SubstSrcOK.bind
      (Qa := fun _ tup =>
        tup.1 = ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP vpE).eval ρM₀) ∧
        tup.2 = rExpr.eval ρ₀)
      (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hvpNo])
        (fun _ hEq _ => by subst hEq; exact ⟨fh, fvp⟩)
        (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩))
      ?_
    refine SubstSrcOK.bind
      (Qa := fun _ yh =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yh.1.2 yh.2 ∧
        ∀ ssReal, yh.1.1 = some ssReal →
          (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
      (revealLazyCsGate_substSrcOK hc hAns hw192 hsIdxFit hsc60 hPref hCnt hu2 hRMono
        (liftEnvFst envMap) (.snd (.var .zero)) (isWireOnly_liftEnvFst hwEnv) rfl
        (by
          fs_prep
          rintro ρ1 ⟨hEq, htupEq, hrEq⟩ _
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ; subst hrEq
          fs_unlift
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_zero]; rw [htupEq]
          exact ⟨hvpVf, hInv0, hVp0⟩))
      ?_
    refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))
      (.fst .v0) rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (by
          fs_prep
          rintro ρ2 ⟨⟨_, hInv2, _⟩, _⟩ _
          rcases ρ2 with _ | ⟨⟨yh1, r2⟩, _⟩
          fs_dunlift
          exact ⟨hInv2, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
    · let env3 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.opt (.base CKASort.ss)))
        (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt (.opt (.base CKASort.ss))) (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap))
      have hw3 : ∀ ⦃u⦄ v, isWireOnly (env3 (u := u) v) = true :=
        isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))
      refine SubstSrcOK.ite_noOp_fs hw3 _ (by simp [vpVR, noOpExpr, Expr.v0, Expr.v2])
        (fun ρ3 _ _ => by
          dsimp only [env3, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v2, Expr.eval]
          refine ⟨⟨trivial, htStarFit⟩, ?_⟩
          split
          · exact trivial
          · refine ⟨trivial, ?_⟩; split <;> exact trivial)
        ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs hw3 rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩)
          (by
            fs_prep
            rintro ρ3 ⟨⟨⟨_, hInv2, _⟩, _⟩, _⟩ _
            rcases ρ3 with _ | ⟨ssReal, _ | ⟨⟨yh1, r2⟩, _⟩⟩
            fs_dunlift
            exact ⟨hInv2, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
      · refine SubstSrcOK.bind _
          (rangeListC_substSrcOK stage la sIdx qep' qR B0 L hL
            (Γ' := .opt (.base .ss) :: .prod (.opt (.opt (.base .ss))) (mHsTyAt ℓ Pt) ::
              .prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ)
            env3 (exprWk1 (.snd (.var .zero))) rfl)
          ?_
        let env4 := liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.list .nat)) (rStTy := routerStTy ℓ Pt) env3
        have hw4 : ∀ ⦃u⦄ v, isWireOnly (env4 (u := u) v) = true := isWireOnly_liftEnvFst hw3
        exact SubstSrcOK.ret_noOp_fs hw4 rfl _
          (by
            simp [realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, unliftMultiVRE,
            CryptoGames.SM.Construction.unliftMultiEntryE, vpVR, noOpExpr,
            Expr.v0, Expr.v1, Expr.v2, Expr.v3])
          (fun ρ4 _ _ => by
            rw [unliftMultiVRE_eq_df]
            have hUnlFit := exprFitsW_unliftMultiDFVRE hL
              (vpVR (.snd (.v3 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _)))
              .v0 (evalEnvMap env4 ρ4) trivial trivial
            exact ⟨⟨⟨trivial, trivial, trivial, trivial, hUnlFit⟩,
              trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩)
          (by
            fs_prep
            rintro ρ4 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, hInv2, hLenSs⟩, hSomeSs⟩, _⟩, _, _, hrEq⟩ _
            rcases ρ4 with _ | ⟨⟨rng, r3⟩, _ | ⟨ssReal, _ | ⟨⟨yh1, r2⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
            try dsimp only [envTl_cons, envHd_cons] at *
            dsimp only [mapVarAux, exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero] at hrEq
            subst ρ; subst r3; subst tup
            (repeat first | rw [evalEnvMap_liftEnv1] at hSomeSs | rw [evalEnvMap_liftEnvFst] at hSomeSs)
            dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hSomeSs
            have hvsLen := hLenSs ssReal hSomeSs
            rw [unliftMultiVRE_eq_df]
            let vp0 : Bool × BitVec 256 × Option (Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) ×
                (ℕ → Option (Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ)) ×
                (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ :=
              (compilePureAuxExpr MP vpE).eval ρM₀
            have hVp0' : FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre vp0 := hVp0
            let ρM4 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
                (.list .nat :: .opt (.base CKASort.ss) :: .prod (.opt (.opt (.base CKASort.ss))) (mHsTyAt ℓ Pt) ::
                  .prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ)) :=
              Env.cons rng (Env.cons ssReal (Env.cons yh1
                (Env.cons ((compilePureAuxExpr MP hE).eval ρM₀, vp0) ρM₀)))
            have hUnlProps := unliftMultiDFVRE_eval_props (B0 := B0) (L := L)
              (tc := vp0.2.2.2.2.2.2) (skipCap := skPre)
              (vpVR (.snd (.v3 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _)))
              .v0 ρM4
              (by
                dsimp only [ρM4, mapVarAux, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, Expr.v3, Expr.eval,
                  Env.get_cons_succ, Env.get_cons_zero]
                exact hVp0'.2.2.1)
              (by
                dsimp only [ρM4, mapVarAux, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, Expr.v3, Expr.eval,
                  Env.get_cons_succ, Env.get_cons_zero]
                exact hVp0'.2.2.2.1)
              (by
                dsimp only [ρM4, mapVarAux, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, Expr.v3, Expr.eval,
                  Env.get_cons_succ, Env.get_cons_zero]
                refine (le_of_eq (congrArg List.sum (List.map_congr_left fun e _ => ?_))).trans hVp0'.2.2.2.2; rcases vp0.2.2.2.1 e with _ | (_ | _) <;> rfl)
            let vrTbl0 : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote :=
              (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
                (unliftMultiDFVRE L (vpVR (.snd (.v3 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _))) .v0)).eval ρM4
            have hArm2 := fig8DFROutBound_arm2_fs (w := w) (n := n) (q := q)
              (p := vp0.1) (rk := vp0.2.1) (vrTbl := vrTbl0) (γv := vp0.2.2.2.2.1) (cur? := vp0.2.2.2.2.2.1)
              hPt hvsLen (hVp0'.1.trans htcBound) (lt_of_le_of_lt hVp0'.1 htc60)
              hUnlProps.2.1
              ((le_of_eq (congrArg List.sum (List.map_congr_left fun k _ => by
                rcases hvk : vrTbl0 k with _ | ⟨_, _, _⟩ <;> (dsimp only [vrTbl0] at hvk; rw [hvk])))).trans
                (hUnlProps.2.2.trans hskBound))
            try dsimp only [env4, env3]
            repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
            dsimp only [vrTbl0, vp0, ρM4, mapVarAux, exprWk1, Expr.renameM, realPartyE, vpMk, vpId, vpΓ, vpRoot,
              vpTcur, vpTcurNat, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.eval,
              Env.get_cons_zero, Env.get_cons_succ] at hArm2 hUnlProps ⊢
            exact ⟨hInv2, hArm2, fun st hst => by
              injection hst with hst'; subst hst'; exact hUnlProps.1⟩)
  · -- `laAux = true`
    have hInv2_0 := fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _
      (fsHookStepInv_hr01 hPref _ _ hInv0)
    dsimp only [fsMultiRevealC, ↓reduceIte]
    refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 (0 + 0))) (by omega) ?_
    refine SubstSrcOK.bind
      (Qa := fun _ tup =>
        tup.1 = ((compilePureAuxExpr MP hE).eval ρM₀, (compilePureAuxExpr MP vpE).eval ρM₀) ∧
        tup.2 = rExpr.eval ρ₀)
      (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hvpNo])
        (fun _ hEq _ => by subst hEq; exact ⟨fh, fvp⟩)
        (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩))
      ?_
    let ssOptOptE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (.prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ)
        (.opt (.opt (.base .ss))) :=
      .caseOpt (vpVS (.snd .v0)) (.some .none) (.caseSum .v0 (.some (.some .v0)) .none)
    refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst hwEnv) ssOptOptE
      (by simp [ssOptOptE, vpVS, noOpExpr, Expr.v0])
      (fun ρ1 _ _ => by
        dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, ssOptOptE, vpVS, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.eval]
        refine ⟨trivial, ?_⟩
        split
        · exact trivial
        · refine ⟨trivial, ?_⟩; split <;> exact trivial)
      ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (by
          fs_prep
          rintro ρ1 ⟨⟨hEq, htupEq, hrEq⟩, _⟩ _
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
          try dsimp only [envTl_cons, envHd_cons] at *
          subst ρ; subst hrEq
          fs_unlift
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero]; rw [htupEq]
          exact ⟨hInv2_0, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
    · let env2 := liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.opt (.base CKASort.ss)))
        (liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap)
      have hw2 : ∀ ⦃u⦄ v, isWireOnly (env2 (u := u) v) = true := isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)
      refine SubstSrcOK.ite_noOp_fs hw2 _ (by simp [vpVR, noOpExpr, Expr.v0, Expr.v1])
        (fun ρ2 _ _ => by
          dsimp only [env2, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.eval]
          refine ⟨⟨trivial, htStarFit⟩, ?_⟩
          split
          · exact trivial
          · refine ⟨trivial, ?_⟩; split <;> exact trivial)
        ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs hw2 rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩)
          (by
            fs_prep
            rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _
            rcases ρ2 with _ | ⟨ssReal, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
            try dsimp only [envTl_cons, envHd_cons] at *
            subst ρ; subst hrEq
            fs_unlift
            dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.eval, Env.get_cons_succ, Env.get_cons_zero]
            rw [htupEq]; try dsimp only
            exact ⟨hInv2_0, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
      · refine SubstSrcOK.bind _
          (rangeListC_substSrcOK stage la sIdx qep' qR B0 L hL
            (Γ' := .opt (.base .ss) :: .prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ)
            env2 (exprWk1 (.snd (.var .zero))) rfl)
          ?_
        let env3 := liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.list .nat)) (rStTy := routerStTy ℓ Pt) env2
        have hw3 : ∀ ⦃u⦄ v, isWireOnly (env3 (u := u) v) = true := isWireOnly_liftEnvFst hw2
        exact SubstSrcOK.ret_noOp_fs hw3 rfl _
          (by
            simp [realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, unliftMultiVRE,
            CryptoGames.SM.Construction.unliftMultiEntryE, vpVR, noOpExpr,
            Expr.v0, Expr.v1, Expr.v2])
          (fun ρ3 _ _ => by
            rw [unliftMultiVRE_eq_df]
            have hUnlFit := exprFitsW_unliftMultiDFVRE hL
              (vpVR (.snd (.v2 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _)))
              .v0 (evalEnvMap env3 ρ3) trivial trivial
            exact ⟨⟨⟨trivial, trivial, trivial, trivial, hUnlFit⟩,
              trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩)
          (by
            fs_prep
            rintro ρ3 ⟨⟨⟨⟨hEq, htupEq, hrEq⟩, hSomeSs⟩, _⟩, _, _, hrEq3⟩ _
            rcases ρ3 with _ | ⟨⟨rng, r3⟩, _ | ⟨ssReal, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
            try dsimp only [envTl_cons, envHd_cons] at *
            dsimp only [mapVarAux, exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero] at hrEq3
            subst ρ; subst r0; subst r3; subst tup
            (repeat first | rw [evalEnvMap_liftEnv1] at hSomeSs | rw [evalEnvMap_liftEnvFst] at hSomeSs)
            dsimp only [mapVarAux, exprWk1, Expr.renameM, ssOptOptE, vpVS, compilePureAuxExpr, Expr.v0, Expr.eval,
              Env.get_cons_zero] at hSomeSs
            let vp0 : Bool × BitVec 256 × Option (Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) ×
                (ℕ → Option (Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ)) ×
                (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ :=
              (compilePureAuxExpr MP vpE).eval ρM₀
            have hVp0' : FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre vp0 := hVp0
            have hvsLen : (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096 := by
              cases hvs : ((compilePureAuxExpr MP vpE).eval ρM₀).2.2.1 with
              | none =>
                rw [hvs] at hSomeSs; injection hSomeSs with h1; subst h1
                exact encode_vsOpt_none_le_4096
              | some ssv =>
                rw [hvs] at hSomeSs
                cases ssv with
                | inl ss =>
                  dsimp only at hSomeSs; injection hSomeSs with h1; subst h1
                  exact encode_vsOpt_some_local_le_4096 hsc60 ss (hVp0'.2.1 ss hvs)
                | inr _ => cases hSomeSs
            rw [unliftMultiVRE_eq_df]
            let ρM3 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
                (.list .nat :: .opt (.base CKASort.ss) :: .prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ)) :=
              Env.cons rng (Env.cons ssReal (Env.cons ((compilePureAuxExpr MP hE).eval ρM₀, vp0) ρM₀))
            have hUnlProps := unliftMultiDFVRE_eval_props (B0 := B0) (L := L)
              (tc := vp0.2.2.2.2.2.2) (skipCap := skPre)
              (vpVR (.snd (.v2 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _)))
              .v0 ρM3
              (by
                dsimp only [ρM3, mapVarAux, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, Expr.v2, Expr.eval,
                  Env.get_cons_succ, Env.get_cons_zero]
                exact hVp0'.2.2.1)
              (by
                dsimp only [ρM3, mapVarAux, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, Expr.v2, Expr.eval,
                  Env.get_cons_succ, Env.get_cons_zero]
                exact hVp0'.2.2.2.1)
              (by
                dsimp only [ρM3, mapVarAux, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, Expr.v2, Expr.eval,
                  Env.get_cons_succ, Env.get_cons_zero]
                refine (le_of_eq (congrArg List.sum (List.map_congr_left fun e _ => ?_))).trans hVp0'.2.2.2.2; rcases vp0.2.2.2.1 e with _ | (_ | _) <;> rfl)
            let vrTbl0 : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote :=
              (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
                (unliftMultiDFVRE L (vpVR (.snd (.v2 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _))) .v0)).eval ρM3
            have hArm2 := fig8DFROutBound_arm2_fs (w := w) (n := n) (q := q)
              (p := vp0.1) (rk := vp0.2.1) (vrTbl := vrTbl0) (γv := vp0.2.2.2.2.1) (cur? := vp0.2.2.2.2.2.1)
              hPt hvsLen (hVp0'.1.trans htcBound) (lt_of_le_of_lt hVp0'.1 htc60)
              hUnlProps.2.1
              ((le_of_eq (congrArg List.sum (List.map_congr_left fun k _ => by
                rcases hvk : vrTbl0 k with _ | ⟨_, _, _⟩ <;> (dsimp only [vrTbl0] at hvk; rw [hvk])))).trans
                (hUnlProps.2.2.trans hskBound))
            try dsimp only [env3, env2]
            repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]
            dsimp only [vrTbl0, vp0, ρM3, mapVarAux, exprWk1, Expr.renameM, realPartyE, vpMk, vpId, vpΓ, vpRoot,
              vpTcur, vpTcurNat, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.eval,
              Env.get_cons_zero, Env.get_cons_succ] at hArm2 hUnlProps ⊢
            exact ⟨hInv2_0, hArm2, fun st hst => by
              injection hst with hst'; subst hst'; exact hUnlProps.1⟩)

end RevealHooks

/-- Closed `DFPkgFs` for `dummyFig8SmDFRed` (else-branch of `clampDFRed` / `clampDFFsRed` when `qep > q + 4`). -/
noncomputable def dummyFig8SmDFRed_dfPkgFs
    {ℓ w n qep q xDI xDS xDF : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      (dummyFig8SmDFRed ℓ C Dh encPt encT lam (withAtomicSmp (fsaeadHeaderIface ℓ Pt))) := by
  have hw0 := pos_of_ramWordWindow hWin
  unfold DFPkgFs
  let Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)) :=
    fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
  let hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      Ans :=
    fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat)
      (capMax := outerPrimCap ℓ) hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n)
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
  let qc := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
  exact (dummyFig8SmDFRed_dfSimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) n q hfin qc (outerDFQinOf Pt ℓ w n)
    (outerDFQinOf_valFitsW hWin hℓ hW) q).mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

end Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK
