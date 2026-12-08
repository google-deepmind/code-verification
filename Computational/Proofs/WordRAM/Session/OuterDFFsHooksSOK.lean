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

1. **§1 Strengthened Book & Step Hook Invariants (`FsBookStrongOK`, `FsHookStepInv`)**
2. **§2 Challenger Answer & `FsOuterQPost` Unpackers (`FsChalAnsOK`, `fsChalAnsOK_opCap`)**
3. **§3–§5 Hook `SubstSrcOK` Certificates (`fsSend`, `fsRecv`, `reveal`) & `dummyFig8SmDFRed`**.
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

/-- Strengthened per-session `book` entry invariant. -/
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

/-- Unified hook + router step invariant for `HR0` / `HR1` / `HR2` in `FsHooksSubstSOK`. -/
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

private theorem fsSendCtOK_of_len {ℓ n q : ℕ} {Pt : Type} [BitCodec Pt]
    (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlen : (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ fsAnsCap ℓ q n .tr) :
    FsSendCtOK ℓ q n Pt ct := by
  have hlen' := hlen
  rw [encode_opt_lct_length_eq (ℓ := ℓ) (Pt := Pt) ct] at hlen'
  dsimp only [fsAnsCap] at hlen'
  have hc25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  exact ⟨by rw [hc25] at hlen'; rw [hc23]; omega, Or.inr hlen⟩

private theorem fsRecvOut_of_len {ℓ n q : ℕ} {Pt : Type} [BitCodec Pt]
    (idx : ℕ) (mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))
    (hlen : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
      (fun p => (lpubOfV p.1, p.2)) (.inr (idx, mo))))).length ≤ fsAnsCap ℓ q n .dl)
    (hidx : idx < fsCapNat + 1) :
    idx ≤ fsCapNat ∧ idx < 2 ^ 192 ∧ (∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m) := by
  have hcap192 : fsCapNat < 2 ^ 192 := by dsimp only [fsCapNat]; norm_num
  refine ⟨Nat.le_of_lt_succ hidx, lt_of_le_of_lt (Nat.le_of_lt_succ hidx) hcap192, fun m hm => ?_⟩
  subst hm
  have henc : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
        (fun p => (lpubOfV p.1, p.2)) (.inr (idx, some m))))).length =
      2 + (BitCodec.encode idx).length + 1 +
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length := by
    change (true :: true :: (BitCodec.encode idx ++ (true :: BitCodec.encode (lpubOfV m.1, m.2)))).length = _
    simp only [List.length_cons, List.length_append]; omega
  rw [henc] at hlen; dsimp only [fsAnsCap] at hlen; unfold FsRecvMsgOK; omega

/-- Zero-residual instantiation of `FsChalAnsOK` on `fsChalAnsA_opCap`. -/
theorem fsChalAnsOK_opCap {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (hw0 : 0 < w) :
    FsChalAnsOK ℓ w n q hw0
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat) where
  tr_ok _ ct h := fsSendCtOK_of_len ct h.1
  ch_ok _ ct h := fsSendCtOK_of_len ct h.1
  dl_ok _ idx mo h := fsRecvOut_of_len (q := q) idx mo h.1 h.2.2.1
  ij_ok _ idx mo h := fsRecvOut_of_len (q := q) idx mo h.1 h.2.2.1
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
  unfold FsOuterQPost at hq; split_ifs at hq with heq
  · exact hAns.tr_ok x.2 ct hq
  · dsimp only [LocalRouterOut, Sat] at hq
    have hserEnc : (BitCodec.encode ct.2.1.1).length ≤ fsAuthCapK ℓ := hq.2.1.1.2
    rw [bv8List_encode_length] at hserEnc; dsimp only [fsAuthCapK] at hserEnc
    have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
    have hc20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    have hlen20 : ct.2.1.1.length ≤ 4 * ℓ + 2 ^ 20 := by rw [hc23] at hserEnc; rw [hc20]; omega
    exact ⟨by rw [hc20] at hlen20; rw [hc23]; omega, Or.inl ⟨lt_of_le_of_lt hq.1 hu60, hlen20⟩⟩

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
  unfold FsOuterQPost at hq; split_ifs at hq with heq
  · obtain ⟨h1, h2, h3⟩ := hAns.dl_ok x.2 idx mo hq; exact ⟨h1.trans hCapAcc, h2, h3⟩
  · have hidxAcc : idx ≤ maxAccCap := (localRouterOut_dl_idx_le hq rfl).trans huAcc
    refine ⟨hidxAcc, lt_of_le_of_lt hidxAcc hAcc192, fun ⟨pv, pl⟩ hm =>
      fsRecvMsgOK_of_bytes_sum ((Nat.add_le_add_right hct 8).trans'
        (lPubOfExpr_eval_bytes_sum_le C encT x.2.2.2 (hq.2 idx pv pl (hm ▸ rfl))))⟩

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
  unfold FsOuterQPost at hq; split_ifs at hq with heq
  · obtain ⟨h1, h2, h3⟩ := hAns.ij_ok x.2 idx mo hq; exact ⟨h1.trans hCapAcc, h2, h3⟩
  · have hidxAcc : idx ≤ maxAccCap := (localRouterOut_ij_idx_le hq rfl).trans huAcc
    refine ⟨hidxAcc, lt_of_le_of_lt hidxAcc hAcc192, fun ⟨pv, pl⟩ hm =>
      fsRecvMsgOK_of_bytes_sum ((Nat.add_le_add_right hct 8).trans'
        (lPubOfExpr_eval_bytes_sum_le C encT x.2.2.2 (hq.2 idx pv pl (hm ▸ rfl))))⟩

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
  unfold FsOuterQPost at hq; split_ifs at hq with heq
  · exact hAns.cs_ok x.2 ss hq
  · dsimp only [LocalRouterOut, Sat] at hq
    have hlt192 : ss.2 < 2 ^ 192 := lt_of_lt_of_le (Nat.lt_of_le_pred (Nat.two_pow_pos w) hq.2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hw192)
    rw [encode_option_some_len, encode_fsSendStOfV_len_eq]
    have hnat := encode_nat_len_le_of_lt_pow hlt192; omega

/-- `LocalRouterIn .tr` from `FsSendMsgOK`, `Fits w hdr.1`, `Fits w (fsAuthCapK ℓ)`, and `hPt`. -/
theorem localRouterIn_tr_of_sendMsgOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hK : Fits w (fsAuthCapK ℓ)) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hdr : ℕ × Option Pt)
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)
    (hEpW : Fits w hdr.1) (hm : FsSendMsgOK ℓ Pt m) :
    LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .tr (hdr, m) := by
  have hhdrSat : Sat (aEnc ℓ Pt) fig8HdrT (ofCaps (fsAuthCapK ℓ) 0 (maxWNat w) fig8HdrT) hdr := by
    refine ⟨le_maxWNat_of_fits hEpW, ?_⟩
    cases hdr.2 with
    | none => exact trivial
    | some p0 => exact sat_pt_of_len (fun p => (hPt p).trans (by dsimp only [fsAuthCapK]; omega)) p0
  rcases m with ⟨⟨pn, pq, sv, addrs⟩, pl⟩
  unfold FsSendMsgOK at hm; rw [encode_prod_length] at hm; dsimp only at hm
  have hpubEq : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (sv, addrs))))).length =
      (BitCodec.encode pn).length + (BitCodec.encode pq).length +
      (BitCodec.encode (ReductionDsl.salt32OfV sv)).length + (BitCodec.encode addrs).length := by
    change (BitCodec.encode (pn, pq, ReductionDsl.salt32OfV sv, addrs)).length = _
    simp only [encode_prod_length]; omega
  rw [hpubEq] at hm
  have hCapK := sessSendMaxF8_le_fsAuthCapK ℓ
  have hpqSat := (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 pq ((by omega : (BitCodec.encode pq).length ≤ sessSendMaxF8 ℓ).trans hCapK)).2
  have hadSat : Sat (aEnc ℓ Pt) (.opt (ReductionDsl.B 32)) (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) addrs := by
    cases hAd : addrs with
    | none => exact trivial
    | some a =>
      rw [hAd, encode_option_some_len] at hm
      exact (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 a (by omega)).2
  exact ⟨hhdrSat, ⟨sat_u32 (by dsimp only [fsAuthCapK]; omega) pn, hpqSat,
    sat_bv256 (by dsimp only [fsAuthCapK]; omega) sv, hadSat⟩, sat_plain (by dsimp only [fsAuthCapK]; omega) pl⟩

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
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t)
    (h : isAutoFitsZero e = true) : isAutoFitsZero (compilePureAuxExpr M e) = true := by
  induction e <;> simp_all [isAutoFitsZero, compilePureAuxExpr]

private theorem exprFitsW_of_isAutoFitsZero {S : Sig} {O : Ops S}
    {w : ℕ} (h0Fit : Fits w 0) (enc : (b : S.Base) → S.den b → List Bool)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : isAutoFitsZero e = true) (ρ : Env Γ) :
    exprFitsW w enc e ρ := by
  induction e with
  | var | unit | bool | none | nil => exact trivial
  | nat n => have hn : n = 0 := beq_iff_eq.mp h; subst hn; exact h0Fit
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h ρ
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb =>
    simp only [isAutoFitsZero, Bool.and_eq_true] at h; exact ⟨iha h.1 ρ, ihb h.2 ρ⟩
  | letE a _ iha ihb =>
    simp only [isAutoFitsZero, Bool.and_eq_true] at h; exact ⟨iha h.1 ρ, ihb h.2 (.cons (a.eval ρ) ρ)⟩
  | ite c _ _ ihc iha ihb =>
    simp only [isAutoFitsZero, Bool.and_eq_true] at h
    refine ⟨ihc h.1.1 ρ, ?_⟩; cases c.eval ρ <;> [exact ihb h.2 ρ; exact iha h.1.2 ρ]
  | caseOpt c _ _ ihc iha ihb =>
    simp only [isAutoFitsZero, Bool.and_eq_true] at h
    refine ⟨ihc h.1.1 ρ, ?_⟩; cases c.eval ρ with | none => exact iha h.1.2 ρ | some x => exact ihb h.2 (.cons x ρ)
  | caseSum c _ _ ihc iha ihb =>
    simp only [isAutoFitsZero, Bool.and_eq_true] at h
    refine ⟨ihc h.1.1 ρ, ?_⟩; cases c.eval ρ with | inl x => exact iha h.1.2 (.cons x ρ) | inr y => exact ihb h.2 (.cons y ρ)
  | tset _ _ _ ihc iha ihb =>
    simp only [isAutoFitsZero, Bool.and_eq_true] at h; exact ⟨ihc h.1.1 ρ, iha h.1.2 ρ, ihb h.2 ρ⟩
  | _ => exact nomatch h

local macro "fs_prep" : tactic =>
  `(tactic| ((try rw [compilePureAuxExpr_fsMulti_eq_fsPure]); (try dsimp only [fsMultiPureAuxBundle])))

local macro "fs_prep" " at " h:ident : tactic =>
  `(tactic| ((try rw [compilePureAuxExpr_fsMulti_eq_fsPure] at $h:ident); (try dsimp only [fsMultiPureAuxBundle] at $h:ident)))

local macro "fs_unlift" : tactic =>
  `(tactic| (repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst]))

local macro "fs_unlift" " at " h:ident : tactic =>
  `(tactic| (repeat first | rw [evalEnvMap_liftEnv1] at $h:ident | rw [evalEnvMap_liftEnvFst] at $h:ident))

local macro "fs_dunlift" : tactic =>
  `(tactic| ((try dsimp only [envTl_cons, envHd_cons] at *); (repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst])))

section HookCerts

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

local notation:max "fOps" B0:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "aOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation:max "fsPB" B0:arg => fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation:max "fsMB" qep':arg qR:arg B0:arg => fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
local notation:max "rQM" stage:arg la:arg sIdx:arg qR:arg => routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
local notation:max "mCtx" Γ:arg => mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "mTy" t:arg => mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) t
local notation:max "auxV" Γ:arg => auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "cP" B0:arg => compilePureAuxExpr (fsPB B0)
local notation:max "lRE0" => liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation:max "FSOK" stage:arg la:arg sIdx:arg qep':arg qR:arg B0:arg =>
  SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd (fsMB qep' qR B0)
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (rQM stage la sIdx qR)
private abbrev FSOKgAux (stage la : Bool) (sIdx qep' qR B0 : ℕ) (Γ : List (Ty (prngSigAt ℓ Pt)))
    {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (P : Env Δ → Prop) (c : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) Γ t)
    (Q : Env Δ → (Ty.prod (mTy t) (routerStTy ℓ Pt)).denote → Prop) (B : ℕ) : Prop :=
  FSOK stage la sIdx qep' qR B0 envMap rExpr P c Q B

private abbrev FSOKtAux (stage la : Bool) (sIdx qep' qR B0 : ℕ) (t : Ty (prngSigAt ℓ Pt))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (P : Env Δ → Prop) (c : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) Γ t)
    (Q : Env Δ → (Ty.prod (mTy t) (routerStTy ℓ Pt)).denote → Prop) (B : ℕ) : Prop :=
  FSOK stage la sIdx qep' qR B0 envMap rExpr P c Q B

local notation:max "FSOKg" => FSOKgAux (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
local notation:max "FSOKt" => FSOKtAux (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
local notation:max "rCert" stage:arg la:arg sIdx:arg qR:arg RInv:arg n:arg uMax:arg qB:arg =>
  RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
    (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB
local notation:max "fsRCerts" B0:arg pqB:arg addrB:arg n:arg =>
  FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n) (2 ^ 24)
    (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23)

private abbrev getBkE {B0 : ℕ} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (hX : Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3)) (sX : Expr (fOps B0) Γ .nat) :
    Expr (fOps B0) Γ (mBookTyAt ℓ Pt) :=
  Expr.caseOpt (.tget (.fst (.snd (.snd (.snd hX)))) sX) (.pair (.bool false) (.pair (.nat 0) .nil)) .v0

private abbrev setBkE {B0 : ℕ} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (hX : Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3)) (sX : Expr (fOps B0) Γ .nat)
    (entX : Expr (fOps B0) Γ (mBookTyAt ℓ Pt)) : Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3) :=
  Expr.pair (.fst hX) (.pair (.fst (.snd hX)) (.pair (.fst (.snd (.snd hX)))
    (.pair (.tset (.fst (.snd (.snd (.snd hX)))) sX (.some entX)) (.snd (.snd (.snd (.snd hX)))))))

private abbrev fsSendTupTy (t1 t2 t3 : Ty (prngSigAt ℓ Pt)) : Ty (prngSigAt ℓ Pt) :=
  .prod (hsBookTailTy t1 t2 t3) (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod .bool (.prod (.sum (.base .ss) .nat) (.prod
      ckaHdrT (.prod (.base .msg) (.opt (.prod (.base .msg) (.base .msg))))))))

private theorem SubstSrcOK.ret_noOp_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u} {rExpr : Expr aOps Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hwR : isWireOnly rExpr = true)
    {P : Env Δ → Prop} (e : Expr (fOps B0) Γ t)
    {Q : Env Δ → (Ty.prod (mTy t) (routerStTy ℓ Pt)).denote → Prop} (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (cP B0 e) (evalEnvMap envMap ρ))
    (hPost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((cP B0 e).eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.ret e) Q 0 := by
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e
  exact OuterDFFsAdapters.SubstSrcOK.ret_noOp _ hwEnv hwR e heNo (fun ρ hp hρ => hEq.symm ▸ heFit ρ hp hρ)
    (fun ρ hp hρ => by rw [hEq]; exact hPost ρ hp hρ)

private theorem SubstSrcOK.le_work {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u} {rExpr : Expr aOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {c : Comp (fOps B0) _ Γ t}
    {Q : Env Δ → (Ty.prod (mTy t) (routerStTy ℓ Pt)).denote → Prop} {B B' : ℕ} (hB : B ≤ B')
    (h : FSOK stage la sIdx qep' qR B0 envMap rExpr P c Q B) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P c Q B' :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB

private theorem bind_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u} {rExpr : Expr aOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {c : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) Γ a}
    {k : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) (a :: Γ) t}
    {Q : Env Δ → (Ty.prod (mTy t) (routerStTy ℓ Pt)).denote → Prop} {Bc Bk : ℕ}
    (Qa : Env Δ → (Ty.prod (mTy a) (routerStTy ℓ Pt)).denote → Prop)
    (hc : FSOK stage la sIdx qep' qR B0 envMap rExpr P c Qa Bc)
    (hk : FSOKg stage la sIdx qep' qR B0 (a :: Γ)
      (liftEnvFst (a := mTy a) (rStTy := routerStTy ℓ Pt) envMap) (.snd (.var .zero))
      (fun ρ' : Env (.prod (mTy a) (routerStTy ℓ Pt) :: Δ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      k (fun ρ' y => Q (envTl ρ') y) Bk) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.bind c k) Q (Bc + Bk) :=
  SubstSrcOK.bind Qa hc hk

private theorem caseOpt_noOp_fs_cka {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u} {rExpr : Expr aOps Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (e : Expr (fOps B0) Γ (.opt a))
    {n : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) Γ t} {s : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) (a :: Γ) t}
    {Q : Env Δ → (Ty.prod (mTy t) (routerStTy ℓ Pt)).denote → Prop} {Bn Bs : ℕ}
    (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (cP B0 e) (evalEnvMap envMap ρ))
    (hn : FSOK stage la sIdx qep' qR B0 envMap rExpr (fun ρ => P ρ ∧ (cP B0 e).eval (evalEnvMap envMap ρ) = none) n Q Bn)
    (hs : FSOKg stage la sIdx qep' qR B0 (a :: Γ) (liftEnv1 (a := mTy a) envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mTy a :: Δ) => P (envTl ρ') ∧ (cP B0 e).eval (evalEnvMap envMap (envTl ρ')) = some (envHd ρ'))
      s (fun ρ' y => Q (envTl ρ') y) Bs) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.caseOpt e n s) Q (max Bn Bs) :=
  SubstSrcOK.caseOpt_noOp_fs hwEnv e heNo heFit hn hs

private theorem caseSum_noOp_fs_cka {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u} {rExpr : Expr aOps Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (e : Expr (fOps B0) Γ (.sum a b))
    {l : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) (a :: Γ) t} {r : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) (b :: Γ) t}
    {Q : Env Δ → (Ty.prod (mTy t) (routerStTy ℓ Pt)).denote → Prop} {Bl Br : ℕ}
    (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (cP B0 e) (evalEnvMap envMap ρ))
    (hl : FSOKg stage la sIdx qep' qR B0 (a :: Γ) (liftEnv1 (a := mTy a) envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mTy a :: Δ) => P (envTl ρ') ∧ (cP B0 e).eval (evalEnvMap envMap (envTl ρ')) = .inl (envHd ρ'))
      l (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : FSOKg stage la sIdx qep' qR B0 (b :: Γ) (liftEnv1 (a := mTy b) envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mTy b :: Δ) => P (envTl ρ') ∧ (cP B0 e).eval (evalEnvMap envMap (envTl ρ')) = .inr (envHd ρ'))
      r (fun ρ' y => Q (envTl ρ') y) Br) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.caseSum e l r) Q (max Bl Br) :=
  SubstSrcOK.caseSum_noOp_fs hwEnv e heNo heFit hl hr

private theorem sessOK_of_noOp_fs {B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {P₀ : Env (mCtx Γ) → Prop} (e : Expr (fOps B0) Γ t) (heNo : noOpExpr e = true)
    (heFit : ∀ ρM, P₀ ρM → exprFitsW w (aEnc ℓ Pt) (cP B0 e) ρM) :
    SessOK w (aEnc ℓ Pt) Ans Wd P₀ (lRE0 (cP B0 e)) (fun ρM y => y = (cP B0 e).eval ρM) 0 :=
  Fig8LiftReSOK.SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ (noOpExpr_compilePureAuxExpr (fsPB B0) e heNo))
    (fun ρM hp _ => heFit ρM hp) (fun _ _ _ => rfl)
    (fun ρM _ _ => le_of_eq (exprWork_of_noOpExpr _ _ (noOpExpr_compilePureAuxExpr (fsPB B0) e heNo) ρM))

omit [SampleableType Pt] in
private theorem hsSetBook_stepInv {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    (HPrefix : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop)
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) {cntCap u : ℕ}
    {h : (mTy (hsBookTailTy t1 t2 t3)).denote} {r : (routerStTy ℓ Pt).denote}
    (hhFit : ValFitsW w (aEnc ℓ Pt) (mTy (hsBookTailTy t1 t2 t3)) h)
    (hPref : HPrefix (h.1, h.2.1, h.2.2.1)) (hBkTbl : FsBookStrongTblOK ℓ cntCap Pt h.2.2.2.1) (hR : RInv u r)
    (sIdx0 : ℕ) (bkNew : (mTy (mBookTyAt ℓ Pt)).denote)
    (hbkFit : ValFitsW w (aEnc ℓ Pt) (mTy (mBookTyAt ℓ Pt)) bkNew)
    (hbkOK : FsBookStrongOK ℓ cntCap Pt bkNew) : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix RInv cntCap u
      (h.1, (h.2.1, (h.2.2.1, ((fun s => if s = sIdx0 then some bkNew else h.2.2.2.1 s), h.2.2.2.2)))) r := by
  refine ⟨⟨hhFit.1, hhFit.2.1, hhFit.2.2.1, fun s hsFit => ?_, hhFit.2.2.2.2⟩,
    hPref, fsBookStrongTblOK_set hBkTbl sIdx0 hbkOK, hR⟩
  dsimp only [ValFitsW]; by_cases hs : s = sIdx0
  · subst hs; simp only [↓reduceIte]; exact hbkFit
  · simp only [hs, ↓reduceIte]; exact hhFit.2.2.2.1 s hsFit

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem getBookAt_props {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {cntCap : ℕ}
    {h : (mTy (hsBookTailTy t1 t2 t3)).denote}
    (hhFit : ValFitsW w (aEnc ℓ Pt) (mTy (hsBookTailTy t1 t2 t3)) h)
    (hBkTbl : FsBookStrongTblOK ℓ cntCap Pt h.2.2.2.1) (sIdx0 : ℕ) (hsFit : Fits w sIdx0) :
    let bk : (mTy (mBookTyAt ℓ Pt)).denote := match h.2.2.2.1 sIdx0 with | none => (false, (0, [])) | some b => b
    ValFitsW w (aEnc ℓ Pt) (mTy (mBookTyAt ℓ Pt)) bk ∧ FsBookStrongOK ℓ cntCap Pt bk := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  rcases hget : h.2.2.2.1 sIdx0 with _ | b
  · exact ⟨⟨trivial, h0Fit, h0Fit, fun _ hm => nomatch hm⟩, ⟨Nat.zero_le _, Nat.zero_le _, fun _ hm => nomatch hm⟩⟩
  · have ht := hhFit.2.2.2.1 sIdx0 hsFit; rw [hget] at ht; exact ⟨ht, hBkTbl sIdx0 b hget⟩

omit [SampleableType Pt] in
private theorem hsSetBook_markCorr_stepInv {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    (HPrefix : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop)
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) {cntPre cntPost u : ℕ} (hCnt : cntPre ≤ cntPost)
    {h : (mTy (hsBookTailTy t1 t2 t3)).denote} {r : (routerStTy ℓ Pt).denote}
    (hhFit : ValFitsW w (aEnc ℓ Pt) (mTy (hsBookTailTy t1 t2 t3)) h)
    (hPref : HPrefix (h.1, h.2.1, h.2.2.1)) (hBkTbl : FsBookStrongTblOK ℓ cntPre Pt h.2.2.2.1) (hR : RInv u r)
    (sIdx0 : ℕ) (hsFit : Fits w sIdx0) :
    let bk0 : (mTy (mBookTyAt ℓ Pt)).denote := match h.2.2.2.1 sIdx0 with | none => (false, (0, [])) | some b => b
    FsHookStepInv (ℓ := ℓ) (w := w) HPrefix RInv cntPost u
      (h.1, (h.2.1, (h.2.2.1, ((fun s => if s = sIdx0 then some (true, bk0.2) else h.2.2.2.1 s), h.2.2.2.2)))) r := by
  have hBk := getBookAt_props hhFit hBkTbl sIdx0 hsFit
  exact hsSetBook_stepInv HPrefix RInv hhFit hPref (fsBookStrongTblOK_mono hCnt hBkTbl) hR sIdx0 _
    ⟨trivial, hBk.1.2⟩ (hBk.2.mono hCnt)

omit [SampleableType Pt] in
private theorem hsSetLfWin_stepInv {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    (HPrefix : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop)
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) {cntCap u : ℕ}
    {h : (mTy (hsBookTailTy t1 t2 t3)).denote} {r : (routerStTy ℓ Pt).denote}
    (hInv : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix RInv cntCap u h r) :
    FsHookStepInv (ℓ := ℓ) (w := w) HPrefix RInv cntCap u (h.1, (h.2.1, (h.2.2.1, (h.2.2.2.1, true)))) r :=
  ⟨⟨hInv.1.1, hInv.1.2.1, hInv.1.2.2.1, hInv.1.2.2.2.1, trivial⟩, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩

/-- Shared `.inl ss` local `CKAOp.fsSend` arm (`2 × shiftedBfsSendOpCap`). -/
private theorem fsSendInl_substSrcOK
    {n q : ℕ} {stage la : Bool} {sIdx qep' qR B0 B scPre scPost cntPre cntPost u0 uMax : ℕ}
    {serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ) serB mEqE hEqE mEqM hEqM)
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix1 : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} (hSc : scPre + 1 ≤ scPost) (hSc60 : scPost < 2 ^ 60)
    (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (ssE : Expr (fOps B0) Γ (.base .ss)) (hdrE : Expr (fOps B0) Γ ckaHdrT)
    (mE : Expr (fOps B0) Γ (.base .msg)) (h0E : Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hssNo : noOpExpr ssE = true) (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true) (hh0No : noOpExpr h0E = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (cP B0 ssE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 mE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 h0E) ρM ∧
      ((cP B0 ssE).eval ρM).2 ≤ scPre ∧ FsSendMsgOK ℓ Pt ((cP B0 mE).eval ρM) ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((cP B0 h0E).eval ρM) (rExpr.eval ρ)) :
    FSOKt stage la sIdx qep' qR B0 (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) (hsBookTailTy t1 t2 t3))
      envMap rExpr P
      (.ret (.pair (.some (.pair
        (.inl (u := .nat) (.fst (.op (O := fOps B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))
        (.snd (.op (O := fOps B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))) h0E))
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' ct, yr.1.1 = some (v', ct) → (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
      (2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) := by
  let P₀ : Env (mCtx Γ) → Prop := fun ρM =>
    ρM.get (auxV Γ) = (idOf .A, idOf .B) ∧
    exprFitsW w (aEnc ℓ Pt) (cP B0 ssE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧
    exprFitsW w (aEnc ℓ Pt) (cP B0 mE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 h0E) ρM ∧
    ((cP B0 ssE).eval ρM).2 ≤ scPre ∧ FsSendMsgOK ℓ Pt ((cP B0 mE).eval ρM)
  have hArg : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (lRE0 (cP B0 (.pair ssE (.pair hdrE mE))))
      (fun ρM v => v = ((cP B0 ssE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 mE).eval ρM)) 0 :=
    (liftReE_pair (sessOK_of_noOp_fs ssE hssNo fun _ h => h.2.1)
      (liftReE_pair (sessOK_of_noOp_fs hdrE hhdrNo fun _ h => h.2.2.1)
        (sessOK_of_noOp_fs mE hmNo fun _ h => h.2.2.2.1))).conseq
      (fun _ h => h) (fun _ _ _ ⟨h1, h2, h3⟩ => Prod.ext h1 (Prod.ext h2 h3)) (by omega)
  have hOp : SessOK w (aEnc ℓ Pt) Ans Wd P₀
      (lRE0 (cP B0 (.op (O := fOps B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))
      (fun ρM res => shiftedFsSendPost (sessOpByteCap ℓ) ((cP B0 ssE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 mE).eval ρM) res)
      (shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) :=
    (pureAux_op (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt)
      (fsPB B0) CKAOp.fsSend (P := P₀)
      (Pop := fun ρ => shiftedFsSendPre (fsSendByteCap ℓ) (fsSendByteCap ℓ) (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (Qop := fun ρ res => shiftedFsSendPost (sessOpByteCap ℓ) (envHd ρ) res) (a := .pair ssE (.pair hdrE mE))
      hArg (fun _ x hp hEq => by
        dsimp only [envTl_cons, envHd_cons, shiftedFsSendPre]; rw [hEq]
        obtain ⟨hpq, had⟩ := trans_msg_bytes_le hp.2.2.2.2.2.2
        exact ⟨⟨lt_of_le_of_lt ((Nat.add_le_add_right hp.2.2.2.2.2.1 1).trans hSc) hSc60,
          hpq.trans (by dsimp only [fsSendByteCap]; omega), had.trans (by dsimp only [fsSendByteCap]; omega)⟩, hp.1⟩)
      hOps.fsSend).conseq (fun _ h => h)
      (fun _ _ _ ⟨_, hEq, hPost⟩ => by dsimp only [fsPureAuxBundle, envTl_cons, envHd_cons] at *; rw [← hEq]; exact hPost)
      (Nat.zero_add _).le
  have hFull : SessOK w (aEnc ℓ Pt) Ans Wd P₀
      (lRE0 (cP B0 (.pair (.some (.pair
        (.inl (u := .nat) (.fst (.op (O := fOps B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))
        (.snd (.op (O := fOps B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))) h0E)))
      (fun ρM y => (∃ o1 o2, y.1 = some (.inl o1.1, o2.2) ∧
        shiftedFsSendPost (sessOpByteCap ℓ) ((cP B0 ssE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 mE).eval ρM) o1 ∧
        shiftedFsSendPost (sessOpByteCap ℓ) ((cP B0 ssE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 mE).eval ρM) o2) ∧
        y.2 = (cP B0 h0E).eval ρM)
      (2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) :=
    (liftReE_pair (liftReE_some (liftReE_pair (liftReE_inl (b := .nat) (liftReE_fst hOp)) (liftReE_snd hOp)))
      (sessOK_of_noOp_fs h0E hh0No fun _ h => h.2.2.2.2.1)).conseq (fun _ h => h)
      (fun _ _ _ h => by
        rcases h with ⟨⟨⟨w1, w2⟩, ⟨⟨v1, ⟨o1, ho1, rfl⟩, hw1⟩, ⟨o2, ho2, hw2⟩⟩, hy1⟩, hh⟩
        dsimp only at hw1 hw2
        exact ⟨⟨o1, o2, hy1.trans (congrArg some (congrArg₂ Prod.mk hw1 hw2)), ho1, ho2⟩, hh⟩) (by omega)
  exact SubstSrcOK.ret_fsPure hwEnv hrWire hFull
    (fun ρ hp hρ => by obtain ⟨f1, f2, f3, f4, hsc0, hm0, _⟩ := hPre ρ hp hρ; exact ⟨hAux ρ hp, f1, f2, f3, f4, hsc0, hm0⟩)
    (fun ρ y hp hρ ⟨⟨o1, o2, hEq1, ho1, ho2⟩, hhEq⟩ => by
      obtain ⟨_, _, _, _, hsc0, _, hH1⟩ := hPre ρ hp hρ
      refine ⟨hhEq ▸ fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ hH1, fun v' ct hSome => ?_⟩
      rw [hEq1] at hSome; rcases Prod.mk.inj (Option.some.inj hSome) with ⟨rfl, rfl⟩
      have hbc := OuterDFPrngOpsOpCap.sessOpByteCap_eq ℓ
      have hc20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
      have hlen : o2.2.2.1.1.length ≤ 2 * ℓ + 1820 := by rw [← hbc]; exact ho2.2.2
      exact ⟨fun x hx => by cases Sum.inl.inj hx; exact (le_trans (le_of_eq ho1.1) (Nat.add_le_add_right hsc0 1)).trans hSc,
        ⟨by rw [hc23]; omega, Or.inl ⟨lt_of_le_of_lt ((le_trans (le_of_eq ho2.2.1) (Nat.add_le_add_right hsc0 1)).trans hSc) hSc60,
          by rw [hc20]; omega⟩⟩⟩)

private theorem exprFitsW_notSafeChAndNotCorr {B0 Δcka epCap idxCap maxAccCap used : ℕ} {VpOK RecOK}
    (hEpDelta : Fits w (epCap + (2 + Δcka))) {Γ : List (Ty (prngSigAt ℓ Pt))}
    (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt))) (pE sCorrE : Expr (fOps B0) Γ .bool) (ρ : Env (mCtx Γ))
    (hctx : exprFitsW w (aEnc ℓ Pt) (cP B0 ctxE) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (cP B0 pE) ρ)
    (hsCorr : exprFitsW w (aEnc ℓ Pt) (cP B0 sCorrE) ρ)
    (hGs : GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK RecOK ((cP B0 ctxE).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (cP B0 (.and (.not (cSafeChE (2 + Δcka) ctxE pE)) (.not sCorrE))) ρ :=
  ⟨⟨⟨hctx, hp⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
    fun x hx => ⟨fits_mono (by omega) hEpDelta, fits_mono (Nat.add_le_add_right (hGs.tL_le x hx) (2 + Δcka)) hEpDelta⟩⟩, hsCorr⟩

/-- Shared `.tr`/`.ch` router query + `setBk` tail of both lazy-`.cs` and no-`.cs` `fsSend`. -/
private theorem fsSendTrChTail_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 scPost cntPre cntPost u1 u2 : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {qB : FSHdrTag → ℕ} (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hK : Fits w (fsAuthCapK ℓ)) (hsIdxFit : Fits w sIdx) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hCntStep : cntPre + 1 ≤ cntPost) (hCntFit : Fits w cntPost)
    (hu12 : u1 + 1 ≤ u2) (hu2 : u2 ≤ uMax) (hu1_60 : u1 + 1 < 2 ^ 60)
    (hRMono : ∀ ⦃a b : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, a ≤ b → b ≤ uMax → RInv a r0 → RInv b r0)
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix1 : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (pairE : Expr (fOps B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    (sIdxE : Expr (fOps B0) Γ .nat) (hdrE : Expr (fOps B0) Γ ckaHdrT) (mE : Expr (fOps B0) Γ (.base .msg))
    (sIdxChE : Expr (fOps B0) (.prod (.base .msg) (.base .msg) :: Γ) .nat)
    (hdrChE : Expr (fOps B0) (.prod (.base .msg) (.base .msg) :: Γ) ckaHdrT)
    (hNoneE : Expr (fOps B0) (.opt (.base .ct) :: Γ) (hsBookTailTy t1 t2 t3))
    (sIdxSomeE : Expr (fOps B0) (.base .ct :: .opt (.base .ct) :: Γ) .nat)
    (hSomeE : Expr (fOps B0) (.base .ct :: .opt (.base .ct) :: Γ) (hsBookTailTy t1 t2 t3))
    (hdrSomeE : Expr (fOps B0) (.base .ct :: .opt (.base .ct) :: Γ) ckaHdrT)
    (hpairNo : noOpExpr pairE = true) (hsIdxNo : noOpExpr sIdxE = true) (hhdrNo : noOpExpr hdrE = true)
    (hmNo : noOpExpr mE = true) (hhNoneNo : noOpExpr hNoneE = true)
    (hsIdxSomeNo : noOpExpr sIdxSomeE = true) (hhSomeNo : noOpExpr hSomeE = true) (hhdrSomeNo : noOpExpr hdrSomeE = true)
    (hsIdxSomeAuto : isAutoFitsZero sIdxSomeE = true) (hhSomeAuto : isAutoFitsZero hSomeE = true)
    (hhdrSomeAuto : isAutoFitsZero hdrSomeE = true) {P : Env Δ → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let ρM := evalEnvMap envMap ρ
      let s0 := (cP B0 sIdxE).eval ρM
      let hdr0 := (cP B0 hdrE).eval ρM
      let m0 := (cP B0 mE).eval ρM
      (cP B0 pairE).eval ρM = none ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 pairE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 sIdxE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 mE) ρM ∧
      Fits w s0 ∧ ValFitsW w (aEnc ℓ Pt) (mTy ckaHdrT) hdr0 ∧ FsSendMsgOK ℓ Pt m0 ∧
      ∃ h1, FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u1 h1 (rExpr.eval ρ) ∧
        (∀ qtr, exprFitsW w (aEnc ℓ Pt) (cP B0 hNoneE) (.cons qtr ρM) ∧ (cP B0 hNoneE).eval (.cons qtr ρM) = h1) ∧
        (∀ ct qtr, (cP B0 sIdxSomeE).eval (.cons ct (.cons qtr ρM)) = s0 ∧
          (cP B0 hSomeE).eval (.cons ct (.cons qtr ρM)) = h1 ∧
          (cP B0 hdrSomeE).eval (.cons ct (.cons qtr ρM)) = hdr0)) :
    FSOKt stage la sIdx qep' qR B0 (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) (hsBookTailTy t1 t2 t3))
      envMap rExpr P
      (.bind (.caseOpt pairE
          (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.tr (.pair sIdxE (.pair hdrE mE)))
          (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ch (.pair sIdxChE (.pair hdrChE .v0))))
        (.caseOpt .v0 (.ret (.pair .none hNoneE))
          (.ret (.pair (.some (.pair (.inr sIdxSomeE) .v0))
            (setBkE hSomeE sIdxSomeE (.pair (.fst (getBkE hSomeE sIdxSomeE))
              (.pair (.add (.fst (.snd (getBkE hSomeE sIdxSomeE))) (.nat 1))
                (.cons (.pair (.add (.fst (.snd (getBkE hSomeE sIdxSomeE))) (.nat 1)) (.pair hdrSomeE .v0))
                  (.snd (.snd (getBkE hSomeE sIdxSomeE)))))))))))
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost u2 yr.1.2 yr.2 ∧
        ∀ v' ct, yr.1.1 = some (v', ct) → (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
      (max (qB .tr) (qB .ch) + max 0 0) := by
  have h1Fit : Fits w 1 := fits_mono (by omega) hCntFit
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨hpairNone, fpair, fsIdx, fhdr, fm, hsIdx0Fit, hhdr0Vf, hm0OK, h1, hInv1, hhNone, hSomeEv⟩ := hPre ρ₀ hp₀ hρ₀
  refine SubstSrcOK.bind
    (Qa := fun _ qtr => RInv u2 qtr.2 ∧ ValFitsW w (aEnc ℓ Pt) (.opt (lctT (ℓ := ℓ) (Pt := Pt))) qtr.1 ∧
      ∀ ct, qtr.1 = some ct → FsSendCtOK ℓ q n Pt ct) ?_ ?_
  · refine SubstSrcOK.caseOpt_noOp_fs hwEnv pairE hpairNo
      (fun _ hEq _ => by subst hEq; exact fpair) ?_ ?_
    · refine (SubstSrcOK.withValFitsW (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0) (Γ := Γ) hc .tr u1
        envMap rExpr (.pair sIdxE (.pair hdrE mE)) hwEnv (by simp [noOpExpr, hsIdxNo, hhdrNo, hmNo]) hrWire
        (Q := fun _ y => RInv u2 y.2 ∧ ∀ ct, y.1 = some ct → FsSendCtOK ℓ q n Pt ct)
        (fun ρ ⟨hEq, _⟩ => by subst ρ; rw [compilePureAuxExpr_fsMulti_eq_fsPure]; exact ⟨fsIdx, fhdr, fm⟩)
        (fun ρ ⟨hEq, _⟩ => by
          subst ρ; rw [compilePureAuxExpr_fsMulti_eq_fsPure]
          exact ⟨⟨hu12.trans hu2, hsIdxFit, hsIdx0Fit, localRouterIn_tr_of_sendMsgOK hK hPt _ _ hhdr0Vf.1 hm0OK⟩, hInv1.2.2.2⟩)
        (fun _ _ _ hqp hri => ⟨hRMono hu12 hu2 hri, fun ct hct => fsSendCtOK_of_qPost_tr hAns hu1_60 _ ct (hct ▸ hqp)⟩))).conseq
        (fun _ h => h) (fun _ _ _ ⟨⟨hri, hct⟩, hvf⟩ => ⟨hri, hvf.1, hct⟩) le_rfl
    · exact SubstSrcOK.of_false _ fun ρ' ⟨hEq, hSome⟩ => by
        rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [envTl_cons] at hEq hSome; subst hEq; rw [hpairNone] at hSome; cases hSome
  · refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst hwEnv) .v0 rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ (by simp [noOpExpr, hhNoneNo])
        (by fs_prep; rintro ρ1 ⟨⟨hEq, _⟩, _⟩ _; rcases ρ1 with _ | ⟨⟨qtr1, r2⟩, ρ⟩; fs_dunlift; subst ρ
            dsimp only [compilePureAuxExpr, exprFitsW]; exact ⟨trivial, (hhNone qtr1).1⟩)
        (by fs_prep; rintro ρ1 ⟨⟨hEq, hR2, _, _⟩, _⟩ _; rcases ρ1 with _ | ⟨⟨qtr1, r2⟩, ρ⟩; fs_dunlift; subst ρ
            dsimp only [compilePureAuxExpr, Expr.eval]; rw [(hhNone qtr1).2]
            exact ⟨⟨hInv1.1, hInv1.2.1, fsBookStrongTblOK_mono (Nat.le_of_succ_le hCntStep) hInv1.2.2.1, hR2⟩, fun _ _ h => nomatch h⟩)
    · have hBkAuto : isAutoFitsZero (getBkE hSomeE sIdxSomeE) = true := by
        simp [isAutoFitsZero, Expr.v0, hhSomeAuto, hsIdxSomeAuto]
      have hAutoFit : ∀ ρM, exprFitsW w (aEnc ℓ Pt) (cP B0 (getBkE hSomeE sIdxSomeE)) ρM := fun ρM =>
        exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ hBkAuto) ρM
      have hBkProps := getBookAt_props hInv1.1 hInv1.2.2.1 _ hsIdx0Fit; dsimp only at hBkProps
      exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _
        (by simp [noOpExpr, Expr.v0, hsIdxSomeNo, hhSomeNo, hhdrSomeNo])
        (by
          fs_prep; rintro ρ2 ⟨⟨hEq, _⟩, _⟩ _; rcases ρ2 with _ | ⟨ct, _ | ⟨⟨qtr1, r2⟩, ρ⟩⟩; fs_dunlift; subst ρ
          obtain ⟨hsEv, hhEv, _⟩ := hSomeEv ct qtr1
          have hStepFit : ∀ {k : ℕ}, k ≤ cntPre → Fits w (k + 1) := fun hk => fits_mono ((Nat.add_le_add_right hk 1).trans hCntStep) hCntFit
          have hF : exprFitsW w (aEnc ℓ Pt) (cP B0 sIdxSomeE) (.cons ct (.cons qtr1 ρM₀)) :=
            exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ hsIdxSomeAuto) _
          have hFh : exprFitsW w (aEnc ℓ Pt) (cP B0 hSomeE) (.cons ct (.cons qtr1 ρM₀)) :=
            exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ hhSomeAuto) _
          have hFhdr : exprFitsW w (aEnc ℓ Pt) (cP B0 hdrSomeE) (.cons ct (.cons qtr1 ρM₀)) :=
            exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ hhdrSomeAuto) _
          dsimp only [setBkE, compilePureAuxExpr, exprFitsW, Expr.v0]
          refine ⟨⟨hF, trivial⟩, hFh, hFh, hFh, ⟨hFh, hF, hAutoFit _,
            ⟨⟨hAutoFit _, h1Fit, ?_⟩, ⟨⟨hAutoFit _, h1Fit, ?_⟩, ⟨hFhdr, trivial⟩⟩, hAutoFit _, ?_⟩⟩, hFh⟩
          · dsimp only [compilePureAuxExpr, Expr.eval, mapVarAux, Env.get_cons_zero]; rw [hhEv, hsEv]
            rcases hget : h1.2.2.2.1 ((cP B0 sIdxE).eval ρM₀) with _ | b <;> (rw [hget] at hBkProps; exact hStepFit hBkProps.2.1)
          · dsimp only [compilePureAuxExpr, Expr.eval, mapVarAux, Env.get_cons_zero]; rw [hhEv, hsEv]
            rcases hget : h1.2.2.2.1 ((cP B0 sIdxE).eval ρM₀) with _ | b <;> (rw [hget] at hBkProps; exact hStepFit hBkProps.2.1)
          · dsimp only [compilePureAuxExpr, Expr.eval, mapVarAux, Env.get_cons_zero]; rw [hhEv, hsEv]
            rcases hget : h1.2.2.2.1 ((cP B0 sIdxE).eval ρM₀) with _ | b <;> (rw [hget] at hBkProps; exact hStepFit hBkProps.2.2.1))
        (by
          fs_prep; rintro ρ2 ⟨⟨hEq, hR2, hvfOpt, hCtPost⟩, hSome⟩ _; rcases ρ2 with _ | ⟨ct, _ | ⟨⟨qtr1, r2⟩, ρ⟩⟩
          dsimp only [envTl_cons, envHd_cons] at hEq hR2 hvfOpt hCtPost hSome; subst ρ
          fs_unlift; (repeat first | rw [evalEnvMap_liftEnv1] at hSome | rw [evalEnvMap_liftEnvFst] at hSome)
          dsimp only [compilePureAuxExpr, Expr.v0, Expr.eval, mapVarAux, Env.get_cons_zero] at hSome
          have hctOK : FsSendCtOK ℓ q n Pt ct := hCtPost ct hSome
          have hctVf : ValFitsW w (aEnc ℓ Pt) (lctT (ℓ := ℓ) (Pt := Pt)) ct := by rw [hSome] at hvfOpt; exact hvfOpt
          obtain ⟨hsEv, hhEv, hhdrEv⟩ := hSomeEv ct qtr1
          refine ⟨?_, fun v' ct' hOutEq => ?_⟩
          · dsimp only [setBkE, getBkE, compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero]
            rw [hhEv, hsEv, hhdrEv]
            rcases hget : h1.2.2.2.1 ((cP B0 sIdxE).eval ρM₀) with _ | b <;>
              (rw [hget] at hBkProps;
               have hCnt1Fit := fits_mono ((Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep) hCntFit;
               have hLen1Fit := fits_mono ((Nat.add_le_add_right hBkProps.2.2.1 1).trans hCntStep) hCntFit;
               refine hsSetBook_stepInv HPrefix1 RInv hInv1.1 hInv1.2.1
                 (fsBookStrongTblOK_mono (Nat.le_of_succ_le hCntStep) hInv1.2.2.1) hR2 _ _
                 ⟨trivial, hCnt1Fit, hLen1Fit, fun e he => by
                   rcases List.mem_cons.mp he with rfl | hm; exact ⟨hCnt1Fit, hhdr0Vf, hctVf⟩; exact hBkProps.1.2.2.2 e hm⟩
                 ⟨(Nat.add_le_add_right hBkProps.2.1 1).trans hCntStep,
                  (Nat.add_le_add_right hBkProps.2.2.1 1).trans hCntStep, fun e he => by
                   rcases List.mem_cons.mp he with rfl | hm; exact hctOK.1; exact hBkProps.2.2.2 e hm⟩)
          · dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hOutEq
            rcases Prod.mk.inj (Option.some.inj hOutEq) with ⟨rfl, rfl⟩
            exact ⟨(fun _ hx => nomatch hx), hctOK⟩)

/-- Unified `fsSend` body certificate (`lazyCs = true`: `fsMultiFsSendC Δcka false` & `fsMultiDFBucketFsSendC`;
`lazyCs = false`: `fsMultiFsSendC Δcka true`). -/
private theorem fsSendCore_substSrcOK (lazyCs : Bool) {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 B Δcka epCap idxCap maxAccCap used tcPre scPre scPost skPre cntPre cntPost u0 : ℕ}
    {serB mEqE hEqE mEqM hEqM : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ) serB mEqE hEqE mEqM hEqM)
    (hK : Fits w (fsAuthCapK ℓ)) (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hSc : scPre + 1 ≤ scPost) (hSc60 : scPost < 2 ^ 60)
    (hCntStep : cntPre + 1 ≤ cntPost) (hCntFit : Fits w cntPost) (hu2 : u0 + 2 ≤ uMax) (hu60 : u0 + 2 < 2 ^ 60)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix1 : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hE : Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (tE : Expr (fOps B0) Γ .nat)
    (vE : Expr (fOps B0) Γ (.sum (.base .ss) .nat)) (hdrE : Expr (fOps B0) Γ ckaHdrT)
    (mE : Expr (fOps B0) Γ (.base .msg)) (pairE : Expr (fOps B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (hpNo : noOpExpr pE = true) (_htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true)
    (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (cP B0 hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 vE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 mE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 pairE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((cP B0 hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((cP B0 ctxE).eval ρM) ∧
      (∀ x, (cP B0 vE).eval ρM = .inl x → x.2 ≤ scPre) ∧
      FsSendMsgOK ℓ Pt ((cP B0 mE).eval ρM) ∧ (cP B0 pairE).eval ρM = none) :
    let inrBody : Comp (fOps B0) fsMultiHdrI (.nat :: fsSendTupTy t1 t2 t3 :: Γ)
        (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) (hsBookTailTy t1 t2 t3)) :=
      if lazyCs then
        .bind (.ite (.and (.not (cSafeChE (2 + Δcka) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))
              (.not (.fst (getBkE (.fst .v1) .v0))))
            (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit)) (.caseOpt .v0
              (.ret (.pair (.bool false) (.fst .v2)))
              (.ret (.pair (.bool true) (setBkE (.fst .v3) .v2 (.pair (.bool true)
                (.pair (.fst (.snd (getBkE (.fst .v3) .v2))) (.snd (.snd (getBkE (.fst .v3) .v2))))))))))
            (.ret (.pair (.bool true) (.fst .v1))))
          (.ite (.not (.fst .v0)) (.ret (.pair .none (.snd .v0))) (.bind
            (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))
              (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.tr (.pair .v1
                (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))))
              (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ch (.pair .v2
                (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) .v0))))
            (.caseOpt .v0 (.ret (.pair .none (.snd .v1))) (.ret (.pair (.some (.pair (.inr .v3) .v0))
              (setBkE (.snd .v2) .v3 (.pair (.fst (getBkE (.snd .v2) .v3))
                (.pair (.add (.fst (.snd (getBkE (.snd .v2) .v3))) (.nat 1))
                  (.cons (.pair (.add (.fst (.snd (getBkE (.snd .v2) .v3))) (.nat 1))
                    (.pair (.fst (.snd (.snd (.snd (.snd .v4))))) .v0))
                    (.snd (.snd (getBkE (.snd .v2) .v3))))))))))))
      else
        .ite (.and (.not (cSafeChE (2 + Δcka) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))
            (.not (.fst (getBkE (.fst .v1) .v0))))
          (.ret (.pair .none (.fst .v1)))
          (.bind (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))
              (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.tr (.pair .v0
                (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))
              (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ch (.pair .v1
                (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) .v0))))
            (.caseOpt .v0 (.ret (.pair .none (.fst .v2))) (.ret (.pair (.some (.pair (.inr .v2) .v0))
              (setBkE (.fst .v3) .v2 (.pair (.fst (getBkE (.fst .v3) .v2))
                (.pair (.add (.fst (.snd (getBkE (.fst .v3) .v2))) (.nat 1))
                  (.cons (.pair (.add (.fst (.snd (getBkE (.fst .v3) .v2))) (.nat 1))
                    (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) .v0))
                    (.snd (.snd (getBkE (.fst .v3) .v2)))))))))))
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.bind (.ret (.pair hE (.pair ctxE (.pair pE (.pair vE (.pair hdrE (.pair mE pairE)))))))
        (.caseSum (.fst (.snd (.snd (.snd .v0)))) (.ret (.pair (.some (.pair
            (.inl (u := .nat) (.fst (.op (O := fOps B0) CKAOp.fsSend (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
              (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))))
            (.snd (.op (O := fOps B0) CKAOp.fsSend (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
              (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))))) (.fst .v1))) inrBody))
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' ct, yr.1.1 = some (v', ct) → (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
      (qB .cs + max (qB .tr) (qB .ch) + 2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) := by
  intro inrBody
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, fctx, fp, _, fv, fhdr, fm, fpair, hInv0, hGs0, hvInl, hmOK, hpairNone⟩ := hPre ρ₀ hp₀ hρ₀
  have hhdrVf := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fhdr
  have hvVf := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fv
  refine SubstSrcOK.le_work
    (B := 0 + max (2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ))
      (qB .cs + (max (qB .tr) (qB .ch) + max 0 0))) (by omega) ?_
  refine SubstSrcOK.bind
    (Qa := fun _ tup => tup.1 = ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 pE).eval ρM₀,
      (cP B0 vE).eval ρM₀, (cP B0 hdrE).eval ρM₀, (cP B0 mE).eval ρM₀, (cP B0 pairE).eval ρM₀) ∧ tup.2 = rExpr.eval ρ₀)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, hpNo, hvNo, hhdrNo, hmNo, hpairNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, fp, fv, fhdr, fm, fpair⟩)
      (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩)) ?_
  refine SubstSrcOK.caseSum_noOp_fs (isWireOnly_liftEnvFst hwEnv) (.fst (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial) ?_ ?_
  · exact fsSendInl_substSrcOK (Γ := .base .ss :: fsSendTupTy t1 t2 t3 :: Γ) hOps hSc hSc60 (Nat.le_of_succ_le hCntStep) hu2 hRMono
      (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) (.fst .v1)
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl rfl
      (by fs_prep; rintro ρ2 ⟨⟨hEq, _⟩, _⟩; rcases ρ2 with _ | ⟨_, _ | ⟨_, ρ⟩⟩; fs_dunlift; subst ρ; exact hAux ρ₀ hp₀)
      (by fs_prep; rintro ρ2 ⟨⟨hEq, htupEq, hrEq⟩, hInl⟩ _; rcases ρ2 with _ | ⟨ss, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq
          (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl); fs_unlift
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hInl ⊢
          rw [htupEq] at hInl ⊢; exact ⟨trivial, trivial, trivial, trivial, hvInl ss hInl, hmOK, hInv0⟩)
  · have hCondFit : ∀ ρ2 : Env (mTy .nat :: .prod (mTy (fsSendTupTy t1 t2 t3)) (routerStTy ℓ Pt) :: Δ),
        ((envTl (envTl ρ2) = ρ₀ ∧ (envHd (envTl ρ2)).1 = ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 pE).eval ρM₀,
            (cP B0 vE).eval ρM₀, (cP B0 hdrE).eval ρM₀, (cP B0 mE).eval ρM₀, (cP B0 pairE).eval ρM₀) ∧
            (envHd (envTl ρ2)).2 = rExpr.eval ρ₀) ∧
          (cP B0 (.fst (.snd (.snd (.snd .v0))) : Expr (fOps B0) (fsSendTupTy t1 t2 t3 :: Γ) _)).eval
            (evalEnvMap (liftEnvFst envMap) (envTl ρ2)) = .inr (envHd ρ2)) →
        exprFitsW w (aEnc ℓ Pt) (cP B0 (.and (.not (cSafeChE (2 + Δcka) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))
          (.not (.fst (getBkE (.fst .v1) .v0))))) (evalEnvMap (liftEnv1 (liftEnvFst envMap)) ρ2) := by
      rintro ρ2 ⟨⟨hEq, htupEq, _⟩, _⟩; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
      dsimp only [envTl_cons, envHd_cons] at *; subst ρ; fs_unlift
      exact exprFitsW_notSafeChAndNotCorr hEpDelta _ _ _ _ trivial trivial
        (exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
        (by rw [htupEq]; exact hGs0)
    have hInrFit : ∀ (sIdx' : ℕ) (tup : (mTy (fsSendTupTy t1 t2 t3)).denote) (r0 : (routerStTy ℓ Pt).denote),
        tup = ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 pE).eval ρM₀, (cP B0 vE).eval ρM₀,
          (cP B0 hdrE).eval ρM₀, (cP B0 mE).eval ρM₀, (cP B0 pairE).eval ρM₀) →
        (cP B0 (.fst (.snd (.snd (.snd .v0))) : Expr (fOps B0) (fsSendTupTy t1 t2 t3 :: Γ) _)).eval
          (evalEnvMap (liftEnvFst envMap) (.cons (tup, r0) ρ₀)) = .inr sIdx' → Fits w sIdx' := by
      intro sIdx' tup r0 htupEq hInr
      rw [evalEnvMap_liftEnvFst] at hInr
      dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hInr
      rw [htupEq] at hInr; dsimp only at hInr; have hv := hvVf; rw [hInr] at hv; exact hv
    cases lazyCs
    · dsimp only [inrBody, Bool.false_eq_true, ↓reduceIte]
      refine SubstSrcOK.le_work (B := max 0 (max (qB .tr) (qB .ch) + max 0 0)) (by omega) ?_
      refine SubstSrcOK.ite_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) _ rfl
        (fun ρ2 hp2 _ => hCondFit ρ2 (by fs_prep at hp2; exact hp2)) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (by fs_prep; rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
              dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq; fs_unlift
              dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.eval]
              rw [htupEq]; exact ⟨fsHookStepInv_hr12 (Nat.le_of_succ_le hCntStep) (Nat.le_add_right u0 2) hu2 hRMono _ _ hInv0, fun _ _ h => nomatch h⟩)
      · exact fsSendTrChTail_substSrcOK (Γ := .nat :: fsSendTupTy t1 t2 t3 :: Γ) hc hAns hK hsIdxFit hPt hCntStep hCntFit (by omega : u0 + 1 ≤ u0 + 2) hu2 (by omega) hRMono
          (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl
          (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0 (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
          .v1 (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst .v2) .v2 (.fst .v3) (.fst (.snd (.snd (.snd (.snd .v3)))))
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by fs_prep; rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, hInr⟩, _⟩ _; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
              dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq
              have hs0F := hInrFit sIdx' tup (rExpr.eval ρ₀) htupEq hInr
              fs_unlift; dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
              rw [htupEq]; refine ⟨hpairNone, trivial, trivial, trivial, trivial, hs0F, hhdrVf, hmOK, (cP B0 hE).eval ρM₀, hInv0, fun _ => ⟨trivial, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩)
    · dsimp only [inrBody, ↓reduceIte]
      refine SubstSrcOK.le_work (B := max (qB .cs + max 0 0) 0 + max 0 (max (qB .tr) (qB .ch) + max 0 0)) (by omega) ?_
      refine SubstSrcOK.bind (Qa := fun _ okh => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh.1.2 okh.2) ?_ ?_
      · refine SubstSrcOK.ite_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) _ rfl
          (fun ρ2 hp2 _ => hCondFit ρ2 (by fs_prep at hp2; exact hp2)) ?_ ?_
        · refine SubstSrcOK.bind (Qa := fun _ qcs => RInv (u0 + 1) qcs.2)
            (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0) (Γ := .nat :: fsSendTupTy t1 t2 t3 :: Γ) hc .cs u0
              (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) (.pair .v0 .unit)
              (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl
              (fun _ _ => by fs_prep; exact ⟨trivial, trivial⟩)
              (by fs_prep; rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, hInr⟩, _⟩; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
                  dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq
                  have hs0F := hInrFit sIdx' tup (rExpr.eval ρ₀) htupEq hInr
                  rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact ⟨⟨by omega, hsIdxFit, hs0F, trivial⟩, hInv0.2.2.2⟩)
              (fun _ _ _ _ hri => hri)) ?_
          refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
            .v0 rfl (fun _ _ _ => trivial) ?_ ?_
          · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl
              (fun _ _ _ => ⟨trivial, trivial⟩)
              (by fs_prep; rintro ρ3 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR1⟩, _⟩ _; rcases ρ3 with _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
                  dsimp only [envTl_cons, envHd_cons] at *; subst ρ; fs_unlift
                  dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v2, Expr.eval]
                  rw [htupEq]; exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1, hR1⟩)
          · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))) rfl _
              (by simp [noOpExpr, Expr.v0, Expr.v2, Expr.v3])
              (by fs_prep; rintro ρ4 _ _; rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩; fs_dunlift
                  exact exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
              (by fs_prep; rintro ρ4 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR1⟩, _⟩ hρ4
                  rcases ρ4 with _ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
                  dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst tup; fs_unlift
                  dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, setBkE, getBkE, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, Expr.eval]
                  have hM := hsSetBook_markCorr_stepInv HPrefix1 RInv le_rfl hInv0.1 hInv0.2.1 hInv0.2.2.1 hR1 sIdx' hρ4.2.2.1
                  rcases hget : ((cP B0 hE).eval ρM₀).2.2.2.1 sIdx' with _ | b <;> (dsimp only at hM; rw [hget] at hM; exact hM))
        · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
            (by fs_prep; rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
                dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq; fs_unlift
                dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.eval]
                rw [htupEq]; exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1, hRMono (by omega) (by omega) hInv0.2.2.2⟩)
      · refine SubstSrcOK.ite_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))
          (.not (.fst .v0)) rfl (fun _ _ _ => trivial) ?_ ?_
        · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl
            (fun _ _ _ => ⟨trivial, trivial⟩)
            (by fs_prep; rintro ρ3 ⟨⟨_, hInv1⟩, _⟩ _; rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _⟩; fs_dunlift
                exact ⟨fsHookStepInv_hr12 (Nat.le_of_succ_le hCntStep) (Nat.add_le_add_left (by decide : 1 ≤ 2) u0) hu2 hRMono _ _ hInv1, fun _ _ h => nomatch h⟩)
        · exact fsSendTrChTail_substSrcOK (Γ := .prod .bool (hsBookTailTy t1 t2 t3) :: .nat :: fsSendTupTy t1 t2 t3 :: Γ)
            hc hAns hK hsIdxFit hPt hCntStep hCntFit le_rfl hu2 hu60 hRMono
            (liftEnvFst (liftEnv1 (liftEnvFst envMap))) (.snd (.var .zero))
            (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl
            (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))) .v1 (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
            .v2 (.fst (.snd (.snd (.snd (.snd .v3))))) (.snd .v1) .v3 (.snd .v2) (.fst (.snd (.snd (.snd (.snd .v4)))))
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by fs_prep; rintro ρ3 ⟨⟨⟨⟨hEq, htupEq, _⟩, hInr⟩, hInv1⟩, _⟩ _; rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
                dsimp only [envTl_cons, envHd_cons] at *; subst ρ
                have hs0F := hInrFit sIdx' tup r0 htupEq hInr
                fs_unlift; dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
                rw [htupEq]; refine ⟨hpairNone, trivial, trivial, trivial, trivial, hs0F, hhdrVf, hmOK, okh1.2, hInv1, fun _ => ⟨trivial, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩)

/-- **`SubstSrcOK` for `fsMultiFsSendC Δcka la`** (`#56`, `mHsTyAt`, both `la = true` and `la = false`). -/
theorem fsMultiFsSendC_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 B Δcka epCap idxCap maxAccCap used tcPre scPre scPost skPre cntPre cntPost u0 : ℕ}
    {serB mEqE hEqE mEqM hEqM : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ) serB mEqE hEqE mEqM hEqM)
    (hK : Fits w (fsAuthCapK ℓ)) (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hSc : scPre + 1 ≤ scPost) (hSc60 : scPost < 2 ^ 60)
    (hCntStep : cntPre + 1 ≤ cntPost) (hCntFit : Fits w cntPost) (hu2 : u0 + 2 ≤ uMax) (hu60 : u0 + 2 < 2 ^ 60)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hE : Expr (fOps B0) Γ (mHsTyAt ℓ Pt)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (tE : Expr (fOps B0) Γ .nat)
    (vE : Expr (fOps B0) Γ (.sum (.base .ss) .nat)) (hdrE : Expr (fOps B0) Γ ckaHdrT)
    (mE : Expr (fOps B0) Γ (.base .msg)) (pairE : Expr (fOps B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (hpNo : noOpExpr pE = true) (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true)
    (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPB B0; let ρM := evalEnvMap envMap ρ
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
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2 ≤ scPre) ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧ (compilePureAuxExpr MP pairE).eval ρM = none) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (fsMultiFsSendC Δcka la hE ctxE pE tE vE hdrE mE pairE)
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' ct, yr.1.1 = some (v', ct) → (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
      (qB .cs + max (qB .tr) (qB .ch) + 2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) := by
  cases la
  · exact fsSendCore_substSrcOK true hc hAns hOps hK hsIdxFit hEpDelta hPt hSc hSc60 hCntStep
      hCntFit hu2 hu60 hRMono envMap rExpr hE ctxE pE tE vE hdrE mE pairE hwEnv hrWire
      hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux hPre
  · exact fsSendCore_substSrcOK false hc hAns hOps hK hsIdxFit hEpDelta hPt hSc hSc60 hCntStep
      hCntFit hu2 hu60 hRMono envMap rExpr hE ctxE pE tE vE hdrE mE pairE hwEnv hrWire
      hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux hPre

/-- **`SubstSrcOK` for `fsMultiDFBucketFsSendC Δcka laAux`** (`#59`, `mbHsTyAt`). -/
theorem fsMultiDFBucketFsSendC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 B Δcka epCap idxCap maxAccCap used tcPre scPre scPost skPre cntPre cntPost u0 : ℕ}
    {serB mEqE hEqE mEqM hEqM : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ) serB mEqE hEqE mEqM hEqM)
    (hK : Fits w (fsAuthCapK ℓ)) (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hSc : scPre + 1 ≤ scPost) (hSc60 : scPost < 2 ^ 60)
    (hCntStep : cntPre + 1 ≤ cntPost) (hCntFit : Fits w cntPost) (hu2 : u0 + 2 ≤ uMax) (hu60 : u0 + 2 < 2 ^ 60)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hE : Expr (fOps B0) Γ (mbHsTyAt ℓ Pt)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (tE : Expr (fOps B0) Γ .nat)
    (vE : Expr (fOps B0) Γ (.sum (.base .ss) .nat)) (hdrE : Expr (fOps B0) Γ ckaHdrT)
    (mE : Expr (fOps B0) Γ (.base .msg)) (pairE : Expr (fOps B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (hpNo : noOpExpr pE = true) (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true)
    (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPB B0; let ρM := evalEnvMap envMap ρ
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
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2 ≤ scPre) ∧
      FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧ (compilePureAuxExpr MP pairE).eval ρM = none) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (fsMultiDFBucketFsSendC Δcka laAux hE ctxE pE tE vE hdrE mE pairE)
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' ct, yr.1.1 = some (v', ct) → (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct)
      (qB .cs + max (qB .tr) (qB .ch) + 2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) :=
  fsSendCore_substSrcOK true hc hAns hOps hK hsIdxFit hEpDelta hPt hSc hSc60 hCntStep
    hCntFit hu2 hu60 hRMono envMap rExpr hE ctxE pE tE vE hdrE mE pairE hwEnv hrWire
    hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux hPre


/-! ## §4. Polymorphic `fsRecv` Hook Certificates (`fsMultiFsRecvC`, `fsMultiDFBucketPaperFsRecvC`) -/

/-- Shared `.inl rs` local `CKAOp.fsReceive B0` arm (`shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)`). -/
private theorem fsRecvInl_substSrcOK {n : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 maxAccCap cntPre cntPost u0 uMax pqB addrB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n) mEqE hEqE mEqM hEqM)
    (hBAcc : B0 ≤ maxAccCap) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax) {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {HPrefix1 : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (rsE : Expr (fOps B0) Γ (.base .rs)) (hdrE : Expr (fOps B0) Γ ckaHdrT) (ctE : Expr (fOps B0) Γ (.base .ct))
    (h0NoneE : Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3))
    (h0SomeE : Expr (fOps B0) (.prod (.base .rs) (.prod .nat (.base .msg)) :: Γ) (hsBookTailTy t1 t2 t3))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hrsNo : noOpExpr rsE = true) (hhdrNo : noOpExpr hdrE = true)
    (hctNo : noOpExpr ctE = true) (hh0NoneNo : noOpExpr h0NoneE = true) (hh0SomeNo : noOpExpr h0SomeE = true)
    (hh0SomeFit : ∀ x ρM, exprFitsW w (aEnc ℓ Pt) (cP B0 h0NoneE) ρM → exprFitsW w (aEnc ℓ Pt) (cP B0 h0SomeE) (.cons x ρM))
    (hh0SomeEval : ∀ x ρM, (cP B0 h0SomeE).eval (.cons x ρM) = (cP B0 h0NoneE).eval ρM)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let ρM := evalEnvMap envMap ρ; let rsVal := (cP B0 rsE).eval ρM; let ctVal := (cP B0 ctE).eval ρM
      exprFitsW w (aEnc ℓ Pt) (cP B0 rsE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 ctE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 h0NoneE) ρM ∧
      rsVal.2.1 < 2 ^ 60 ∧ (∀ p ∈ rsVal.2.2, p.1 < 2 ^ 60) ∧
      ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ ctVal.1 < 2 ^ 60 ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((cP B0 h0NoneE).eval ρM) (rExpr.eval ρ)) :
    FSOKt stage la sIdx qep' qR B0 (.prod (.opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))) (hsBookTailTy t1 t2 t3))
      envMap rExpr P
      (.caseOpt (.op (O := fOps B0) (CKAOp.fsReceive B0) (.pair rsE (.pair hdrE ctE)))
        (.ret (.pair (.some .none) h0NoneE))
        (.ret (.pair (.some (.some (.pair (.inl (u := .nat) (.fst .v0)) (.snd .v0)))) h0SomeE)))
      (fun ρ yr =>
        let rs0 := (cP B0 rsE).eval (evalEnvMap envMap ρ)
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤ rs0.2.2.length + maxForwardJumps)
      (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) := by
  let P₀ : Env (mCtx Γ) → Prop := fun ρM =>
    ρM.get (auxV Γ) = (idOf .A, idOf .B) ∧
    exprFitsW w (aEnc ℓ Pt) (cP B0 rsE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧
    exprFitsW w (aEnc ℓ Pt) (cP B0 ctE) ρM ∧
    ((cP B0 rsE).eval ρM).2.1 < 2 ^ 60 ∧ (∀ p ∈ ((cP B0 rsE).eval ρM).2.2, p.1 < 2 ^ 60) ∧
    ((cP B0 ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n ∧ ((cP B0 ctE).eval ρM).1 < 2 ^ 60
  have hArg : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (lRE0 (cP B0 (.pair rsE (.pair hdrE ctE))))
      (fun ρM y => y = ((cP B0 rsE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 ctE).eval ρM)) 0 :=
    (liftReE_pair (sessOK_of_noOp_fs rsE hrsNo fun _ h => h.2.1)
      (liftReE_pair (sessOK_of_noOp_fs hdrE hhdrNo fun _ h => h.2.2.1)
        (sessOK_of_noOp_fs ctE hctNo fun _ h => h.2.2.2.1))).conseq
      (fun _ h => h) (fun _ _ _ ⟨h1, h2, h3⟩ => Prod.ext h1 (Prod.ext h2 h3)) (by omega)
  have hOp : SessOK w (aEnc ℓ Pt) Ans Wd P₀
      (lRE0 (cP B0 (.op (O := fOps B0) (CKAOp.fsReceive B0) (.pair rsE (.pair hdrE ctE)))))
      (fun ρM res => shiftedFsRecvPost B0 B0 (fsRecvByteCap ℓ n) ((cP B0 rsE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 ctE).eval ρM) res)
      (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) :=
    (pureAux_op (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt)
      (fsPB B0) (CKAOp.fsReceive B0) (P := P₀)
      (Pop := fun ρ => shiftedFsRecvPre (fsRecvByteCap ℓ n) (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (Qop := fun ρ res => shiftedFsRecvPost B0 B0 (fsRecvByteCap ℓ n) (envHd ρ) res) (a := .pair rsE (.pair hdrE ctE))
      hArg (fun _ x hp hEq => by
        dsimp only [envTl_cons, envHd_cons]; subst hEq
        obtain ⟨hAux0, _, _, _, hr1, hr2, hc1, hc2⟩ := hp; exact ⟨⟨hc1, hc2, hr1, hr2⟩, hAux0⟩)
      hOps.fsReceive).conseq (fun _ h => h)
      (fun _ _ _ ⟨_, hEq, hPost⟩ => by dsimp only [fsPureAuxBundle, envTl_cons, envHd_cons] at *; rw [← hEq]; exact hPost)
      (Nat.zero_add _).le
  refine SubstSrcOK.le_work (B := shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n) + max 0 0) (by omega) ?_
  refine SubstSrcOK.caseOpt_fsPure hwEnv hOp (fun ρ hp hρ => by
      obtain ⟨f1, f2, f3, _, hr1, hr2, hc1, hc2, _⟩ := hPre ρ hp hρ; exact ⟨hAux ρ hp, f1, f2, f3, hr1, hr2, hc1, hc2⟩) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hh0NoneNo])
      (fun ρ ⟨hp, _⟩ hρ => ⟨trivial, (hPre ρ hp hρ).2.2.2.1⟩)
      (fun ρ ⟨hp, _⟩ hρ => ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ (hPre ρ hp hρ).2.2.2.2.2.2.2.2, fun _ _ _ h => nomatch h⟩)
  · exact SubstSrcOK.ret_noOp_fs (Γ := _ :: Γ) (isWireOnly_liftEnv1 hwEnv) ((isWireOnly_renameM _ _).trans hrWire) _
      (by simp [noOpExpr, Expr.v0, hh0SomeNo])
      (by fs_prep; rintro ρ' ⟨hp, _⟩ hρ'; rcases ρ' with _ | ⟨x, ρ⟩; rw [evalEnvMap_liftEnv1]
          exact ⟨⟨trivial, trivial⟩, hh0SomeFit x _ (hPre ρ hp hρ'.2).2.2.2.1⟩)
      (by fs_prep; rintro ρ' ⟨hp, hPost⟩ hρ'; rcases ρ' with _ | ⟨⟨rs', idx', pub, pl⟩, ρ⟩
          have hPre0 := hPre ρ hp hρ'.2; rw [evalEnvMap_liftEnv1]; erw [exprWk1_eval]
          dsimp only [exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
          rw [hh0SomeEval]; refine ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ hPre0.2.2.2.2.2.2.2.2, ?_⟩
          intro v' idx mOut hSome
          rcases Prod.mk.inj (Option.some.inj (Option.some.inj hSome)) with ⟨rfl, hRest⟩
          rcases Prod.mk.inj hRest with ⟨rfl, rfl⟩
          dsimp only [shiftedFsRecvPost] at hPost
          have hc60 : (2 : ℕ) ^ 60 ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
          exact ⟨hPost.2.2.2.1.trans hBAcc, lt_of_lt_of_le hPost.2.2.2.2.1 hc60, fsRecvMsgOK_of_bytes_sum hPost.2.2.2.2.2,
            fun x hx => by cases Sum.inl.inj hx; exact ⟨hPost.1, hPost.2.1⟩,
            hPost.2.2.1.trans (Nat.add_le_add_right (Nat.min_le_right _ _) _)⟩)

/-- Helper: `SessOK` for `fsTransFindE L (.snd (.snd (getBkE hE sIdxE))) (.pair hdrE ctE)` (`cntPre * 375000000`). -/
private theorem matched_sessOK {B0 L n cntPre pqB addrB : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hOps : fsRCerts B0 pqB addrB n) {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P₀ : Env (mCtx Γ) → Prop} (hE : Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3)) (sIdxE : Expr (fOps B0) Γ .nat)
    (hdrE : Expr (fOps B0) Γ ckaHdrT) (ctE : Expr (fOps B0) Γ (.base .ct))
    (hhNo : noOpExpr hE = true) (hsNo : noOpExpr sIdxE = true) (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hAux : ∀ ρM, P₀ ρM → ρM.get (auxV Γ) = (idOf .A, idOf .B))
    (hProps : ∀ ρM, P₀ ρM →
      exprFitsW w (aEnc ℓ Pt) (cP B0 hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 sIdxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 ctE) ρM ∧
      FsBookStrongTblOK ℓ cntPre Pt ((cP B0 hE).eval ρM).2.2.2.1 ∧
      ((cP B0 ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n) :
    SessOK w (aEnc ℓ Pt) Ans Wd P₀ (lRE0 (cP B0 (fsTransFindE L (.snd (.snd (getBkE hE sIdxE))) (.pair hdrE ctE))))
      (fun _ _ => True) (cntPre * 375000000) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  have hTr : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (lRE0 (cP B0 (.snd (.snd (getBkE hE sIdxE)))))
      (fun _ l => (List.take L l).length ≤ cntPre ∧ ∀ e ∈ List.take L l, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) 0 :=
    (sessOK_of_noOp_fs (.snd (.snd (getBkE hE sIdxE))) (by simp [noOpExpr, Expr.v0, hhNo, hsNo]) fun ρM hp => by
      obtain ⟨fh, fs, _, _, _, _⟩ := hProps ρM hp
      dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, getBkE, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.eval]
      refine ⟨⟨fh, fs⟩, ?_⟩; cases ((cP B0 hE).eval ρM).2.2.2.1 ((cP B0 sIdxE).eval ρM) with
      | none => exact ⟨trivial, h0Fit, trivial⟩ | some _ => exact trivial).conseq (fun _ h => h)
      (fun ρM l hp hEq => by
        subst hEq; obtain ⟨_, _, _, _, hBkTbl, _⟩ := hProps ρM hp
        dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, getBkE, compilePureAuxExpr, Expr.v0, Expr.eval]
        rcases hget : ((cP B0 hE).eval ρM).2.2.2.1 ((cP B0 sIdxE).eval ρM) with _ | b
        · exact ⟨(List.length_take_le' L []).trans (Nat.zero_le _), fun _ hm => nomatch List.mem_of_mem_take hm⟩
        · have hb := hBkTbl _ b hget
          exact ⟨(List.length_take_le' L b.2.2).trans hb.2.1, fun e he => hb.2.2 e (List.mem_of_mem_take he)⟩) le_rfl
  have hHc : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (lRE0 (cP B0 (.pair hdrE ctE))) (fun _ cval => cval.2.2.1.1.length ≤ fsRecvByteCap ℓ n) 0 :=
    (sessOK_of_noOp_fs (w := w) (.pair hdrE ctE) (by simp [noOpExpr, hhdrNo, hctNo])
      fun ρM hp => by dsimp only [compilePureAuxExpr, exprFitsW]; exact ⟨(hProps ρM hp).2.2.1, (hProps ρM hp).2.2.2.1⟩).conseq (fun _ h => h)
      (fun ρM cval hp hEq => by subst hEq; exact (hProps ρM hp).2.2.2.2.2) le_rfl
  exact (fsTransFindE_sessOK hw64 hℓ hL hOps (.snd (.snd (getBkE hE sIdxE))) (.pair hdrE ctE) hAux hTr hHc).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le

private abbrev mkH4Expr (B0 L : ℕ) {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (h0E h1E : Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3)) (sIdxE msgIdxE : Expr (fOps B0) Γ .nat)
    (hdrE : Expr (fOps B0) Γ ckaHdrT) (ctE : Expr (fOps B0) Γ (.base .ct)) :
    Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3) :=
  setBkE h1E sIdxE (.pair (.fst (getBkE h1E sIdxE)) (.pair (.fst (.snd (getBkE h1E sIdxE)))
    (fsTransFilterE L (.snd (.snd (getBkE h1E sIdxE)))
      (Expr.caseOpt (fsTransFindE L (.snd (.snd (getBkE h0E sIdxE))) (.pair hdrE ctE)) msgIdxE (.fst .v0)))))

/-- Helper: `SessOK` for `mkH4Expr B0 L h0E h1E sIdxE msgIdxE hdrE ctE` (`cntPre * 375000000` work). -/
private theorem filterSetBk_sessOK {B0 L n cntPre cntPost pqB addrB : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    (hOps : fsRCerts B0 pqB addrB n) {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {HPrefix1 : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P₀ : Env (mCtx Γ) → Prop}
    (h0E h1E : Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3)) (sIdxE msgIdxE : Expr (fOps B0) Γ .nat)
    (hdrE : Expr (fOps B0) Γ ckaHdrT) (ctE : Expr (fOps B0) Γ (.base .ct))
    (hh0No : noOpExpr h0E = true) (hh1No : noOpExpr h1E = true) (hsNo : noOpExpr sIdxE = true)
    (hmNo : noOpExpr msgIdxE = true) (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hAux : ∀ ρM, P₀ ρM → ρM.get (auxV Γ) = (idOf .A, idOf .B))
    (hProps : ∀ ρM, P₀ ρM →
      exprFitsW w (aEnc ℓ Pt) (cP B0 h0E) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 h1E) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 sIdxE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 msgIdxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 ctE) ρM ∧
      ValFitsW w (aEnc ℓ Pt) (mTy (hsBookTailTy t1 t2 t3)) ((cP B0 h1E).eval ρM) ∧
      HPrefix1 (((cP B0 h1E).eval ρM).1, ((cP B0 h1E).eval ρM).2.1, ((cP B0 h1E).eval ρM).2.2.1) ∧
      FsBookStrongTblOK ℓ cntPre Pt ((cP B0 h0E).eval ρM).2.2.2.1 ∧
      FsBookStrongTblOK ℓ cntPre Pt ((cP B0 h1E).eval ρM).2.2.2.1 ∧
      Fits w ((cP B0 sIdxE).eval ρM) ∧ ((cP B0 ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n) :
    SessOK w (aEnc ℓ Pt) Ans Wd P₀ (lRE0 (cP B0 (mkH4Expr B0 L h0E h1E sIdxE msgIdxE hdrE ctE)))
      (fun _ (h4Val : (mTy (hsBookTailTy t1 t2 t3)).denote) =>
        ValFitsW w (aEnc ℓ Pt) (mTy (hsBookTailTy t1 t2 t3)) h4Val ∧
        HPrefix1 (h4Val.1, h4Val.2.1, h4Val.2.2.1) ∧ FsBookStrongTblOK ℓ cntPost Pt h4Val.2.2.2.1)
      (cntPre * 375000000) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  have hBk1Fit : ∀ ρM, P₀ ρM → exprFitsW w (aEnc ℓ Pt) (cP B0 (getBkE h1E sIdxE)) ρM := by
    intro ρM hp; obtain ⟨_, fh1, fs, _, _, _, _⟩ := hProps ρM hp
    dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, getBkE, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.eval]
    refine ⟨⟨fh1, fs⟩, ?_⟩; cases ((cP B0 h1E).eval ρM).2.2.2.1 ((cP B0 sIdxE).eval ρM) with
    | none => exact ⟨trivial, h0Fit, trivial⟩ | some _ => exact trivial
  have hMatch := matched_sessOK hw64 hℓ hL hOps h0E sIdxE hdrE ctE hh0No hsNo hhdrNo hctNo hAux
    fun ρM hp => by obtain ⟨fh0, _, fs, _, fhdr, fct, _, _, hBk0, _, _, hctLen⟩ := hProps ρM hp; exact ⟨fh0, fs, fhdr, fct, hBk0, hctLen⟩
  have hDrop : SessOK w (aEnc ℓ Pt) Ans Wd P₀
      (lRE0 (cP B0 (Expr.caseOpt (fsTransFindE L (.snd (.snd (getBkE h0E sIdxE))) (.pair hdrE ctE)) msgIdxE (.fst .v0))))
      (fun _ _ => True) (cntPre * 375000000) :=
    (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0) hMatch (fun _ _ _ _ => trivial)
      ((sessOK_of_noOp_fs (w := w) msgIdxE hmNo fun ρM ⟨hp, _⟩ => (hProps ρM hp).2.2.2.1).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((sessOK_of_noOp_fs (w := w) (.fst (.v0 : Expr (fOps B0) _ _)) rfl fun _ _ => by dsimp only [compilePureAuxExpr, Expr.v0, exprFitsW]).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le
  have hTr1 : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (lRE0 (cP B0 (.snd (.snd (getBkE h1E sIdxE)))))
      (fun _ l => (List.take L l).length ≤ cntPre ∧ ∀ e ∈ List.take L l, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) 0 :=
    (sessOK_of_noOp_fs (.snd (.snd (getBkE h1E sIdxE))) (by simp [noOpExpr, Expr.v0, hh1No, hsNo]) hBk1Fit).conseq
      (fun _ h => h) (fun ρM l hp hEq => by
        subst hEq; have hBk1 := (hProps ρM hp).2.2.2.2.2.2.2.2.2.1
        dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, getBkE, compilePureAuxExpr, Expr.v0, Expr.eval]
        rcases hget : ((cP B0 h1E).eval ρM).2.2.2.1 ((cP B0 sIdxE).eval ρM) with _ | b
        · exact ⟨(List.length_take_le' L []).trans (Nat.zero_le _), fun _ hm => nomatch List.mem_of_mem_take hm⟩
        · have hb := hBk1 _ b hget
          exact ⟨(List.length_take_le' L b.2.2).trans hb.2.1, fun e he => hb.2.2 e (List.mem_of_mem_take he)⟩) le_rfl
  have hTrs' := OuterDFFsAdapters.SessOK.withValFitsW (fsTransFilterE_sessOK hL (.snd (.snd (getBkE h1E sIdxE))) _ hTr1 hDrop)
  have hNewBk := liftReE_some (liftReE_pair (sessOK_of_noOp_fs (.fst (getBkE h1E sIdxE)) (by simp [noOpExpr, Expr.v0, hh1No, hsNo]) hBk1Fit)
    (liftReE_pair (sessOK_of_noOp_fs (.fst (.snd (getBkE h1E sIdxE))) (by simp [noOpExpr, Expr.v0, hh1No, hsNo]) hBk1Fit) hTrs'))
  have hTset := liftReE_tset (sessOK_of_noOp_fs (.fst (.snd (.snd (.snd h1E)))) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1)
    (sessOK_of_noOp_fs sIdxE hsNo fun ρM hp => (hProps ρM hp).2.2.1) hNewBk
  exact (OuterDFFsAdapters.SessOK.withValFitsW (liftReE_pair
    (sessOK_of_noOp_fs (.fst h1E) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1)
    (liftReE_pair (sessOK_of_noOp_fs (.fst (.snd h1E)) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1)
      (liftReE_pair (sessOK_of_noOp_fs (.fst (.snd (.snd h1E))) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1)
        (liftReE_pair hTset (sessOK_of_noOp_fs (.snd (.snd (.snd (.snd h1E)))) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1)))))).conseq
    (fun _ h => h) (fun ρM h4Val hp ⟨⟨hEq1, hEq2, hEq3, ⟨t0, s0, bOpt, ht0, _, ⟨⟨scV, cntV, l'⟩, ⟨_, hcntEq, ⟨htkLen, htkMem⟩, _⟩, hbOptEq⟩, hTblEq⟩, _⟩, hh4Vf⟩ => by
      subst hbOptEq; obtain ⟨_, _, _, _, _, _, hh1Vf, hPref1, _, hBk1, hsFit, _⟩ := hProps ρM hp
      dsimp only at hcntEq htkLen htkMem
      have hlLen : l'.length ≤ cntPre := by rw [List.length_take] at htkLen; omega
      have htkEq : List.take L l' = l' := List.take_of_length_le (by omega)
      have hcntLe : cntV ≤ cntPre := by
        rw [hcntEq]; have hBkP := getBookAt_props hh1Vf hBk1 _ hsFit
        dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, getBkE, compilePureAuxExpr, Expr.v0, Expr.eval]
        cases hget : ((cP B0 h1E).eval ρM).2.2.2.1 ((cP B0 sIdxE).eval ρM) with
        | none => exact Nat.zero_le _ | some b => dsimp only at hBkP; rw [hget] at hBkP; exact hBkP.2.1
      refine ⟨hh4Vf, by rw [hEq1, hEq2, hEq3]; exact hPref1, ?_⟩
      rw [hTblEq, ht0]; intro s bk hs; by_cases heq : s = s0
      · subst heq; rw [Function.update_self] at hs; injection hs with hs'; subst hs'
        exact ⟨hcntLe.trans hCnt, hlLen.trans hCnt, fun e he => htkMem e (htkEq.symm ▸ he)⟩
      · rw [Function.update_of_ne heq] at hs; exact (hBk1 s bk hs).mono hCnt) (by omega)

/-- Shared `.ij` / `.dl` router query block after `matched` check (`cntPre * 375000000 + max (qB .dl) (qB .ij)`). -/
private theorem fsRecvIjDlQuery_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre u1 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {qB : FSHdrTag → ℕ} (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hsIdxFit : Fits w sIdx)
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) (hu1 : u1 + 1 ≤ uMax) {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (h0E : Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3)) (sIdxE : Expr (fOps B0) Γ .nat)
    (hdrE : Expr (fOps B0) Γ ckaHdrT) (ctE : Expr (fOps B0) Γ (.base .ct))
    (sIdxWkE : Expr (fOps B0) (.prod .nat ckaHdrCtT :: Γ) .nat)
    (hdrWkE : Expr (fOps B0) (.prod .nat ckaHdrCtT :: Γ) ckaHdrT)
    (ctWkE : Expr (fOps B0) (.prod .nat ckaHdrCtT :: Γ) (.base .ct))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hh0No : noOpExpr h0E = true) (hsNo : noOpExpr sIdxE = true) (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hsWkNo : noOpExpr sIdxWkE = true) (hhdrWkNo : noOpExpr hdrWkE = true) (hctWkNo : noOpExpr ctWkE = true)
    (hsWkFit : ∀ x ρM, exprFitsW w (aEnc ℓ Pt) (cP B0 sIdxE) ρM → exprFitsW w (aEnc ℓ Pt) (cP B0 sIdxWkE) (.cons x ρM))
    (hhdrWkFit : ∀ x ρM, exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM → exprFitsW w (aEnc ℓ Pt) (cP B0 hdrWkE) (.cons x ρM))
    (hctWkFit : ∀ x ρM, exprFitsW w (aEnc ℓ Pt) (cP B0 ctE) ρM → exprFitsW w (aEnc ℓ Pt) (cP B0 ctWkE) (.cons x ρM))
    (hsWkEval : ∀ x ρM, (cP B0 sIdxWkE).eval (.cons x ρM) = (cP B0 sIdxE).eval ρM)
    (hhdrWkEval : ∀ x ρM, (cP B0 hdrWkE).eval (.cons x ρM) = (cP B0 hdrE).eval ρM)
    (hctWkEval : ∀ x ρM, (cP B0 ctWkE).eval (.cons x ρM) = (cP B0 ctE).eval ρM)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    {hdr0 : (mTy ckaHdrT).denote} {ct0 : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hLR0 : LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (hdr0, ct0))
    (hctLen0 : ct0.2.1.1.length ≤ fsRecvByteCap ℓ n) (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (cP B0 h0E) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 sIdxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 ctE) ρM ∧
      Fits w ((cP B0 sIdxE).eval ρM) ∧ FsBookStrongTblOK ℓ cntPre Pt ((cP B0 h0E).eval ρM).2.2.2.1 ∧
      (cP B0 hdrE).eval ρM = hdr0 ∧ (cP B0 ctE).eval ρM = ct0 ∧ RInv u1 (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.caseOpt (fsTransFindE L (.snd (.snd (getBkE h0E sIdxE))) (.pair hdrE ctE))
        (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ij (.pair sIdxE (.pair hdrE ctE)))
        (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.dl (.pair sIdxWkE (.pair hdrWkE ctWkE))))
      (fun _ qres => RInv (u1 + 1) qres.2 ∧
        ValFitsW w (aEnc ℓ Pt) (.opt (.sum .unit (.prod .nat (.opt (.prod lpubT PlainT))))) qres.1 ∧
        ∀ idx mo, qres.1 = some (.inr (idx, mo)) → idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
      (cntPre * 375000000 + max (qB .dl) (qB .ij)) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  obtain ⟨fh0, fs, fhdr, fct, hsFit, hBk0, hhdrEq, hctEq, hR1⟩ := hPre ρ₀ hp₀ hρ₀
  have hctLen : ((cP B0 ctE).eval (evalEnvMap envMap ρ₀)).2.1.1.length ≤ fsRecvByteCap ℓ n := hctEq ▸ hctLen0
  have hMatch := matched_sessOK (P₀ := fun ρM => ρM = evalEnvMap envMap ρ₀) hw64 hℓ hL hOps h0E sIdxE hdrE ctE
    hh0No hsNo hhdrNo hctNo (fun _ hEq => by subst hEq; exact hAux ρ₀ hp₀)
    (fun _ hEq => by subst hEq; exact ⟨fh0, fs, fhdr, fct, hBk0, hctLen⟩)
  refine SubstSrcOK.le_work (B := cntPre * 375000000 + max (qB .ij) (qB .dl)) (by omega) ?_
  refine SubstSrcOK.caseOpt_fsPure hwEnv hMatch (fun _ hEq _ => by subst hEq; rfl) ?_ ?_
  · refine (SubstSrcOK.withValFitsW (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0) (Γ := Γ)
        (Q := fun _ y => RInv (u1 + 1) y.2 ∧ ∀ idx mo, y.1 = some (Sum.inr (idx, mo)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
        hc .ij u1 envMap rExpr (.pair sIdxE (.pair hdrE ctE)) hwEnv (by simp [noOpExpr, hsNo, hhdrNo, hctNo]) hrWire
        (fun ρ ⟨hEq, _⟩ => by subst ρ; rw [compilePureAuxExpr_fsMulti_eq_fsPure]; exact ⟨fs, fhdr, fct⟩)
        (fun ρ ⟨hEq, _⟩ => by
          subst ρ; rw [compilePureAuxExpr_fsMulti_eq_fsPure]
          dsimp only [fsMultiPureAuxBundle, fsPureAuxBundle, compilePureAuxExpr, Expr.eval]; erw [hhdrEq, hctEq]
          exact ⟨⟨hu1, hsIdxFit, hsFit, hLR0⟩, hR1⟩)
        (fun ρ y ⟨hEq, _⟩ hqp hri => ⟨hri, fun idx mo hy => by
          subst ρ; rw [compilePureAuxExpr_fsMulti_eq_fsPure] at hqp
          dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, toFsMultiDom, toFsMultiCod, compilePureAuxExpr, Expr.eval] at hqp
          rw [hy] at hqp
          exact fsRecvOut_of_qPost_ij hAns hCapAcc ((Nat.mul_le_mul_right _ hu1).trans huAcc) hAcc192 _ hctLen idx mo hqp⟩))).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨hri, hout⟩, hvf⟩ => ⟨hri, hvf.1, hout⟩) le_rfl
  · refine (SubstSrcOK.withValFitsW (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0) (Γ := .prod .nat ckaHdrCtT :: Γ)
        (Q := fun _ y => RInv (u1 + 1) y.2 ∧ ∀ idx mo, y.1 = some (Sum.inr (idx, mo)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
        hc .dl u1 (liftEnv1 envMap) (exprWk1 rExpr) (.pair sIdxWkE (.pair hdrWkE ctWkE))
        (isWireOnly_liftEnv1 hwEnv) (by simp [noOpExpr, hsWkNo, hhdrWkNo, hctWkNo]) ((isWireOnly_renameM _ _).trans hrWire)
        (by fs_prep; rintro ρ' ⟨hEq, _⟩; rcases ρ' with _ | ⟨x, ρ⟩; dsimp only [envTl_cons] at hEq; subst ρ
            rw [evalEnvMap_liftEnv1]; exact ⟨hsWkFit x _ fs, hhdrWkFit x _ fhdr, hctWkFit x _ fct⟩)
        (by fs_prep; rintro ρ' ⟨hEq, _⟩; rcases ρ' with _ | ⟨x, ρ⟩; dsimp only [envTl_cons] at hEq; subst ρ
            rw [evalEnvMap_liftEnv1, exprWk1_eval]
            dsimp only [fsMultiPureAuxBundle, fsPureAuxBundle, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.eval]
            erw [hsWkEval, hhdrWkEval, hctWkEval, hhdrEq, hctEq]; exact ⟨⟨hu1, hsIdxFit, hsFit, hLR0⟩, hR1⟩)
        (fun ρ' y ⟨hEq, _⟩ hqp hri => ⟨hri, fun idx mo hy => by
          rcases ρ' with _ | ⟨x, ρ⟩; change ρ = ρ₀ at hEq; subst ρ
          erw [compilePureAuxExpr_fsMulti_eq_fsPure, evalEnvMap_liftEnv1] at hqp
          dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, toFsMultiDom, toFsMultiCod, compilePureAuxExpr, Expr.eval] at hqp
          erw [hsWkEval, hhdrWkEval, hctWkEval, hy] at hqp
          exact fsRecvOut_of_qPost_dl hAns hCapAcc ((Nat.mul_le_mul_right _ hu1).trans huAcc) hAcc192 _ hctLen idx mo hqp⟩))).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨hri, hout⟩, hvf⟩ => ⟨hri, hvf.1, hout⟩) le_rfl

private abbrev fsRecvTupTy (hsTy : Ty (prngSigAt ℓ Pt)) : Ty (prngSigAt ℓ Pt) :=
  .prod hsTy (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod .nat (.prod (.sum (.base .rs) .nat) (.prod ckaHdrT
      (.prod (.base .ct) (.opt cRecTy))))))
private abbrev fsRecvQResTy : Ty (prngSigAt ℓ Pt) := .opt (.sum .unit (.prod .nat (.opt (.base .msg))))
private abbrev fsRecvSumTy : Ty (prngSigAt ℓ Pt) := .sum .unit (.prod .nat (.opt (.base .msg)))
private abbrev fsRecvIdxMoTy : Ty (prngSigAt ℓ Pt) := .prod .nat (.opt (.base .msg))
private abbrev fsRecvOutOptTy : Ty (prngSigAt ℓ Pt) := .opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg)))

private theorem fsRecvOkGate_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre u0 pqB addrB : ℕ}
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hOps : fsRCerts B0 pqB addrB n)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hsIdxFit : Fits w sIdx)
    (hEpDelta : Fits w (epCap + (2 + Δcka))) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get (auxV Γ) = (idOf .A, idOf .B))
    (tup0 : (mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))).denote)
    (hInv0 : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 tup0.1 (rExpr.eval ρ₀))
    (hGs0 : GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup0.2.1)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hvVf : ValFitsW w (aEnc ℓ Pt) (mTy (.sum (.base .rs) .nat)) tup0.2.2.2.1)
    {P2 : Env (mTy .nat :: .prod (mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (routerStTy ℓ Pt) :: Δ) → Prop}
    (hP2 : ∀ sIdx' tup r0 ρ, P2 (.cons sIdx' (.cons (tup, r0) ρ)) → ρ = ρ₀ ∧ tup = tup0 ∧ r0 = rExpr.eval ρ₀ ∧ tup0.2.2.2.1 = .inr sIdx') :
    FSOKg stage la sIdx qep' qR B0 (.nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
      (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (rStTy := routerStTy ℓ Pt) envMap))
      (exprWk1 (.snd (.var .zero))) P2
      (.caseOpt (fsTransFindE L (.snd (.snd (getBkE (.fst .v1) .v0))) (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
        (.ite (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1))))) (.not (.fst (getBkE (.fst .v1) .v0))))
          (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit)) (.caseOpt .v0
              (.ret (.pair (.bool false) (.fst .v2)))
              (.ret (.pair (.bool true) (setBkE (.fst .v3) .v2 (.pair (.bool true) (.snd (getBkE (.fst .v3) .v2))))))))
          (.ret (.pair (.bool true) (.fst .v1))))
        (.ret (.pair (.bool true) (.fst .v2))))
      (fun _ okh => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh.1.2 okh.2)
      (cntPre * 375000000 + max (max (qB .cs + max 0 0) 0) 0) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w; have hΔ : Fits w (2 + Δcka) := fits_mono (by omega) hEpDelta
  have hMatchGate := matched_sessOK (Γ := .nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
    (P₀ := fun ρM => ρM.get (auxV (.nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)) = (idOf .A, idOf .B) ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ .zero)).1.2.2.2.1 ∧ (ρM.get (.succ .zero)).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    hw64 hℓ hL hOps (.fst .v1) .v0 (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
    rfl rfl rfl rfl (fun _ h => h.1) (fun _ h => ⟨trivial, trivial, trivial, trivial, h.2.1, h.2.2⟩)
  refine SubstSrcOK.caseOpt_fsPure (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) hMatchGate
    (by intro ρ2 hp2 _; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩; obtain ⟨rfl, rfl, _, _⟩ := hP2 _ _ _ _ hp2
        fs_unlift; exact ⟨hAux0, hInv0.2.2.1, hctLen⟩) ?_ ?_
  · refine SubstSrcOK.ite_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) _ rfl
      (by rintro ρ2 ⟨hp2, _⟩ _; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩; obtain ⟨rfl, rfl, _, _⟩ := hP2 _ _ _ _ hp2
          fs_unlift; exact ⟨exprFitsW_healedByE (O := aOps) trivial trivial fun x hx => ⟨hΔ, fits_mono (Nat.add_le_add_right (hGs0.tL_le x hx) (2 + Δcka)) hEpDelta⟩,
            exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _⟩) ?_ ?_
    · refine SubstSrcOK.bind (Qa := fun _ qcs => RInv (u0 + 1) qcs.2)
        (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0) (Γ := .nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
          hc .cs u0 (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) (.pair .v0 .unit)
          (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl (fun _ _ => by fs_prep; exact ⟨trivial, trivial⟩)
          (by fs_prep; rintro ρ2 ⟨⟨hp2, _⟩, _⟩; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
              obtain ⟨rfl, rfl, rfl, hInr⟩ := hP2 _ _ _ _ hp2
              have hsIdxVal : Fits w sIdx' := by have hv := hvVf; rw [hInr] at hv; exact hv
              rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact ⟨⟨by omega, hsIdxFit, hsIdxVal, trivial⟩, hInv0.2.2.2⟩)
          (fun _ _ _ _ hri => hri)) ?_
      refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) .v0 rfl (fun _ _ _ => trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (by fs_prep; rintro ρ3 ⟨⟨⟨⟨hp2, _⟩, _⟩, hR1⟩, _⟩ _; rcases ρ3 with _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              dsimp only [envTl_cons, envHd_cons] at *; obtain ⟨rfl, rfl, _, _⟩ := hP2 _ _ _ _ hp2; fs_unlift
              dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v2, Expr.eval]
              exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1, hR1⟩)
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))) rfl _ rfl
          (by fs_prep; rintro ρ4 ⟨⟨⟨⟨hp2, _⟩, _⟩, _⟩, _⟩ _; rcases ρ4 with _ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
              dsimp only [envTl_cons, envHd_cons] at *; obtain ⟨rfl, rfl, _, _⟩ := hP2 _ _ _ _ hp2; fs_unlift
              exact exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
          (by fs_prep; rintro ρ4 ⟨⟨⟨⟨hp2, _⟩, _⟩, hR1⟩, _⟩ hρ4; rcases ρ4 with _ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
              dsimp only [envTl_cons, envHd_cons] at *; obtain ⟨rfl, rfl, _, _⟩ := hP2 _ _ _ _ hp2; fs_unlift
              dsimp only [setBkE, getBkE, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, Expr.eval]
              have hM := hsSetBook_markCorr_stepInv HPrefix1 RInv le_rfl hInv0.1 hInv0.2.1 hInv0.2.2.1 hR1 sIdx' hρ4.2.2.1
              rcases hget : tup.1.2.2.2.1 sIdx' with _ | b <;> (dsimp only at hM; rw [hget] at hM; exact hM))
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (by fs_prep; rintro ρ2 ⟨⟨hp2, _⟩, _⟩ _; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
            obtain ⟨rfl, rfl, rfl, _⟩ := hP2 _ _ _ _ hp2; fs_unlift
            dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.eval]
            exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1, hRMono (by omega) (by omega) hInv0.2.2.2⟩)
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (by fs_prep; rintro ρ3 ⟨hp2, _⟩ _; rcases ρ3 with _ | ⟨mEnt, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
          dsimp only [envTl_cons, envHd_cons] at *; obtain ⟨rfl, rfl, rfl, _⟩ := hP2 _ _ _ _ hp2; fs_unlift
          dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v2, Expr.eval]
          exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1, hRMono (by omega) (by omega) hInv0.2.2.2⟩)

/-- Unified injection-condition `SessOK` (covers both `mbInjCond` and `laTrueInjCond`). -/
private theorem injCondCore_sessOK {n B0 L cntPre pqB addrB : ℕ} (hOps : fsRCerts B0 pqB addrB n)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {P₀ : Env (mCtx Γ') → Prop}
    (h0E h1E : Expr (fOps B0) Γ' (hsBookTailTy t1 t2 t3)) (sIdxE msgIdxE : Expr (fOps B0) Γ' .nat)
    (hdrE : Expr (fOps B0) Γ' ckaHdrT) (ctE : Expr (fOps B0) Γ' (.base .ct))
    (hh0No : noOpExpr h0E = true) (hh1No : noOpExpr h1E = true) (hsNo : noOpExpr sIdxE = true)
    (hmNo : noOpExpr msgIdxE = true) (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hAuto : isAutoFitsZero (cP B0 (getBkE h1E sIdxE)) = true)
    (hP₀ : ∀ ρM, P₀ ρM → ρM.get (auxV Γ') = (idOf .A, idOf .B) ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 h0E) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 sIdxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 msgIdxE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 ctE) ρM ∧
      FsBookStrongTblOK ℓ cntPre Pt ((cP B0 h0E).eval ρM).2.2.2.1 ∧
      ((cP B0 ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n) :
    SessOK w (aEnc ℓ Pt) Ans Wd P₀
      (lRE0 (cP B0 (.caseOpt (fsTransFindE L (.snd (.snd (getBkE h0E sIdxE))) (.pair hdrE ctE))
        (.and (.not (.fst (getBkE h1E sIdxE))) (.lt (.fst (.snd (getBkE h1E sIdxE))) msgIdxE)) (.bool false))))
      (fun _ _ => True) (cntPre * 375000000) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  have hMatch := matched_sessOK (P₀ := P₀) hw64 hℓ hL hOps h0E sIdxE hdrE ctE hh0No hsNo hhdrNo hctNo
    (fun ρM h => (hP₀ ρM h).1) (fun ρM h => by obtain ⟨_, f0, fs, _, fh, fc, hb, hl⟩ := hP₀ ρM h; exact ⟨f0, fs, fh, fc, hb, hl⟩)
  have hBkFit : ∀ ρM, exprFitsW w (aEnc ℓ Pt) (cP B0 (getBkE h1E sIdxE)) ρM :=
    fun _ => exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ hAuto _
  have hNoneArm : SessOK w (aEnc ℓ Pt) Ans Wd (fun ρM => P₀ ρM ∧ True)
      (lRE0 (cP B0 (.and (.not (.fst (getBkE h1E sIdxE))) (.lt (.fst (.snd (getBkE h1E sIdxE))) msgIdxE))))
      (fun _ _ => True) 0 :=
    (sessOK_of_noOp_fs (P₀ := fun ρM => P₀ ρM ∧ True)
      (.and (.not (.fst (getBkE h1E sIdxE))) (.lt (.fst (.snd (getBkE h1E sIdxE))) msgIdxE))
      (by simp [noOpExpr, Expr.v0, hh1No, hsNo, hmNo])
      fun ρM ⟨hp, _⟩ => by dsimp only [compilePureAuxExpr, exprFitsW]; exact ⟨hBkFit ρM, hBkFit ρM, (hP₀ ρM hp).2.2.2.1⟩).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  exact (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0) hMatch (fun _ _ _ _ => trivial) hNoneArm
    ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le

private abbrev fsRecvOutExpr6 (B0 : ℕ) (hsTy : Ty (prngSigAt ℓ Pt)) {Γ : List (Ty (prngSigAt ℓ Pt))} :
    Expr (fOps B0) (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool hsTy :: .nat :: fsRecvTupTy hsTy :: Γ) (.opt fsRecvOutOptTy) :=
  .caseOpt (.snd .v0) (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v5)))))) .none
    (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) (cRecMsg .v0)))))) (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) .v0))))

private abbrev fsRecvOutExpr5 (B0 : ℕ) {Γ : List (Ty (prngSigAt ℓ Pt))} :
    Expr (fOps B0) (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ) (.opt fsRecvOutOptTy) :=
  .caseOpt (.snd .v0) (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v4)))))) .none
    (.some (.some (.pair (.inr .v4) (.pair (.fst .v1) (cRecMsg .v0)))))) (.some (.some (.pair (.inr .v4) (.pair (.fst .v1) .v0))))

/-- Generic `ret (.pair outE (mkH4Expr ...))` certificate shared by `mbAccept`, `laFalseAccept`, and `laTrueAccept`. -/
private theorem retFilterSetBk_substSrcOK {n : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre cntPost u0 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix1 : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop}
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty (atomicSig ℓ Pt))}
    (env' : ∀ ⦃u⦄, Var (mCtx Γ') u → Expr aOps Δ' u) (rExpr' : Expr aOps Δ' (routerStTy ℓ Pt))
    (hw' : ∀ ⦃u⦄ v, isWireOnly (env' (u := u) v) = true) (hr' : isWireOnly rExpr' = true)
    (outE : Expr (fOps B0) Γ' (.opt fsRecvOutOptTy))
    (h0E h1E : Expr (fOps B0) Γ' (hsBookTailTy t1 t2 t3)) (sIdxE msgIdxE : Expr (fOps B0) Γ' .nat)
    (hdrE : Expr (fOps B0) Γ' ckaHdrT) (ctE : Expr (fOps B0) Γ' (.base .ct))
    (houtNo : noOpExpr outE = true) (hh0No : noOpExpr h0E = true) (hh1No : noOpExpr h1E = true)
    (hsNo : noOpExpr sIdxE = true) (hmNo : noOpExpr msgIdxE = true) (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    {P' : Env Δ' → Prop} {P₀ : Env (mCtx Γ') → Prop}
    (houtFit : ∀ ρM, P₀ ρM → exprFitsW w (aEnc ℓ Pt) (cP B0 outE) ρM)
    (hP₀Aux : ∀ ρM, P₀ ρM → ρM.get (auxV Γ') = (idOf .A, idOf .B))
    (hP₀Props : ∀ ρM, P₀ ρM →
      exprFitsW w (aEnc ℓ Pt) (cP B0 h0E) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 h1E) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 sIdxE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 msgIdxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 ctE) ρM ∧
      ValFitsW w (aEnc ℓ Pt) (mTy (hsBookTailTy t1 t2 t3)) ((cP B0 h1E).eval ρM) ∧
      HPrefix1 (((cP B0 h1E).eval ρM).1, ((cP B0 h1E).eval ρM).2.1, ((cP B0 h1E).eval ρM).2.2.1) ∧
      FsBookStrongTblOK ℓ cntPre Pt ((cP B0 h0E).eval ρM).2.2.2.1 ∧
      FsBookStrongTblOK ℓ cntPre Pt ((cP B0 h1E).eval ρM).2.2.2.1 ∧
      Fits w ((cP B0 sIdxE).eval ρM) ∧ ((cP B0 ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hBridge : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P₀ (evalEnvMap env' ρ))
    (hPost : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv (u0 + 2) (rExpr'.eval ρ) ∧
      ∀ v' idx mOut, (cP B0 outE).eval (evalEnvMap env' ρ) = some (some (v', idx, mOut)) →
        idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x)) :
    FSOK stage la sIdx qep' qR B0 env' rExpr' P' (.ret (.pair outE (mkH4Expr B0 L h0E h1E sIdxE msgIdxE hdrE ctE)))
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x))
      (cntPre * 375000000) := by
  have hH4 := filterSetBk_sessOK (P₀ := P₀) (HPrefix1 := HPrefix1) hw64 hℓ hL hCntLtL hCnt hOps
    h0E h1E sIdxE msgIdxE hdrE ctE hh0No hh1No hsNo hmNo hhdrNo hctNo hP₀Aux hP₀Props
  have hFull := (liftReE_pair (sessOK_of_noOp_fs outE houtNo houtFit) hH4).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  exact SubstSrcOK.ret_fsPure hw' hr' hFull hBridge fun ρ yr hp hρ ⟨hOutEq, hh4Vf, hPref4, hBk4⟩ =>
    ⟨⟨hh4Vf, hPref4, hBk4, (hPost ρ hp hρ).1⟩, fun v' idx mOut hYr => (hPost ρ hp hρ).2 v' idx mOut (hOutEq.symm.trans hYr)⟩

/-- Shared `caseOpt outE (ret (none, h4None)) (ret (some v0, h4Some))` accept block for `laFalse` and `laTrue`. -/
private theorem caseOptAccept_substSrcOK {n : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre cntPost u0 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix1 : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop}
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty (atomicSig ℓ Pt))}
    (env' : ∀ ⦃u⦄, Var (mCtx Γ') u → Expr aOps Δ' u) (rExpr' : Expr aOps Δ' (routerStTy ℓ Pt))
    (hw' : ∀ ⦃u⦄ v, isWireOnly (env' (u := u) v) = true) (hr' : isWireOnly rExpr' = true)
    (outE : Expr (fOps B0) Γ' (.opt fsRecvOutOptTy))
    (h0E h1E : Expr (fOps B0) Γ' (hsBookTailTy t1 t2 t3)) (sIdxE msgIdxE : Expr (fOps B0) Γ' .nat)
    (hdrE : Expr (fOps B0) Γ' ckaHdrT) (ctE : Expr (fOps B0) Γ' (.base .ct))
    (h0E' h1E' : Expr (fOps B0) (fsRecvOutOptTy :: Γ') (hsBookTailTy t1 t2 t3))
    (sIdxE' msgIdxE' : Expr (fOps B0) (fsRecvOutOptTy :: Γ') .nat)
    (hdrE' : Expr (fOps B0) (fsRecvOutOptTy :: Γ') ckaHdrT) (ctE' : Expr (fOps B0) (fsRecvOutOptTy :: Γ') (.base .ct))
    (houtNo : noOpExpr outE = true) (hh0No : noOpExpr h0E = true) (hh1No : noOpExpr h1E = true)
    (hsNo : noOpExpr sIdxE = true) (hmNo : noOpExpr msgIdxE = true) (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hh0No' : noOpExpr h0E' = true) (hh1No' : noOpExpr h1E' = true) (hsNo' : noOpExpr sIdxE' = true)
    (hmNo' : noOpExpr msgIdxE' = true) (hhdrNo' : noOpExpr hdrE' = true) (hctNo' : noOpExpr ctE' = true)
    {P' : Env Δ' → Prop} {P₀ : Env (mCtx Γ') → Prop} {P₀' : Env (mCtx (fsRecvOutOptTy :: Γ')) → Prop}
    (houtFit : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (cP B0 outE) (evalEnvMap env' ρ))
    (hP₀Aux : ∀ ρM, P₀ ρM → ρM.get (auxV Γ') = (idOf .A, idOf .B))
    (hP₀Props : ∀ ρM, P₀ ρM →
      exprFitsW w (aEnc ℓ Pt) (cP B0 h0E) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 h1E) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 sIdxE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 msgIdxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 ctE) ρM ∧
      ValFitsW w (aEnc ℓ Pt) (mTy (hsBookTailTy t1 t2 t3)) ((cP B0 h1E).eval ρM) ∧
      HPrefix1 (((cP B0 h1E).eval ρM).1, ((cP B0 h1E).eval ρM).2.1, ((cP B0 h1E).eval ρM).2.2.1) ∧
      FsBookStrongTblOK ℓ cntPre Pt ((cP B0 h0E).eval ρM).2.2.2.1 ∧
      FsBookStrongTblOK ℓ cntPre Pt ((cP B0 h1E).eval ρM).2.2.2.1 ∧
      Fits w ((cP B0 sIdxE).eval ρM) ∧ ((cP B0 ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hP₀'Aux : ∀ ρM, P₀' ρM → ρM.get (auxV (fsRecvOutOptTy :: Γ')) = (idOf .A, idOf .B))
    (hP₀'Props : ∀ ρM, P₀' ρM →
      exprFitsW w (aEnc ℓ Pt) (cP B0 h0E') ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 h1E') ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 sIdxE') ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 msgIdxE') ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE') ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 ctE') ρM ∧
      ValFitsW w (aEnc ℓ Pt) (mTy (hsBookTailTy t1 t2 t3)) ((cP B0 h1E').eval ρM) ∧
      HPrefix1 (((cP B0 h1E').eval ρM).1, ((cP B0 h1E').eval ρM).2.1, ((cP B0 h1E').eval ρM).2.2.1) ∧
      FsBookStrongTblOK ℓ cntPre Pt ((cP B0 h0E').eval ρM).2.2.2.1 ∧
      FsBookStrongTblOK ℓ cntPre Pt ((cP B0 h1E').eval ρM).2.2.2.1 ∧
      Fits w ((cP B0 sIdxE').eval ρM) ∧ ((cP B0 ctE').eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hBridge : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P₀ (evalEnvMap env' ρ))
    (hBridge' : ∀ x ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) (.cons x ρ) → P₀' (.cons x (evalEnvMap env' ρ)))
    (hPost : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv (u0 + 2) (rExpr'.eval ρ) ∧
      ∀ v' idx mOut, (cP B0 outE).eval (evalEnvMap env' ρ) = some (some (v', idx, mOut)) →
        idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x)) :
    FSOK stage la sIdx qep' qR B0 env' rExpr' P'
      (.caseOpt outE
        (.ret (.pair .none (mkH4Expr B0 L h0E h1E sIdxE msgIdxE hdrE ctE)))
        (.ret (.pair (.some .v0) (mkH4Expr B0 L h0E' h1E' sIdxE' msgIdxE' hdrE' ctE'))))
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x))
      (max (cntPre * 375000000) (cntPre * 375000000)) := by
  refine caseOpt_noOp_fs_cka hw' outE houtNo houtFit ?_ ?_
  · exact retFilterSetBk_substSrcOK hOps hw64 hℓ hL hCntLtL hCnt env' rExpr' hw' hr' .none
      h0E h1E sIdxE msgIdxE hdrE ctE rfl hh0No hh1No hsNo hmNo hhdrNo hctNo
      (fun _ _ => trivial) hP₀Aux hP₀Props (fun ρ ⟨hp, _⟩ hρ => hBridge ρ hp hρ)
      (fun ρ ⟨hp, _⟩ hρ => ⟨(hPost ρ hp hρ).1, fun _ _ _ h => nomatch h⟩)
  · exact retFilterSetBk_substSrcOK (Γ' := fsRecvOutOptTy :: Γ') hOps hw64 hℓ hL hCntLtL hCnt
      (liftEnv1 (a := mTy fsRecvOutOptTy) env') (exprWk1 rExpr') (isWireOnly_liftEnv1 hw')
      ((isWireOnly_renameM _ _).trans hr') (.some .v0)
      h0E' h1E' sIdxE' msgIdxE' hdrE' ctE' rfl hh0No' hh1No' hsNo' hmNo' hhdrNo' hctNo'
      (fun _ _ => trivial) hP₀'Aux hP₀'Props
      (fun ρ' ⟨hp, _⟩ hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; rw [evalEnvMap_liftEnv1]; exact hBridge' x ρ hp hρ')
      (fun ρ' ⟨hp, hOut⟩ hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩; dsimp only [envTl_cons, envHd_cons] at hp hOut
        rw [exprWk1_eval]; refine ⟨(hPost ρ hp hρ'.2).1, fun v' idx mOut hYr => ?_⟩
        rw [evalEnvMap_liftEnv1] at hYr
        dsimp only [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get_cons_zero] at hYr
        exact (hPost ρ hp hρ'.2).2 v' idx mOut (hOut.trans hYr))

/-- Shared outer `pointwise → bind tup → caseSum v → (.inl rs | .inr sIdx')` wrapper for all 3 `fsRecv` hooks. -/
private theorem fsRecvBindCaseSum_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 pqB addrB BInr : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {HPrefix1 : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop}
    (hOps : fsRCerts B0 pqB addrB n) (hBAcc : B0 ≤ maxAccCap) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hE : Expr (fOps B0) Γ (hsBookTailTy t1 t2 t3)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (tE : Expr (fOps B0) Γ .nat) (vE : Expr (fOps B0) Γ (.sum (.base .rs) .nat))
    (hdrE : Expr (fOps B0) Γ ckaHdrT) (ctE : Expr (fOps B0) Γ (.base .ct)) (recE : Expr (fOps B0) Γ (.opt cRecTy))
    (cInr : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) (.nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
      (.prod (.opt fsRecvOutOptTy) (hsBookTailTy t1 t2 t3)))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true)
    (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let ρM := evalEnvMap envMap ρ; let hdrVal := (cP B0 hdrE).eval ρM; let ctVal := (cP B0 ctE).eval ρM
      exprFitsW w (aEnc ℓ Pt) (cP B0 hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 vE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 ctE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 recE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((cP B0 hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((cP B0 ctxE).eval ρM) ∧
      (∀ x, (cP B0 vE).eval ρM = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
      ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ ctVal.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (hdrVal, ctVal) ∧
      (∀ r, (cP B0 recE).eval ρM = some r → FsRecOK ℓ q n Pt r))
    (hInrArm : ∀ ρ₀, P ρ₀ → EnvFitsW w (aEnc ℓ Pt) ρ₀ →
      let ρM₀ := evalEnvMap envMap ρ₀
      let tup0 : (mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))).denote :=
        ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 tE).eval ρM₀, (cP B0 vE).eval ρM₀,
         (cP B0 hdrE).eval ρM₀, (cP B0 ctE).eval ρM₀, (cP B0 recE).eval ρM₀)
      FSOKg stage la sIdx qep' qR B0 (.nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
        (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (rStTy := routerStTy ℓ Pt) envMap))
        (exprWk1 (.snd (.var .zero)))
        (fun ρ2 : Env (mTy .nat :: .prod (mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (routerStTy ℓ Pt) :: Δ) =>
          (envTl (envTl ρ2) = ρ₀ ∧ (envHd (envTl ρ2)).1 = tup0 ∧ (envHd (envTl ρ2)).2 = rExpr.eval ρ₀) ∧
          (cP B0 (.fst (.snd (.snd (.snd .v0))) : Expr (fOps B0) (fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ) (.sum (.base .rs) .nat))).eval
            (evalEnvMap (liftEnvFst (a := mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (rStTy := routerStTy ℓ Pt) envMap) (envTl ρ2)) = .inr (envHd ρ2))
        cInr
        (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
          ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
            idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x))
        BInr) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.bind (.ret (.pair hE (.pair ctxE (.pair tE (.pair vE (.pair hdrE (.pair ctE recE)))))))
        (.caseSum (.fst (.snd (.snd (.snd .v0))))
          (.caseOpt (.op (O := fOps B0) (CKAOp.fsReceive B0)
              (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))
            (.ret (.pair (.some .none) (.fst .v1)))
            (.ret (.pair (.some (.some (.pair (.inl (u := .nat) (.fst .v0)) (.snd .v0)))) (.fst .v2))))
          cInr))
      (fun ρ yr =>
        let v0 := (cP B0 vE).eval (evalEnvMap envMap ρ)
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
            (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps)
      (max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) BInr) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, fctx, _, ft, fv, fhdr, fct, frec, hInv0, _, hvInl, hctLen, hct60, _, _⟩ := hPre ρ₀ hp₀ hρ₀
  refine SubstSrcOK.le_work (B := 0 + max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) BInr) (by omega) ?_
  refine bind_fs (Qa := fun _ tup => tup.1 = ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 tE).eval ρM₀,
      (cP B0 vE).eval ρM₀, (cP B0 hdrE).eval ρM₀, (cP B0 ctE).eval ρM₀, (cP B0 recE).eval ρM₀) ∧ tup.2 = rExpr.eval ρ₀)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, htNo, hvNo, hhdrNo, hctNo, hrecNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, ft, fv, fhdr, fct, frec⟩) (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩)) ?_
  refine caseSum_noOp_fs_cka (Γ := fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ) (isWireOnly_liftEnvFst hwEnv)
    (.fst (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial) ?_ ?_
  · refine (fsRecvInl_substSrcOK (qep' := qep') (HPrefix1 := HPrefix1)
      (Γ := .base .rs :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ) hOps hBAcc hCnt hu2 hRMono
      (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
      (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) (.fst .v1) (.fst .v2)
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl rfl rfl
      (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]) (fun _ _ => rfl)
      (by fs_prep; rintro ρ2 ⟨⟨hEq, _⟩, _⟩; rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          dsimp only [envTl_cons, envHd_cons] at *; subst ρ; fs_unlift; exact hAux ρ₀ hp₀)
      (by fs_prep; rintro ρ2 ⟨⟨hEq, htupEq, hrEq⟩, hInl⟩ _; rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq
          (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl); fs_unlift
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hInl ⊢
          rw [htupEq] at hInl ⊢; obtain ⟨hr1, hr2⟩ := hvInl rs hInl
          exact ⟨trivial, trivial, trivial, trivial, hr1, hr2, hctLen, hct60, hInv0⟩)).conseq (fun _ h => h)
      (by fs_prep; rintro ρ2 yr ⟨⟨hEq, htupEq, _⟩, hInl⟩ ⟨hInv2, hOut⟩; rcases ρ2 with _ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          dsimp only [envTl_cons, envHd_cons] at *; subst ρ
          (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl)
          (repeat first | rw [evalEnvMap_liftEnv1] at hOut | rw [evalEnvMap_liftEnvFst] at hOut)
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hInl hOut
          rw [congrArg (fun x => x.2.2.2.1) htupEq] at hInl
          refine ⟨hInv2, fun v' idx mOut hSome => ?_⟩; obtain ⟨c1, c2, c3, c4, c5⟩ := hOut v' idx mOut hSome
          exact ⟨c1, c2, c3, c4, by dsimp only [ρM₀] at hInl; rw [hInl]; rcases v' with _ | _ <;> exact c5⟩) le_rfl
  · exact (hInrArm ρ₀ hp₀ hρ₀).conseq (fun _ h => h) (fun _ _ _ ⟨hInv2, hOut⟩ => ⟨hInv2, fun v' idx mOut hSome => by
      obtain ⟨c1, c2, c3, hNotInl⟩ := hOut v' idx mOut hSome
      exact ⟨c1, c2, c3, fun x hx => (hNotInl x hx).elim, by rcases v' with x | _; exact (hNotInl x rfl).elim; exact Nat.zero_le _⟩⟩) le_rfl

/-- Shared `.inr sIdx'` body (`fsRecvOkGate → ite ¬ok → fsRecvIjDlQuery → caseOpt → caseSum`) for `mb` and `laFalse`. -/
private theorem fsRecvOkGateInr_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 pqB addrB BIdxMo : ℕ}
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {HPrefix1 : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka)))
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get (auxV Γ) = (idOf .A, idOf .B))
    (tup0 : (mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))).denote)
    (hInv0 : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 tup0.1 (rExpr.eval ρ₀))
    (hGs0 : GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup0.2.1)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hvVf : ValFitsW w (aEnc ℓ Pt) (mTy (.sum (.base .rs) .nat)) tup0.2.2.2.1)
    (hLR : LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (tup0.2.2.2.2.1, tup0.2.2.2.2.2.1))
    (cIdxMo : Comp (fOps B0) (fsMultiHdrIface ℓ Pt)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (hsBookTailTy t1 t2 t3) :: .nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
      (.prod (.opt fsRecvOutOptTy) (hsBookTailTy t1 t2 t3)))
    (hIdxMo : ∀ {P6 : Env (mTy fsRecvIdxMoTy :: mTy fsRecvSumTy :: .prod (mTy fsRecvQResTy) (routerStTy ℓ Pt) ::
        .prod (mTy (.prod .bool (hsBookTailTy t1 t2 t3))) (routerStTy ℓ Pt) :: mTy .nat ::
        .prod (mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (routerStTy ℓ Pt) :: Δ) → Prop},
      (∀ msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ,
        P6 (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2) (.cons (okh1, r1) (.cons sIdx' (.cons (tup, r0) ρ)))))) →
        ρ = ρ₀ ∧ tup = tup0 ∧ FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh1.2 r1 ∧
        RInv (u0 + 2) r2 ∧ msgIdx ≤ maxAccCap ∧ msgIdx < 2 ^ 192 ∧ (∀ m, mo' = some m → FsRecvMsgOK ℓ n Pt m)) →
      FSOKg stage la sIdx qep' qR B0
        (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (hsBookTailTy t1 t2 t3) :: .nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
        (liftEnv1 (a := mTy fsRecvIdxMoTy) (liftEnv1 (a := mTy fsRecvSumTy)
          (liftEnvFst (a := mTy fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := mTy (.prod .bool (hsBookTailTy t1 t2 t3))) (rStTy := routerStTy ℓ Pt)
              (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (rStTy := routerStTy ℓ Pt) envMap))))))
        (exprWk1 (exprWk1 (.snd (.var .zero)))) P6 cIdxMo
        (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
          ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
            idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x))
        BIdxMo) :
    FSOKg stage la sIdx qep' qR B0 (.nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
      (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (rStTy := routerStTy ℓ Pt) envMap))
      (exprWk1 (.snd (.var .zero)))
      (fun ρ2 : Env (mTy .nat :: .prod (mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (routerStTy ℓ Pt) :: Δ) =>
        (envTl (envTl ρ2) = ρ₀ ∧ (envHd (envTl ρ2)).1 = tup0 ∧ (envHd (envTl ρ2)).2 = rExpr.eval ρ₀) ∧
        (cP B0 (.fst (.snd (.snd (.snd .v0))) : Expr (fOps B0) (fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ) (.sum (.base .rs) .nat))).eval
          (evalEnvMap (liftEnvFst (a := mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (rStTy := routerStTy ℓ Pt) envMap) (envTl ρ2)) = .inr (envHd ρ2))
      (.bind (.caseOpt (fsTransFindE L (.snd (.snd (getBkE (.fst .v1) .v0))) (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
          (.ite (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1))))) (.not (.fst (getBkE (.fst .v1) .v0))))
            (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit)) (.caseOpt .v0
                (.ret (.pair (.bool false) (.fst .v2)))
                (.ret (.pair (.bool true) (setBkE (.fst .v3) .v2 (.pair (.bool true) (.snd (getBkE (.fst .v3) .v2))))))))
            (.ret (.pair (.bool true) (.fst .v1))))
          (.ret (.pair (.bool true) (.fst .v2))))
        (.ite (.not (.fst .v0)) (.ret (.pair .none (.snd .v0)))
          (.bind (.caseOpt (fsTransFindE L (.snd (.snd (getBkE (.fst .v2) .v1)))
                (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))))
              (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ij (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))))
              (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.dl (.pair .v2 (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))))))
            (.caseOpt .v0 (.ret (.pair .none (.snd .v1)))
              (.caseSum .v0 (.ret (.pair (.some .none) (.snd .v3))) cIdxMo)))))
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x))
      ((cntPre * 375000000 + max (max (qB .cs + max 0 0) 0) 0) +
        max 0 ((cntPre * 375000000 + max (qB .dl) (qB .ij)) + max 0 (max 0 BIdxMo))) := by
  refine bind_fs (Qa := fun _ okh => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh.1.2 okh.2)
    (fsRecvOkGate_substSrcOK (qep' := qep') hc hOps hw64 hℓ hL hsIdxFit hEpDelta hu2 hRMono
      envMap rExpr hwEnv ρ₀ hAux0 tup0 hInv0 hGs0 hctLen hvVf fun sIdx' tup r0 ρ ⟨⟨hEq, htupEq, hrEq⟩, hInr⟩ => by
        dsimp only [envTl_cons, envHd_cons] at hEq htupEq hrEq hInr; subst hEq; rw [evalEnvMap_liftEnvFst] at hInr
        dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hInr
        rw [congrArg (fun x => x.2.2.2.1) htupEq] at hInr; exact ⟨rfl, htupEq, hrEq, hInr⟩) ?_
  let env3 := liftEnvFst (a := mTy (.prod .bool (hsBookTailTy t1 t2 t3))) (rStTy := routerStTy ℓ Pt)
    (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (rStTy := routerStTy ℓ Pt) envMap))
  have hw3 : ∀ ⦃u⦄ v, isWireOnly (env3 (u := u) v) = true := isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))
  refine SubstSrcOK.ite_noOp_fs hw3 (.not (.fst .v0)) rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs hw3 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (by fs_prep; rintro ρ3 ⟨⟨_, hInv1⟩, _⟩ _; rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _⟩; fs_dunlift
          exact ⟨fsHookStepInv_hr12 hCnt (Nat.add_le_add_left (by decide : 1 ≤ 2) u0) hu2 hRMono _ _ hInv1, fun _ _ _ h => nomatch h⟩)
  · refine bind_fs (Qa := fun _ qres => RInv (u0 + 2) qres.2 ∧
        ValFitsW w (aEnc ℓ Pt) (.opt (.sum .unit (.prod .nat (.opt (.prod lpubT PlainT))))) qres.1 ∧
        ∀ idx mo, qres.1 = some (.inr (idx, mo)) → idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
      (fsRecvIjDlQuery_substSrcOK (qep' := qep') (Γ := .prod .bool (hsBookTailTy t1 t2 t3) :: .nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
        hc hAns hOps hw64 hℓ hL hsIdxFit huAcc hCapAcc hAcc192 hu2 env3 (.snd (.var .zero))
        (.fst .v2) .v1 (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
        .v2 (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3)))))) hw3
        rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW])
        (fun _ _ _ => by dsimp only [Expr.v3, compilePureAuxExpr, exprFitsW])
        (fun _ _ _ => by dsimp only [Expr.v3, compilePureAuxExpr, exprFitsW]) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (by fs_prep; rintro ρ3 ⟨⟨⟨⟨hEq, _⟩, _⟩, _⟩, _⟩; rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
            dsimp only [envTl_cons, envHd_cons] at *; subst ρ; fs_unlift; exact hAux0)
        hLR hctLen
        (by fs_prep; rintro ρ3 ⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, hInv1⟩, _⟩ hρ3; rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
            dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst htupEq; fs_unlift
            exact ⟨trivial, trivial, trivial, trivial, hρ3.2.1, hInv0.2.2.1, rfl, rfl, hInv1.2.2.2⟩)) ?_
    let env4 := liftEnvFst (a := mTy fsRecvQResTy) (rStTy := routerStTy ℓ Pt) env3
    have hw4 : ∀ ⦃u⦄ v, isWireOnly (env4 (u := u) v) = true := isWireOnly_liftEnvFst hw3
    refine caseOpt_noOp_fs_cka hw4 .v0 rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs hw4 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (by fs_prep; rintro ρ4 ⟨⟨⟨⟨_, hInv1⟩, _⟩, hR2, _, _⟩, _⟩ _; rcases ρ4 with _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _⟩⟩; fs_dunlift
            exact ⟨⟨hInv1.1, hInv1.2.1, fsBookStrongTblOK_mono hCnt hInv1.2.2.1, hR2⟩, fun _ _ _ h => nomatch h⟩)
    · let env5 := liftEnv1 (a := mTy fsRecvSumTy) env4
      have hw5 : ∀ ⦃u⦄ v, isWireOnly (env5 (u := u) v) = true := isWireOnly_liftEnv1 hw4
      refine caseSum_noOp_fs_cka hw5 .v0 rfl (fun _ _ _ => trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 hw5) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (by fs_prep; rintro ρ6 ⟨⟨⟨⟨⟨_, hInv1⟩, _⟩, hR2, _, _⟩, _⟩, _⟩ _; rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _⟩⟩⟩⟩
              fs_dunlift; exact ⟨⟨hInv1.1, hInv1.2.1, fsBookStrongTblOK_mono hCnt hInv1.2.2.1, hR2⟩, fun _ _ _ h => nomatch h⟩)
      · exact hIdxMo fun msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ ⟨⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, hInv1⟩, _⟩, hR2, _, hQPost⟩, hSomeQ⟩, hInrQ⟩ => by
          dsimp only [fsMultiPureAuxBundle, envTl_cons, envHd_cons] at hEq htupEq hInv1 hR2 hQPost hSomeQ hInrQ; subst hEq
          (repeat first | rw [evalEnvMap_liftEnv1] at hInrQ | rw [evalEnvMap_liftEnvFst] at hInrQ)
          (repeat first | rw [evalEnvMap_liftEnv1] at hSomeQ | rw [evalEnvMap_liftEnvFst] at hSomeQ)
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hInrQ hSomeQ
          have hIdxMo := hQPost msgIdx mo' (hSomeQ.trans (congrArg some hInrQ))
          exact ⟨rfl, htupEq, hInv1, hR2, hIdxMo.1, hIdxMo.2.1, hIdxMo.2.2⟩

private theorem mbAccept_substSrcOK {n q : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre cntPost u0 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get (auxV Γ) = (idOf .A, idOf .B))
    (tup0 : (mTy (fsRecvTupTy (mbHsTyAt ℓ Pt))).denote)
    (hBk0 : FsBookStrongTblOK ℓ cntPre Pt tup0.1.2.2.2.1)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hRec : ∀ r, tup0.2.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r)
    {P6 : Env (mTy fsRecvIdxMoTy :: mTy fsRecvSumTy :: .prod (mTy fsRecvQResTy) (routerStTy ℓ Pt) ::
      .prod (mTy (.prod .bool (mbHsTyAt ℓ Pt))) (routerStTy ℓ Pt) :: mTy .nat ::
      .prod (mTy (fsRecvTupTy (mbHsTyAt ℓ Pt))) (routerStTy ℓ Pt) :: Δ) → Prop}
    (hP6 : ∀ msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ,
      P6 (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2) (.cons (okh1, r1) (.cons sIdx' (.cons (tup, r0) ρ)))))) →
      ρ = ρ₀ ∧ tup = tup0 ∧ FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh1.2 r1 ∧
      RInv (u0 + 2) r2 ∧ msgIdx ≤ maxAccCap ∧ msgIdx < 2 ^ 192 ∧ (∀ m, mo' = some m → FsRecvMsgOK ℓ n Pt m)) :
    FSOKg stage la sIdx qep' qR B0
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) :: .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)
      (liftEnv1 (a := mTy fsRecvIdxMoTy) (liftEnv1 (a := mTy fsRecvSumTy)
        (liftEnvFst (a := mTy fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := mTy (.prod .bool (mbHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt)
            (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (mbHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap))))))
      (exprWk1 (exprWk1 (.snd (.var .zero)))) P6
      (.ret (.pair (fsRecvOutExpr6 (idOf := idOf) B0 (mbHsTyAt ℓ Pt))
        (mkH4Expr B0 L (.fst .v5) (.snd .v3) .v4 (.fst .v0)
          (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))))))
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x))
      (cntPre * 375000000) := by
  let env6 := liftEnv1 (a := mTy fsRecvIdxMoTy) (liftEnv1 (a := mTy fsRecvSumTy)
    (liftEnvFst (a := mTy fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := mTy (.prod .bool (mbHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt)
        (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (mbHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap)))))
  have hw6 : ∀ ⦃u⦄ v, isWireOnly (env6 (u := u) v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))))
  let P₀6 : Env (mCtx (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) :: .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
    ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.2.2.1 ∧
    FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ .zero)))).2.2.2.2.1 ∧ Fits w (ρM.get (.succ (.succ (.succ (.succ .zero))))) ∧
    ValFitsW w (aEnc ℓ Pt) (mTy (mbHsTyAt ℓ Pt)) (ρM.get (.succ (.succ (.succ .zero)))).2 ∧
    HPrefix1 ((ρM.get (.succ (.succ (.succ .zero)))).2.1, (ρM.get (.succ (.succ (.succ .zero)))).2.2.1, (ρM.get (.succ (.succ (.succ .zero)))).2.2.2.1) ∧
    (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
  exact retFilterSetBk_substSrcOK (Γ' := fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) :: .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)
    hOps hw64 hℓ hL hCntLtL hCnt env6 (exprWk1 (exprWk1 (.snd (.var .zero)))) hw6 rfl
    (fsRecvOutExpr6 (idOf := idOf) B0 (mbHsTyAt ℓ Pt)) (.fst .v5) (.snd .v3) .v4 (.fst .v0)
    (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))
    (by simp [cRecMsg, noOpExpr, Expr.v0, Expr.v1, Expr.v5]) rfl rfl rfl rfl rfl rfl
    (P₀ := P₀6)
    (fun ρM _ => by
      dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, fsRecvOutExpr6, cRecMsg, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v5, Expr.eval]
      refine ⟨trivial, ?_⟩
      split
      · refine ⟨trivial, ?_⟩; split <;> first | exact trivial | exact ⟨trivial, trivial, trivial⟩
      · exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => h.1) (fun _ h => ⟨trivial, trivial, trivial, trivial, trivial, trivial, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩)
    (fun ρ6 hp6 hρ6 => by
      rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
      obtain ⟨hρEq, htupEq, hInv1, _, _, _, _⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6; subst ρ; subst tup
      dsimp only [P₀6, env6]; fs_unlift; exact ⟨hAux0, hBk0, hInv1.2.2.1, hρ6.2.2.2.2.1, hInv1.1, hInv1.2.1, hctLen⟩)
    (fun ρ6 hp6 _ => by
      rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
      obtain ⟨hρEq, htupEq, _, hR2, hIdxAcc, hIdx192, hMoOK⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6; subst ρ; subst tup
      refine ⟨hR2, fun v' idx mOut hYr => ?_⟩
      dsimp only [env6] at hYr; fs_unlift at hYr
      dsimp only [mapVarAux, exprWk1, Expr.renameM, fsRecvOutExpr6, cRecMsg, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v5, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hYr
      rcases mo' with _ | m
      · rcases hrec : tup0.2.2.2.2.2.2 with _ | r <;> rw [hrec] at hYr
        · cases hYr
        · rcases Prod.mk.inj (Option.some.inj (Option.some.inj hYr)) with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact ⟨hIdxAcc, hIdx192, fsRecvMsgOK_of_send (hRec r hrec).1, fun _ h => nomatch h⟩
      · rcases Prod.mk.inj (Option.some.inj (Option.some.inj hYr)) with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        exact ⟨hIdxAcc, hIdx192, hMoOK m rfl, fun _ h => nomatch h⟩)

private theorem mbInrIdxMo_substSrcOK {n q : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre cntPost u0 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get (auxV Γ) = (idOf .A, idOf .B))
    (tup0 : (mTy (fsRecvTupTy (mbHsTyAt ℓ Pt))).denote)
    (hBk0 : FsBookStrongTblOK ℓ cntPre Pt tup0.1.2.2.2.1)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hRec : ∀ r, tup0.2.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r)
    {P6 : Env (mTy fsRecvIdxMoTy :: mTy fsRecvSumTy :: .prod (mTy fsRecvQResTy) (routerStTy ℓ Pt) ::
      .prod (mTy (.prod .bool (mbHsTyAt ℓ Pt))) (routerStTy ℓ Pt) :: mTy .nat ::
      .prod (mTy (fsRecvTupTy (mbHsTyAt ℓ Pt))) (routerStTy ℓ Pt) :: Δ) → Prop}
    (hP6 : ∀ msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ,
      P6 (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2) (.cons (okh1, r1) (.cons sIdx' (.cons (tup, r0) ρ)))))) →
      ρ = ρ₀ ∧ tup = tup0 ∧ FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh1.2 r1 ∧
      RInv (u0 + 2) r2 ∧ msgIdx ≤ maxAccCap ∧ msgIdx < 2 ^ 192 ∧ (∀ m, mo' = some m → FsRecvMsgOK ℓ n Pt m)) :
    FSOKg stage la sIdx qep' qR B0
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) :: .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)
      (liftEnv1 (a := mTy fsRecvIdxMoTy) (liftEnv1 (a := mTy fsRecvSumTy)
        (liftEnvFst (a := mTy fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := mTy (.prod .bool (mbHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt)
            (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (mbHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap))))))
      (exprWk1 (exprWk1 (.snd (.var .zero)))) P6
      (.ite (.and (.bool laAux)
          (.caseOpt (fsTransFindE L (.snd (.snd (getBkE (.fst .v5) .v4)))
              (.pair (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))
            (.and (.not (.fst (getBkE (.snd .v3) .v4)))
              (.lt (.fst (.snd (getBkE (.snd .v3) .v4))) (.fst .v0)))
            (.bool false)))
        (.ret (.pair .none (.pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3)))
          (.pair (.fst (.snd (.snd (.snd .v3)))) (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) (.bool true)))))))
        (.ret (.pair (fsRecvOutExpr6 (idOf := idOf) B0 (mbHsTyAt ℓ Pt))
          (mkH4Expr B0 L (.fst .v5) (.snd .v3) .v4 (.fst .v0)
            (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))))
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x))
      (cntPre * 375000000 + max 0 (cntPre * 375000000)) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  let env6 := liftEnv1 (a := mTy fsRecvIdxMoTy) (liftEnv1 (a := mTy fsRecvSumTy)
    (liftEnvFst (a := mTy fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := mTy (.prod .bool (mbHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt)
        (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (mbHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap)))))
  have hw6 : ∀ ⦃u⦄ v, isWireOnly (env6 (u := u) v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))))
  let P₀6 : Env (mCtx (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mbHsTyAt ℓ Pt) :: .nat :: fsRecvTupTy (mbHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
    ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.2.2.1 ∧
    (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
  have hLaCond := (liftReE_and (liftReE_bool P₀6 laAux) (injCondCore_sessOK (P₀ := P₀6) hOps hw64 hℓ hL
    (.fst .v5) (.snd .v3) .v4 (.fst .v0) (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))
    rfl rfl rfl rfl rfl rfl (isAutoFitsZero_compilePureAuxExpr _ _ rfl)
    fun _ h => ⟨h.1, trivial, trivial, trivial, trivial, trivial, h.2.1, h.2.2⟩)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  refine SubstSrcOK.ite_fsPure hw6 hLaCond
    (fun ρ6 hp6 _ => by
      rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
      obtain ⟨hρEq, htupEq, _, _, _, _, _⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6; subst ρ; subst tup
      dsimp only [P₀6, env6]; fs_unlift; exact ⟨hAux0, hBk0, hctLen⟩) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs hw6 rfl _ rfl
      (fun _ _ _ => exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
      (by fs_prep; rintro ρ6 ⟨hp6, _⟩ _
          rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
          obtain ⟨_, _, hInv1, hR2, _, _, _⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6; try dsimp only [env6]
          fs_unlift
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v3, Expr.eval, Env.get_cons_succ, Env.get_cons_zero]
          exact ⟨hsSetLfWin_stepInv HPrefix1 RInv ⟨hInv1.1, hInv1.2.1, fsBookStrongTblOK_mono hCnt hInv1.2.2.1, hR2⟩, fun _ _ _ h => nomatch h⟩)
  · exact mbAccept_substSrcOK hOps hw64 hℓ hL hCntLtL hCnt envMap hwEnv ρ₀ hAux0 tup0 hBk0 hctLen hRec
      fun msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ ⟨hp6, _⟩ => hP6 msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ hp6

/-- **`SubstSrcOK` for `fsMultiDFBucketPaperFsRecvC L B0 laAux Δcka`** (`#59`, `mbHsTyAt`, any `laAux : Bool`). -/
theorem fsMultiDFBucketPaperFsRecvC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ} {pqB addrB : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka))) (hBAcc : B0 ≤ maxAccCap)
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hE : Expr (fOps B0) Γ (mbHsTyAt ℓ Pt)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (tE : Expr (fOps B0) Γ .nat) (vE : Expr (fOps B0) Γ (.sum (.base .rs) .nat))
    (hdrE : Expr (fOps B0) Γ ckaHdrT) (ctE : Expr (fOps B0) Γ (.base .ct)) (recE : Expr (fOps B0) Γ (.opt cRecTy))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPB B0; let ρM := evalEnvMap envMap ρ; let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM; let ctVal := (compilePureAuxExpr MP ctE).eval ρM
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP recE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
      ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ ctVal.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (hdrVal, ctVal) ∧
      (∀ r, (compilePureAuxExpr MP recE).eval ρM = some r → FsRecOK ℓ q n Pt r)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (fsMultiDFBucketPaperFsRecvC L B0 laAux Δcka hE ctxE pE tE vE hdrE ctE recE)
      (fun ρ yr =>
        let MP := fsPB B0; let v0 := (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ)
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
            (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps)
      (max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij))) := by
  dsimp only [fsMultiDFBucketPaperFsRecvC, fsMultiDFBucketHsGetBookAt, fsMultiDFBucketHsSetBookAt, fsMultiDFBucketHsSetLfWin,
    fsMultiDFBucketHsMk, fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin]
  refine SubstSrcOK.le_work (B := max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
      ((cntPre * 375000000 + max (max (qB .cs + max 0 0) 0) 0) + max 0 ((cntPre * 375000000 + max (qB .dl) (qB .ij)) +
        max 0 (max 0 (cntPre * 375000000 + max 0 (cntPre * 375000000))))))
    (by simp only [Nat.max_zero, Nat.zero_max, Nat.add_zero]; apply max_le_max le_rfl; generalize max (qB .dl) (qB .ij) = qdlij; omega) ?_
  refine fsRecvBindCaseSum_substSrcOK hOps hBAcc hCnt hu2 hRMono envMap rExpr hE ctxE pE tE vE hdrE ctE recE _
    hwEnv hrWire hhNo hctxNo htNo hvNo hhdrNo hctNo hrecNo hAux hPre fun ρ₀ hp₀ hρ₀ => ?_
  obtain ⟨_, _, _, _, fv, _, _, _, hInv0, hGs0, _, hctLen, _, hLR, hRec⟩ := hPre ρ₀ hp₀ hρ₀
  let ρM₀ := evalEnvMap envMap ρ₀
  let tup0 : (mTy (fsRecvTupTy (mbHsTyAt ℓ Pt))).denote :=
    ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 tE).eval ρM₀, (cP B0 vE).eval ρM₀,
     (cP B0 hdrE).eval ρM₀, (cP B0 ctE).eval ρM₀, (cP B0 recE).eval ρM₀)
  exact fsRecvOkGateInr_substSrcOK hc hAns hOps hw64 hℓ hL hsIdxFit hEpDelta huAcc hCapAcc hAcc192 hCnt hu2 hRMono
    envMap rExpr hwEnv ρ₀ (hAux ρ₀ hp₀) tup0 hInv0 hGs0 hctLen
    (exprFitsW_val w (aEnc ℓ Pt) _ _ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fv) hLR _
    fun hP6 => mbInrIdxMo_substSrcOK hOps hw64 hℓ hL hCntLtL hCnt envMap hwEnv ρ₀ (hAux ρ₀ hp₀) tup0 hInv0.2.2.1 hctLen hRec hP6

private theorem laTrueBlocked_sessOK {n q B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre pqB addrB : ℕ}
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hEpDelta : Fits w (epCap + (2 + Δcka))) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P₀2 : Env (mCtx (.nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) → Prop}
    (hP₀2 : ∀ ρM, P₀2 ρM → ρM.get (auxV (.nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) = (idOf .A, idOf .B) ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ .zero)).1.2.2.2.1 ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) (ρM.get (.succ .zero)).2.1 ∧
      (ρM.get (.succ .zero)).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n) :
    SessOK w (aEnc ℓ Pt) Ans Wd P₀2
      (lRE0 (cP B0 (.caseOpt (fsTransFindE L (.snd (.snd (getBkE (.fst .v1) .v0)))
          (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
        (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1))))) (.not (.fst (getBkE (.fst .v1) .v0))))
        (.bool false))))
      (fun _ _ => True) (cntPre * 375000000) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w; have hΔ : Fits w (2 + Δcka) := fits_mono (by omega) hEpDelta
  have hMatch2 := matched_sessOK (P₀ := P₀2) hw64 hℓ hL hOps (.fst .v1) .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
    (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) rfl rfl rfl rfl (fun ρM h => (hP₀2 ρM h).1)
    (fun ρM h => ⟨trivial, trivial, trivial, trivial, (hP₀2 ρM h).2.1, (hP₀2 ρM h).2.2.2⟩)
  have hNoneB0 : SessOK w (aEnc ℓ Pt) Ans Wd (fun ρM => P₀2 ρM ∧ True)
      (lRE0 (cP B0 (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1))))) (.not (.fst (getBkE (.fst .v1) .v0))))))
      _ 0 :=
    sessOK_of_noOp_fs (P₀ := fun ρM => P₀2 ρM ∧ True)
      (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1))))) (.not (.fst (getBkE (.fst .v1) .v0))))
      (by simp [healedByE, cGsTL, CryptoGames.SM.leN, noOpExpr, Expr.v0, Expr.v1])
      fun ρM ⟨hp, _⟩ => show exprFitsW w (aEnc ℓ Pt) (cP B0 (healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1))))) ρM ∧
          exprFitsW w (aEnc ℓ Pt) (cP B0 (getBkE (.fst .v1) .v0)) ρM from
        ⟨exprFitsW_healedByE (O := aOps) trivial trivial fun x hx => ⟨hΔ, fits_mono (Nat.add_le_add_right ((hP₀2 ρM hp).2.2.1.tL_le x hx) (2 + Δcka)) hEpDelta⟩,
         exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) (cP B0 (getBkE (.fst .v1) .v0)) (isAutoFitsZero_compilePureAuxExpr (fsPB B0) (getBkE (.fst .v1) .v0) rfl) ρM⟩
  have hNoneB := hNoneB0.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  exact (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0) hMatch2 (fun _ _ _ _ => trivial) hNoneB
    ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le

private theorem laFalseInrIdxMo_substSrcOK {n q : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre cntPost u0 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get (auxV Γ) = (idOf .A, idOf .B))
    (tup0 : (mTy (fsRecvTupTy (mHsTyAt ℓ Pt))).denote)
    (hBk0 : FsBookStrongTblOK ℓ cntPre Pt tup0.1.2.2.2.1)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hRec : ∀ r, tup0.2.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r)
    {P6 : Env (mTy fsRecvIdxMoTy :: mTy fsRecvSumTy :: .prod (mTy fsRecvQResTy) (routerStTy ℓ Pt) ::
      .prod (mTy (.prod .bool (mHsTyAt ℓ Pt))) (routerStTy ℓ Pt) :: mTy .nat ::
      .prod (mTy (fsRecvTupTy (mHsTyAt ℓ Pt))) (routerStTy ℓ Pt) :: Δ) → Prop}
    (hP6 : ∀ msgIdx mo' resSum qres1 r2 okh1 r1 sIdx' tup r0 ρ,
      P6 (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2) (.cons (okh1, r1) (.cons sIdx' (.cons (tup, r0) ρ)))))) →
      ρ = ρ₀ ∧ tup = tup0 ∧ FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre (u0 + 1) okh1.2 r1 ∧
      RInv (u0 + 2) r2 ∧ msgIdx ≤ maxAccCap ∧ msgIdx < 2 ^ 192 ∧ (∀ m, mo' = some m → FsRecvMsgOK ℓ n Pt m)) :
    FSOKg stage la sIdx qep' qR B0
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mHsTyAt ℓ Pt) :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
      (liftEnv1 (a := mTy fsRecvIdxMoTy) (liftEnv1 (a := mTy fsRecvSumTy)
        (liftEnvFst (a := mTy fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := mTy (.prod .bool (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt)
            (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap))))))
      (exprWk1 (exprWk1 (.snd (.var .zero)))) P6
      (.caseOpt (fsRecvOutExpr6 (idOf := idOf) B0 (mHsTyAt ℓ Pt))
        (.ret (.pair .none (mkH4Expr B0 L (.fst .v5) (.snd .v3) .v4 (.fst .v0)
          (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))))))
        (.ret (.pair (.some .v0) (mkH4Expr B0 L (.fst .v6) (.snd .v4) .v5 (.fst .v1)
          (.fst (.snd (.snd (.snd (.snd .v6))))) (.fst (.snd (.snd (.snd (.snd (.snd .v6))))))))))
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x))
      (max (cntPre * 375000000) (cntPre * 375000000)) := by
  let env6 := liftEnv1 (a := mTy fsRecvIdxMoTy) (liftEnv1 (a := mTy fsRecvSumTy)
    (liftEnvFst (a := mTy fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := mTy (.prod .bool (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt)
        (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap)))))
  have hw6 : ∀ ⦃u⦄ v, isWireOnly (env6 (u := u) v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))))
  exact caseOptAccept_substSrcOK (Γ' := fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .prod .bool (mHsTyAt ℓ Pt) :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
    hOps hw64 hℓ hL hCntLtL hCnt env6 (exprWk1 (exprWk1 (.snd (.var .zero)))) hw6 rfl
    (fsRecvOutExpr6 (idOf := idOf) B0 (mHsTyAt ℓ Pt))
    (.fst .v5) (.snd .v3) .v4 (.fst .v0) (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))
    (.fst .v6) (.snd .v4) .v5 (.fst .v1) (.fst (.snd (.snd (.snd (.snd .v6))))) (.fst (.snd (.snd (.snd (.snd (.snd .v6))))))
    (by simp [cRecMsg, noOpExpr, Expr.v0, Expr.v1, Expr.v5]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (P₀ := fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.2.2.1 ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ .zero)))).2.2.2.2.1 ∧ Fits w (ρM.get (.succ (.succ (.succ (.succ .zero))))) ∧
      ValFitsW w (aEnc ℓ Pt) (mTy (mHsTyAt ℓ Pt)) (ρM.get (.succ (.succ (.succ .zero)))).2 ∧
      HPrefix1 ((ρM.get (.succ (.succ (.succ .zero)))).2.1, (ρM.get (.succ (.succ (.succ .zero)))).2.2.1, (ρM.get (.succ (.succ (.succ .zero)))).2.2.2.1) ∧
      (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (P₀' := fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))).1.2.2.2.1 ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ .zero))))).2.2.2.2.1 ∧ Fits w (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))) ∧
      ValFitsW w (aEnc ℓ Pt) (mTy (mHsTyAt ℓ Pt)) (ρM.get (.succ (.succ (.succ (.succ .zero))))).2 ∧
      HPrefix1 ((ρM.get (.succ (.succ (.succ (.succ .zero))))).2.1, (ρM.get (.succ (.succ (.succ (.succ .zero))))).2.2.1, (ρM.get (.succ (.succ (.succ (.succ .zero))))).2.2.2.1) ∧
      (ρM.get (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (fun _ _ _ => by
      dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, fsRecvOutExpr6, cRecMsg, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v5, Expr.eval]
      refine ⟨trivial, ?_⟩
      split
      · refine ⟨trivial, ?_⟩; split <;> first | exact trivial | exact ⟨trivial, trivial, trivial⟩
      · exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => h.1) (fun _ h => ⟨trivial, trivial, trivial, trivial, trivial, trivial, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩)
    (fun _ h => h.1) (fun _ h => ⟨trivial, trivial, trivial, trivial, trivial, trivial, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩)
    (fun ρ6 hp6 hρ6 => by
      rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
      obtain ⟨hρEq, htupEq, hInv1, _, _, _, _⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6; subst ρ; subst tup; dsimp only [env6]; fs_unlift
      exact ⟨hAux0, hBk0, hInv1.2.2.1, hρ6.2.2.2.2.1, hInv1.1, hInv1.2.1, hctLen⟩)
    (fun x ρ6 hp6 hρ7 => by
      rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
      obtain ⟨hρEq, htupEq, hInv1, _, _, _, _⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6; subst ρ; subst tup; dsimp only [env6]; fs_unlift
      exact ⟨hAux0, hBk0, hInv1.2.2.1, hρ7.2.2.2.2.2.1, hInv1.1, hInv1.2.1, hctLen⟩)
    (fun ρ6 hp6 _ => by
      rcases ρ6 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩⟩
      obtain ⟨hρEq, htupEq, _, hR2, hIdxAcc, hIdx192, hMoOK⟩ := hP6 _ _ _ _ _ _ _ _ _ _ _ hp6; subst ρ; subst tup
      refine ⟨hR2, fun v' idx mOut hYr => ?_⟩; dsimp only [env6] at hYr; fs_unlift at hYr
      dsimp only [mapVarAux, exprWk1, Expr.renameM, fsRecvOutExpr6, cRecMsg, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v5, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hYr
      rcases mo' with _ | m
      · rcases hrec : tup0.2.2.2.2.2.2 with _ | r <;> rw [hrec] at hYr
        · cases hYr
        · rcases Prod.mk.inj (Option.some.inj (Option.some.inj hYr)) with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact ⟨hIdxAcc, hIdx192, fsRecvMsgOK_of_send (hRec r hrec).1, fun _ h => nomatch h⟩
      · rcases Prod.mk.inj (Option.some.inj (Option.some.inj hYr)) with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        exact ⟨hIdxAcc, hIdx192, hMoOK m rfl, fun _ h => nomatch h⟩)

private theorem laTrueAccept_substSrcOK {n q : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 L maxAccCap cntPre cntPost u0 pqB addrB : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (ρ₀ : Env Δ) (hAux0 : (evalEnvMap envMap ρ₀).get (auxV Γ) = (idOf .A, idOf .B))
    (tup0 : (mTy (fsRecvTupTy (mHsTyAt ℓ Pt))).denote) {r0_unused : (routerStTy ℓ Pt).denote}
    (hInv0 : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 tup0.1 r0_unused)
    (hctLen : tup0.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hRec : ∀ r, tup0.2.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r)
    {P5 : Env (mTy fsRecvIdxMoTy :: mTy fsRecvSumTy :: .prod (mTy fsRecvQResTy) (routerStTy ℓ Pt) ::
      mTy .nat :: .prod (mTy (fsRecvTupTy (mHsTyAt ℓ Pt))) (routerStTy ℓ Pt) :: Δ) → Prop}
    (hP5 : ∀ msgIdx mo' resSum qres1 r2 sIdx' tup r0 ρ,
      P5 (.cons (msgIdx, mo') (.cons resSum (.cons (qres1, r2) (.cons sIdx' (.cons (tup, r0) ρ))))) →
      ρ = ρ₀ ∧ tup = tup0 ∧ RInv (u0 + 2) r2 ∧ msgIdx ≤ maxAccCap ∧ msgIdx < 2 ^ 192 ∧ (∀ m, mo' = some m → FsRecvMsgOK ℓ n Pt m)) :
    FSOKg stage la sIdx qep' qR B0
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
      (liftEnv1 (a := mTy fsRecvIdxMoTy) (liftEnv1 (a := mTy fsRecvSumTy)
        (liftEnvFst (a := mTy fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
          (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap)))))
      (exprWk1 (exprWk1 (.snd (.var .zero)))) P5
      (.caseOpt (fsRecvOutExpr5 (idOf := idOf) B0)
        (.ret (.pair .none (mkH4Expr B0 L (.fst .v4) (.fst .v4) .v3 (.fst .v0)
          (.fst (.snd (.snd (.snd (.snd .v4))))) (.fst (.snd (.snd (.snd (.snd (.snd .v4)))))))))
        (.ret (.pair (.some .v0) (mkH4Expr B0 L (.fst .v5) (.fst .v5) .v4 (.fst .v1)
          (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))))
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x))
      (max (cntPre * 375000000) (cntPre * 375000000)) := by
  let env5 := liftEnv1 (a := mTy fsRecvIdxMoTy) (liftEnv1 (a := mTy fsRecvSumTy)
    (liftEnvFst (a := mTy fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
      (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap))))
  have hw5 : ∀ ⦃u⦄ v, isWireOnly (env5 (u := u) v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))))
  exact caseOptAccept_substSrcOK (Γ' := fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
    hOps hw64 hℓ hL hCntLtL hCnt env5 (exprWk1 (exprWk1 (.snd (.var .zero)))) hw5 rfl
    (fsRecvOutExpr5 (idOf := idOf) B0)
    (.fst .v4) (.fst .v4) .v3 (.fst .v0) (.fst (.snd (.snd (.snd (.snd .v4))))) (.fst (.snd (.snd (.snd (.snd (.snd .v4))))))
    (.fst .v5) (.fst .v5) .v4 (.fst .v1) (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))
    (by simp [cRecMsg, noOpExpr, Expr.v0, Expr.v1, Expr.v4]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (P₀ := fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.2.2.1 ∧
      Fits w (ρM.get (.succ (.succ (.succ .zero)))) ∧ ValFitsW w (aEnc ℓ Pt) (mTy (mHsTyAt ℓ Pt)) (ρM.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
      HPrefix1 ((ρM.get (.succ (.succ (.succ (.succ .zero))))).1.1, (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.1, (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.2.1) ∧
      (ρM.get (.succ (.succ (.succ (.succ .zero))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (P₀' := fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.2.2.1 ∧
      Fits w (ρM.get (.succ (.succ (.succ (.succ .zero))))) ∧ ValFitsW w (aEnc ℓ Pt) (mTy (mHsTyAt ℓ Pt)) (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1 ∧
      HPrefix1 ((ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.1, (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.1, (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1.2.2.1) ∧
      (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (fun _ _ _ => by
      dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, fsRecvOutExpr5, cRecMsg, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.v4, Expr.eval]
      refine ⟨trivial, ?_⟩
      split
      · refine ⟨trivial, ?_⟩; split <;> first | exact trivial | exact ⟨trivial, trivial, trivial⟩
      · exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => h.1) (fun _ h => ⟨trivial, trivial, trivial, trivial, trivial, trivial, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩)
    (fun _ h => h.1) (fun _ h => ⟨trivial, trivial, trivial, trivial, trivial, trivial, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩)
    (fun ρ5 hp5 hρ5 => by
      rcases ρ5 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
      obtain ⟨hρEq, htupEq, _, _, _, _⟩ := hP5 _ _ _ _ _ _ _ _ _ hp5; subst ρ; subst tup; dsimp only [env5]; fs_unlift
      exact ⟨hAux0, hInv0.2.2.1, hρ5.2.2.2.1, hInv0.1, hInv0.2.1, hctLen⟩)
    (fun x ρ5 hp5 hρ6 => by
      rcases ρ5 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
      obtain ⟨hρEq, htupEq, _, _, _, _⟩ := hP5 _ _ _ _ _ _ _ _ _ hp5; subst ρ; subst tup; dsimp only [env5]; fs_unlift
      exact ⟨hAux0, hInv0.2.2.1, hρ6.2.2.2.2.1, hInv0.1, hInv0.2.1, hctLen⟩)
    (fun ρ5 hp5 _ => by
      rcases ρ5 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
      obtain ⟨hρEq, htupEq, hR2, hIdxAcc, hIdx192, hMoOK⟩ := hP5 _ _ _ _ _ _ _ _ _ hp5; subst ρ; subst tup
      refine ⟨hR2, fun v' idx mOut hYr => ?_⟩; dsimp only [env5] at hYr; fs_unlift at hYr
      dsimp only [mapVarAux, exprWk1, Expr.renameM, fsRecvOutExpr5, cRecMsg, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v4, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hYr
      rcases mo' with _ | m
      · rcases hrec : tup0.2.2.2.2.2.2 with _ | r <;> rw [hrec] at hYr
        · cases hYr
        · rcases Prod.mk.inj (Option.some.inj (Option.some.inj hYr)) with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          exact ⟨hIdxAcc, hIdx192, fsRecvMsgOK_of_send (hRec r hrec).1, fun _ h => nomatch h⟩
      · rcases Prod.mk.inj (Option.some.inj (Option.some.inj hYr)) with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        exact ⟨hIdxAcc, hIdx192, hMoOK m rfl, fun _ h => nomatch h⟩)

/-- **`SubstSrcOK` for `fsMultiFsRecvC L B0 laAux Δcka`** (`#56`, `mHsTyAt`, both `laAux = true` and `laAux = false`). -/
theorem fsMultiFsRecvC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ} {pqB addrB : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka))) (hBAcc : B0 ≤ maxAccCap)
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hE : Expr (fOps B0) Γ (mHsTyAt ℓ Pt)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (tE : Expr (fOps B0) Γ .nat) (vE : Expr (fOps B0) Γ (.sum (.base .rs) .nat))
    (hdrE : Expr (fOps B0) Γ ckaHdrT) (ctE : Expr (fOps B0) Γ (.base .ct)) (recE : Expr (fOps B0) Γ (.opt cRecTy))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPB B0; let ρM := evalEnvMap envMap ρ; let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM; let ctVal := (compilePureAuxExpr MP ctE).eval ρM
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hdrE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP recE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
      ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ ctVal.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (hdrVal, ctVal) ∧
      (∀ r, (compilePureAuxExpr MP recE).eval ρM = some r → FsRecOK ℓ q n Pt r)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (fsMultiFsRecvC L B0 laAux Δcka hE ctxE pE tE vE hdrE ctE recE)
      (fun ρ yr =>
        let MP := fsPB B0; let v0 := (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ)
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
            (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps)
      (max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij))) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  cases laAux
  · -- `laAux = false`
    dsimp only [fsMultiFsRecvC, Bool.false_eq_true, ↓reduceIte, fsMultiHsGetBookAt, fsMultiHsSetBookAt,
      fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin]
    refine SubstSrcOK.le_work (B := max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        ((cntPre * 375000000 + max (max (qB .cs + max 0 0) 0) 0) + max 0 ((cntPre * 375000000 + max (qB .dl) (qB .ij)) +
          max 0 (max 0 (max (cntPre * 375000000) (cntPre * 375000000))))))
      (by simp only [Nat.max_zero, Nat.zero_max, Nat.add_zero, Nat.max_self]; apply max_le_max le_rfl; generalize max (qB .dl) (qB .ij) = qdlij; omega) ?_
    refine fsRecvBindCaseSum_substSrcOK hOps hBAcc hCnt hu2 hRMono envMap rExpr hE ctxE pE tE vE hdrE ctE recE _
      hwEnv hrWire hhNo hctxNo htNo hvNo hhdrNo hctNo hrecNo hAux hPre fun ρ₀ hp₀ hρ₀ => ?_
    obtain ⟨_, _, _, _, fv, _, _, _, hInv0, hGs0, _, hctLen, _, hLR, hRec⟩ := hPre ρ₀ hp₀ hρ₀
    let ρM₀ := evalEnvMap envMap ρ₀
    let tup0 : (mTy (fsRecvTupTy (mHsTyAt ℓ Pt))).denote :=
      ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 tE).eval ρM₀, (cP B0 vE).eval ρM₀,
       (cP B0 hdrE).eval ρM₀, (cP B0 ctE).eval ρM₀, (cP B0 recE).eval ρM₀)
    exact fsRecvOkGateInr_substSrcOK hc hAns hOps hw64 hℓ hL hsIdxFit hEpDelta huAcc hCapAcc hAcc192 hCnt hu2 hRMono
      envMap rExpr hwEnv ρ₀ (hAux ρ₀ hp₀) tup0 hInv0 hGs0 hctLen
      (exprFitsW_val w (aEnc ℓ Pt) _ _ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fv) hLR _
      fun hP6 => laFalseInrIdxMo_substSrcOK hOps hw64 hℓ hL hCntLtL hCnt envMap hwEnv ρ₀ (hAux ρ₀ hp₀) tup0 hInv0.2.2.1 hctLen hRec hP6
  · -- `laAux = true`
    dsimp only [fsMultiFsRecvC, ↓reduceIte, fsMultiHsGetBookAt, fsMultiHsSetBookAt, fsMultiHsSetLfWin,
      fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin]
    refine SubstSrcOK.le_work (B := max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        (cntPre * 375000000 + max 0 ((cntPre * 375000000 + max (qB .dl) (qB .ij)) +
          max 0 (max 0 (cntPre * 375000000 + max 0 (max (cntPre * 375000000) (cntPre * 375000000)))))))
      (by simp only [Nat.zero_max, Nat.max_self]; apply max_le_max le_rfl; generalize max (qB .dl) (qB .ij) = qdlij; omega) ?_
    refine fsRecvBindCaseSum_substSrcOK hOps hBAcc hCnt hu2 hRMono envMap rExpr hE ctxE pE tE vE hdrE ctE recE _
      hwEnv hrWire hhNo hctxNo htNo hvNo hhdrNo hctNo hrecNo hAux hPre fun ρ₀ hp₀ hρ₀ => ?_
    obtain ⟨_, _, _, _, _, _, _, _, hInv0, hGs0, _, hctLen, _, hLR, hRec⟩ := hPre ρ₀ hp₀ hρ₀
    have hBlockedSess := laTrueBlocked_sessOK (Γ := Γ) (P₀2 := fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧
      FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ .zero)).1.2.2.2.1 ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) (ρM.get (.succ .zero)).2.1 ∧
      (ρM.get (.succ .zero)).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n) hOps hw64 hℓ hL hEpDelta fun _ h => h
    refine SubstSrcOK.ite_fsPure (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) hBlockedSess
      (by fs_prep; rintro ρ2 ⟨⟨hEq, htupEq, _⟩, _⟩ _; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
          dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst htupEq; fs_unlift; exact ⟨hAux ρ₀ hp₀, hInv0.2.2.1, hGs0, hctLen⟩) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (by fs_prep; rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
            dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq; fs_unlift
            dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.eval]
            rw [congrArg Prod.fst htupEq]; exact ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ hInv0, fun _ _ _ h => nomatch h⟩)
    · refine bind_fs (Qa := fun _ qres => RInv (u0 + 2) qres.2 ∧
          ValFitsW w (aEnc ℓ Pt) (.opt (.sum .unit (.prod .nat (.opt (.prod lpubT PlainT))))) qres.1 ∧
          ∀ idx mo, qres.1 = some (.inr (idx, mo)) → idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
        ((fsRecvIjDlQuery_substSrcOK (qep' := qep') (Γ := .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
          hc hAns hOps hw64 hℓ hL hsIdxFit huAcc hCapAcc hAcc192 (by omega : u0 + 1 ≤ uMax)
          (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
          (.fst .v1) .v0 (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
          .v1 (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
          (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)) rfl rfl rfl rfl rfl rfl rfl rfl
          (fun _ _ _ => by dsimp only [Expr.v1, compilePureAuxExpr, exprFitsW])
          (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW])
          (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (by fs_prep; rintro ρ2 ⟨⟨⟨hEq, _⟩, _⟩, _⟩; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
              dsimp only [envTl_cons, envHd_cons] at *; subst ρ; fs_unlift; exact hAux ρ₀ hp₀)
          hLR hctLen
          (by fs_prep; rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ hρ2; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
              dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq; subst htupEq; fs_unlift
              exact ⟨trivial, trivial, trivial, trivial, hρ2.1, hInv0.2.2.1, rfl, rfl, hInv0.2.2.2⟩)).conseq
          (fun _ h => h) (fun _ _ _ ⟨hri, hvf, hout⟩ => ⟨hRMono (by omega) hu2 hri, hvf, hout⟩) le_rfl) ?_
      refine caseOpt_noOp_fs_cka (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) .v0 rfl (fun _ _ _ => trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (by fs_prep; rintro ρ3 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR2, _, _⟩, _⟩ _; rcases ρ3 with _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              dsimp only [envTl_cons, envHd_cons] at *; subst ρ; fs_unlift
              dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v2, Expr.eval]
              rw [congrArg Prod.fst htupEq]; exact ⟨⟨hInv0.1, hInv0.2.1, fsBookStrongTblOK_mono hCnt hInv0.2.2.1, hR2⟩, fun _ _ _ h => nomatch h⟩)
      · refine caseSum_noOp_fs_cka (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)))) .v0 rfl (fun _ _ _ => trivial) ?_ ?_
        · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))))) rfl _ rfl
            (fun _ _ _ => ⟨trivial, trivial⟩)
            (by fs_prep; rintro ρ5 ⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR2, _, _⟩, _⟩, _⟩ _; rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
                dsimp only [envTl_cons, envHd_cons] at *; subst ρ; fs_unlift
                dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v4, Expr.eval]
                rw [congrArg Prod.fst htupEq]; exact ⟨⟨hInv0.1, hInv0.2.1, fsBookStrongTblOK_mono hCnt hInv0.2.2.1, hR2⟩, fun _ _ _ h => nomatch h⟩)
        · let env5 := liftEnv1 (a := mTy fsRecvIdxMoTy) (liftEnv1 (a := mTy fsRecvSumTy)
            (liftEnvFst (a := mTy fsRecvQResTy) (rStTy := routerStTy ℓ Pt)
              (liftEnv1 (a := mTy .nat) (liftEnvFst (a := mTy (fsRecvTupTy (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap))))
          have hw5 : ∀ ⦃u⦄ v, isWireOnly (env5 (u := u) v) = true :=
            isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv))))
          let P₀5 : Env (mCtx (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
            ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsBookStrongTblOK ℓ cntPre Pt (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.2.2.1 ∧
            Fits w (ρM.get (.succ (.succ (.succ .zero)))) ∧ ValFitsW w (aEnc ℓ Pt) (mTy (mHsTyAt ℓ Pt)) (ρM.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
            HPrefix1 ((ρM.get (.succ (.succ (.succ (.succ .zero))))).1.1, (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.1, (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.2.2.1) ∧
            (ρM.get (.succ (.succ (.succ (.succ .zero))))).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
          have hLaCond5 := injCondCore_sessOK (P₀ := P₀5) hOps hw64 hℓ hL
            (.fst .v4) (.fst .v4) .v3 (.fst .v0) (.fst (.snd (.snd (.snd (.snd .v4))))) (.fst (.snd (.snd (.snd (.snd (.snd .v4))))))
            rfl rfl rfl rfl rfl rfl (isAutoFitsZero_compilePureAuxExpr _ _ rfl)
            fun _ h => ⟨h.1, trivial, trivial, trivial, trivial, trivial, h.2.1, h.2.2.2.2.2⟩
          refine SubstSrcOK.ite_fsPure hw5 hLaCond5
            (by rintro ρ5 ⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, _, _, _⟩, _⟩, _⟩ hρ5
                rcases ρ5 with _ | ⟨idxMo, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
                dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst htupEq; dsimp only [P₀5, env5]; fs_unlift
                exact ⟨hAux ρ₀ hp₀, hInv0.2.2.1, hρ5.2.2.2.1, hInv0.1, hInv0.2.1, hctLen⟩) ?_ ?_
          · exact SubstSrcOK.ret_noOp_fs hw5 rfl _ rfl
              (fun _ _ _ => exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
              (by fs_prep; rintro ρ5 ⟨⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR2, _, _⟩, _⟩, _⟩, _⟩ _
                  rcases ρ5 with _ | ⟨idxMo, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩⟩
                  dsimp only [envTl_cons, envHd_cons] at *; subst ρ; try dsimp only [env5]
                  fs_unlift
                  dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v4, Expr.eval, Env.get_cons_succ, Env.get_cons_zero]
                  rw [congrArg Prod.fst htupEq]
                  exact ⟨hsSetLfWin_stepInv HPrefix1 RInv ⟨hInv0.1, hInv0.2.1, fsBookStrongTblOK_mono hCnt hInv0.2.2.1, hR2⟩, fun _ _ _ h => nomatch h⟩)
          · let ρM₀ := evalEnvMap envMap ρ₀
            let tup0 : (mTy (fsRecvTupTy (mHsTyAt ℓ Pt))).denote :=
              ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 tE).eval ρM₀, (cP B0 vE).eval ρM₀,
               (cP B0 hdrE).eval ρM₀, (cP B0 ctE).eval ρM₀, (cP B0 recE).eval ρM₀)
            exact laTrueAccept_substSrcOK hOps hw64 hℓ hL hCntLtL hCnt envMap hwEnv ρ₀ (hAux ρ₀ hp₀) tup0 hInv0 hctLen hRec
              fun msgIdx mo' resSum qres1 r2 sIdx' tup r0 ρ ⟨⟨⟨⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩, hR2, _, hQPost⟩, hSomeQ⟩, hInrQ⟩, _⟩ => by
                dsimp only [fsMultiPureAuxBundle, envTl_cons, envHd_cons] at hEq htupEq hR2 hQPost hSomeQ hInrQ; subst hEq
                (repeat first | rw [evalEnvMap_liftEnv1] at hInrQ | rw [evalEnvMap_liftEnvFst] at hInrQ)
                (repeat first | rw [evalEnvMap_liftEnv1] at hSomeQ | rw [evalEnvMap_liftEnvFst] at hSomeQ)
                dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hInrQ hSomeQ
                have hIdxMo := hQPost msgIdx mo' (hSomeQ.trans (congrArg some hInrQ))
                exact ⟨rfl, htupEq, hR2, hIdxMo.1, hIdxMo.2.1, hIdxMo.2.2⟩

/-! ## §5. Polymorphic `reveal` Hook Certificates & `dummyFig8SmDFRed_dfPkgFs` -/

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem encode_vsOpt_none_le_4096 :
    (BitCodec.encode ((none : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote).map fsSendStOfV)).length ≤ 4096 := by
  dsimp only [Option.map]; rw [encode_option_none_len]; decide

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem encode_vsOpt_some_local_le_4096 {scPre : ℕ} (hsc60 : scPre < 2 ^ 60)
    (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) (hss : ss.2 ≤ scPre) :
    (BitCodec.encode ((some ss).map fsSendStOfV)).length ≤ 4096 := by
  dsimp only [Option.map]
  have hc60 : (2 : ℕ) ^ 60 ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
  rw [encode_option_some_len, encode_fsSendStOfV_len_eq]
  have hnat := encode_nat_len_le_of_lt_pow (lt_of_le_of_lt hss (lt_of_lt_of_le hsc60 hc60)); omega

/-- Shared unlift-postcondition helper deduplicating the 3 reveal `unliftMultiDFVRE_eval_props` + `fig8DFROutBound_arm2_fs` blocks. -/
private theorem revealUnlift_post {n q B0 L tcPre scPre skPre : ℕ}
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512) (htcBound : tcPre ≤ 2 * q + 6)
    (htc60 : tcPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000)
    {Γ' : List (Ty (prngSigAt ℓ Pt))} (vpE : Expr (fOps B0) Γ' (mVpTyAt ℓ Pt)) (rngE : Expr (fOps B0) Γ' (.list .nat))
    (ρM : Env (mCtx Γ')) (ssReal : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote)
    (hvsLen : (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
    (hVp : FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((cP B0 vpE).eval ρM)) :
    let vp0 := (cP B0 vpE).eval ρM
    let vrTbl0 := (cP B0 (unliftMultiDFVRE L (vpVR vpE) rngE)).eval ρM
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some (vp0.1, vp0.2.1, ssReal, vrTbl0, vp0.2.2.2.2.1, vp0.2.2.2.2.2.1, vp0.2.2.2.2.2.2)))) ∧
    ∀ k > vp0.2.2.2.2.2.2, vrTbl0 k = none := by
  intro vp0 vrTbl0
  have hUnl := unliftMultiDFVRE_eval_props (B0 := B0) (L := L) (tc := vp0.2.2.2.2.2.2) (skipCap := skPre) (vpVR vpE) rngE ρM
    hVp.2.2.1 hVp.2.2.2.1 ((le_of_eq (congrArg List.sum (List.map_congr_left fun e _ => by
      dsimp only [vpVR, compilePureAuxExpr, Expr.eval]; rcases vp0.2.2.2.1 e with _ | (_ | _) <;> rfl))).trans hVp.2.2.2.2)
  exact ⟨fig8DFROutBound_arm2_fs (w := w) (n := n) (q := q) (p := vp0.1) (rk := vp0.2.1) (vrTbl := vrTbl0)
    (γv := vp0.2.2.2.2.1) (cur? := vp0.2.2.2.2.2.1) hPt hvsLen (hVp.1.trans htcBound) (lt_of_le_of_lt hVp.1 htc60)
    hUnl.2.1 ((le_of_eq (congrArg List.sum (List.map_congr_left fun k _ => by
      rcases hvk : vrTbl0 k with _ | ⟨_, _, _⟩ <;> (dsimp only [vrTbl0] at hvk; rw [hvk])))).trans (hUnl.2.2.trans hskBound)),
    hUnl.1⟩

/-- Shared lazy-`.cs` sender-state unlift block at the start of `fsMultiRevealC` (`la = false`) and `fsMultiDFBucketRevealC` (`qB .cs` work). -/
private theorem revealLazyCsGate_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 tcPre scPre skPre cntPre cntPost u0 : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {qB : FSHdrTag → ℕ} (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hw192 : w ≤ 192) (hsIdxFit : Fits w sIdx) (hsc60 : scPre < 2 ^ 60) {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {HPrefix0 HPrefix1 : (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop}
    (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx (.prod (hsBookTailTy t1 t2 t3) (mVpTyAt ℓ Pt) :: Γ)) u → Expr aOps Δ u)
    (rExpr : Expr aOps Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let tup := (evalEnvMap envMap ρ).get .zero
      ValFitsW w (aEnc ℓ Pt) (mTy (mVpTyAt ℓ Pt)) tup.2 ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 tup.1 (rExpr.eval ρ) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre tup.2) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.caseOpt (vpVS (.snd .v0)) (.ret (.pair (.some .none) (.fst .v0)))
        (.caseSum .v0 (.ret (.pair (.some (.some .v0)) (.fst .v2)))
          (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit)) (.caseOpt .v0
              (.ret (.pair .none (.fst .v3)))
              (.ret (.pair (.some (.some .v0)) (setBkE (.fst .v4) .v2 (.pair (.bool true) (.snd (getBkE (.fst .v4) .v2))))))))))
      (fun _ yh => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yh.1.2 yh.2 ∧
        ∀ ssReal, yh.1.1 = some ssReal → (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
      (qB .cs) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  obtain ⟨hvpVf0, hInv0, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
  have hInv1_0 := fsHookStepInv_hr01 hPref _ _ hInv0
  refine SubstSrcOK.le_work (B := max 0 (max 0 (qB .cs + max 0 0))) (by omega) ?_
  refine SubstSrcOK.caseOpt_noOp_fs hwEnv (vpVS (.snd .v0)) (by simp [vpVS, noOpExpr, Expr.v0]) (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs hwEnv hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ ⟨hEq, _⟩ _ => by subst ρ; exact ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ hInv1_0,
        fun ssReal hSome => by cases Option.some.inj hSome; exact encode_vsOpt_none_le_4096⟩)
  · refine SubstSrcOK.caseSum_noOp_fs (isWireOnly_liftEnv1 hwEnv) .v0 rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (Γ := _ :: _ :: _ :: Γ) (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv))
        ((isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans hrWire)) _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (by fs_prep; rintro ρ2 ⟨⟨hEq, hSome⟩, hInl⟩ _; rcases ρ2 with _ | ⟨ss, _ | ⟨ssv, ρ⟩⟩
            dsimp only [envTl_cons, envHd_cons] at *; subst ρ
            (repeat first | rw [evalEnvMap_liftEnv1] at hInl | rw [evalEnvMap_liftEnvFst] at hInl)
            dsimp only [mapVarAux, exprWk1, Expr.renameM, vpVS, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hInl hSome
            have hssLe := hVp0.2.1 ss (hSome.trans (congrArg some hInl)); fs_unlift; erw [exprWk1_eval, exprWk1_eval]
            dsimp only [exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
            exact ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ hInv1_0,
              fun ssReal hOut => by cases Option.some.inj hOut; exact encode_vsOpt_some_local_le_4096 hsc60 ss hssLe⟩)
    · refine SubstSrcOK.bind (Qa := fun _ qcs => RInv (u0 + 2) qcs.2 ∧ ValFitsW w (aEnc ℓ Pt) (.opt fsSendStT) qcs.1 ∧
            ∀ ss, qcs.1 = some ss → (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096)
        ((SubstSrcOK.withValFitsW (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0)
            (Γ := .nat :: .sum (.base .ss) .nat :: .prod (hsBookTailTy t1 t2 t3) (mVpTyAt ℓ Pt) :: Γ)
            hc .cs u0 (liftEnv1 (liftEnv1 envMap)) (exprWk1 (exprWk1 rExpr)) (.pair .v0 .unit)
            (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv)) rfl ((isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans hrWire))
            (Q := fun _ y => RInv (u0 + 2) y.2 ∧ ∀ ss, y.1 = some ss → (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096)
            (fun _ _ => by fs_prep; exact ⟨trivial, trivial⟩)
            (by fs_prep; rintro ρ2 ⟨⟨hEq, hSome⟩, hInr⟩; rcases ρ2 with _ | ⟨sIdx', _ | ⟨ssv, ρ⟩⟩
                dsimp only [envTl_cons, envHd_cons] at *; subst ρ; (repeat rw [evalEnvMap_liftEnv1] at hInr)
                dsimp only [exprWk1, Expr.renameM, vpVS, compilePureAuxExpr, Expr.v0, Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ] at hInr hSome
                have hsIdxVal : Fits w sIdx' := by have hv := hvpVf0.2.2.1; rw [hSome, hInr] at hv; exact hv
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, exprWk1_eval, exprWk1_eval]
                exact ⟨⟨by omega, hsIdxFit, hsIdxVal, trivial⟩, hInv0.2.2.2⟩)
            (fun _ y _ hqp hri => ⟨hRMono (by omega) hu2 hri, fun ss hss => vsLen_of_qPost_cs hw192 hAns _ ss (hss ▸ hqp)⟩))).conseq
          (fun _ h => h) (fun _ _ _ ⟨⟨hri, hlen⟩, hvf⟩ => ⟨hri, hvf.1, hlen⟩) le_rfl) ?_
      refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv))) .v0 rfl (fun _ _ _ => trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv))) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (by fs_prep; rintro ρ3 ⟨⟨⟨⟨hEq, _⟩, _⟩, hR2, _, _⟩, _⟩ _; rcases ρ3 with _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨ssv, ρ⟩⟩⟩
              dsimp only [envTl_cons, envHd_cons] at *; subst ρ; fs_unlift
              dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v3, Expr.eval, Env.get_cons_succ, Env.get_cons_zero]
              exact ⟨⟨hInv1_0.1, hInv1_0.2.1, fsBookStrongTblOK_mono hCnt hInv1_0.2.2.1, hR2⟩, fun _ h => nomatch h⟩)
      · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv)))) rfl _
          (by simp [noOpExpr, Expr.v0, Expr.v2, Expr.v4])
          (by fs_prep; rintro ρ4 _ _; rcases ρ4 with _ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨ssv, ρ⟩⟩⟩⟩; fs_dunlift
              exact exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ _ rfl) _)
          (by fs_prep; rintro ρ4 ⟨⟨⟨⟨hEq, _⟩, _⟩, hR2, _, hLenPost⟩, hSomeCs⟩ hρ4
              rcases ρ4 with _ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, _ | ⟨sIdx', _ | ⟨ssv, ρ⟩⟩⟩⟩
              dsimp only [envTl_cons, envHd_cons] at *; subst ρ; fs_unlift
              dsimp only [mapVarAux, exprWk1, Expr.renameM, setBkE, getBkE, compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v4, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
              refine ⟨?_, fun ssReal hOut => by cases Option.some.inj hOut; exact hLenPost ss hSomeCs⟩
              have hM := hsSetBook_markCorr_stepInv HPrefix1 RInv hCnt hInv1_0.1 hInv1_0.2.1 hInv1_0.2.2.1 hR2 sIdx' hρ4.2.2.1
              rcases hget : ((evalEnvMap envMap ρ₀).get .zero).1.2.2.2.1 sIdx' with _ | b <;> (dsimp only at hM; rw [hget] at hM; exact hM))

/-- **`SubstSrcOK` for `fsMultiDFBucketRevealC L laAux`** (`#59`, `mbHsTyAt`, `qB .cs` work). -/
theorem fsMultiDFBucketRevealC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hw192 : w ≤ 192)
    (hL : Fits w L) (hsIdxFit : Fits w sIdx) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60) (hsc60 : scPre < 2 ^ 60)
    (hskBound : skPre ≤ (q + 2) * 50000) {HPrefix0 HPrefix1 : _ → Prop}
    (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hE : Expr (fOps B0) Γ (mbHsTyAt ℓ Pt)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (vpE : Expr (fOps B0) Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (_hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (_hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPB B0; let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (fsMultiDFBucketRevealC L laAux hE ctxE pE vpE)
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
        (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)) (qB .cs) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, _, _, fvp, hInv0, _, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
  have hvpVf := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fvp
  dsimp only [fsMultiDFBucketRevealC, fsMultiDFBucketHsGetBookAt, fsMultiDFBucketHsSetBookAt,
    fsMultiDFBucketHsMk, fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin]
  refine SubstSrcOK.le_work (B := 0 + (qB .cs + max 0 (0 + max 0 0))) (by omega) ?_
  refine SubstSrcOK.bind (Qa := fun _ tup => tup.1 = ((cP B0 hE).eval ρM₀, (cP B0 vpE).eval ρM₀) ∧ tup.2 = rExpr.eval ρ₀)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hvpNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fvp⟩) (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩)) ?_
  refine SubstSrcOK.bind (Qa := fun _ yh => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yh.1.2 yh.2 ∧
      ∀ ssReal, yh.1.1 = some ssReal → (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
    (revealLazyCsGate_substSrcOK hc hAns hw192 hsIdxFit hsc60 hPref hCnt hu2 hRMono
      (liftEnvFst envMap) (.snd (.var .zero)) (isWireOnly_liftEnvFst hwEnv) rfl
      (by fs_prep; rintro ρ1 ⟨hEq, htupEq, hrEq⟩ _; rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
          dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq; fs_unlift
          dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_zero]; rw [htupEq]; exact ⟨hvpVf, hInv0, hVp0⟩)) ?_
  refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) (.fst .v0) rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (by fs_prep; rintro ρ2 ⟨⟨_, hInv2, _⟩, _⟩ _; rcases ρ2 with _ | ⟨⟨yh1, r2⟩, _⟩; fs_dunlift
          exact ⟨hInv2, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
  · refine SubstSrcOK.bind _ (rangeListC_substSrcOK stage la sIdx qep' qR B0 L hL
      (Γ' := .opt (.base .ss) :: .prod (.opt (.opt (.base .ss))) (mbHsTyAt ℓ Pt) :: .prod (mbHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ)
      (liftEnv1 (liftEnvFst (liftEnvFst envMap))) (exprWk1 (.snd (.var .zero))) rfl) ?_
    let env4 := liftEnvFst (a := mTy (.list .nat)) (rStTy := routerStTy ℓ Pt)
      (liftEnv1 (a := mTy (.opt (.base CKASort.ss))) (liftEnvFst (a := mTy (.prod (.opt (.opt (.base CKASort.ss))) (mbHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := mTy (.prod (mbHsTyAt ℓ Pt) (mVpTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap)))
    have hw4 : ∀ ⦃u⦄ v, isWireOnly (env4 (u := u) v) = true := isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)))
    refine SubstSrcOK.ite_noOp_fs hw4 (anyExtMultiDFVRE L (vpVR (.snd .v3)) .v0)
      (by simp [anyExtMultiDFVRE, CryptoGames.SM.Construction.isExtMultiDFEntryE, vpVR, noOpExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
      (fun _ _ _ => exprFitsW_anyExtMultiDFVRE hL _ _ _ trivial trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs hw4 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (by fs_prep; rintro ρ4 ⟨⟨⟨⟨_, hInv2, _⟩, _⟩, _, _, hrEq⟩, _⟩ _; rcases ρ4 with _ | ⟨⟨rng, r3⟩, _ | ⟨ssReal, _ | ⟨⟨yh1, r2⟩, _⟩⟩⟩
            dsimp only [envTl_cons, envHd_cons, mapVarAux, exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero] at *; subst hrEq
            (try dsimp only [env4]); fs_unlift; exact ⟨hInv2, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
    · exact SubstSrcOK.ret_noOp_fs hw4 rfl _
        (by simp [realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, unliftMultiDFVRE, CryptoGames.SM.Construction.unliftMultiDFEntryE, vpVR, noOpExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
        (fun ρ4 _ _ => ⟨⟨⟨trivial, trivial, trivial, trivial, exprFitsW_unliftMultiDFVRE hL (vpVR (.snd (.v3 : Expr (fOps B0) _ _))) .v0 (evalEnvMap env4 ρ4) trivial trivial⟩,
          trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩)
        (by fs_prep; rintro ρ4 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, hInv2, hLenSs⟩, hSomeSs⟩, _, _, hrEq⟩, _⟩ _
            rcases ρ4 with _ | ⟨⟨rng, r3⟩, _ | ⟨ssReal, _ | ⟨⟨yh1, r2⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
            dsimp only [envTl_cons, envHd_cons, mapVarAux, exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero] at *
            subst ρ; subst r3; subst tup
            (repeat first | rw [evalEnvMap_liftEnv1] at hSomeSs | rw [evalEnvMap_liftEnvFst] at hSomeSs)
            dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hSomeSs
            have hPost := revealUnlift_post (w := w) (n := n) (q := q) (B0 := B0) (L := L) hPt htcBound htc60 hskBound
              (.snd (.v3 : Expr (fOps B0) _ _)) .v0 (Env.cons rng (Env.cons ssReal (Env.cons yh1 (Env.cons ((cP B0 hE).eval ρM₀, (cP B0 vpE).eval ρM₀) ρM₀))))
              ssReal (hLenSs ssReal hSomeSs) hVp0
            (try dsimp only [env4]); fs_unlift
            dsimp only [mapVarAux, exprWk1, Expr.renameM, realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hPost ⊢
            exact ⟨hInv2, hPost.1, fun st hst => by cases Option.some.inj hst; exact hPost.2⟩)

/-- **`SubstSrcOK` for `fsMultiDFBucketForgedHdrRevealC L laAux tL`** (`#59`, `mbHsTyAt`, `qB .cs` work). -/
theorem fsMultiDFBucketForgedHdrRevealC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool} {tL : Option ℕ}
    {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hw192 : w ≤ 192)
    (hL : Fits w L) (hsIdxFit : Fits w sIdx) (htHFit : Fits w (healEpoch tL))
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512) (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000) {HPrefix0 HPrefix1 : _ → Prop}
    (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hE : Expr (fOps B0) Γ (mbHsTyAt ℓ Pt)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (vpE : Expr (fOps B0) Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPB B0; let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (fsMultiDFBucketForgedHdrRevealC L laAux tL hE ctxE pE vpE)
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
        (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)) (qB .cs) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, fctx, fp, fvp, hInv0, hGs0, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
  dsimp only [fsMultiDFBucketForgedHdrRevealC]
  refine SubstSrcOK.le_work (B := 0 + max 0 (qB .cs)) (by omega) ?_
  refine SubstSrcOK.bind (Qa := fun _ tup => tup.1 = ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 pE).eval ρM₀, (cP B0 vpE).eval ρM₀) ∧ tup.2 = rExpr.eval ρ₀)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, hpNo, hvpNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, fp, fvp⟩) (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩)) ?_
  refine SubstSrcOK.ite_noOp_fs (isWireOnly_liftEnvFst hwEnv) _
    (by simp [orE, maxN, CryptoGames.SM.leN, vpTcurNat, cGsEpoch, noOpExpr, Expr.v0])
    (fun _ _ _ => exprFitsW_orE (O := aOps) ⟨trivial, htHFit⟩ ⟨exprFitsW_maxN (O := aOps) trivial trivial, htHFit⟩) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (by fs_prep; rintro ρ1 ⟨⟨hEq, htupEq, hrEq⟩, _⟩ _; rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
          dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq; fs_unlift
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero]; rw [htupEq]
          exact ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ (fsHookStepInv_hr01 hPref _ _ hInv0),
            fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
  · exact fsMultiDFBucketRevealC_substSrcOK (laAux := laAux) (Γ := _ :: Γ) hc hAns hw192 hL hsIdxFit hPt htcBound htc60 hsc60
      hskBound hPref hCnt hu2 hRMono (liftEnvFst envMap) (.snd (.var .zero)) (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
      (isWireOnly_liftEnvFst hwEnv) rfl rfl rfl rfl rfl
      (by fs_prep; rintro ρ1 ⟨⟨hEq, _⟩, _⟩; rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩; dsimp only [envTl_cons, envHd_cons] at *; subst ρ; fs_unlift; exact hAux ρ₀ hp₀)
      (by fs_prep; rintro ρ1 ⟨⟨hEq, htupEq, hrEq⟩, _⟩ _; rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
          dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq; fs_unlift
          dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero]; rw [htupEq]
          exact ⟨trivial, trivial, trivial, trivial, hInv0, hGs0, hVp0⟩)

/-- **`SubstSrcOK` for `fsMultiDFBucketModeRevealC L gMain laAux tL`** (`#59`, `mbHsTyAt`, `qB .cs` work). -/
theorem fsMultiDFBucketModeRevealC_substSrcOK {n q uMax : ℕ} {stage la gMain laAux : Bool} {tL : Option ℕ}
    {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hw192 : w ≤ 192)
    (hL : Fits w L) (hsIdxFit : Fits w sIdx) (htHFit : Fits w (healEpoch tL))
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512) (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000) {HPrefix0 HPrefix1 : _ → Prop}
    (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hE : Expr (fOps B0) Γ (mbHsTyAt ℓ Pt)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (vpE : Expr (fOps B0) Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPB B0; let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (fsMultiDFBucketModeRevealC L gMain laAux tL hE ctxE pE vpE)
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
        (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)) (qB .cs) := by
  cases gMain
  · exact fsMultiDFBucketForgedHdrRevealC_substSrcOK hc hAns hw192 hL hsIdxFit htHFit hPt htcBound htc60 hsc60
      hskBound hPref hCnt hu2 hRMono envMap rExpr hE ctxE pE vpE hwEnv hrWire hhNo hctxNo hpNo hvpNo hAux hPre
  · exact fsMultiDFBucketRevealC_substSrcOK (laAux := laAux) hc hAns hw192 hL hsIdxFit hPt htcBound htc60 hsc60
      hskBound hPref hCnt hu2 hRMono envMap rExpr hE ctxE pE vpE hwEnv hrWire hhNo hctxNo hpNo hvpNo hAux hPre

/-- **`SubstSrcOK` for `fsMultiRevealC L mo laAux`** (`#56`, `mHsTyAt`, both `laAux = true` and `laAux = false`, `qB .cs` work). -/
theorem fsMultiRevealC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool} {mo : Mode}
    {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hw192 : w ≤ 192)
    (hL : Fits w L) (hsIdxFit : Fits w sIdx) (htStarFit : Fits w mo.tStar)
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512) (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000) {HPrefix0 HPrefix1 : _ → Prop}
    (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u) (rExpr : Expr aOps Δ (routerStTy ℓ Pt))
    (hE : Expr (fOps B0) Γ (mHsTyAt ℓ Pt)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (vpE : Expr (fOps B0) Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (_hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (_hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPB B0; let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP vpE) ρM ∧
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) ((compilePureAuxExpr MP ctxE).eval ρM) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (fsMultiRevealC L mo laAux hE ctxE pE vpE)
      (fun _ yr => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
        (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)) (qB .cs) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, _, _, fvp, hInv0, _, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
  have hvpVf := exprFitsW_val w (aEnc ℓ Pt) _ ρM₀ (envFitsW_evalEnvMap_wire w (aEnc ℓ Pt) envMap hwEnv hρ₀) fvp
  cases laAux
  · dsimp only [fsMultiRevealC, Bool.false_eq_true, ↓reduceIte, fsMultiHsGetBookAt, fsMultiHsSetBookAt,
      fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin]
    refine SubstSrcOK.le_work (B := 0 + (qB .cs + max 0 (max 0 (0 + 0)))) (by omega) ?_
    refine SubstSrcOK.bind (Qa := fun _ tup => tup.1 = ((cP B0 hE).eval ρM₀, (cP B0 vpE).eval ρM₀) ∧ tup.2 = rExpr.eval ρ₀)
      (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hvpNo])
        (fun _ hEq _ => by subst hEq; exact ⟨fh, fvp⟩) (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩)) ?_
    refine SubstSrcOK.bind (Qa := fun _ yh => FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yh.1.2 yh.2 ∧
        ∀ ssReal, yh.1.1 = some ssReal → (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
      (revealLazyCsGate_substSrcOK hc hAns hw192 hsIdxFit hsc60 hPref hCnt hu2 hRMono
        (liftEnvFst envMap) (.snd (.var .zero)) (isWireOnly_liftEnvFst hwEnv) rfl
        (by fs_prep; rintro ρ1 ⟨hEq, htupEq, hrEq⟩ _; rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
            dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq; fs_unlift
            dsimp only [mapVarAux, exprWk1, Expr.renameM, Env.get_cons_zero]; rw [htupEq]; exact ⟨hvpVf, hInv0, hVp0⟩)) ?_
    refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) (.fst .v0) rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (by fs_prep; rintro ρ2 ⟨⟨_, hInv2, _⟩, _⟩ _; rcases ρ2 with _ | ⟨⟨yh1, r2⟩, _⟩; fs_dunlift
            exact ⟨hInv2, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
    · let env3 := liftEnv1 (a := mTy (.opt (.base CKASort.ss)))
        (liftEnvFst (a := mTy (.prod (.opt (.opt (.base CKASort.ss))) (mHsTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := mTy (.prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap))
      have hw3 : ∀ ⦃u⦄ v, isWireOnly (env3 (u := u) v) = true := isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))
      refine SubstSrcOK.ite_noOp_fs hw3 _ (by simp [vpVR, noOpExpr, Expr.v0, Expr.v2])
        (fun _ _ _ => by dsimp only [env3, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v2, Expr.eval]
                         refine ⟨⟨trivial, htStarFit⟩, ?_⟩; split; exact trivial; refine ⟨trivial, ?_⟩; split <;> exact trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs hw3 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (by fs_prep; rintro ρ3 ⟨⟨⟨_, hInv2, _⟩, _⟩, _⟩ _; rcases ρ3 with _ | ⟨ssReal, _ | ⟨⟨yh1, r2⟩, _⟩⟩; fs_dunlift
              exact ⟨hInv2, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
      · refine SubstSrcOK.bind _ (rangeListC_substSrcOK stage la sIdx qep' qR B0 L hL
          (Γ' := .opt (.base .ss) :: .prod (.opt (.opt (.base .ss))) (mHsTyAt ℓ Pt) :: .prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ)
          env3 (exprWk1 (.snd (.var .zero))) rfl) ?_
        let env4 := liftEnvFst (a := mTy (.list .nat)) (rStTy := routerStTy ℓ Pt) env3
        have hw4 : ∀ ⦃u⦄ v, isWireOnly (env4 (u := u) v) = true := isWireOnly_liftEnvFst hw3
        exact SubstSrcOK.ret_noOp_fs hw4 rfl _
          (by simp [realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, unliftMultiVRE, CryptoGames.SM.Construction.unliftMultiEntryE, vpVR, noOpExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
          (fun ρ4 _ _ => by rw [unliftMultiVRE_eq_df]; exact ⟨⟨⟨trivial, trivial, trivial, trivial,
            exprFitsW_unliftMultiDFVRE hL (vpVR (.snd (.v3 : Expr (fOps B0) _ _))) .v0 (evalEnvMap env4 ρ4) trivial trivial⟩,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩)
          (by fs_prep; rintro ρ4 ⟨⟨⟨⟨⟨hEq, htupEq, _⟩, hInv2, hLenSs⟩, hSomeSs⟩, _⟩, _, _, hrEq⟩ _
              rcases ρ4 with _ | ⟨⟨rng, r3⟩, _ | ⟨ssReal, _ | ⟨⟨yh1, r2⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩⟩
              dsimp only [envTl_cons, envHd_cons, mapVarAux, exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero] at *
              subst ρ; subst r3; subst tup
              (repeat first | rw [evalEnvMap_liftEnv1] at hSomeSs | rw [evalEnvMap_liftEnvFst] at hSomeSs)
              dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hSomeSs
              rw [unliftMultiVRE_eq_df]
              have hPost := revealUnlift_post (w := w) (n := n) (q := q) (B0 := B0) (L := L) hPt htcBound htc60 hskBound
                (.snd (.v3 : Expr (fOps B0) _ _)) .v0 (Env.cons rng (Env.cons ssReal (Env.cons yh1 (Env.cons ((cP B0 hE).eval ρM₀, (cP B0 vpE).eval ρM₀) ρM₀))))
                ssReal (hLenSs ssReal hSomeSs) hVp0
              (try dsimp only [env4, env3]); fs_unlift
              dsimp only [mapVarAux, exprWk1, Expr.renameM, realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hPost ⊢
              exact ⟨hInv2, hPost.1, fun st hst => by cases Option.some.inj hst; exact hPost.2⟩)
  · have hInv2_0 := fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ (fsHookStepInv_hr01 hPref _ _ hInv0)
    dsimp only [fsMultiRevealC, ↓reduceIte]
    refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 (0 + 0))) (by omega) ?_
    refine SubstSrcOK.bind (Qa := fun _ tup => tup.1 = ((cP B0 hE).eval ρM₀, (cP B0 vpE).eval ρM₀) ∧ tup.2 = rExpr.eval ρ₀)
      (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp [noOpExpr, hhNo, hvpNo])
        (fun _ hEq _ => by subst hEq; exact ⟨fh, fvp⟩) (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩)) ?_
    let ssOptOptE : Expr (fOps B0) (.prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ) (.opt (.opt (.base .ss))) :=
      .caseOpt (vpVS (.snd .v0)) (.some .none) (.caseSum .v0 (.some (.some .v0)) .none)
    refine SubstSrcOK.caseOpt_noOp_fs (isWireOnly_liftEnvFst hwEnv) ssOptOptE (by simp [ssOptOptE, vpVS, noOpExpr, Expr.v0])
      (fun _ _ _ => by dsimp only [mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, ssOptOptE, vpVS, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.eval]
                       refine ⟨trivial, ?_⟩; split; exact trivial; refine ⟨trivial, ?_⟩; split <;> exact trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (by fs_prep; rintro ρ1 ⟨⟨hEq, htupEq, hrEq⟩, _⟩ _; rcases ρ1 with _ | ⟨⟨tup, r0⟩, ρ⟩
            dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq; fs_unlift
            dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero]; rw [htupEq]
            exact ⟨hInv2_0, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
    · let env2 := liftEnv1 (a := mTy (.opt (.base CKASort.ss))) (liftEnvFst (a := mTy (.prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) envMap)
      have hw2 : ∀ ⦃u⦄ v, isWireOnly (env2 (u := u) v) = true := isWireOnly_liftEnv1 (isWireOnly_liftEnvFst hwEnv)
      refine SubstSrcOK.ite_noOp_fs hw2 _ (by simp [vpVR, noOpExpr, Expr.v0, Expr.v1])
        (fun _ _ _ => by dsimp only [env2, mapVarAux, Env.get_cons_zero, Env.get_cons_succ, exprWk1, Expr.renameM, vpVR, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, Expr.eval]
                         refine ⟨⟨trivial, htStarFit⟩, ?_⟩; split; exact trivial; refine ⟨trivial, ?_⟩; split <;> exact trivial) ?_ ?_
      · exact SubstSrcOK.ret_noOp_fs hw2 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (by fs_prep; rintro ρ2 ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _; rcases ρ2 with _ | ⟨ssReal, _ | ⟨⟨tup, r0⟩, ρ⟩⟩
              dsimp only [envTl_cons, envHd_cons] at *; subst ρ; subst hrEq; fs_unlift
              dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr, Expr.v1, Expr.eval, Env.get_cons_succ, Env.get_cons_zero]; rw [htupEq]
              exact ⟨hInv2_0, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
      · refine SubstSrcOK.bind _ (rangeListC_substSrcOK stage la sIdx qep' qR B0 L hL
          (Γ' := .opt (.base .ss) :: .prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ) env2 (exprWk1 (.snd (.var .zero))) rfl) ?_
        let env3 := liftEnvFst (a := mTy (.list .nat)) (rStTy := routerStTy ℓ Pt) env2
        have hw3 : ∀ ⦃u⦄ v, isWireOnly (env3 (u := u) v) = true := isWireOnly_liftEnvFst hw2
        exact SubstSrcOK.ret_noOp_fs hw3 rfl _
          (by simp [realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, unliftMultiVRE, CryptoGames.SM.Construction.unliftMultiEntryE, vpVR, noOpExpr, Expr.v0, Expr.v1, Expr.v2])
          (fun ρ3 _ _ => by rw [unliftMultiVRE_eq_df]; exact ⟨⟨⟨trivial, trivial, trivial, trivial,
            exprFitsW_unliftMultiDFVRE hL (vpVR (.snd (.v2 : Expr (fOps B0) _ _))) .v0 (evalEnvMap env3 ρ3) trivial trivial⟩,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩)
          (by fs_prep; rintro ρ3 ⟨⟨⟨⟨hEq, htupEq, hrEq⟩, hSomeSs⟩, _⟩, _, _, hrEq3⟩ _
              rcases ρ3 with _ | ⟨⟨rng, r3⟩, _ | ⟨ssReal, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              dsimp only [envTl_cons, envHd_cons, mapVarAux, exprWk1, Expr.renameM, Expr.eval, Env.get_cons_succ, Env.get_cons_zero] at *
              subst ρ; subst r0; subst r3; subst tup
              (repeat first | rw [evalEnvMap_liftEnv1] at hSomeSs | rw [evalEnvMap_liftEnvFst] at hSomeSs)
              dsimp only [mapVarAux, exprWk1, Expr.renameM, ssOptOptE, vpVS, compilePureAuxExpr, Expr.v0, Expr.eval, Env.get_cons_zero] at hSomeSs
              have hvsLen : (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096 := by
                cases hvs : ((cP B0 vpE).eval ρM₀).2.2.1 with
                | none => rw [hvs] at hSomeSs; cases Option.some.inj hSomeSs; exact encode_vsOpt_none_le_4096
                | some ssv => rw [hvs] at hSomeSs; cases ssv with
                  | inl ss => dsimp only at hSomeSs; cases Option.some.inj hSomeSs; exact encode_vsOpt_some_local_le_4096 hsc60 ss (hVp0.2.1 ss hvs)
                  | inr _ => cases hSomeSs
              rw [unliftMultiVRE_eq_df]
              have hPost := revealUnlift_post (w := w) (n := n) (q := q) (B0 := B0) (L := L) hPt htcBound htc60 hskBound
                (.snd (.v2 : Expr (fOps B0) _ _)) .v0 (Env.cons rng (Env.cons ssReal (Env.cons ((cP B0 hE).eval ρM₀, (cP B0 vpE).eval ρM₀) ρM₀)))
                ssReal hvsLen hVp0
              (try dsimp only [env3, env2]); fs_unlift
              dsimp only [mapVarAux, exprWk1, Expr.renameM, realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hPost ⊢
              exact ⟨hInv2_0, hPost.1, fun st hst => by cases Option.some.inj hst; exact hPost.2⟩)

end HookCerts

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
  exact (dummyFig8SmDFRed_dfSimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) n q
    (fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (w := w) (capNat := fsCapNat) (capMax := outerPrimCap ℓ) hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n)
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
    (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
    (outerDFQinOf Pt ℓ w n) (outerDFQinOf_valFitsW hWin hℓ hW) q).mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

end Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK
