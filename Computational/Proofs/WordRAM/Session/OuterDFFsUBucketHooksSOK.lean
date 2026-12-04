/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK  -- proof-setup: allow-public-import FsHooksSubstSOK, fsPureLite, and fsMultiOpCerts_deliverEC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK  -- proof-setup: allow-public-import FsHookStepInv appears in exported hook-bundle signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK  -- proof-setup: allow-public-import shared fsRouterMacroQBudget, routerQueryCert_concrete_fits, and fsOuterRouterBudget_holds
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import hooksFSMultiDFBucketPaperModeC, rootFSMultiDFBucketPaperC, and bucket start/init helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fsQC appears in exported RouterQueryCert and FsHooksSubstSOK signatures
public import Computational.Proofs.WordRAM.Session.RouterMacroCerts  -- proof-setup: allow-public-import RouterHooks, Shp, and maxWNat appear in exported router helper signatures
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOK  -- proof-setup: allow-public-import RouterBoundedInv and routerQueryMacroBudgetOfKd appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.SpecLemmas.Reductions.Primitives.FSAEAD.CostedTables
import Computational.Proofs.WordRAM.Compile.NatRangeHooks
import Computational.Proofs.WordRAM.Session.LiftReExprSOK
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.RedFSAuthPosts
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK

/-!
# Leaf `#59` (`SESS-ODF-9`, `B_fs_u`): Bucket Hook `SubstSrcOK` & Router Certificates (`OuterDFFsUBucketHooksSOK`)

**Not trusted.** Provides the bucket-mode hook certificates, concrete `#59` router certificates, and
real-hook `FsHooksSubstSOK` instantiations (with Regime A & Regime B witnesses) for `#59`
(`SESS-ODF-9`, `(v1SessionRedsHaltedClamped …).B_fs_u`):

* **§1. Caps, `FitsBytesHead`, Concrete `FsMultiOpCerts`, & Bucket `sIdx` Word-Fit:**
  `fits_bucketSIdx`, `fsSamplerBounds_opCap`, and `SubstSrcOK` wire/pure helpers.
* **§2. Bucket `mbHsTy` Prefix Invariant (`MbBucketPrefix`) & Table/Session/Root/Start/Init Certs:**
  `lookupMultiDFBucketFC_substSrcOK`, `regSessMultiDFBucketE_sessOK`,
  `regSessOptMultiDFBucketE_sessOK`, `rootFSMultiDFBucketPaperC_substSrcOK`,
  `fsMultiDFBucketPaperStartSendC_substSrcOK`, `fsMultiDFBucketPaperModeStartRecvC_substSrcOK`
  (both `gMain = true` and `gMain = false`), and `initFSMultiDFBucketPaperEStateC_substSrcOK`.
* **§3. Concrete `#59` `RouterQueryCert` & `FsOuterRouterBudget`:**
  `routerQueryCert_concrete_u` (parameterized by `Fits w sIdx` so bucket session indices
  `sIdx = q * (t - healEpoch tL) + j` plug in directly via `fits_bucketSIdx`) and
  `fsOuterRouterBudget_holds_u`.
* **§4. Byte-Cap-Free `FsHooksSubstSOK` on `hooksFSMultiDFBucketPaperModeC` & Regime A/B Witnesses:**
  `hooksFSMultiDFBucketPaperModeC_substSOK` plus named real-hook witnesses
  `hooksFSMultiDFBucketPaperModeC_substSOK_witness_regimeA` (`w = 64, n = 2 ^ 20, ℓ = 999999, q = 2 ^ 24`)
  and `hooksFSMultiDFBucketPaperModeC_substSOK_witness_regimeB` (`w = 192, n = 2 ^ 130, ℓ = 999999, q = 2 ^ 30`,
  no `ramWireMax`), discharging `Fits w sIdx` internally via `fits_bucketSIdx` with zero byte caps
  (COORD Option (b) obligation for `#59`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (healedByE ltOptE orE senderOfE validGuessE)
open CryptoGames.SM.Construction (Header Mode fsMultiDFBucketCommitC fsMultiDFBucketEsTy
  fsMultiDFBucketHsBook fsMultiDFBucketHsCache fsMultiDFBucketHsEmptyE fsMultiDFBucketHsLfWin
  fsMultiDFBucketHsMk fsMultiDFBucketHsSessionsTbl fsMultiDFBucketHsSetCache
  fsMultiDFBucketHsSetSessionsAt fsMultiDFBucketHsSetTableAt fsMultiDFBucketHsTableTbl
  fsMultiDFBucketHsTy fsMultiDFCacheEntryTy fsMultiDFSessBookTy fsMultiDFBucketPaperMainStartRecvC
  fsMultiDFBucketPaperModeStartRecvC fsMultiDFBucketPaperStartRecvC fsMultiDFBucketPaperStartSendC
  fsMultiVpTy fsaeadMultiHeaderAdIface healEpoch hooksFSMultiDFBucketPaperModeC
  initFSMultiDFBucketPaperEStateC lookupMultiDFBucketFC postLeakDFBucketE regSessMultiDFBucketE
  regSessOptMultiDFBucketE rootFSMultiDFBucketPaperC sessionsAppendOneE sessionsIdxOfE
  sessionsLenE sessionsMemE tableLookupE validGuessBucketParPaperE)
open CryptoGames.SM.Engine (HooksC cGsInitE cGsMk cGsTL cGsTy cRecTy esAbort esG esH esMk esTy
  mkPartiesE optNatLit vpMk)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG fsQ)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase BV256 Comp Env Expr FSAEADTag IdKey Iface Ops
  PlainT PtT Sig Ty UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig
  ckaStT fig8SmCodecDF fsRecvStT fsSendStT fsaeadHeaderIface lctT lpubT)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK

open Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK (auxVar_fs1 auxVar_fsFst
  bind_fs ckaOpE cpa_caseOpt cpa_fst cpa_inl cpa_inr cpa_ite cpa_letE cpa_pair cpa_snd
  cpa_some cpa_tset env_eval_fs1 env_eval_fsFst exprFitsW_of_isAutoFits0
  exprFitsW_of_isAutoFitsZero fsLiftEnv fsOp get_auxVar_cons hw_fsFst isAutoFits0
  isAutoFits0_compilePureAuxExpr isAutoFitsZero isAutoFitsZero_compilePureAuxExpr
  noOpExpr_of_isAutoFits0 noOpExpr_of_isAutoFitsZero pureAuto0 pureAutoZero
  sampleBv256_fs)

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl encode_sum_inr lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst exprWk1 fsMultiPureAuxBundle liftEnv1 liftEnvFst liftFsExpr
  routerQueryMacro routerStTy toFsTag)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length
  encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsChalAnsA_at_valFitsW fsQC_ch_XQ_le
  fsQC_cr_XQ_le fsQC_cs_XQ_le fsQC_dl_XQ_le fsQC_ij_XQ_le fsQC_tr_XQ_le)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxSlot)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK exprFitsW_healedByE gsOK_init)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiOpCerts SubstSrcOK.ret_noOp
  SubstSrcOK.withValFitsW prngSigAt)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsOuterQPost FsOuterQPre
  FsOuterRouterBudget FsRecOK FsRecvMsgOK FsSendCtOK FsSendMsgOK FsVpInv SubstSrcOK.caseOpt_fsPure
  SubstSrcOK.caseOpt_noOp_fs SubstSrcOK.ite_fsPure SubstSrcOK.ite_noOp_fs SubstSrcOK.of_false
  SubstSrcOK.ret_fsPure compilePureAuxExpr_fsMulti_eq_fsPure fsOuterStepOverhead fsRecvByteCap
  fsSendByteCap sessionsAppendOneE_sessOK sessionsIdxOfE_sessOK sessionsLenE_sessOK
  sessionsMemE_sessOK tableLookupE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK (FsHooksSubstSOK
  compilePureAuxExpr_fsLite_eq_fsPure exprOps_false_of_noOpExpr fsMultiOpCerts_deliverEC fsPureLite)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_add liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_cons liftReE_eqN liftReE_fst liftReE_inl liftReE_inr liftReE_ite
  liftReE_letE liftReE_lt liftReE_mulK liftReE_nat liftReE_nil liftReE_none liftReE_not
  liftReE_pair liftReE_snd liftReE_some liftReE_sub liftReE_tconst liftReE_tget liftReE_tset
  liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead encode_opt_bytes_le
  optBytesLen sessOpTag_len_grp sessOpTag_len_sym_nonHmac signalMsgParse_eval_sum_le valFitsW_pt)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primQueryBnd_fs_opCap
  primQueryBnd_opCap_eqs sessOpByteCap sessOpByteCap_eq shiftedBfsRecvOpCap
  shiftedBfsRecvOpCap_le_489n shiftedBfsSendOpCap shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps pureAux_op)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXS outerPrimCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_succ env_get_zero
  exprFitsW_of_isWireOnly isWireOnly isWireOnly_liftEnv1 isWireOnly_liftEnvFst noOpExpr)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (encode_nat_length_le_of_lt_pow
  encode_option_length_le encode_opt_lct_length_eq encode_salt32_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (SubstSrcOK.sample_bv256_fsMulti
  SubstSrcOK.sample_pt_fsMulti fsAuthCapIn fsAuthCapK)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget RouterHooks
  hybRecShp lpubShp maxWNat ofCaps ofCaps_le slotAdShp wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (RouterBoundedInv RouterOut
  aeadKDecExpr_joint_sessOK aeadKDecParseBudget aeadKDecSomeWork aeadRDecOfKdBudget aeadREncBudget
  anyInTransitAsymBudget baseSampBounds_sessDynKit chainFromBudget decIdxSlotOfKdBudget
  encIdxRealBudget encIdxSlotBudget eqPlainBudget findInTransitAsymBudget genStepKcBudget
  genUpToBudget lPubZeroBudget prgGenOpBudget realDlStepOfKdBudget realIjStepOfKdBudget
  realTrStepBudget receiveRealOfKdBudget receiveSlotOfKdBudget routerHooks_sound_of_sessWireAnsA_le
  routerQueryCert_conseq routerQueryCert_of_hooks_kd routerQueryLocalBudgetOfKd
  routerQueryMacroBudgetOfKd sampleIdealBudget senderKeyBudget slotDlStepOfKdBudget
  slotIjStepOfKdBudget slotKeyBudget slotOtccaOfKdBudget slotSaltDecOfKdBudget slotSaltEncBudget
  slotTrStepBudget)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  sessPureHooks sessPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap mkSessQueryCodeOfChal_opCap_prim_XQ_le sessOpAnsCap
  sessOpAnsCap_le_primCap)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (saltSlotShp)

/-! ## §1. Caps, Bucket `sIdx` Word-Fit, Sampler Bounds, & Pure/Wire Helpers -/

section CapsAndHelpers

theorem pos_of_ge64 {w : ℕ} (hw64 : 64 ≤ w) : 0 < w := lt_of_lt_of_le (by decide) hw64

theorem fits_of_lt64 {w k : ℕ} (hw64 : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

/-- Bucket session index `q * (t - healEpoch tL) + j` fits in `w ≥ 64` whenever `hq32`,
`t ≤ q + 14`, and `j < q` (`q * (q + 14) + q < 2 ^ 63 < 2 ^ 64 ≤ 2 ^ w`). -/
theorem fits_bucketSIdx {w q t j : ℕ} {tL : Option ℕ} (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (ht : t ≤ q + 14) (hj : j < q) : Fits w (q * (t - healEpoch tL) + j) := by
  have hq31 : q < 2 ^ 31 := by omega
  have htd : t - healEpoch tL ≤ 2 ^ 31 := by omega
  have hmul : q * (t - healEpoch tL) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (Nat.le_of_lt hq31) htd
  exact fits_of_lt64 hw64 (by omega)

/-- Upper bound `(L - 1) * tCap + L < 2 ^ w` for `regSessMultiDFBucketE` at `L ≤ q + 1` and
`tCap ≤ q + 15`. -/
theorem fits_bucketRegCap {w q L tCap : ℕ} (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hL : L ≤ q + 1) (htCap : tCap ≤ q + 15) : Fits w ((L - 1) * tCap + L) := by
  have h1 : L - 1 ≤ 2 ^ 31 := by omega
  have h2 : tCap ≤ 2 ^ 31 := by omega
  have hmul : (L - 1) * tCap ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul h1 h2
  exact fits_of_lt64 hw64 (by omega)

/-- Monotonicity of `RouterBoundedInv` across step query counts `u₁ ≤ u₂ ≤ uMax`. -/
theorem routerBoundedInv_mono {ℓ w capK uMax : ℕ} {Pt : Type} [BitCodec Pt]
    {u₁ u₂ : ℕ} {r : (routerStTy ℓ Pt).denote} (hu : u₁ ≤ u₂) (huMax : u₂ ≤ uMax)
    (h : RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u₁ r) :
    RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u₂ r :=
  ⟨Nat.le_succ_of_le huMax, h.2.mono le_rfl hu le_rfl⟩

/-- Discharges `16 * w * (2 * (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 24) + 80 + 2 * (ℓ / 32) + 256) < 2 ^ w`
for `fsMultiOpCerts_deliverEC` directly from the slot-headroom bound `hSlot`. -/
theorem deliverEC_headroom_of_slot {ℓ w n : ℕ}
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w) :
    16 * w * (2 * (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 24) + 80 + 2 * (ℓ / 32) + 256) < 2 ^ w := by
  have hinner : 2 * (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 24) + 80 + 2 * (ℓ / 32) + 256 ≤
      64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [fsRecvByteCap, sessQueryMaxSlot]
    have h24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
    have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
    have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
    have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    rw [h24, h25, h22, h16]
    omega
  have hle : 16 * w * (2 * (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 24) + 80 + 2 * (ℓ / 32) + 256) ≤
      1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    calc 16 * w * (2 * (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 24) + 80 + 2 * (ℓ / 32) + 256)
        ≤ 16 * w * (64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)) := Nat.mul_le_mul_left (16 * w) hinner
      _ = 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by ring
  exact lt_of_le_of_lt hle hSlot

/-- Byte-cap-free bound on `2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)`. -/
theorem fsSendOpWork_le (ℓ : ℕ) : 2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ) ≤
      240000 * ℓ + 1200000000 := by
  dsimp only [shiftedBfsSendOpCap, fsSendByteCap]
  have hc18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  rw [hc18]; omega

/-- Byte-cap-free bound on `shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)` (`489 * n` slope!). -/
theorem fsRecvOpWork_le {ℓ w n : ℕ} (hw64 : 64 ≤ w) : shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n) ≤
      489 * n + 65000 * ℓ + 159000000000 := by
  have h := shiftedBfsRecvOpCap_le_489n (ℓ := ℓ) (w := w)
    (serB := fsRecvByteCap ℓ n) (n := n + 18 * ℓ + 2 ^ 21) hw64
    (by dsimp only [fsRecvByteCap]; omega)
  have hc21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  rw [hc21] at h; omega

export OuterDFFsRouterSOK (fsSamplerBounds_opCap ret_noOp_fs)

end CapsAndHelpers

/-! ## §2. Bucket `mbHsTy` Prefix Invariant (`MbBucketPrefix`) & Subroutines -/

section BucketSubroutines

abbrev mBookTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiDFSessBookTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev mVpTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev mbHsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiDFBucketHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev mbEsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiDFBucketEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Prefix `(cache, fTable, sessions)` invariant on `mbHsTy`: bounds per-epoch `fTable` list
lengths by `tblCap`, per-epoch `sessions` list lengths by `sesCap`, and cached `some s` session
indices by `Fits w s`. -/
@[expose] def MbBucketPrefix (_ℓ w : ℕ) (Pt : Type) [_inst : BitCodec Pt] (tblCap sesCap : ℕ)
    (p : (ℕ → Option (Pt × BitVec 256 × BitVec 256 × Option ℕ)) ×
      (ℕ → List (Pt × BitVec 256)) × (ℕ → List Pt)) : Prop :=
  (∀ t0, (p.2.1 t0).length ≤ tblCap) ∧
  (∀ t0, (p.2.2 t0).length ≤ sesCap) ∧
  (∀ t0 Tc σc kv s, p.1 t0 = some (Tc, (σc, (kv, some s))) → Fits w s)

theorem MbBucketPrefix.mono {ℓ w t1 t2 s1 s2 : ℕ} {Pt : Type} [BitCodec Pt] (ht : t1 ≤ t2) (hs : s1 ≤ s2) {p}
    (h : MbBucketPrefix ℓ w Pt t1 s1 p) : MbBucketPrefix ℓ w Pt t2 s2 p :=
  ⟨fun t0 => (h.1 t0).trans ht, fun t0 => (h.2.1 t0).trans hs, h.2.2⟩

theorem MbBucketPrefix.empty (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (tblCap sesCap : ℕ) :
    MbBucketPrefix ℓ w Pt tblCap sesCap (fun _ => none, fun _ => [], fun _ => []) :=
  ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ _ _ h => nomatch h⟩

theorem MbBucketPrefix.setTableAt {ℓ w tblCap sesCap : ℕ} {Pt : Type} [BitCodec Pt]
    {ca : ℕ → Option (Pt × BitVec 256 × BitVec 256 × Option ℕ)}
    {tb : ℕ → List (Pt × BitVec 256)} {se : ℕ → List Pt} (h : MbBucketPrefix ℓ w Pt tblCap sesCap (ca, tb, se))
    (t0 : ℕ) (ik : Pt) (kNew : BitVec 256) : MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap
      (ca, (fun t => if t = t0 then (ik, kNew) :: tb t0 else tb t), se) := by
  refine ⟨fun t => ?_, h.2.1, h.2.2⟩
  dsimp only
  split_ifs with heq
  · rw [List.length_cons]; exact Nat.succ_le_succ (h.1 t0)
  · exact (h.1 t).trans (Nat.le_succ _)

theorem MbBucketPrefix.setSessionsUpdate {ℓ w tblCap sesCap : ℕ} {Pt : Type} [BitCodec Pt]
    {ca : ℕ → Option (Pt × BitVec 256 × BitVec 256 × Option ℕ)}
    {tb : ℕ → List (Pt × BitVec 256)} {se : ℕ → List Pt} (h : MbBucketPrefix ℓ w Pt tblCap sesCap (ca, tb, se))
    (t0 : ℕ) {ses' : List Pt} (hses' : ses'.length ≤ sesCap + 1) : MbBucketPrefix ℓ w Pt tblCap (sesCap + 1)
      (ca, tb, Function.update se t0 ses') := by
  refine ⟨h.1, fun t => ?_, h.2.2⟩
  dsimp only
  by_cases heq : t = t0
  · subst heq; rw [Function.update_self]; exact hses'
  · rw [Function.update_of_ne heq]; exact (h.2.1 t).trans (Nat.le_succ _)

/-- Book table invariant matching `OuterDFFsHooksSOK.FsBookStrongTblOK` definitionally (`rfl`). -/
@[expose] def MbBucketBookOK (ℓ cntCap : ℕ) (Pt : Type) [BitCodec Pt]
    (book : ℕ → Option ((mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)).denote)) : Prop :=
  ∀ s bk, book s = some bk →
    bk.2.1 ≤ cntCap ∧ bk.2.2.length ≤ cntCap ∧
    ∀ e ∈ bk.2.2, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23

/-- Strengthened `mbHsTy` + router step invariant matching
`OuterDFFsHooksSOK.FsHookStepInv (MbBucketPrefix ℓ w Pt tblCap sesCap) RInv cntCap u`
definitionally (`rfl`). -/
@[expose] def MbBucketStepInv (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (tblCap sesCap cntCap u : ℕ)
    (h : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote) (r : (routerStTy ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)) h ∧
  MbBucketPrefix ℓ w Pt tblCap sesCap (h.1, h.2.1, h.2.2.1) ∧
  MbBucketBookOK ℓ cntCap Pt h.2.2.2.1 ∧
  RInv u r

abbrev fsPureBundleAt (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :
    PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (fsaeadHeaderIface ℓ Pt) (.prod IdKey IdKey) :=
  fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))

private theorem foldr_cons_length {α : Type} :
    ∀ (xs ys : List α), (xs.foldr List.cons ys).length = xs.length + ys.length
  | [], ys => by simp
  | _ :: xs, ys => by
      simp only [List.foldr_cons, List.length_cons, foldr_cons_length xs ys]
      omega

private theorem lookupBucket_work_le (Bh Bt Bi L : ℕ) :
    ((Bh + (Bt + Bi)) + ((0 + 0 + L * 3250000) + max (6 + 0) 0)) ≤ (Bh + Bt + Bi) + (L * 3250000 + 6) := by
  have h1 : max (6 + 0) 0 = 6 := rfl
  rw [h1]; omega

private theorem rootBucket_work_le (Bh Bt Bik Bσ Bpl L : ℕ) : ((Bh + (Bt + (Bik + (Bσ + Bpl)))) + max (2 * 6350000)
        (max (max (3100000 + (6 + 6350000)) (((0 + 0 + 0) + (L * 3250000 + 6)) + 6350000))
          (max (3100000 + (6 + 6350000)) (2 * 6350000)))) ≤
      (Bh + Bt + Bik + Bσ + Bpl) + (L * 3250000 + 16000000) := by
  omega

private theorem startSendBucket_work_le (L : ℕ) :
    (0 + (max 6 0 + (((0 + 0 + 9500000 + 0 + 0) + (L * 3250000 + 16000000)) +
      (3 * 9500000 + 7 * (4 * L * 3250000))))) ≤
      L * 100000000 + 60000000 := by
  have h1 : max 6 0 = 6 := rfl
  rw [h1]; omega

private theorem startRecvBucket_work_le (L : ℕ) : (0 + (3250000 + max (max (max 0
          (max (3200000 + (3200000 + 6350000) + (3200000 + 6350000)) (((0 + 0 + 3200000) + (L * 3250000 + 6)) +
              (3200000 + (3200000 + 6350000) + (3200000 + 2 * L * 3250000) + (3200000 + 2 * L * 3250000)))))
        0)
      3200000)) ≤ L * 20000000 + 30000000 := by
  omega

private theorem initBucket_work_le (L : ℕ) :
    (0 + (6 + (6 + (((0 + 0 + 3100000 + 0 + 0) + (L * 3250000 + 16000000)) +
      (2 * (6300000 + 2 * (4 * L * 3250000)) + 4 * L * 3250000))))) ≤
      L * 70000000 + 40000000 := by
  omega

section CpaLemmas

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
  {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
  (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty S₁)}

private theorem cpa_add (x y : Expr O₁ Γ .nat) :
    compilePureAuxExpr M (.add x y) = .add (compilePureAuxExpr M x) (compilePureAuxExpr M y) := rfl

private theorem cpa_sub (x y : Expr O₁ Γ .nat) :
    compilePureAuxExpr M (.sub x y) = .sub (compilePureAuxExpr M x) (compilePureAuxExpr M y) := rfl

private theorem cpa_mulK (k : ℕ) (x : Expr O₁ Γ .nat) :
    compilePureAuxExpr M (.mulK k x) = .mulK k (compilePureAuxExpr M x) := rfl

private theorem cpa_none {a : Ty S₁} : compilePureAuxExpr M (.none (t := a) : Expr O₁ Γ (.opt a)) = .none := rfl

end CpaLemmas

section PureBucketGuards


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
  {idOf : Party → IdentityKey}

local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noOpExpr_postLeakDFBucketE {O' : Ops (prngSigAt ℓ Pt)}
 {vpT : Ty (prngSigAt ℓ Pt)} {Γ'}
 (tL : Option ℕ) {ctxE : Expr O' Γ' (cGsTy vpT)} (hc : noOpExpr ctxE = true) :
    noOpExpr (postLeakDFBucketE tL ctxE) = true := by
  cases tL <;> simp [postLeakDFBucketE, cGsTL, ltOptE, optNatLit, Expr.v0, Expr.v1, noOpExpr, hc]

theorem exprFitsW_postLeakDFBucketE {B0 : ℕ}
 {tL : Option ℕ} (htLFit : ∀ x, tL = some x → Fits w x)
 {Γ : List (Ty (prngSigAt ℓ Pt))}
 (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
 (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
 (hctx : exprFitsW w (sEnc) (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) ctxE) ρM) :
    exprFitsW w (sEnc)
      (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
        (postLeakDFBucketE tL ctxE)) ρM := by
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  dsimp only [postLeakDFBucketE, cGsTL, ltOptE, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1,
    mapVarAux, Expr.eval, Env.get]
  refine ⟨hctx, ?_⟩
  cases ((compilePureAuxExpr MP ctxE).eval ρM).2.2.2.2.2.1 with
  | none => exact trivial
  | some cur =>
    cases tL with
    | none => exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
    | some x =>
      exact ⟨⟨htLFit x rfl, trivial⟩, trivial, trivial, trivial⟩

theorem noOpExpr_validGuessBucketParPaperE {S' : Sig} {O' : Ops S'} {Γ'} (Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    {tE : Expr O' Γ' .nat} (ht : noOpExpr tE = true) :
    noOpExpr (validGuessBucketParPaperE Δbucket tL par tE) = true := by
  cases tL <;> cases par <;>
    simp [validGuessBucketParPaperE, validGuessE, healedByE, CryptoGames.SM.leN, optNatLit,
      senderOfE, Expr.v0, Expr.v1, noOpExpr, ht]

theorem exprFitsW_validGuessBucketParPaperE {B0 Δbucket : ℕ}
 (hw64 : 64 ≤ w) {tL : Option ℕ} (par : Bool)
 (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
 {Γ : List (Ty (prngSigAt ℓ Pt))}
 (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
 (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
 (ht : exprFitsW w (sEnc) (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) tE) ρM) :
    exprFitsW w (sEnc)
      (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
        (validGuessBucketParPaperE Δbucket tL par tE)) ρM := by
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  have h1 : Fits w 1 := fits_of_lt64 hw64 (by norm_num)
  have h2 : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hHeal : exprFitsW w (sEnc)
      (healedByE (compilePureAuxExpr MP (optNatLit tL)) Δbucket (compilePureAuxExpr MP tE)) ρM := by
    refine exprFitsW_healedByE ?_ ht (fun x hx => ?_)
    · cases tL with
      | none => exact trivial
      | some x => exact (htLFit x rfl).1
    · cases tL with
      | none => cases hx
      | some x0 =>
        dsimp only [optNatLit, compilePureAuxExpr, Expr.eval] at hx
        injection hx with hEq; subst hEq
        exact (htLFit x0 rfl).2
  refine ⟨hHeal, trivial, ?_⟩
  cases par <;> (dsimp only [MP, compilePureAuxExpr, Expr.eval, ↓reduceIte]; exact ⟨⟨h2, ht⟩, h1⟩)

end AutoVars

end PureBucketGuards

section HelpersBody

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

/-- `SubstSrcOK` for `lookupMultiDFBucketFC L hE tE ikE`: preserves `MbBucketStepInv` with
`tblCap → tblCap + 1` in `(Bh + Bt + Bi) + (L * 3250000 + 6)` work. -/
theorem lookupMultiDFBucketFC_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L : ℕ}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6) (hLFit : Fits w L)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {tblCap sesCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i)) {P : Env Δ → Prop}
    {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop} {Bh Bt Bi : ℕ}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hP₀ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P₀ (evalEnvMap envMap ρ)) (hh : SOKw Ans Wd P₀
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) hE))
      (fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
        MbBucketPrefix ℓ w Pt tblCap sesCap (h0.1, h0.2.1, h0.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1) Bh)
    (ht : SOKw Ans Wd P₀ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) tE))
      (fun _ _ => True) Bt)
    (hik : SOKw Ans Wd P₀ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) ikE))
      (fun _ _ => True) Bi)
    (hRInv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv u (rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (lookupMultiDFBucketFC L hE tE ikE)
      (fun _ yr => MbBucketStepInv ℓ w Pt RInv (tblCap + 1) sesCap cntCap u yr.1.2 yr.2)
      ((Bh + Bt + Bi) + (L * 3250000 + 6)) := by
  let tupT : Ty (prngSigAt ℓ Pt) := .prod (mbHsTyAt ℓ Pt) (.prod .nat (.base CKASort.i))
  have hCore : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (lookupMultiDFBucketFC L hE tE ikE)
      (fun _ yr =>
        MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap (yr.1.2.1, yr.1.2.2.1, yr.1.2.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt yr.1.2.2.2.2.1 ∧
        RInv u yr.2)
      ((Bh + (Bt + Bi)) + ((0 + 0 + L * 3250000) + max (6 + 0) 0)) := by
    dsimp only [lookupMultiDFBucketFC]
    refine bind_fs envMap tupT
      (fun _ tup =>
        MbBucketPrefix ℓ w Pt tblCap sesCap (tup.1.1.1, tup.1.1.2.1, tup.1.1.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt tup.1.1.2.2.2.1 ∧
        RInv u tup.2)
      (SubstSrcOK.ret_fsPure hwEnv hrWire (liftReE_pair hh (liftReE_pair ht hik)) hP₀
        (fun ρ _ hp hρ ⟨hh0, _⟩ => ⟨hh0.1, hh0.2, hRInv ρ hp hρ⟩))
      ?_
    have henv1 := hw_fsFst tupT hwEnv
    refine SubstSrcOK.caseOpt_fsPure henv1
      (P₀ := fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupT :: Γ)) = (idOf .A, idOf .B))
      (Qe₀ := fun _ _ => True)
      (tableLookupE_sessOK hOps hLFit
        (.tget (fsMultiDFBucketHsTableTbl (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))
        (fun _ h => h)
        (pureAuto0 (.tget (fsMultiDFBucketHsTableTbl (.fst .v0)) (.fst (.snd .v0))) rfl (fun _ _ _ => trivial))
        (pureAuto0 (.snd (.snd .v0)) rfl (fun _ _ _ => trivial)))
      (fun ρ1 hp1 _ => (auxVar_fsFst _ _).trans (hAux _ hp1.1))
      ?_ ?_
    · refine bind_fs (fsLiftEnv tupT envMap) (.base CKASort.k)
        (fun ρ1 kv => kv.2 = (envHd ρ1).2)
        (sampleBv256_fs hw64 hWs tupT envMap .k (Or.inr (Or.inr (Or.inr rfl))) rfl)
        (ret_noOp_fs (isWireOnly_liftEnvFst henv1) rfl _ rfl
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨⟨kNew, r1⟩, _ | ⟨⟨⟨h0, t0, ik0⟩, r0⟩, ρ⟩⟩
            have hLen : (h0.2.1 t0).length + 1 ≤ tblCap + 1 := Nat.succ_le_succ (hp2.1.1.2.1.1 t0)
            dsimp only [fsMultiDFBucketHsSetTableAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsCache,
              fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook,
              fsMultiDFBucketHsLfWin, compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, exprFitsW,
              Expr.eval, Env.get]
            exact ⟨trivial, ⟨trivial, ⟨trivial, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
                  by
                    erw [env_eval_fsFst, env_eval_fsFst]
                    dsimp only [envHd_cons, envTl_cons, Env.get]
                    exact fits_mono hLen hTbl1Fit⟩,
                trivial, trivial, trivial⟩⟩)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨⟨kNew, r1⟩, _ | ⟨⟨⟨h0, t0, ik0⟩, r0⟩, ρ⟩⟩
            obtain ⟨⟨⟨_, hPre0, hBk0, hR0⟩, _⟩, hr1Eq⟩ := hp2
            change MbBucketPrefix ℓ w Pt tblCap sesCap (h0.1, h0.2.1, h0.2.2.1) at hPre0
            change MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1 at hBk0
            change RInv u r0 at hR0
            change r1 = r0 at hr1Eq
            erw [env_eval_fsFst, env_eval_fsFst]
            dsimp only [fsMultiPureAuxBundle, envHd_cons, envTl_cons, fsMultiDFBucketHsSetTableAt,
              fsMultiDFBucketHsMk, fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl,
              fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin,
              compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, Expr.eval, Env.get]
            rw [hr1Eq]
            exact ⟨hPre0.setTableAt t0 ik0 kNew, hBk0, hR0⟩))
    · exact ret_noOp_fs (isWireOnly_liftEnv1 henv1) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨kFound, _ | ⟨⟨⟨h0, t0, ik0⟩, r0⟩, ρ⟩⟩
          obtain ⟨⟨_, hPre0, hBk0, hR0⟩, _⟩ := hp2
          change MbBucketPrefix ℓ w Pt tblCap sesCap (h0.1, h0.2.1, h0.2.2.1) at hPre0
          change MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1 at hBk0
          change RInv u r0 at hR0
          erw [env_eval_fs1, env_eval_fsFst]
          dsimp only [fsMultiPureAuxBundle, envHd_cons, envTl_cons, compilePureAuxExpr,
            Expr.v0, Expr.v1, mapVarAux, Expr.eval, Env.get]
          exact ⟨hPre0.mono (Nat.le_succ _) le_rfl, hBk0, hR0⟩)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨hP, hB, hR⟩, hv⟩ => ⟨hv.1.2, hP, hB, hR⟩) (lookupBucket_work_le Bh Bt Bi L)

/-- Pure `0`-work `SessOK` for `sessionsAppendOneE L sesE ikE` on `isAutoFits0` arguments, tracking
exact output list length `≤ sesCap + 1`. -/
private theorem sessionsAppendOneE_auto_sessOK {B0 L sesCap : ℕ} (hL1Fit : Fits w (L + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (sesE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.list (.base CKASort.i)))
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base CKASort.i))
    (hSesAuto : isAutoFits0 sesE = true) (hIkAuto : isAutoFits0 ikE = true) (hSesLen : ∀ ρ, P ρ →
      ((compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) sesE).eval ρ).length ≤
        sesCap) :
    SOKw Ans Wd P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) (sessionsAppendOneE L sesE ikE)))
      (fun _ (acc : List Pt) => acc.length ≤ sesCap + 1) 0 := by
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have h1Fit : Fits w 1 := fits_mono (by omega) hL1Fit
  have hNo : noOpExpr (sessionsAppendOneE L sesE ikE) = true := by
    simp only [sessionsAppendOneE, noOpExpr, Expr.v0, Expr.v1, Bool.and_eq_true]
    exact ⟨⟨noOpExpr_of_isAutoFits0 sesE hSesAuto, noOpExpr_of_isAutoFits0 ikE hIkAuto, trivial⟩,
      trivial, trivial⟩
  refine pureAux_of_noOps (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd)
    (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt)
    MP (sessionsAppendOneE L sesE ikE)
    (exprOps_false_of_noOpExpr _ hNo) (fun ρ _ _ => ?_) (fun ρ hp _ => ?_)
  · dsimp only [sessionsAppendOneE, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, mapVarAux, Expr.eval]
    refine ⟨hLFit, exprFitsW_of_isAutoFits0 w (aEnc ℓ Pt) _ (isAutoFits0_compilePureAuxExpr MP sesE hSesAuto) ρ,
      ⟨exprFitsW_of_isAutoFits0 w (aEnc ℓ Pt) _ (isAutoFits0_compilePureAuxExpr MP ikE hIkAuto) ρ,
        trivial, h1Fit⟩,
      fun j x hj => ⟨trivial, trivial, ?_⟩⟩
    simp only [Env.get_cons_zero, Env.get_cons_succ]
    have hjlt : j < (((compilePureAuxExpr MP sesE).eval ρ).take L).length := (List.getElem?_eq_some_iff.mp hj).1
    have htk : (((compilePureAuxExpr MP sesE).eval ρ).take L).length ≤ L := by
      rw [List.length_take]; exact Nat.min_le_left _ _
    have hfl := foldr_cons_length ((((compilePureAuxExpr MP sesE).eval ρ).take L).drop (j + 1))
      [(compilePureAuxExpr MP ikE).eval ρ]
    rw [hfl, List.length_drop, List.length_singleton]
    exact fits_mono (by omega) hL1Fit
  · dsimp only [sessionsAppendOneE, compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, Expr.eval]
    simp only [Env.get_cons_zero, Env.get_cons_succ]
    have hfl := foldr_cons_length (((compilePureAuxExpr MP sesE).eval ρ).take L)
      [(compilePureAuxExpr MP ikE).eval ρ]
    have htk : (((compilePureAuxExpr MP sesE).eval ρ).take L).length ≤
        ((compilePureAuxExpr MP sesE).eval ρ).length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    have hsl : ((compilePureAuxExpr MP sesE).eval ρ).length ≤ sesCap := hSesLen ρ hp
    rw [hfl, List.length_singleton]
    omega

/-- `SessOK` for `regSessMultiDFBucketE L tL hE tE ikE`: returns `Fits w res.1` and updates
`sesCap → sesCap + 1` in `(Bh + Bt + Bi) + 2 * L * 3250000` work whenever `tE` evaluates `≤ tCap`
with `Fits w ((L - 1) * tCap + L)`. -/
theorem regSessMultiDFBucketE_sessOK {B0 L tCap pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} {tL : Option ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hL1Fit : Fits w (L + 1)) (htHFit : Fits w (healEpoch tL)) (hSIdxFit : Fits w ((L - 1) * tCap + L))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {tblCap sesCap cntCap : ℕ} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base CKASort.i)) {Bh Bt Bi : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOKw Ans Wd P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) hE))
      (fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
        MbBucketPrefix ℓ w Pt tblCap sesCap (h0.1, h0.2.1, h0.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1) Bh)
    (ht : SOKw Ans Wd P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) tE))
      (fun _ t0 => t0 ≤ tCap) Bt)
    (hik : SOKw Ans Wd P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) ikE))
      (fun _ _ => True) Bi) :
    SOKw Ans Wd P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
          (regSessMultiDFBucketE L tL hE tE ikE)))
      (fun _ (res : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .nat (mbHsTyAt ℓ Pt)))) =>
        Fits w res.1 ∧
        MbBucketPrefix ℓ w Pt tblCap (sesCap + 1) (res.2.1, res.2.2.1, res.2.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt res.2.2.2.2.1)
      ((Bh + Bt + Bi) + 2 * L * 3250000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hLm1Fit : Fits w (L - 1) := fits_mono (by omega) hL1Fit
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  let tupT : Ty (prngSigAt ℓ Pt) := .prod (mbHsTyAt ℓ Pt) (.prod .nat (.base CKASort.i))
  let Γ₁ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupT :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧
    (MbBucketPrefix ℓ w Pt tblCap sesCap ((envHd ρ').1.1, (envHd ρ').1.2.1, (envHd ρ').1.2.2.1) ∧
      MbBucketBookOK ℓ cntCap Pt (envHd ρ').1.2.2.2.1) ∧
    (envHd ρ').2.1 ≤ tCap ∧ True
  have hAux1 : ∀ ρ', P₁ ρ' → ρ'.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupT :: Γ)) =
      (idOf .A, idOf .B) := fun ρ' hp' => by
    rw [get_auxVar_cons]; exact hAux _ hp'.1
  let ses0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (tupT :: Γ) (.list (.base CKASort.i)) :=
    .tget (fsMultiDFBucketHsSessionsTbl (.fst .v0)) (.fst (.snd .v0))
  let ik0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (tupT :: Γ) (.base CKASort.i) :=
    .snd (.snd .v0)
  have hSes0 : SOKw Ans Wd P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP ses0E))
      (fun _ _ => True) 0 :=
    pureAuto0 ses0E rfl (fun _ _ _ => trivial)
  have hIk0 : SOKw Ans Wd P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP ik0E))
      (fun _ _ => True) 0 :=
    pureAuto0 ik0E rfl (fun _ _ _ => trivial)
  have hMem := sessionsMemE_sessOK hOps hLFit ses0E ik0E hAux1 hSes0 hIk0
  have hIdx := sessionsIdxOfE_sessOK hOps hLFit ses0E ik0E hAux1 hSes0 hIk0
  have hLen := sessionsLenE_sessOK hLFit ses0E hSes0
  have hApp := sessionsAppendOneE_auto_sessOK (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans)
    (Wd := Wd) (P := P₁) (sesCap := sesCap) hL1Fit ses0E ik0E rfl rfl
    (fun ρ' hp' => by
      rcases ρ' with _ | ⟨⟨h0, t0, ik0⟩, _⟩
      exact hp'.2.1.1.2.1 t0)
  have hSub : SOKw Ans Wd P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.sub (.fst (.snd .v0)) (.nat (healEpoch tL)))))
      (fun _ d => d ≤ tCap) 0 := by
    rw [cpa_sub]
    refine (liftReE_sub (B₁ := 0) (B₂ := 0)
      (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁) (Q' := fun _ t0 => t0 ≤ tCap) (.fst (.snd .v0)) rfl
        (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, t0, _⟩, _⟩; exact hp'.2.2.1))
      (liftReE_nat P₁ (healEpoch tL) htHFit)).conseq
      (fun _ h => h)
      (fun _ d _ ⟨t0, th, ht0, _, hd⟩ => hd ▸ (Nat.sub_le t0 th).trans ht0)
      le_rfl
  have hMul : SOKw Ans Wd P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.mulK (L - 1) (.sub (.fst (.snd .v0)) (.nat (healEpoch tL))))))
      (fun _ m => m ≤ (L - 1) * tCap) 0 := by
    rw [cpa_mulK]
    refine (liftReE_mulK (L - 1) hLm1Fit hSub (fun _ d _ hd => ?_)).conseq (fun _ h => h)
      (fun _ m _ ⟨d, hd, hm⟩ => hm ▸ Nat.mul_le_mul_left (L - 1) hd)
      le_rfl
    exact fits_mono ((Nat.mul_le_mul_left (L - 1) hd).trans (Nat.le_add_right _ L)) hSIdxFit
  have hAddIdx : SOKw Ans Wd P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.add (.mulK (L - 1) (.sub (.fst (.snd .v0)) (.nat (healEpoch tL))))
            (sessionsIdxOfE L ses0E ik0E))))
      (fun _ s => Fits w s) (L * 3250000) := by
    rw [cpa_add]
    refine (liftReE_add hMul hIdx (fun _ m idx _ hm hidx =>
      fits_mono (Nat.add_le_add hm hidx) hSIdxFit)).conseq
      (fun _ h => h)
      (fun _ s _ ⟨m, idx, hm, hidx, hs⟩ => hs ▸ fits_mono (Nat.add_le_add hm hidx) hSIdxFit)
      (by omega)
  have hAddLen : SOKw Ans Wd P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.add (.mulK (L - 1) (.sub (.fst (.snd .v0)) (.nat (healEpoch tL))))
            (sessionsLenE L ses0E))))
      (fun _ s => Fits w s) 0 := by
    rw [cpa_add]
    refine (liftReE_add hMul hLen (fun _ m len _ hm hlen =>
      fits_mono (Nat.add_le_add hm hlen) hSIdxFit)).conseq
      (fun _ h => h)
      (fun _ s _ ⟨m, len, hm, hlen, hs⟩ => hs ▸ fits_mono (Nat.add_le_add hm hlen) hSIdxFit)
      (by omega)
  have hH0 : SOKw Ans Wd P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.fst .v0)))
      (fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
        MbBucketPrefix ℓ w Pt tblCap (sesCap + 1) (h0.1, h0.2.1, h0.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1) 0 :=
    pureAuto0 (idOf := idOf) (B0 := B0) (.fst .v0) rfl (fun ρ' hp' _ => by
      rcases ρ' with _ | ⟨⟨h0, _⟩, _⟩
      exact ⟨hp'.2.1.1.mono le_rfl (Nat.le_succ _), hp'.2.1.2⟩)
  have hSetSes : SOKw Ans Wd P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (fsMultiDFBucketHsSetSessionsAt (.fst .v0) (.fst (.snd .v0))
            (sessionsAppendOneE L ses0E ik0E))))
      (fun _ (h' : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
        MbBucketPrefix ℓ w Pt tblCap (sesCap + 1) (h'.1, h'.2.1, h'.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt h'.2.2.2.1) 0 := by
    dsimp only [fsMultiDFBucketHsSetSessionsAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsCache,
      fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook,
      fsMultiDFBucketHsLfWin]
    nth_rw 1 [cpa_pair]
    nth_rw 1 [cpa_pair]
    nth_rw 1 [cpa_pair]
    rw [cpa_tset]
    nth_rw 1 [cpa_pair]
    exact (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁) (Q' := fun ρ' ca => ca = (envHd ρ').1.1)
        (.fst (.fst .v0)) rfl
        (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; rfl))
      (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁) (Q' := fun ρ' tb => tb = (envHd ρ').1.2.1)
          (.fst (.snd (.fst .v0))) rfl
          (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; rfl))
        (liftReE_pair (liftReE_tset (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁)
              (Q' := fun ρ' se => se = (envHd ρ').1.2.2.1)
              (.fst (.snd (.snd (.fst .v0)))) rfl
              (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; rfl))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁)
              (Q' := fun ρ' t0 => t0 = (envHd ρ').2.1) (.fst (.snd .v0)) rfl
              (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; rfl))
            hApp)
          (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁)
              (Q' := fun _ bk => MbBucketBookOK ℓ cntCap Pt bk)
              (.fst (.snd (.snd (.snd (.fst .v0))))) rfl
              (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨h0, _⟩, _⟩; exact hp'.2.1.2))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁) (Q' := fun _ _ => True)
              (.snd (.snd (.snd (.snd (.fst .v0))))) rfl (fun _ _ _ => trivial)))))).conseq
      (fun _ h => h)
      (fun ρ' _ hp' ⟨hca, htb, ⟨se0, t0, ses', hse0, ht0, hses', hseEq⟩, hbk, _⟩ => by
        subst hse0; subst ht0
        rw [hca, htb, hseEq]
        exact ⟨hp'.2.1.1.setSessionsUpdate _ hses', hbk⟩)
      (by omega)
  dsimp only [regSessMultiDFBucketE]
  rw [cpa_letE]
  nth_rw 1 [cpa_pair]
  nth_rw 1 [cpa_pair]
  rw [cpa_ite]
  nth_rw 1 [cpa_pair]
  nth_rw 1 [cpa_pair]
  refine (liftReE_letE
    (Qb := fun _ (res : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod .nat (mbHsTyAt ℓ Pt)))) =>
      Fits w res.1 ∧
      MbBucketPrefix ℓ w Pt tblCap (sesCap + 1) (res.2.1, res.2.2.1, res.2.2.2.1) ∧
      MbBucketBookOK ℓ cntCap Pt res.2.2.2.2.1)
    (liftReE_pair hh (liftReE_pair ht hik))
    (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (Bbody := L * 3250000) hMem
      ((liftReE_pair hAddIdx hH0).conseq (fun _ h => h) (fun _ _ _ ⟨hi, hh0⟩ => ⟨hi, hh0⟩) (by omega))
      ((liftReE_pair hAddLen hSetSes).conseq (fun _ h => h) (fun _ _ _ ⟨hl, hh1⟩ => ⟨hl, hh1⟩) (by omega)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `SessOK` for `regSessOptMultiDFBucketE L tL hE tE sidE` (`(Bh + Bt + Bs) + 4 * L * 3250000`
work): whenever `(tE, sidE)` satisfy `∀ ik, sid0 = some ik → t0 ≤ tCap`, returns
`(∀ sIdx, res.1 = some sIdx → Fits w sIdx)` and updates `sesCap → sesCap + 1`. -/
theorem regSessOptMultiDFBucketE_sessOK {B0 L tCap pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} {tL : Option ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hL1Fit : Fits w (L + 1)) (htHFit : Fits w (healEpoch tL)) (hSIdxFit : Fits w ((L - 1) * tCap + L))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {tblCap sesCap cntCap : ℕ} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (sidE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base CKASort.i))) {Bh Bt Bs : ℕ}
    {Qt : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → ℕ → Prop}
    {Qs : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Option Pt → Prop}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOKw Ans Wd P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) hE))
      (fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
        MbBucketPrefix ℓ w Pt tblCap sesCap (h0.1, h0.2.1, h0.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1) Bh)
    (ht : SOKw Ans Wd P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) tE))
      Qt Bt)
    (hsid : SOKw Ans Wd P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) sidE))
      Qs Bs)
    (htSome : ∀ ρ t0 ik, P ρ → Qt ρ t0 → Qs ρ (some ik) → t0 ≤ tCap) : SOKw Ans Wd P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
          (regSessOptMultiDFBucketE L tL hE tE sidE)))
      (fun _ (res : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt .nat) (mbHsTyAt ℓ Pt)))) =>
        (∀ sIdx, res.1 = some sIdx → Fits w sIdx) ∧
        MbBucketPrefix ℓ w Pt tblCap (sesCap + 1) (res.2.1, res.2.2.1, res.2.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt res.2.2.2.2.1)
      ((Bh + Bt + Bs) + 4 * L * 3250000) := by
  let tupT : Ty (prngSigAt ℓ Pt) := .prod (mbHsTyAt ℓ Pt) (.prod .nat (.opt (.base CKASort.i)))
  let Γ₁ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupT :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧
    (MbBucketPrefix ℓ w Pt tblCap sesCap ((envHd ρ').1.1, (envHd ρ').1.2.1, (envHd ρ').1.2.2.1) ∧
      MbBucketBookOK ℓ cntCap Pt (envHd ρ').1.2.2.2.1) ∧
    Qt (envTl ρ') (envHd ρ').2.1 ∧
    Qs (envTl ρ') (envHd ρ').2.2
  let Γ₂ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.base CKASort.i :: tupT :: Γ)
  let P₂ : Env Γ₂ → Prop := fun ρ'' => P₁ (envTl ρ'') ∧ (envHd (envTl ρ'')).2.2 = some (envHd ρ'')
  have hReg := regSessMultiDFBucketE_sessOK (tCap := tCap) hOps hL1Fit htHFit hSIdxFit (P := P₂)
    (.fst .v1) (.fst (.snd .v1)) .v0
    (fun ρ'' hp'' => by rw [get_auxVar_cons, get_auxVar_cons]; exact hAux _ hp''.1.1)
    (pureAuto0 (idOf := idOf) (B0 := B0) (.fst .v1) rfl
      (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩; exact hp''.1.2.1))
    (pureAuto0 (idOf := idOf) (B0 := B0) (.fst (.snd .v1)) rfl
      (fun ρ'' hp'' _ => by
        rcases ρ'' with _ | ⟨ik, _ | ⟨⟨h0, t0, sid0⟩, ρ⟩⟩
        have hqs : Qs ρ (some ik) := hp''.2 ▸ hp''.1.2.2.2
        exact htSome ρ t0 ik hp''.1.1 hp''.1.2.2.1 hqs))
    (pureAuto0 (idOf := idOf) (B0 := B0) .v0 rfl (fun _ _ _ => trivial))
  let regSubE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (.base CKASort.i :: tupT :: Γ) (.prod .nat (mbHsTyAt ℓ Pt)) :=
    regSessMultiDFBucketE L tL (.fst .v1) (.fst (.snd .v1)) .v0
  have hScrut : SOKw Ans Wd P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
          (.snd (.snd (Expr.v0 (t := tupT) (Γ := Γ))))))
      (fun ρ' s => (envHd ρ').2.2 = s) 0 :=
    pureAuto0 (idOf := idOf) (B0 := B0) (t := .opt (.base CKASort.i))
      (P' := P₁) (Q' := fun ρ' s => (envHd ρ').2.2 = s)
      (.snd (.snd .v0)) rfl
      (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _, _⟩, _⟩; rfl)
  have hNoneH0 : SOKw Ans Wd P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
          (.fst (Expr.v0 (t := tupT) (Γ := Γ)))))
      (fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
        MbBucketPrefix ℓ w Pt tblCap (sesCap + 1) (h0.1, h0.2.1, h0.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1) 0 :=
    pureAuto0 (idOf := idOf) (B0 := B0) (t := mbHsTyAt ℓ Pt) (P' := P₁)
      (Q' := fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
        MbBucketPrefix ℓ w Pt tblCap (sesCap + 1) (h0.1, h0.2.1, h0.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1)
      (.fst .v0) rfl
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨⟨h0, _⟩, _⟩
        exact ⟨hp'.2.1.1.mono le_rfl (Nat.le_succ _), hp'.2.1.2⟩)
  dsimp only [regSessOptMultiDFBucketE]
  rw [cpa_letE]
  nth_rw 1 [cpa_pair]
  nth_rw 1 [cpa_pair]
  rw [cpa_caseOpt]
  nth_rw 1 [cpa_pair]
  nth_rw 1 [cpa_pair]
  rw [cpa_none, cpa_some _ (.fst regSubE), cpa_fst _ regSubE, cpa_snd _ regSubE]
  refine (liftReE_letE
    (Qb := fun _ (res : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt .nat) (mbHsTyAt ℓ Pt)))) =>
      (∀ sIdx, res.1 = some sIdx → Fits w sIdx) ∧
      MbBucketPrefix ℓ w Pt tblCap (sesCap + 1) (res.2.1, res.2.2.1, res.2.2.2.1) ∧
      MbBucketBookOK ℓ cntCap Pt res.2.2.2.2.1)
    (liftReE_pair hh (liftReE_pair ht hsid)) (liftReE_caseOpt (Bbody := 4 * L * 3250000) hScrut
      (Qa := fun (ρ' : Env Γ₁) ik => (envHd ρ').2.2 = some ik) (fun _ _ _ h => h)
      ((liftReE_pair (liftReE_none P₁) hNoneH0).conseq (fun _ h => h.1)
        (fun _ _ _ ⟨hn, hh0⟩ => ⟨(fun _ hs => by rw [hn] at hs; cases hs), hh0⟩)
        (Nat.zero_le (4 * L * 3250000)))
      ((liftReE_pair (liftReE_some (liftReE_fst hReg)) (liftReE_snd hReg)).conseq (fun _ h => h)
        (fun _ _ _ ⟨⟨_, ⟨_, ⟨h1, _⟩, rfl⟩, hEq1⟩, ⟨_, ⟨_, h2⟩, hEq2⟩⟩ =>
          ⟨(fun _ hs => by rw [hEq1] at hs; exact Option.some.inj hs ▸ h1), hEq2 ▸ h2⟩)
        (by omega)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `SubstSrcOK` for `rootFSMultiDFBucketPaperC L Δbucket qep tL par hE tE plE ikE σE`:
updates `tblCap → tblCap + 1` in `(Bh + Bt + Bik + Bσ + Bpl) + (L * 3250000 + 16000000)` work and
proves `∀ ik, yr.1.1.2.2 = some ik → t0 ≤ qep + 1`. -/
theorem rootFSMultiDFBucketPaperC_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 L Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (hLFit : Fits w L) (hqep1Fit : Fits w (qep + 1)) (htHFit : Fits w (healEpoch tL))
    (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {tblCap sesCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (plE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig)) {P : Env Δ → Prop}
    {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop} {Bh Bt Bik Bσ Bpl : ℕ}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hP₀ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P₀ (evalEnvMap envMap ρ)) (hh : SOKw Ans Wd P₀
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) hE))
      (fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
        MbBucketPrefix ℓ w Pt tblCap sesCap (h0.1, h0.2.1, h0.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1) Bh)
    (ht : SOKw Ans Wd P₀ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) tE))
      (fun ρM v => v = (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) tE).eval ρM) Bt)
    (hik : SOKw Ans Wd P₀ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) ikE))
      (fun _ _ => True) Bik)
    (hσ : SOKw Ans Wd P₀ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) σE))
      (fun _ _ => True) Bσ)
    (hpl : SOKw Ans Wd P₀ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) plE))
      (fun _ _ => True) Bpl)
    (hRInv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv u (rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (rootFSMultiDFBucketPaperC L Δbucket qep tL par hE tE plE ikE σE)
      (fun ρ yr =>
        MbBucketStepInv ℓ w Pt RInv (tblCap + 1) sesCap cntCap u yr.1.2 yr.2 ∧
        (∀ ik, yr.1.1.2.2 = some ik →
          (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) tE).eval
            (evalEnvMap envMap ρ) ≤ qep + 1))
      ((Bh + Bt + Bik + Bσ + Bpl) + (L * 3250000 + 16000000)) := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  have hArg5 := liftReE_pair hh (liftReE_pair ht (liftReE_pair hik (liftReE_pair hσ hpl)))
  let tupT : Ty (prngSigAt ℓ Pt) :=
    .prod (mbHsTyAt ℓ Pt) (.prod .nat (.prod (.base CKASort.i) (.prod (.base CKASort.sig) .bool)))
  have hCore : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (rootFSMultiDFBucketPaperC L Δbucket qep tL par hE tE plE ikE σE)
      (fun ρ yr =>
        (MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap (yr.1.2.1, yr.1.2.2.1, yr.1.2.2.2.1) ∧
          MbBucketBookOK ℓ cntCap Pt yr.1.2.2.2.2.1 ∧
          RInv u yr.2) ∧
        (∀ ik, yr.1.1.2.2 = some ik → (compilePureAuxExpr MP tE).eval (evalEnvMap envMap ρ) ≤ qep + 1))
      ((Bh + (Bt + (Bik + (Bσ + Bpl)))) + max (2 * 6350000) (max
            (max (3100000 + (6 + 6350000)) (((0 + 0 + 0) + (L * 3250000 + 6)) + 6350000))
            (max (3100000 + (6 + 6350000)) (2 * 6350000)))) := by
    dsimp only [rootFSMultiDFBucketPaperC]
    refine bind_fs (idOf := idOf) (B0 := B0) envMap tupT
      (fun ρ tup =>
        MbBucketPrefix ℓ w Pt tblCap sesCap (tup.1.1.1, tup.1.1.2.1, tup.1.1.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt tup.1.1.2.2.2.1 ∧
        RInv u tup.2 ∧
        tup.1.2.1 = (compilePureAuxExpr MP tE).eval (evalEnvMap envMap ρ))
      (SubstSrcOK.ret_fsPure hwEnv hrWire hArg5 hP₀
        (fun ρ _ hp hρ ⟨hh0, ht0, _⟩ => ⟨hh0.1, hh0.2, hRInv ρ hp hρ, ht0⟩))
      ?_
    have henv1 := hw_fsFst tupT hwEnv
    let P1 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupT :: Γ)) → Prop :=
      fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupT :: Γ)) = (idOf .A, idOf .B) ∧
        MbBucketPrefix ℓ w Pt tblCap sesCap ((envHd ρM).1.1, (envHd ρM).1.2.1, (envHd ρM).1.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt (envHd ρM).1.2.2.2.1
    have hPrngIk1 : SOKw Ans Wd P1 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp
              (.pair (.fst (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd .v0)))))))
        (fun _ _ => True) 6350000 :=
      (fsOp CKAOp.prngUp (P' := P1) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (Qop := fun _ _ => True)
        (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
          (.pair (.fst (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd .v0)))) rfl
          (fun _ _ _ => trivial))
        (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
        hOps.prngUp).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    let prngIkE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (tupT :: Γ) (.prod (.base CKASort.sig) (.base CKASort.k)) :=
      ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp
        (.pair (.fst (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd .v0))))
    have heDefault : SOKw Ans Wd P1
        (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
            (.pair (.pair (.fst prngIkE) (.pair (.snd prngIkE) .none)) (.fst .v0))))
        (fun _ (y : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt)
            (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i))))
              (mbHsTyAt ℓ Pt)))) =>
          y.1.2.2 = none ∧
          MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap (y.2.1, y.2.2.1, y.2.2.2.1) ∧
          MbBucketBookOK ℓ cntCap Pt y.2.2.2.2.1)
        (2 * 6350000) := by
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      rw [cpa_fst _ prngIkE, cpa_snd _ prngIkE, cpa_none]
      exact (liftReE_pair (liftReE_pair (liftReE_fst hPrngIk1)
          (liftReE_pair (liftReE_snd hPrngIk1) (liftReE_none P1)))
        (pureAuto0 (idOf := idOf) (B0 := B0) (t := mbHsTyAt ℓ Pt) (P' := P1)
          (Q' := fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
            MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap (h0.1, h0.2.1, h0.2.2.1) ∧
            MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1)
          (.fst .v0) rfl
          (fun ρM hpM _ => by
            rcases ρM with _ | ⟨⟨h0, _⟩, _⟩
            exact ⟨hpM.2.1.mono (Nat.le_succ _) le_rfl, hpM.2.2⟩))).conseq
        (fun _ h => h)
        (fun _ _ _ ⟨⟨_, _, hNone⟩, hh0⟩ => ⟨hNone, hh0⟩)
        (by omega)
    have hRetDefault : ∀ {P_br : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) tupT) (routerStTy ℓ Pt) :: Δ) → Prop},
        (∀ ρ1, P_br ρ1 → P (envTl ρ1) ∧ MbBucketPrefix ℓ w Pt tblCap sesCap
            ((envHd ρ1).1.1.1, (envHd ρ1).1.1.2.1, (envHd ρ1).1.1.2.2.1) ∧
          MbBucketBookOK ℓ cntCap Pt (envHd ρ1).1.1.2.2.2.1 ∧
          RInv u (envHd ρ1).2) →
        SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
          (fsLiftEnv tupT envMap) (.snd (.var .zero)) P_br
          (.ret (.pair (.pair (.fst prngIkE) (.pair (.snd prngIkE) .none)) (.fst .v0)))
          (fun ρ1 yr =>
            (MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap (yr.1.2.1, yr.1.2.2.1, yr.1.2.2.2.1) ∧
              MbBucketBookOK ℓ cntCap Pt yr.1.2.2.2.2.1 ∧
              RInv u yr.2) ∧
            (∀ ik, yr.1.1.2.2 = some ik →
              (compilePureAuxExpr MP tE).eval (evalEnvMap envMap (envTl ρ1)) ≤ qep + 1))
          (2 * 6350000) := fun hPbr =>
      SubstSrcOK.ret_fsPure henv1 rfl heDefault
        (fun ρ1 hp1 _ => by
          obtain ⟨hp0, hPre0, hBk0, _⟩ := hPbr ρ1 hp1
          rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩
          refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp0), ?_⟩
          erw [env_eval_fsFst]
          exact ⟨hPre0, hBk0⟩)
        (fun ρ1 _ hp1 _ ⟨hNone, hPre1, hBk1⟩ => by
          obtain ⟨_, _, _, hR0⟩ := hPbr ρ1 hp1
          rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, _⟩
          exact ⟨⟨hPre1, hBk1, hR0⟩, fun _ hs => by rw [hNone] at hs; cases hs⟩)
    -- Guard 1: `orE pl0 (nat (qep + 1) < t0)`
    refine SubstSrcOK.ite_noOp_fs henv1 _
      rfl
      (fun ρ1 _ _ => by
        dsimp only [orE, compilePureAuxExpr, Expr.v0, mapVarAux, exprFitsW]
        refine ⟨trivial, ?_⟩
        split
        · exact trivial
        · exact ⟨hqep1Fit, trivial⟩)
      (hRetDefault fun _ hp1 => ⟨hp1.1.1, hp1.1.2.1, hp1.1.2.2.1, hp1.1.2.2.2.1⟩)
      ?_
    -- Guard 2: `validGuessBucketParPaperE Δbucket tL par t0`
    refine SubstSrcOK.ite_noOp_fs henv1 _ (noOpExpr_validGuessBucketParPaperE Δbucket tL par rfl)
      (fun ρ1 _ _ => exprFitsW_validGuessBucketParPaperE hw64 par htLFit (.fst (.snd .v0))
        (evalEnvMap (fsLiftEnv tupT envMap) ρ1) trivial)
      ?_ ?_
    · -- `validGuess = true`: Guard 3 `bool tL.isSome && (t0 == nat tH)`
      refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, trivial, htHFit⟩) ?_ ?_
      · -- Sample `ir`, `kSample` -> `some ir`
        refine bind_fs (fsLiftEnv tupT envMap) (.base CKASort.i) (fun ρ1 iv => iv.2 = (envHd ρ1).2)
          (SubstSrcOK.sample_pt_fsMulti (idOf := idOf) stage la sIdx qep' qR B0 (Γ := tupT :: Γ)
            (fsLiftEnv tupT envMap) (.snd (.var .zero)) rfl
            (fun ρ1 _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ rfl ρ1)
            (fun _ _ _ => ⟨hWqPt, fun y _ => valFitsW_pt hw64 hPt768 y⟩)
            (fun ρ1 iv => iv.2 = (envHd ρ1).2)
            (fun ρ1 _ _ _ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rfl))
          ?_
        have henv2 := hw_fsFst (.base CKASort.i) henv1
        refine bind_fs (fsLiftEnv (.base CKASort.i) (fsLiftEnv tupT envMap)) (.base CKASort.k)
          (fun ρ2 kv => kv.2 = (envHd ρ2).2)
          (sampleBv256_fs hw64 hWs (.base CKASort.i) (fsLiftEnv tupT envMap) .k (Or.inr (Or.inr (Or.inr rfl))) rfl)
          ?_
        have henv3 := hw_fsFst (.base CKASort.k) henv2
        let P3 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
            (.base CKASort.k :: .base CKASort.i :: tupT :: Γ)) → Prop :=
          fun ρM =>
            ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
              (.base CKASort.k :: .base CKASort.i :: tupT :: Γ)) = (idOf .A, idOf .B) ∧
            MbBucketPrefix ℓ w Pt tblCap sesCap
              ((envHd (envTl (envTl ρM))).1.1, (envHd (envTl (envTl ρM))).1.2.1,
                (envHd (envTl (envTl ρM))).1.2.2.1) ∧
            MbBucketBookOK ℓ cntCap Pt (envHd (envTl (envTl ρM))).1.2.2.2.1
        have hPrngIr3 : SOKw Ans Wd P3
            (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
                (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v2)))) .v1))))
            (fun _ _ => True) 6350000 :=
          (fsOp CKAOp.prngUp (P' := P3) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
            (Qop := fun _ _ => True)
            (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
              (.pair (.fst (.snd (.snd (.snd .v2)))) .v1) rfl (fun _ _ _ => trivial))
            (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
            hOps.prngUp).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        exact SubstSrcOK.conseq
          (SubstSrcOK.ret_fsPure henv3 rfl (liftReE_pair (liftReE_pair (liftReE_fst hPrngIr3) (liftReE_pair
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) .v0 rfl (fun _ _ _ => trivial))
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.some .v1) rfl
                    (fun _ _ _ => trivial))))
              (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P3)
                (Q' := fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
                  MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap (h0.1, h0.2.1, h0.2.2.1) ∧
                  MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1)
                (.fst .v2) rfl
                (fun ρM hpM _ => by
                  rcases ρM with _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩⟩
                  exact ⟨hpM.2.1.mono (Nat.le_succ _) le_rfl, hpM.2.2⟩)))
            (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨⟨kS, r2⟩, _ | ⟨⟨ir, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩⟩
              refine ⟨(auxVar_fsFst _ _).trans
                ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1.1.1.1))), ?_⟩
              erw [env_eval_fsFst, env_eval_fsFst, env_eval_fsFst]
              exact ⟨hp3.1.1.1.1.1.2.1, hp3.1.1.1.1.1.2.2.1⟩)
            (fun ρ3 _ hp3 _ ⟨_, hh0⟩ => by
              rcases ρ3 with _ | ⟨⟨kS, r2⟩, _ | ⟨⟨ir, r1⟩, _ | ⟨⟨⟨h0, t0, ik0, σ0, pl0⟩, r0⟩, ρ⟩⟩⟩
              have hrEq : r2 = r0 := hp3.2.trans hp3.1.2
              have hNotOr : (if pl0 = true then true else decide (qep + 1 < t0)) = false := hp3.1.1.1.1.2
              have ht0Le : t0 ≤ qep + 1 := by
                cases pl0
                · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hNotOr
                  exact Nat.le_of_not_lt hNotOr
                · simp only [↓reduceIte] at hNotOr; nomatch hNotOr
              have htEq : t0 = (compilePureAuxExpr MP tE).eval (evalEnvMap envMap ρ) := hp3.1.1.1.1.1.2.2.2.2
              dsimp only [Expr.eval, env_get_zero]
              rw [hrEq]
              exact ⟨⟨hh0.1, hh0.2, hp3.1.1.1.1.1.2.2.2.1⟩, fun _ _ => htEq ▸ ht0Le⟩))
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      · -- `lookupMultiDFBucketFC L h0 t0 ik0` -> `some ik0`
        let Plk : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupT :: Γ)) → Prop :=
          fun ρM =>
            MbBucketPrefix ℓ w Pt tblCap sesCap ((envHd ρM).1.1, (envHd ρM).1.2.1, (envHd ρM).1.2.2.1) ∧
            MbBucketBookOK ℓ cntCap Pt (envHd ρM).1.2.2.2.1
        refine bind_fs (fsLiftEnv tupT envMap) (.prod (.base CKASort.k) (mbHsTyAt ℓ Pt))
          (fun _ kv => MbBucketStepInv ℓ w Pt RInv (tblCap + 1) sesCap cntCap u kv.1.2 kv.2)
          (lookupMultiDFBucketFC_substSrcOK (P₀ := Plk) hw64 hOps hWs hLFit hTbl1Fit
            (fsLiftEnv tupT envMap) (.snd (.var .zero))
            (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
            henv1 rfl
            (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1))
            (fun ρ1 hp1 _ => by
              rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩
              erw [env_eval_fsFst]
              exact ⟨hp1.1.1.1.2.1, hp1.1.1.1.2.2.1⟩)
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := Plk) (.fst .v0) rfl
              (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨h0, _⟩, _⟩; exact hpM))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := Plk) (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := Plk) (.fst (.snd (.snd .v0))) rfl (fun _ _ _ => trivial))
            (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, r0⟩, _⟩; exact hp1.1.1.1.2.2.2.1))
          ?_
        have henv2 := hw_fsFst (.prod (.base CKASort.k) (mbHsTyAt ℓ Pt)) henv1
        let P2 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
            (.prod (.base CKASort.k) (mbHsTyAt ℓ Pt) :: tupT :: Γ)) → Prop :=
          fun ρM =>
            ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
              (.prod (.base CKASort.k) (mbHsTyAt ℓ Pt) :: tupT :: Γ)) = (idOf .A, idOf .B) ∧
            MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap ((envHd ρM).2.1, (envHd ρM).2.2.1, (envHd ρM).2.2.2.1) ∧
            MbBucketBookOK ℓ cntCap Pt (envHd ρM).2.2.2.2.1
        have hPrngIk2 : SOKw Ans Wd P2
            (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
                (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp
                  (.pair (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd .v1)))))))
            (fun _ _ => True) 6350000 :=
          (fsOp CKAOp.prngUp (P' := P2) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
            (Qop := fun _ _ => True)
            (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
              (.pair (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd .v1)))) rfl
              (fun _ _ _ => trivial))
            (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
            hOps.prngUp).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        exact SubstSrcOK.conseq
          (SubstSrcOK.ret_fsPure henv2 rfl (liftReE_pair (liftReE_pair (liftReE_fst hPrngIk2) (liftReE_pair
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst .v0) rfl
                    (fun _ _ _ => trivial))
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.some (.fst (.snd (.snd .v1)))) rfl
                    (fun _ _ _ => trivial))))
              (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2)
                (Q' := fun _ (h1 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
                  MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap (h1.1, h1.2.1, h1.2.2.1) ∧
                  MbBucketBookOK ℓ cntCap Pt h1.2.2.2.1)
                (.snd .v0) rfl
                (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, h1⟩, _⟩; exact hpM.2)))
            (fun ρ2 hp2 _ => by
              rcases ρ2 with _ | ⟨⟨⟨kL, h1⟩, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩
              refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1.1.1)), ?_⟩
              erw [env_eval_fsFst, env_eval_fsFst]
              exact ⟨hp2.2.2.1, hp2.2.2.2.1⟩)
            (fun ρ2 _ hp2 _ ⟨_, hh1⟩ => by
              rcases ρ2 with _ | ⟨⟨⟨kL, h1⟩, r1⟩, _ | ⟨⟨⟨h0, t0, ik0, σ0, pl0⟩, r0⟩, ρ⟩⟩
              have hNotOr : (if pl0 = true then true else decide (qep + 1 < t0)) = false := hp2.1.1.1.2
              have ht0Le : t0 ≤ qep + 1 := by
                cases pl0
                · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hNotOr
                  exact Nat.le_of_not_lt hNotOr
                · simp only [↓reduceIte] at hNotOr; nomatch hNotOr
              have htEq : t0 = (compilePureAuxExpr MP tE).eval (evalEnvMap envMap ρ) := hp2.1.1.1.1.2.2.2.2
              exact ⟨⟨hh1.1, hh1.2, hp2.2.2.2.2⟩, fun _ _ => htEq ▸ ht0Le⟩))
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
    · -- `validGuess = false`: Guard 4 `bool tL.isSome && (t0 == nat tH)`
      refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, trivial, htHFit⟩) ?_
        (hRetDefault fun _ hp1 => ⟨hp1.1.1.1.1, hp1.1.1.1.2.1, hp1.1.1.1.2.2.1, hp1.1.1.1.2.2.2.1⟩)
      refine bind_fs (fsLiftEnv tupT envMap) (.base CKASort.i) (fun ρ1 iv => iv.2 = (envHd ρ1).2)
        (SubstSrcOK.sample_pt_fsMulti (idOf := idOf) stage la sIdx qep' qR B0 (Γ := tupT :: Γ)
          (fsLiftEnv tupT envMap) (.snd (.var .zero)) rfl
          (fun ρ1 _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ rfl ρ1)
          (fun _ _ _ => ⟨hWqPt, fun y _ => valFitsW_pt hw64 hPt768 y⟩)
          (fun ρ1 iv => iv.2 = (envHd ρ1).2)
          (fun ρ1 _ _ _ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rfl))
        ?_
      have henv2 := hw_fsFst (.base CKASort.i) henv1
      refine bind_fs (fsLiftEnv (.base CKASort.i) (fsLiftEnv tupT envMap)) (.base CKASort.k)
        (fun ρ2 kv => kv.2 = (envHd ρ2).2)
        (sampleBv256_fs hw64 hWs (.base CKASort.i) (fsLiftEnv tupT envMap) .k (Or.inr (Or.inr (Or.inr rfl))) rfl)
        ?_
      have henv3 := hw_fsFst (.base CKASort.k) henv2
      let P3 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (.base CKASort.k :: .base CKASort.i :: tupT :: Γ)) → Prop :=
        fun ρM =>
          ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
            (.base CKASort.k :: .base CKASort.i :: tupT :: Γ)) = (idOf .A, idOf .B) ∧
          MbBucketPrefix ℓ w Pt tblCap sesCap
            ((envHd (envTl (envTl ρM))).1.1, (envHd (envTl (envTl ρM))).1.2.1,
              (envHd (envTl (envTl ρM))).1.2.2.1) ∧
          MbBucketBookOK ℓ cntCap Pt (envHd (envTl (envTl ρM))).1.2.2.2.1
      have hPrngIr3 : SOKw Ans Wd P3
          (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
              (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v2)))) .v1))))
          (fun _ _ => True) 6350000 :=
        (fsOp CKAOp.prngUp (P' := P3) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (Qop := fun _ _ => True)
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
            (.pair (.fst (.snd (.snd (.snd .v2)))) .v1) rfl (fun _ _ _ => trivial))
          (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
          hOps.prngUp).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
      let prngIr3E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (.base CKASort.k :: .base CKASort.i :: tupT :: Γ)
          (.prod (.base CKASort.sig) (.base CKASort.k)) :=
        ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v2)))) .v1)
      have heRet3 : SOKw Ans Wd P3 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
              (.pair (.pair (.fst prngIr3E) (.pair .v0 .none)) (.fst .v2))))
          (fun _ (y : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt)
              (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i))))
                (mbHsTyAt ℓ Pt)))) =>
            y.1.2.2 = none ∧
            MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap (y.2.1, y.2.2.1, y.2.2.2.1) ∧
            MbBucketBookOK ℓ cntCap Pt y.2.2.2.2.1)
          6350000 := by
        nth_rw 1 [cpa_pair]
        nth_rw 1 [cpa_pair]
        nth_rw 1 [cpa_pair]
        rw [cpa_fst _ prngIr3E, cpa_none]
        exact (liftReE_pair (liftReE_pair (liftReE_fst hPrngIr3) (liftReE_pair
              (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) .v0 rfl (fun _ _ _ => trivial))
              (liftReE_none P3)))
          (pureAuto0 (idOf := idOf) (B0 := B0) (t := mbHsTyAt ℓ Pt) (P' := P3)
            (Q' := fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
              MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap (h0.1, h0.2.1, h0.2.2.1) ∧
              MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1)
            (.fst .v2) rfl
            (fun ρM hpM _ => by
              rcases ρM with _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩⟩
              exact ⟨hpM.2.1.mono (Nat.le_succ _) le_rfl, hpM.2.2⟩))).conseq
          (fun _ h => h)
          (fun _ _ _ ⟨⟨_, _, hNone⟩, hh0⟩ => ⟨hNone, hh0⟩)
          (by omega)
      exact SubstSrcOK.conseq
        (SubstSrcOK.ret_fsPure henv3 rfl heRet3
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨⟨kS, r2⟩, _ | ⟨⟨ir, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩⟩
            refine ⟨(auxVar_fsFst _ _).trans
              ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1.1.1.1))), ?_⟩
            erw [env_eval_fsFst, env_eval_fsFst, env_eval_fsFst]
            exact ⟨hp3.1.1.1.1.1.2.1, hp3.1.1.1.1.1.2.2.1⟩)
          (fun ρ3 _ hp3 _ ⟨hNone, hh0⟩ => by
            rcases ρ3 with _ | ⟨⟨kS, r2⟩, _ | ⟨⟨ir, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩⟩
            have hrEq : r2 = r0 := hp3.2.trans hp3.1.2
            dsimp only [Expr.eval, env_get_zero]
            rw [hrEq]
            exact ⟨⟨hh0.1, hh0.2, hp3.1.1.1.1.1.2.2.2.1⟩, fun _ hs => by rw [hNone] at hs; cases hs⟩))
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨⟨hP, hB, hR⟩, hsid⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hsid⟩) (rootBucket_work_le Bh Bt Bik Bσ Bpl L)

/-- `SubstSrcOK` for `fsMultiDFBucketPaperStartSendC L Δbucket qep tL par`:
updates `(tblCap, sesCap) → (tblCap + 1, sesCap + 1)` and proves `ss.2 = 0` on `.inl` in
`L * 100000000 + 60000000` work. -/
theorem fsMultiDFBucketPaperStartSendC_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 L Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (hL1Fit : Fits w (L + 1)) (hqep1Fit : Fits w (qep + 1)) (htHFit : Fits w (healEpoch tL))
    (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (hSIdxFit : Fits w ((L - 1) * (qep + 1) + L)) {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {tblCap sesCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (ccoinsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .ccoins)))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hγNo : noOpExpr γE = true) (hσNo : noOpExpr σE = true)
    (hcNo : noOpExpr ccoinsE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP γE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP σE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ccoinsE) ρM ∧
      MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u
        ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P
      (fsMultiDFBucketPaperStartSendC L Δbucket qep tL par hE ctxE pE tE γE σE ccoinsE)
      (fun _ yr =>
        MbBucketStepInv ℓ w Pt RInv (tblCap + 1) (sesCap + 1) cntCap u yr.1.2 yr.2 ∧
        ∀ γ' T' σ' ss, yr.1.1 = some (γ', T', σ', ss) →
          ∀ x, ss = .inl x → x.2 = 0)
      (L * 100000000 + 60000000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  let tup0T : Ty (prngSigAt ℓ Pt) :=
    .prod (mbHsTyAt ℓ Pt)
      (.prod .nat (.prod (.base CKASort.γ)
        (.prod (.base CKASort.sig) (.prod (.opt (.base CKASort.ccoins)) .bool))))
  have hCore : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P
      (fsMultiDFBucketPaperStartSendC L Δbucket qep tL par hE ctxE pE tE γE σE ccoinsE)
      (fun _ yr =>
        (MbBucketPrefix ℓ w Pt (tblCap + 1) (sesCap + 1) (yr.1.2.1, yr.1.2.2.1, yr.1.2.2.2.1) ∧
          MbBucketBookOK ℓ cntCap Pt yr.1.2.2.2.2.1 ∧
          RInv u yr.2) ∧
        ∀ γ' T' σ' ss, yr.1.1 = some (γ', T', σ', ss) →
          ∀ x, ss = .inl x → x.2 = 0)
      (0 + (max 6 0 + (((0 + 0 + 9500000 + 0 + 0) + (L * 3250000 + 16000000)) +
        (3 * 9500000 + 7 * (4 * L * 3250000))))) := by
    dsimp only [fsMultiDFBucketPaperStartSendC]
    refine bind_fs (idOf := idOf) (B0 := B0) envMap tup0T
      (fun _ tup => MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u tup.1.1 tup.2)
      (ret_noOp_fs hwEnv hrWire
        (.pair hE (.pair tE (.pair γE (.pair σE (.pair ccoinsE (postLeakDFBucketE tL ctxE))))))
        (by simp only [noOpExpr, hhNo, htNo, hγNo, hσNo, hcNo, noOpExpr_postLeakDFBucketE tL hctxNo, Bool.and_self])
        (fun ρ hp hρ => by
          obtain ⟨f1, f2, _, f4, f5, f6, f7, _⟩ := hPre ρ hp hρ
          exact ⟨f1, f4, f5, f6, f7, exprFitsW_postLeakDFBucketE (fun x hx => (htLFit x hx).1) ctxE _ f2⟩)
        (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2))
      ?_
    have henv1 := hw_fsFst tup0T hwEnv
    refine bind_fs (idOf := idOf) (B0 := B0) (fsLiftEnv tup0T envMap) (.base CKASort.ccoins)
      (fun ρ1 cv => cv.2 = (envHd ρ1).2)
      (SubstSrcOK.caseOpt_noOp_fs henv1 (.fst (.snd (.snd (.snd (.snd .v0))))) rfl (fun _ _ _ => trivial)
        (sampleBv256_fs hw64 hWs tup0T envMap .ccoins (Or.inr (Or.inr (Or.inl rfl))) rfl)
        (ret_noOp_fs (isWireOnly_liftEnv1 henv1) rfl .v0 rfl (fun _ _ _ => trivial)
          (fun ρ2 _ _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)))
      ?_
    have henv2 := hw_fsFst (.base CKASort.ccoins) henv1
    let P2 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.base CKASort.ccoins :: tup0T :: Γ)) → Prop :=
      fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (.base CKASort.ccoins :: tup0T :: Γ)) = (idOf .A, idOf .B) ∧
        MbBucketPrefix ℓ w Pt tblCap sesCap
          ((envHd (envTl ρM)).1.1, (envHd (envTl ρM)).1.2.1, (envHd (envTl ρM)).1.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt (envHd (envTl ρM)).1.2.2.2.1
    have hCkaSend2 : SOKw Ans Wd P2
        (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
            (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0))))
        (fun _ _ => True) 9500000 :=
      (fsOp CKAOp.ckaSend (P' := P2) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
        (Qop := fun _ _ => True)
        (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
          (.pair (.fst (.snd (.snd .v1))) .v0) rfl (fun _ _ _ => trivial))
        (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
        hOps.ckaSend).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    let rtOutT : Ty (prngSigAt ℓ Pt) :=
      .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) (mbHsTyAt ℓ Pt)
    refine bind_fs (idOf := idOf) (B0 := B0) (fsLiftEnv (.base CKASort.ccoins) (fsLiftEnv tup0T envMap)) rtOutT
      (fun ρ2 rv =>
        MbBucketStepInv ℓ w Pt RInv (tblCap + 1) sesCap cntCap u rv.1.2 rv.2 ∧
        (∀ ik, rv.1.1.2.2 = some ik → (envHd (envTl ρ2)).1.2.1 ≤ qep + 1))
      ((rootFSMultiDFBucketPaperC_substSrcOK (P₀ := P2) hw64 hPt hOps hWs hWqPt hLFit hqep1Fit
        htHFit htLFit hTbl1Fit
        (fsLiftEnv (.base CKASort.ccoins) (fsLiftEnv tup0T envMap)) (.snd (.var .zero))
        (.fst .v1) (.fst (.snd .v1)) (.snd (.snd (.snd (.snd (.snd .v1)))))
        (.snd (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0))))
        (.fst (.snd (.snd (.snd .v1))))
        henv2 rfl
        (fun ρ2 hp2 => (auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)))
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨⟨coins, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩
          refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)), ?_⟩
          erw [env_eval_fsFst, env_eval_fsFst]
          exact ⟨hp2.1.2.2.1, hp2.1.2.2.2.1⟩)
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2) (.fst .v1) rfl
          (fun ρM hpM _ => by rcases ρM with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩; exact hpM.2))
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2) (.fst (.snd .v1)) rfl (fun _ _ _ => rfl))
        ((liftReE_snd (liftReE_snd hCkaSend2)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2) (.fst (.snd (.snd (.snd .v1)))) rfl (fun _ _ _ => trivial))
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2)
          (.snd (.snd (.snd (.snd (.snd .v1))))) rfl (fun _ _ _ => trivial))
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨⟨coins, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩
          have hrEq : r1 = r0 := hp2.2
          dsimp only [Expr.eval, Env.get]
          rw [hrEq]
          exact hp2.1.2.2.2.2)).conseq
        (fun _ h => h)
        (fun ρ2 rv _ ⟨hInv, hsid⟩ => ⟨hInv, fun ik hik => by
          have h1 := hsid ik hik
          rcases ρ2 with _ | ⟨⟨coins, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩
          erw [env_eval_fsFst, env_eval_fsFst] at h1
          exact h1⟩)
        le_rfl)
      ?_
    have henv3 := hw_fsFst rtOutT henv2
    let P3 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (rtOutT :: .base CKASort.ccoins :: tup0T :: Γ)) → Prop :=
      fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (rtOutT :: .base CKASort.ccoins :: tup0T :: Γ)) = (idOf .A, idOf .B) ∧
        MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap ((envHd ρM).2.1, (envHd ρM).2.2.1, (envHd ρM).2.2.2.1) ∧
        MbBucketBookOK ℓ cntCap Pt (envHd ρM).2.2.2.2.1 ∧
        (∀ ik, (envHd ρM).1.2.2 = some ik → (envHd (envTl (envTl ρM))).2.1 ≤ qep + 1)
    have hCkaSend3 : SOKw Ans Wd P3
        (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
            (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v2))) .v1))))
        (fun _ _ => True) 9500000 :=
      (fsOp CKAOp.ckaSend (P' := P3) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
        (Qop := fun _ _ => True)
        (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
          (.pair (.fst (.snd (.snd .v2))) .v1) rfl (fun _ _ _ => trivial))
        (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
        hOps.ckaSend).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    have hReg3 := regSessOptMultiDFBucketE_sessOK (tCap := qep + 1) hOps hL1Fit htHFit hSIdxFit
      (P := P3) (.snd .v0) (.fst (.snd .v2)) (.snd (.snd (.fst .v0)))
      (Qt := fun ρM t0 => t0 = (envHd (envTl (envTl ρM))).2.1)
      (Qs := fun ρM s => s = (envHd ρM).1.2.2)
      (fun _ hpM => hpM.1)
      (pureAuto0 (.snd .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, h1⟩, _⟩; exact ⟨hpM.2.1, hpM.2.2.1⟩))
      (pureAuto0 (.fst (.snd .v2)) rfl (fun ρM _ _ => by rcases ρM with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; rfl))
      (pureAuto0 (.snd (.snd (.fst .v0))) rfl (fun ρM _ _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; rfl))
      (fun _ _ ik hpM htEq hsEq => htEq ▸ hpM.2.2.2 ik hsEq.symm)
    let regExpr : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (rtOutT :: .base .ccoins :: tup0T :: Γ) (.prod (.opt .nat) (mbHsTyAt ℓ Pt)) :=
      regSessOptMultiDFBucketE L tL (.snd .v0) (.fst (.snd .v2)) (.snd (.snd (.fst .v0)))
    have hSsv3 : SOKw Ans Wd P3 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (.caseOpt (.fst regExpr)
              (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitSender (.fst (.snd (.fst .v0)))))
              (.inr .v0))))
        (fun _ (ssv : Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
          ∀ x, ssv = .inl x → x.2 = 0)
        (4 * L * 3250000) := by
      let P3s : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (.nat :: rtOutT :: .base .ccoins :: tup0T :: Γ)) → Prop :=
        fun ρM' => P3 (envTl ρM') ∧ Fits w (envHd ρM')
      rw [cpa_caseOpt, cpa_fst, cpa_inl]
      exact SessOK.conseq
        (liftReE_caseOpt (Bbody := 0) (liftReE_fst hReg3) (Qa := fun _ s => Fits w s)
          (fun _ s _ ⟨_, ⟨h1, _⟩, hpEq⟩ => h1 s hpEq.symm)
          (SessOK.conseq (liftReE_inl (b := .nat) (fsOp CKAOp.fsInitSender (P' := P3)
                (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
                (Qop := fun _ ss => shiftedSsInitPost ss)
                (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                  (.fst (.snd (.fst .v0))) rfl (fun _ _ _ => trivial))
                (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
                hOps.fsInitSender))
            (fun _ h => h.1)
            (fun _ _ _ ⟨_, ⟨_, _, hss⟩, hy⟩ x hx => by
              rw [hy] at hx; injection hx with hEq; subst hEq; exact hss)
            (Nat.zero_add _).le)
          (SessOK.conseq (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P3s)
              (Q' := fun _ (ssv : Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
                ∀ x, ssv = .inl x → x.2 = 0)
              (.inr (t := .base CKASort.ss) .v0) rfl
              (fun ρM' _ _ _ hx => by rcases ρM' with _ | ⟨_, _⟩; cases hx))
            (fun _ h => h) (fun _ _ _ h => h) le_rfl))
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hH2 : SOKw Ans Wd P3 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (.snd regExpr)))
        (fun _ (h2 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
          MbBucketPrefix ℓ w Pt (tblCap + 1) (sesCap + 1) (h2.1, h2.2.1, h2.2.2.1) ∧
          MbBucketBookOK ℓ cntCap Pt h2.2.2.2.1)
        (4 * L * 3250000) := by
      rw [cpa_snd]
      exact (liftReE_snd hReg3).conseq (fun _ h => h)
        (fun _ _ _ ⟨_, ⟨_, hPre2, hBk2⟩, hy⟩ => hy ▸ ⟨hPre2, hBk2⟩) (by omega)
    have hH3 : SOKw Ans Wd P3 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (fsMultiDFBucketHsSetCache (.snd regExpr)
              (.tset (fsMultiDFBucketHsCache (.snd regExpr)) (.fst (.snd .v2)) (.some (.pair
                  (.fst (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaSend
                    (.pair (.fst (.snd (.snd .v2))) .v1))))
                  (.pair (.fst (.fst .v0)) (.pair (.fst (.snd (.fst .v0))) (.fst regExpr)))))))))
        (fun _ (h3 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
          MbBucketPrefix ℓ w Pt (tblCap + 1) (sesCap + 1) (h3.1, h3.2.1, h3.2.2.1) ∧
          MbBucketBookOK ℓ cntCap Pt h3.2.2.2.1)
        (9500000 + 6 * (4 * L * 3250000)) := by
      let ckaSendE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (rtOutT :: .base .ccoins :: tup0T :: Γ) _ :=
        ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v2))) .v1)
      dsimp only [fsMultiDFBucketHsSetCache, fsMultiDFBucketHsMk, fsMultiDFBucketHsCache,
        fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook,
        fsMultiDFBucketHsLfWin]
      nth_rw 1 [cpa_pair]
      rw [cpa_tset, cpa_some]
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      rw [cpa_fst _ (.snd regExpr), cpa_fst _ (.snd ckaSendE), cpa_snd _ ckaSendE, cpa_fst _ regExpr,
        cpa_fst _ (.snd (.snd regExpr)),
        cpa_fst _ (.snd (.snd (.snd regExpr))),
        cpa_fst _ (.snd (.snd (.snd (.snd regExpr)))),
        cpa_snd _ (.snd (.snd (.snd (.snd regExpr)))),
        cpa_snd _ (.snd (.snd (.snd regExpr))),
        cpa_snd _ (.snd (.snd regExpr)),
        cpa_snd _ (.snd regExpr)]
      exact SessOK.conseq
        (liftReE_pair (liftReE_tset (liftReE_fst hH2)
            (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst (.snd .v2)) rfl
              (fun _ _ _ => trivial))
            (liftReE_some (liftReE_pair (liftReE_fst (liftReE_snd hCkaSend3)) (liftReE_pair
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst (.fst .v0)) rfl
                    (fun _ _ _ => trivial))
                  (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                      (.fst (.snd (.fst .v0))) rfl (fun _ _ _ => trivial))
                    (liftReE_fst hReg3))))))
          (liftReE_pair (liftReE_fst (liftReE_snd hH2)) (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd hH2)))
              (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd hH2))))
                (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd hH2))))))))
        (fun _ h => h)
        (fun _ _ _ hh => by
          rcases hh with ⟨⟨ca2, t0, ent, ⟨h2a, ⟨hPre2a, _⟩, hca2Eq⟩, _,
              ⟨ent0, ⟨_, _, _, ⟨rOpt, ⟨hOptFit, _⟩, hoptEq⟩⟩, hentEq⟩, hcaEq⟩,
            ⟨_, ⟨_, ⟨hPre2b, _⟩, rfl⟩, htbEq⟩,
            ⟨_, ⟨_, ⟨_, ⟨hPre2c, _⟩, rfl⟩, rfl⟩, hseEq⟩,
            ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hBk2⟩, rfl⟩, rfl⟩, rfl⟩, hbkEq⟩, _⟩
          subst hca2Eq; subst hentEq
          rw [hcaEq, htbEq, hseEq, hbkEq]
          refine ⟨⟨hPre2b.1, hPre2c.2.1, fun t Tc' σc' kv' s hca => ?_⟩, hBk2⟩
          simp only [Function.update_apply] at hca
          split_ifs at hca with heq
          · injection hca with hEq
            have h4 : (Tc', σc', kv', some s).2.2.2 = ent0.2.2.2 :=
              congrArg (fun p => p.2.2.2) hEq.symm
            dsimp only at h4
            rw [hoptEq] at h4
            exact hOptFit s h4.symm
          · exact hPre2a.2.2 t Tc' σc' kv' s hca)
        (by omega)
    exact SubstSrcOK.conseq
      (SubstSrcOK.ret_fsPure henv3 rfl (liftReE_pair (liftReE_some (liftReE_pair (liftReE_fst hCkaSend3)
              (liftReE_pair (liftReE_fst (liftReE_snd hCkaSend3)) (liftReE_pair
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst (.fst .v0)) rfl
                    (fun _ _ _ => trivial))
                  hSsv3))))
          hH3)
        (fun ρ3 hp3 _ => by
          rcases ρ3 with _ | ⟨⟨⟨_, h1⟩, r2⟩, _ | ⟨⟨coins, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩⟩
          refine ⟨(auxVar_fsFst _ _).trans
            ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))),
            hp3.2.1.2.1, hp3.2.1.2.2.1, ?_⟩
          exact hp3.2.2)
        (fun ρ3 _ hp3 _ ⟨⟨_, ⟨_, _, _, hssv⟩, hy1⟩, hh3⟩ => by
          rcases ρ3 with _ | ⟨⟨⟨_, h1⟩, r2⟩, _⟩
          refine ⟨⟨hh3.1, hh3.2, hp3.2.1.2.2.2⟩, fun γ' T' σ' ss hs => ?_⟩
          rw [hy1] at hs
          injection hs with hpEq
          subst hpEq
          exact hssv))
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨⟨hP, hB, hR⟩, hss⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hss⟩) (startSendBucket_work_le L)

/-- `SubstSrcOK` for `fsMultiDFBucketPaperMainStartRecvC` (`gMain = true` branch of
`fsMultiDFBucketPaperModeStartRecvC`). -/
theorem fsMultiDFBucketPaperMainStartRecvC_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 L Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hqep1Fit : Fits w (qep + 1)) (htHFit : Fits w (healEpoch tL))
    (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {tblCap sesCap cntCap u : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (_hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hγNo : noOpExpr γE = true) (_hσNo : noOpExpr σE = true)
    (htnNo : noOpExpr tnE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP γE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP σE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tnE) ρM ∧
      MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u
        ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P
      (fsMultiDFBucketPaperMainStartRecvC Δbucket qep tL par hE ctxE pE tE γE σE tnE)
      (fun _ yr =>
        MbBucketStepInv ℓ w Pt RInv (tblCap + 1) (sesCap + 1) cntCap u yr.1.2 yr.2 ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) →
          ∀ x, rs = .inl x →
            x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
      (L * 20000000 + 30000000) := by
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  let tup0T : Ty (prngSigAt ℓ Pt) := .prod (mbHsTyAt ℓ Pt) (.prod .nat (.prod (.base CKASort.γ) (.base CKASort.t)))
  let entT : Ty (prngSigAt ℓ Pt) :=
    fsMultiDFCacheEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  have hCore : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P
      (fsMultiDFBucketPaperMainStartRecvC Δbucket qep tL par hE ctxE pE tE γE σE tnE)
      (fun _ yr =>
        (MbBucketPrefix ℓ w Pt (tblCap + 1) (sesCap + 1) (yr.1.2.1, yr.1.2.2.1, yr.1.2.2.2.1) ∧
          MbBucketBookOK ℓ cntCap Pt yr.1.2.2.2.2.1 ∧
          RInv u yr.2) ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) →
          ∀ x, rs = .inl x →
            x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
      (0 + (3250000 + max (max 0 0) 3200000)) := by
    dsimp only [fsMultiDFBucketPaperMainStartRecvC]
    refine bind_fs (idOf := idOf) (B0 := B0) envMap tup0T
      (fun _ tup => MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u tup.1.1 tup.2)
      (ret_noOp_fs hwEnv hrWire (.pair hE (.pair tE (.pair γE tnE)))
        (by simp only [noOpExpr, hhNo, htNo, hγNo, htnNo, Bool.and_self])
        (fun ρ hp hρ => by
          obtain ⟨f1, _, _, f4, f5, _, f7, _⟩ := hPre ρ hp hρ
          exact ⟨f1, f4, f5, f7⟩)
        (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2))
      ?_
    have henv1 := hw_fsFst tup0T hwEnv
    let P1 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) → Prop :=
      fun ρM => ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) = (idOf .A, idOf .B)
    let P1s : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (entT :: tup0T :: Γ)) → Prop :=
      fun ρM' => P1 (envTl ρM') ∧ True
    have hHonest : SOKw Ans Wd P1 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (.caseOpt (.tget (fsMultiDFBucketHsCache (.fst .v0)) (.fst (.snd .v0))) .none
              (.ite (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.eqT (.pair (.fst .v0) (.snd (.snd (.snd .v1)))))
                (.some (.snd .v0)) .none))))
        (fun _ _ => True) 3250000 := by
      rw [cpa_caseOpt, cpa_ite]
      exact SessOK.conseq
        (liftReE_caseOpt (Bbody := 3250000) (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1) (Q' := fun _ _ => True)
            (.tget (fsMultiDFBucketHsCache (.fst .v0)) (.fst (.snd .v0))) rfl (fun _ _ _ => trivial))
          (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
          (SessOK.conseq (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1) (Q' := fun _ _ => True)
              .none rfl (fun _ _ _ => trivial))
            (fun _ h => h.1) (fun _ _ _ _ => trivial) (Nat.zero_le 3250000))
          (SessOK.conseq (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (Bbody := 0) (fsOp CKAOp.eqT
                (P' := P1s)
                (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
                (Qop := fun _ _ => True)
                (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                  (.pair (.fst .v0) (.snd (.snd (.snd .v1)))) rfl (fun _ _ _ => trivial))
                (fun ρM' _ hpM' _ => by
                  simp only [envHd_cons, envTl_cons]; rw [get_auxVar_cons]; exact hpM'.1)
                hOps.eqT)
              (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1s) (Q' := fun _ _ => True)
                (.some (.snd .v0)) rfl (fun _ _ _ => trivial))
              (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1s) (Q' := fun _ _ => True)
                .none rfl (fun _ _ _ => trivial)))
            (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)))
        (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    refine SubstSrcOK.caseOpt_fsPure henv1 (P₀ := P1) (Qe₀ := fun _ _ => True) hHonest
      (fun ρ1 hp1 _ => (auxVar_fsFst _ _).trans (hAux _ hp1.1))
      ?_ ?_
    · refine SubstSrcOK.ite_noOp_fs henv1 _
        (by dsimp only [orE, noOpExpr, Expr.v0]; rw [noOpExpr_validGuessBucketParPaperE Δbucket tL par rfl]; rfl)
        (fun ρ1 _ _ => by
          refine ⟨⟨⟨hqep1Fit, trivial⟩, exprFitsW_validGuessBucketParPaperE hw64 par htLFit (.fst (.snd .v0))
              (evalEnvMap (fsLiftEnv tup0T envMap) ρ1) trivial⟩,
            ⟨trivial, trivial, htHFit⟩⟩)
        (ret_noOp_fs henv1 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ1 hp1 _ => by
            rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, _⟩
            rw [env_eval_fsFst]
            exact ⟨⟨hp1.1.1.2.2.1.mono (Nat.le_succ _) (Nat.le_succ _),
              hp1.1.1.2.2.2.1, hp1.1.1.2.2.2.2⟩, fun _ _ _ hs => by cases hs⟩))
        (ret_noOp_fs henv1 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ1 hp1 _ => by
            rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, _⟩
            rw [env_eval_fsFst]
            exact ⟨⟨hp1.1.1.2.2.1.mono (Nat.le_succ _) (Nat.le_succ _),
              hp1.1.1.2.2.2.1, hp1.1.1.2.2.2.2⟩, fun _ _ _ hs => by cases hs⟩))
    · let entSubT : Ty (prngSigAt ℓ Pt) :=
        .prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt .nat))
      have henv2 := isWireOnly_liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) entSubT) henv1
      let P2c : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (entSubT :: tup0T :: Γ)) → Prop :=
        fun ρM =>
          ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (entSubT :: tup0T :: Γ)) = (idOf .A, idOf .B) ∧
          MbBucketPrefix ℓ w Pt tblCap sesCap
            ((envHd (envTl ρM)).1.1, (envHd (envTl ρM)).1.2.1, (envHd (envTl ρM)).1.2.2.1) ∧
          MbBucketBookOK ℓ cntCap Pt (envHd (envTl ρM)).1.2.2.2.1
      have hCkaRecvC : SOKw Ans Wd P2c
          (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
              (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1)))))))
          (fun _ _ => True) 3200000 :=
        (fsOp CKAOp.ckaReceive (P' := P2c) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (Qop := fun _ _ => True)
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
            (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1)))) rfl
            (fun _ _ _ => trivial))
          (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
          hOps.ckaReceive).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
      have hRsvC : SOKw Ans Wd P2c (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr MP (.caseOpt (.snd (.snd .v0))
                (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitReceiver (.fst (.snd .v0))))
                (.inr .v0))))
          (fun _ (rsv : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
            ∀ x, rsv = .inl x →
              x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0) 0 := by
        let P2cs : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.nat :: entSubT :: tup0T :: Γ)) → Prop :=
          fun ρM' => P2c (envTl ρM') ∧ True
        rw [cpa_caseOpt, cpa_inl]
        exact SessOK.conseq
          (liftReE_caseOpt (Bbody := 0) (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2c) (Q' := fun _ _ => True)
              (.snd (.snd .v0)) rfl (fun _ _ _ => trivial))
            (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
            (SessOK.conseq (liftReE_inl (b := .nat) (fsOp CKAOp.fsInitReceiver (P' := P2c)
                  (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
                  (Qop := fun _ rs => shiftedRsInitPost rs)
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                    (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
                  (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
                  hOps.fsInitReceiver))
              (fun _ h => h.1)
              (fun _ _ _ ⟨_, ⟨_, _, hrs⟩, hy⟩ x hx => by
                rw [hy] at hx; injection hx with hEq; subst hEq
                exact ⟨by rw [hrs.1]; norm_num, (fun _ hm => by rw [hrs.2] at hm; nomatch hm),
                  (by rw [hrs.2]; rfl)⟩)
              (Nat.zero_add _).le)
            (SessOK.conseq (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2cs)
                (Q' := fun _ (rsv : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
                  ∀ x, rsv = .inl x →
                    x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
                (.inr (t := .base CKASort.rs) .v0) rfl
                (fun ρM' _ _ _ hx => by rcases ρM' with _ | ⟨_, _⟩; cases hx))
              (fun _ h => h) (fun _ _ _ h => h) le_rfl))
          (fun _ h => h) (fun _ _ _ h => h) le_rfl
      exact SubstSrcOK.conseq
        (SubstSrcOK.ret_fsPure henv2 (rExpr := exprWk1 (.snd (.var .zero))) rfl (liftReE_pair
            (liftReE_some (liftReE_some (liftReE_pair (liftReE_fst hCkaRecvC) (liftReE_pair
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst .v0) rfl
                    (fun _ _ _ => trivial))
                  hRsvC))))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2c)
              (Q' := fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
                MbBucketPrefix ℓ w Pt (tblCap + 1) (sesCap + 1) (h0.1, h0.2.1, h0.2.2.1) ∧
                MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1)
              (.fst .v1) rfl
              (fun ρM hpM _ => by
                rcases ρM with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩
                exact ⟨hpM.2.1.mono (Nat.le_succ _) (Nat.le_succ _), hpM.2.2⟩)))
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨ent, _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩⟩
            refine ⟨(auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)), ?_⟩
            erw [env_eval_fs1, env_eval_fsFst]
            exact ⟨hp2.1.2.2.1, hp2.1.2.2.2.1⟩)
          (fun ρ2 _ hp2 _ ⟨⟨_, ⟨_, ⟨_, _, hrsv⟩, rfl⟩, hy1⟩, hh0⟩ => by
            rcases ρ2 with _ | ⟨ent, _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩⟩
            refine ⟨⟨hh0.1, hh0.2, hp2.1.2.2.2.2⟩, fun γ' σ' rs hs => ?_⟩
            rw [hy1] at hs
            injection hs with hs'
            injection hs' with hpEq
            subst hpEq
            exact hrsv))
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨⟨hP, hB, hR⟩, hrs⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hrs⟩) (by omega)

/-- `SubstSrcOK` for `fsMultiDFBucketPaperStartRecvC` (`gMain = false` branch of
`fsMultiDFBucketPaperModeStartRecvC`). -/
theorem fsMultiDFBucketPaperStartRecvC_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 L Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hL1Fit : Fits w (L + 1)) (hqep1Fit : Fits w (qep + 1)) (htHFit : Fits w (healEpoch tL))
    (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (hSIdxFit : Fits w ((L - 1) * (qep + 1) + L)) {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {tblCap sesCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hγNo : noOpExpr γE = true) (hσNo : noOpExpr σE = true)
    (htnNo : noOpExpr tnE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP γE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP σE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tnE) ρM ∧
      MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u
        ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P
      (fsMultiDFBucketPaperStartRecvC L Δbucket qep tL par hE ctxE pE tE γE σE tnE)
      (fun _ yr =>
        MbBucketStepInv ℓ w Pt RInv (tblCap + 1) (sesCap + 1) cntCap u yr.1.2 yr.2 ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) →
          ∀ x, rs = .inl x →
            x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
      (L * 20000000 + 30000000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  let tup0T : Ty (prngSigAt ℓ Pt) :=
    .prod (mbHsTyAt ℓ Pt)
      (.prod .nat (.prod (.base CKASort.γ) (.prod (.base CKASort.sig) (.prod (.base CKASort.t) .bool))))
  let entT : Ty (prngSigAt ℓ Pt) :=
    fsMultiDFCacheEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  have hCore : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P
      (fsMultiDFBucketPaperStartRecvC L Δbucket qep tL par hE ctxE pE tE γE σE tnE)
      (fun _ yr =>
        (MbBucketPrefix ℓ w Pt (tblCap + 1) (sesCap + 1) (yr.1.2.1, yr.1.2.2.1, yr.1.2.2.2.1) ∧
          MbBucketBookOK ℓ cntCap Pt yr.1.2.2.2.2.1 ∧
          RInv u yr.2) ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) →
          ∀ x, rs = .inl x →
            x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
      (0 + (3250000 + max (max (max 0 (max (3200000 + (3200000 + 6350000) + (3200000 + 6350000))
              (((0 + 0 + 3200000) + (L * 3250000 + 6)) +
                (3200000 + (3200000 + 6350000) + (3200000 + 2 * L * 3250000) + (3200000 + 2 * L * 3250000)))))
          0)
        3200000)) := by
    dsimp only [fsMultiDFBucketPaperStartRecvC]
    refine bind_fs (idOf := idOf) (B0 := B0) envMap tup0T
      (fun _ tup => MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u tup.1.1 tup.2)
      (ret_noOp_fs hwEnv hrWire (.pair hE (.pair tE (.pair γE (.pair σE (.pair tnE (postLeakDFBucketE tL ctxE))))))
        (by simp only [noOpExpr, hhNo, htNo, hγNo, hσNo, htnNo, noOpExpr_postLeakDFBucketE tL hctxNo, Bool.and_self])
        (fun ρ hp hρ => by
          obtain ⟨f1, f2, _, f4, f5, f6, f7, _⟩ := hPre ρ hp hρ
          exact ⟨f1, f4, f5, f6, f7, exprFitsW_postLeakDFBucketE (fun x hx => (htLFit x hx).1) ctxE _ f2⟩)
        (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2))
      ?_
    have henv1 := hw_fsFst tup0T hwEnv
    let P1 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) → Prop :=
      fun ρM => ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) = (idOf .A, idOf .B)
    let P1s : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (entT :: tup0T :: Γ)) → Prop :=
      fun ρM' => P1 (envTl ρM') ∧ True
    have hHonest : SOKw Ans Wd P1 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (.caseOpt (.tget (fsMultiDFBucketHsCache (.fst .v0)) (.fst (.snd .v0))) .none
              (.ite (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.eqT
                  (.pair (.fst .v0) (.fst (.snd (.snd (.snd (.snd .v1)))))))
                (.some (.snd .v0)) .none))))
        (fun _ _ => True) 3250000 := by
      rw [cpa_caseOpt, cpa_ite]
      exact SessOK.conseq
        (liftReE_caseOpt (Bbody := 3250000) (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1) (Q' := fun _ _ => True)
            (.tget (fsMultiDFBucketHsCache (.fst .v0)) (.fst (.snd .v0))) rfl (fun _ _ _ => trivial))
          (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
          (SessOK.conseq (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1) (Q' := fun _ _ => True)
              .none rfl (fun _ _ _ => trivial))
            (fun _ h => h.1) (fun _ _ _ _ => trivial) (Nat.zero_le 3250000))
          (SessOK.conseq (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (Bbody := 0) (fsOp CKAOp.eqT
                (P' := P1s)
                (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
                (Qop := fun _ _ => True)
                (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                  (.pair (.fst .v0) (.fst (.snd (.snd (.snd (.snd .v1)))))) rfl
                  (fun _ _ _ => trivial))
                (fun ρM' _ hpM' _ => by
                  simp only [envHd_cons, envTl_cons]; rw [get_auxVar_cons]; exact hpM'.1)
                hOps.eqT)
              (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1s) (Q' := fun _ _ => True)
                (.some (.snd .v0)) rfl (fun _ _ _ => trivial))
              (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1s) (Q' := fun _ _ => True)
                .none rfl (fun _ _ _ => trivial)))
            (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)))
        (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    refine SubstSrcOK.caseOpt_fsPure henv1 (P₀ := P1) (Qe₀ := fun _ _ => True) hHonest
      (fun ρ1 hp1 _ => (auxVar_fsFst _ _).trans (hAux _ hp1.1))
      ?_ ?_
    · -- `honest = none`
      refine SubstSrcOK.ite_noOp_fs henv1 _
        (by dsimp only [orE, noOpExpr, Expr.v0]; rw [noOpExpr_validGuessBucketParPaperE Δbucket tL par rfl]; rfl)
        (fun ρ1 _ _ =>
          ⟨⟨hqep1Fit, trivial⟩, exprFitsW_validGuessBucketParPaperE hw64 par htLFit (.fst (.snd .v0))
              (evalEnvMap (fsLiftEnv tup0T envMap) ρ1) trivial⟩)
        ?_
        (ret_noOp_fs henv1 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ1 hp1 _ => by
            rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, _⟩
            rw [env_eval_fsFst]
            exact ⟨⟨hp1.1.1.2.2.1.mono (Nat.le_succ _) (Nat.le_succ _),
              hp1.1.1.2.2.2.1, hp1.1.1.2.2.2.2⟩, fun _ _ _ hs => by cases hs⟩))
      refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, trivial, htHFit⟩)
        (ret_noOp_fs henv1 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ1 hp1 _ => by
            rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, _⟩
            rw [env_eval_fsFst]
            exact ⟨⟨hp1.1.1.1.2.2.1.mono (Nat.le_succ _) (Nat.le_succ _),
              hp1.1.1.1.2.2.2.1, hp1.1.1.1.2.2.2.2⟩, fun _ _ _ hs => by cases hs⟩))
        ?_
      refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => trivial) ?_ ?_
      · -- `pl0 = true`: local `ckaReceive`, `prngUp`, `fsInitReceiver`
        let P1p : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) → Prop :=
          fun ρM =>
            ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) = (idOf .A, idOf .B) ∧
            MbBucketPrefix ℓ w Pt tblCap sesCap ((envHd ρM).1.1, (envHd ρM).1.2.1, (envHd ρM).1.2.2.1) ∧
            MbBucketBookOK ℓ cntCap Pt (envHd ρM).1.2.2.2.1
        have hCkaRecvP : SOKw Ans Wd P1p
            (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
                (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                  (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0)))))))))
            (fun _ _ => True) 3200000 :=
          (fsOp CKAOp.ckaReceive (P' := P1p) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
            (Qop := fun _ _ => True)
            (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
              (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0)))))) rfl
              (fun _ _ _ => trivial))
            (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
            hOps.ckaReceive).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        have hPrngArgP : SOKw Ans Wd P1p
            (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
                (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                    (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0)))))))))))
            (fun _ _ => True) 3200000 := by
          rw [cpa_pair, cpa_snd]
          exact SessOK.conseq
            (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                (.fst (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial))
              (liftReE_snd hCkaRecvP))
            (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        have hPrngUpP : SOKw Ans Wd P1p
            (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
                (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v0))))
                    (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                      (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0))))))))))))
            (fun _ _ => True) (3200000 + 6350000) :=
          SessOK.conseq
            (fsOp CKAOp.prngUp (P' := P1p) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
              (Qop := fun _ _ => True)
              hPrngArgP
              (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
              hOps.prngUp)
            (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
        have hRsInitP : SOKw Ans Wd P1p
            (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
                (.inl (u := .nat) (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitReceiver
                    (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v0))))
                        (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v0)))
                            (.fst (.snd (.snd (.snd (.snd .v0)))))))))))))))
            (fun _ (rsv : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
              ∀ x, rsv = .inl x →
                x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
            (3200000 + 6350000) := by
          rw [cpa_inl]
          exact SessOK.conseq
            (liftReE_inl (b := .nat) (fsOp CKAOp.fsInitReceiver (P' := P1p) (Qa := fun _ _ => True)
                (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
                (Qop := fun _ rs => shiftedRsInitPost rs)
                (by
                  rw [cpa_snd]
                  exact (liftReE_snd hPrngUpP).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
                (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
                hOps.fsInitReceiver))
            (fun _ h => h)
            (fun _ _ _ ⟨_, ⟨_, _, hrs⟩, hy⟩ x hx => by
              rw [hy] at hx; injection hx with hEq; subst hEq
              exact ⟨by rw [hrs.1]; norm_num, (fun _ hm => by rw [hrs.2] at hm; nomatch hm), (by rw [hrs.2]; rfl)⟩)
            (by omega)
        exact SubstSrcOK.conseq
          (SubstSrcOK.ret_fsPure henv1 rfl (liftReE_pair (liftReE_some (liftReE_some
                (liftReE_pair (liftReE_fst hCkaRecvP) (liftReE_pair (liftReE_fst hPrngUpP) hRsInitP))))
              (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1p)
                (Q' := fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
                  MbBucketPrefix ℓ w Pt (tblCap + 1) (sesCap + 1) (h0.1, h0.2.1, h0.2.2.1) ∧
                  MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1)
                (.fst .v0) rfl
                (fun ρM hpM _ => by
                  rcases ρM with _ | ⟨⟨h0, _⟩, _⟩
                  exact ⟨hpM.2.1.mono (Nat.le_succ _) (Nat.le_succ _), hpM.2.2⟩)))
            (fun ρ1 hp1 _ => by
              rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩
              refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1.1), ?_⟩
              erw [env_eval_fsFst]
              exact ⟨hp1.1.1.1.1.2.2.1, hp1.1.1.1.1.2.2.2.1⟩)
            (fun ρ1 _ hp1 _ ⟨⟨_, ⟨_, ⟨_, _, hrs⟩, rfl⟩, hy1⟩, hh0⟩ => by
              rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, _⟩
              refine ⟨⟨hh0.1, hh0.2, hp1.1.1.1.1.2.2.2.2⟩, fun γ' σ' rs hs => ?_⟩
              rw [hy1] at hs
              injection hs with hs'
              injection hs' with hpEq
              subst hpEq
              exact hrs))
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      · -- `pl0 = false`: `lookupMultiDFBucketFC` + `regSessMultiDFBucketE`
        let P1k : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) → Prop :=
          fun ρM =>
            ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) = (idOf .A, idOf .B) ∧
            MbBucketPrefix ℓ w Pt tblCap sesCap ((envHd ρM).1.1, (envHd ρM).1.2.1, (envHd ρM).1.2.2.1) ∧
            MbBucketBookOK ℓ cntCap Pt (envHd ρM).1.2.2.2.1
        have hCkaRecv1 : SOKw Ans Wd P1k
            (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
                (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                  (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0)))))))))
            (fun _ _ => True) 3200000 :=
          (fsOp CKAOp.ckaReceive (P' := P1k) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
            (Qop := fun _ _ => True)
            (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
              (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0)))))) rfl
              (fun _ _ _ => trivial))
            (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
            hOps.ckaReceive).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        refine bind_fs (idOf := idOf) (B0 := B0) (fsLiftEnv tup0T envMap) (.prod (.base CKASort.k) (mbHsTyAt ℓ Pt))
          (fun _ kv => MbBucketStepInv ℓ w Pt RInv (tblCap + 1) sesCap cntCap u kv.1.2 kv.2)
          (lookupMultiDFBucketFC_substSrcOK (P₀ := P1k) hw64 hOps hWs hLFit hTbl1Fit
            (fsLiftEnv tup0T envMap) (.snd (.var .zero))
            (.fst .v0) (.fst (.snd .v0))
            (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
              (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0))))))))
            henv1 rfl
            (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1.1))
            (fun ρ1 hp1 _ => by
              rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩
              refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1.1), ?_⟩
              erw [env_eval_fsFst]
              exact ⟨hp1.1.1.1.1.2.2.1, hp1.1.1.1.1.2.2.2.1⟩)
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1k) (.fst .v0) rfl
              (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨h0, _⟩, _⟩; exact hpM.2))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1k) (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
            (by
              rw [cpa_snd]
              exact SessOK.conseq (liftReE_snd hCkaRecv1) (fun _ h => h) (fun _ _ _ _ => trivial)
                le_rfl)
            (fun ρ1 hp1 _ => by
              rcases ρ1 with _ | ⟨⟨_, r0⟩, _⟩
              exact hp1.1.1.1.1.2.2.2.2))
          ?_
        have henv2 := hw_fsFst (.prod (.base CKASort.k) (mbHsTyAt ℓ Pt)) henv1
        let P2k : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
            (.prod (.base CKASort.k) (mbHsTyAt ℓ Pt) :: tup0T :: Γ)) → Prop :=
          fun ρM =>
            ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
              (.prod (.base CKASort.k) (mbHsTyAt ℓ Pt) :: tup0T :: Γ)) = (idOf .A, idOf .B) ∧
            MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap ((envHd ρM).2.1, (envHd ρM).2.2.1, (envHd ρM).2.2.2.1) ∧
            MbBucketBookOK ℓ cntCap Pt (envHd ρM).2.2.2.2.1 ∧
            (envHd (envTl ρM)).2.1 ≤ qep + 1
        have hCkaRecv2 : SOKw Ans Wd P2k
            (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
                (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                  (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd .v1)))))))))
            (fun _ _ => True) 3200000 :=
          (fsOp CKAOp.ckaReceive (P' := P2k) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
            (Qop := fun _ _ => True)
            (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
              (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd .v1)))))) rfl
              (fun _ _ _ => trivial))
            (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
            hOps.ckaReceive).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        have hPrngArg2 : SOKw Ans Wd P2k
            (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
                (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                    (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd .v1)))))))))))
            (fun _ _ => True) 3200000 := by
          rw [cpa_pair, cpa_snd]
          exact SessOK.conseq
            (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                (.fst (.snd (.snd (.snd .v1)))) rfl (fun _ _ _ => trivial))
              (liftReE_snd hCkaRecv2))
            (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        have hPrngUp2 : SOKw Ans Wd P2k
            (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
                (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1))))
                    (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v1)))
                        (.fst (.snd (.snd (.snd (.snd .v1))))))))))))
            (fun _ _ => True) (3200000 + 6350000) :=
          SessOK.conseq
            (fsOp CKAOp.prngUp (P' := P2k) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
              (Qop := fun _ _ => True)
              hPrngArg2
              (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
              hOps.prngUp)
            (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
        have hReg2 := regSessMultiDFBucketE_sessOK (tCap := qep + 1) hOps hL1Fit htHFit hSIdxFit
          (P := P2k) (.snd .v0) (.fst (.snd .v1))
          (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
            (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd .v1))))))))
          (fun _ hpM => hpM.1)
          (pureAuto0 (idOf := idOf) (B0 := B0) (.snd .v0) rfl
            (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, h1⟩, _⟩; exact ⟨hpM.2.1, hpM.2.2.1⟩))
          (pureAuto0 (idOf := idOf) (B0 := B0) (.fst (.snd .v1)) rfl
            (fun ρM hpM _ => by rcases ρM with _ | ⟨_, _ | ⟨⟨_, t0, _⟩, _⟩⟩; exact hpM.2.2.2))
          (by
            rw [cpa_snd]
            exact SessOK.conseq (liftReE_snd hCkaRecv2) (fun _ h => h) (fun _ _ _ _ => trivial)
              le_rfl)
        exact SubstSrcOK.conseq
          (SubstSrcOK.ret_fsPure henv2 rfl (liftReE_pair (liftReE_some (liftReE_some
                (liftReE_pair (liftReE_fst hCkaRecv2) (liftReE_pair (liftReE_fst hPrngUp2)
                    (liftReE_inr (a := fsRecvStT (ℓ := ℓ) (Pt := Pt)) (liftReE_fst hReg2))))))
              (liftReE_snd hReg2))
            (fun ρ2 hp2 _ => by
              rcases ρ2 with _ | ⟨⟨⟨_, h1⟩, r1⟩, _ | ⟨⟨⟨h0, t0, rest⟩, r0⟩, ρ⟩⟩
              have ht0Le : t0 ≤ qep + 1 := by
                have h1' : (!decide (qep + 1 < t0)) = true := ((Bool.and_eq_true _ _).mp hp2.1.1.1.2).1
                simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1'
                exact Nat.le_of_not_lt h1'
              refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1.1.1.1)), ?_⟩
              erw [env_eval_fsFst, env_eval_fsFst]
              exact ⟨hp2.2.2.1, hp2.2.2.2.1, ht0Le⟩)
            (fun ρ2 _ hp2 _ ⟨⟨_, ⟨_, ⟨_, _, ⟨_, _, hInr⟩⟩, rfl⟩, hy1⟩, ⟨_, ⟨_, hh2⟩, hy2⟩⟩ => by
              rcases ρ2 with _ | ⟨⟨⟨_, h1⟩, r1⟩, _⟩
              rw [hy2]
              refine ⟨⟨hh2.1, hh2.2, hp2.2.2.2.2⟩, fun _ _ _ hs x hx => ?_⟩
              rw [hy1] at hs
              injection hs with hs'
              injection hs' with hpEq
              subst hpEq
              dsimp only at hInr
              rw [hInr] at hx; cases hx))
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
    · -- `honest = some (σc, kVal, optIdx)`
      let entSubT : Ty (prngSigAt ℓ Pt) := .prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt .nat))
      have henv2 := isWireOnly_liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) entSubT) henv1
      let P2c : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (entSubT :: tup0T :: Γ)) → Prop :=
        fun ρM =>
          ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (entSubT :: tup0T :: Γ)) = (idOf .A, idOf .B) ∧
          MbBucketPrefix ℓ w Pt tblCap sesCap
            ((envHd (envTl ρM)).1.1, (envHd (envTl ρM)).1.2.1, (envHd (envTl ρM)).1.2.2.1) ∧
          MbBucketBookOK ℓ cntCap Pt (envHd (envTl ρM)).1.2.2.2.1
      have hCkaRecvC : SOKw Ans Wd P2c
          (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
              (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd .v1)))))))))
          (fun _ _ => True) 3200000 :=
        (fsOp CKAOp.ckaReceive (P' := P2c) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (Qop := fun _ _ => True)
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
            (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd .v1)))))) rfl
            (fun _ _ _ => trivial))
          (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
          hOps.ckaReceive).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
      have hRsvC : SOKw Ans Wd P2c (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr MP (.caseOpt (.snd (.snd .v0))
                (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitReceiver (.fst (.snd .v0))))
                (.inr .v0))))
          (fun _ (rsv : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
            ∀ x, rsv = .inl x →
              x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0) 0 := by
        let P2cs : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.nat :: entSubT :: tup0T :: Γ)) → Prop :=
          fun ρM' => P2c (envTl ρM') ∧ True
        rw [cpa_caseOpt, cpa_inl]
        exact SessOK.conseq
          (liftReE_caseOpt (Bbody := 0) (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2c) (Q' := fun _ _ => True)
              (.snd (.snd .v0)) rfl (fun _ _ _ => trivial))
            (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
            (SessOK.conseq (liftReE_inl (b := .nat) (fsOp CKAOp.fsInitReceiver (P' := P2c)
                  (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
                  (Qop := fun _ rs => shiftedRsInitPost rs)
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                    (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
                  (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
                  hOps.fsInitReceiver))
              (fun _ h => h.1)
              (fun _ _ _ ⟨_, ⟨_, _, hrs⟩, hy⟩ x hx => by
                rw [hy] at hx; injection hx with hEq; subst hEq
                exact ⟨by rw [hrs.1]; norm_num, (fun _ hm => by rw [hrs.2] at hm; nomatch hm),
                  (by rw [hrs.2]; rfl)⟩)
              (Nat.zero_add _).le)
            (SessOK.conseq (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2cs)
                (Q' := fun _ (rsv : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
                  ∀ x, rsv = .inl x →
                    x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
                (.inr (t := .base CKASort.rs) .v0) rfl
                (fun ρM' _ _ _ hx => by rcases ρM' with _ | ⟨_, _⟩; cases hx))
              (fun _ h => h) (fun _ _ _ h => h) le_rfl))
          (fun _ h => h) (fun _ _ _ h => h) le_rfl
      exact SubstSrcOK.conseq
        (SubstSrcOK.ret_fsPure henv2 (rExpr := exprWk1 (.snd (.var .zero))) rfl (liftReE_pair
            (liftReE_some (liftReE_some (liftReE_pair (liftReE_fst hCkaRecvC) (liftReE_pair
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst .v0) rfl
                    (fun _ _ _ => trivial))
                  hRsvC))))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2c)
              (Q' := fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt))) =>
                MbBucketPrefix ℓ w Pt (tblCap + 1) (sesCap + 1) (h0.1, h0.2.1, h0.2.2.1) ∧
                MbBucketBookOK ℓ cntCap Pt h0.2.2.2.1)
              (.fst .v1) rfl
              (fun ρM hpM _ => by
                rcases ρM with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩
                exact ⟨hpM.2.1.mono (Nat.le_succ _) (Nat.le_succ _), hpM.2.2⟩)))
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨ent, _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩⟩
            refine ⟨(auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)), ?_⟩
            erw [env_eval_fs1, env_eval_fsFst]
            exact ⟨hp2.1.2.2.1, hp2.1.2.2.2.1⟩)
          (fun ρ2 _ hp2 _ ⟨⟨_, ⟨_, ⟨_, _, hrsv⟩, rfl⟩, hy1⟩, hh0⟩ => by
            rcases ρ2 with _ | ⟨ent, _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩⟩
            refine ⟨⟨hh0.1, hh0.2, hp2.1.2.2.2.2⟩, fun γ' σ' rs hs => ?_⟩
            rw [hy1] at hs
            injection hs with hs'
            injection hs' with hpEq
            subst hpEq
            exact hrsv))
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨⟨hP, hB, hR⟩, hrs⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hrs⟩) (startRecvBucket_work_le L)

/-- Mode-parameterized `SubstSrcOK` for `fsMultiDFBucketPaperModeStartRecvC` (`gMain = true/false`,
`L * 20000000 + 30000000` work). -/
theorem fsMultiDFBucketPaperModeStartRecvC_substSrcOK
    {stage la gMain : Bool} {sIdx qep' qR B0 L Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hL1Fit : Fits w (L + 1)) (hqep1Fit : Fits w (qep + 1)) (htHFit : Fits w (healEpoch tL))
    (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (hSIdxFit : Fits w ((L - 1) * (qep + 1) + L)) {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {tblCap sesCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mbHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hγNo : noOpExpr γE = true) (hσNo : noOpExpr σE = true)
    (htnNo : noOpExpr tnE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP γE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP σE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tnE) ρM ∧
      MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u
        ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P
      (fsMultiDFBucketPaperModeStartRecvC L Δbucket qep gMain tL par hE ctxE pE tE γE σE tnE)
      (fun _ yr =>
        MbBucketStepInv ℓ w Pt RInv (tblCap + 1) (sesCap + 1) cntCap u yr.1.2 yr.2 ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) →
          ∀ x, rs = .inl x →
            x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
      (L * 20000000 + 30000000) := by
  dsimp only [fsMultiDFBucketPaperModeStartRecvC]
  cases gMain
  · exact fsMultiDFBucketPaperStartRecvC_substSrcOK hw64 hOps hWs hL1Fit hqep1Fit htHFit htLFit
      hSIdxFit hTbl1Fit envMap rExpr hE ctxE pE tE γE σE tnE hwEnv hrWire hhNo hctxNo hpNo htNo
      hγNo hσNo htnNo hAux hPre
  · exact fsMultiDFBucketPaperMainStartRecvC_substSrcOK hw64 hOps hqep1Fit htHFit htLFit
      envMap rExpr hE ctxE pE tE γE σE tnE hwEnv hrWire hhNo hctxNo hpNo htNo hγNo hσNo htnNo
      hAux hPre

/-- `SubstSrcOK` for `initFSMultiDFBucketPaperEStateC L Δbucket qep tL par (.bool false)`:
establishes initial `GsOK` (`used = 0`, `FsVpInv 0 0 0`) and
`MbBucketStepInv ℓ w Pt RInv 1 1 0 0` in `L * 70000000 + 40000000` work. -/
theorem initFSMultiDFBucketPaperEStateC_substSrcOK
    {n q : ℕ} {stage la : Bool} {sIdx qep' qR B0 L Δbucket qep epCap idxCap maxAccCap : ℕ}
    {tL : Option ℕ} {par : Bool} {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (hL1Fit : Fits w (L + 1)) (hqep1Fit : Fits w (qep + 1)) (htHFit : Fits w (healEpoch tL))
    (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (hSIdxFit : Fits w ((L - 1) * (qep + 1) + L)) {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (aFig8Ops) Δ u)
    (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hR0 : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv 0 (rExpr.eval ρ)) : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (initFSMultiDFBucketPaperEStateC L Δbucket qep tL par (.bool false))
      (fun _ yr =>
        ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mbEsTyAt ℓ Pt)) yr.1 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
          (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) yr.1.1 ∧
        MbBucketStepInv ℓ w Pt RInv 1 1 0 0 yr.1.2.1 yr.2)
      (L * 70000000 + 40000000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have h0Fit : Fits w 0 := fits_of_lt64 hw64 (by norm_num)
  have h1Fit : Fits w 1 := fits_of_lt64 hw64 (by norm_num)
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  have hCore : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (initFSMultiDFBucketPaperEStateC L Δbucket qep tL par (.bool false))
      (fun _ yr =>
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
          (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) yr.1.1 ∧
        MbBucketPrefix ℓ w Pt 1 1 (yr.1.2.1.1, yr.1.2.1.2.1, yr.1.2.1.2.2.1) ∧
        MbBucketBookOK ℓ 0 Pt yr.1.2.1.2.2.2.1 ∧
        RInv 0 yr.2)
      (0 + (6 + (6 + (((0 + 0 + 3100000 + 0 + 0) + (L * 3250000 + 16000000)) +
        (2 * (6300000 + 2 * (4 * L * 3250000)) + 4 * L * 3250000))))) := by
    dsimp only [initFSMultiDFBucketPaperEStateC]
    refine bind_fs (idOf := idOf) (B0 := B0) envMap .bool (fun ρ b => b.2 = rExpr.eval ρ)
      (ret_noOp_fs hwEnv hrWire (.bool false) rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl))
      ?_
    have henv1 := hw_fsFst .bool hwEnv
    refine bind_fs (idOf := idOf) (B0 := B0) (fsLiftEnv .bool envMap) (.base CKASort.kr)
      (fun ρ1 kv => kv.2 = (envHd ρ1).2)
      (sampleBv256_fs hw64 hWs .bool envMap .kr (Or.inl rfl) rfl)
      ?_
    have henv2 := hw_fsFst (.base CKASort.kr) henv1
    refine bind_fs (idOf := idOf) (B0 := B0)
      (fsLiftEnv (.base CKASort.kr) (fsLiftEnv .bool envMap)) (.base CKASort.kc)
      (fun ρ2 kv => kv.2 = (envHd ρ2).2)
      (sampleBv256_fs hw64 hWs (.base CKASort.kr) (fsLiftEnv .bool envMap) .kc (Or.inr (Or.inl rfl)) rfl)
      ?_
    have henv3 := hw_fsFst (.base CKASort.kc) henv2
    let P3 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (.base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)) → Prop :=
      fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (.base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)) = (idOf .A, idOf .B)
    let rtOutT : Ty (prngSigAt ℓ Pt) :=
      .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) (mbHsTyAt ℓ Pt)
    refine bind_fs (idOf := idOf) (B0 := B0)
      (fsLiftEnv (.base CKASort.kc) (fsLiftEnv (.base CKASort.kr) (fsLiftEnv .bool envMap))) rtOutT
      (fun _ rv => MbBucketStepInv ℓ w Pt RInv 1 0 0 0 rv.1.2 rv.2)
      ((rootFSMultiDFBucketPaperC_substSrcOK (P₀ := P3) hw64 hPt hOps hWs hWqPt hLFit hqep1Fit htHFit htLFit h1Fit
        (fsLiftEnv (.base CKASort.kc) (fsLiftEnv (.base CKASort.kr) (fsLiftEnv .bool envMap)))
        (.snd (.var .zero))
        fsMultiDFBucketHsEmptyE (.nat 0) (.bool false)
        (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.lamI .unit)
        (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngInit .v1)
        henv3 rfl
        (fun ρ3 hp3 => (auxVar_fsFst _ _).trans
          ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))))
        (fun ρ3 hp3 _ => (auxVar_fsFst _ _).trans
          ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))))
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P3) fsMultiDFBucketHsEmptyE rfl
          (fun _ _ _ => ⟨MbBucketPrefix.empty ℓ w Pt 0 0, fun _ _ h => by
            dsimp only [fsMultiDFBucketHsEmptyE, fsMultiDFBucketHsMk, compilePureAuxExpr, Expr.eval] at h
            cases h⟩))
        (pureAutoZero (idOf := idOf) (B0 := B0) (P' := P3) h0Fit (.nat 0) rfl (fun _ _ _ => rfl))
        ((fsOp CKAOp.lamI (P' := P3) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (Qop := fun _ _ => True)
          (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P3) (Q' := fun _ _ => True) .unit rfl (fun _ _ _ => trivial))
          (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM)
          hOps.lamI).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)
        ((fsOp CKAOp.prngInit (P' := P3) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (Qop := fun _ _ => True)
          (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P3) (Q' := fun _ _ => True) .v1 rfl (fun _ _ _ => trivial))
          (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM)
          hOps.prngInit).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P3) (Q' := fun _ _ => True)
          (.bool false) rfl (fun _ _ _ => trivial))
        (fun ρ3 hp3 hρ3 => by
          rcases ρ3 with _ | ⟨⟨kc, r2⟩, _ | ⟨⟨kr, r1⟩, _ | ⟨⟨b0, r0⟩, ρ⟩⟩⟩
          have hrEq : r2 = rExpr.eval ρ := hp3.2.trans (hp3.1.2.trans hp3.1.1.2)
          dsimp only [Expr.eval, env_get_zero]
          rw [hrEq]
          exact hR0 ρ hp3.1.1.1 hρ3.2.2.2)).conseq
        (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
      ?_
    have henv4 := hw_fsFst rtOutT henv3
    let P4 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)) → Prop :=
      fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)) = (idOf .A, idOf .B) ∧
        MbBucketPrefix ℓ w Pt 1 0 ((envHd ρM).2.1, (envHd ρM).2.2.1, (envHd ρM).2.2.2.1) ∧
        MbBucketBookOK ℓ 0 Pt (envHd ρM).2.2.2.2.1
    let reg0E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)
        (.prod (.opt .nat) (mbHsTyAt ℓ Pt)) :=
      regSessOptMultiDFBucketE L tL (.snd .v0) (.nat 0) (.snd (.snd (.fst .v0)))
    have hReg4 : SOKw Ans Wd P4 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP reg0E))
        (fun _ (res : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt .nat) (mbHsTyAt ℓ Pt)))) =>
          (∀ sIdx, res.1 = some sIdx → Fits w sIdx) ∧
          MbBucketPrefix ℓ w Pt 1 1 (res.2.1, res.2.2.1, res.2.2.2.1) ∧
          MbBucketBookOK ℓ 0 Pt res.2.2.2.2.1)
        (4 * L * 3250000) :=
      (regSessOptMultiDFBucketE_sessOK (tCap := qep + 1) hOps hL1Fit htHFit hSIdxFit
        (P := P4) (.snd .v0) (.nat 0) (.snd (.snd (.fst .v0)))
        (Qt := fun _ t0 => t0 = 0) (Qs := fun _ _ => True)
        (fun _ hpM => hpM.1)
        (pureAuto0 (idOf := idOf) (B0 := B0) (.snd .v0) rfl
          (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, h1⟩, _⟩; exact hpM.2))
        (pureAutoZero (idOf := idOf) (B0 := B0) h0Fit (.nat 0) rfl (fun _ _ _ => rfl))
        (pureAuto0 (idOf := idOf) (B0 := B0) (.snd (.snd (.fst .v0))) rfl (fun _ _ _ => trivial))
        (fun _ _ _ _ ht0 _ => by omega)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hSsv0 : SOKw Ans Wd P4 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (.caseOpt (.fst reg0E)
              (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitSender (.fst (.snd (.fst .v0)))))
              (.inr .v0))))
        (fun _ (ssv : Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
          ∀ x, ssv = .inl x → x.2 = 0)
        (4 * L * 3250000) := by
      let P4s : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (.nat :: rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)) → Prop :=
        fun ρM' => P4 (envTl ρM') ∧ True
      rw [cpa_caseOpt, cpa_fst, cpa_inl]
      exact SessOK.conseq
        (liftReE_caseOpt (Bbody := 0) (liftReE_fst hReg4) (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
          (SessOK.conseq (liftReE_inl (b := .nat) (fsOp CKAOp.fsInitSender (P' := P4)
                (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
                (Qop := fun _ ss => shiftedSsInitPost ss)
                (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                  (.fst (.snd (.fst .v0))) rfl (fun _ _ _ => trivial))
                (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
                hOps.fsInitSender))
            (fun _ h => h.1)
            (fun _ _ _ ⟨_, ⟨_, _, hss⟩, hy⟩ x hx => by
              rw [hy] at hx; injection hx with hEq; subst hEq; exact hss)
            le_rfl)
          (SessOK.conseq (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P4s)
              (Q' := fun _ (ssv : Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
                ∀ x, ssv = .inl x → x.2 = 0)
              (.inr (t := .base CKASort.ss) .v0) rfl
              (fun ρM' _ _ _ hx => by rcases ρM' with _ | ⟨_, _⟩; cases hx))
            (fun _ h => h) (fun _ _ _ h => h) le_rfl))
        (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
    have hRsv0 : SOKw Ans Wd P4 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (.caseOpt (.fst reg0E)
              (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitReceiver (.fst (.snd (.fst .v0)))))
              (.inr .v0))))
        (fun _ (rsv : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
          ∀ x, rsv = .inl x → x.2.1 = 0 ∧ x.2.2 = [])
        (4 * L * 3250000) := by
      let P4s : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (.nat :: rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)) → Prop :=
        fun ρM' => P4 (envTl ρM') ∧ True
      rw [cpa_caseOpt, cpa_fst, cpa_inl]
      exact SessOK.conseq
        (liftReE_caseOpt (Bbody := 0) (liftReE_fst hReg4) (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
          (SessOK.conseq (liftReE_inl (b := .nat) (fsOp CKAOp.fsInitReceiver (P' := P4)
                (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
                (Qop := fun _ rs => shiftedRsInitPost rs)
                (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                  (.fst (.snd (.fst .v0))) rfl (fun _ _ _ => trivial))
                (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
                hOps.fsInitReceiver))
            (fun _ h => h.1)
            (fun _ _ _ ⟨_, ⟨_, _, hrs⟩, hy⟩ x hx => by
              rw [hy] at hx; injection hx with hEq; subst hEq; exact hrs)
            le_rfl)
          (SessOK.conseq (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P4s)
              (Q' := fun _ (rsv : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
                ∀ x, rsv = .inl x → x.2.1 = 0 ∧ x.2.2 = [])
              (.inr (t := .base CKASort.rs) .v0) rfl
              (fun ρM' _ _ _ hx => by rcases ρM' with _ | ⟨_, _⟩; cases hx))
            (fun _ h => h) (fun _ _ _ h => h) le_rfl))
        (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
    have hPAB : SOKw Ans Wd P4 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (mkPartiesE (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaInitA .v1)
              (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaInitB .v1)
              (.fst (.fst .v0))
              (.caseOpt (.fst reg0E)
                (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitSender (.fst (.snd (.fst .v0)))))
                (.inr .v0))
              (.caseOpt (.fst reg0E)
                (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitReceiver (.fst (.snd (.fst .v0)))))
                (.inr .v0)))))
        (fun _ (pAB : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)) ×
            Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt))) =>
          FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.1 ∧
          FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.2)
        (6300000 + 2 * (4 * L * 3250000)) := by
      have hInitA := (fsOp CKAOp.ckaInitA (P' := P4) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
        (Qop := fun _ _ => True)
        (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) .v1 rfl (fun _ _ _ => trivial))
        (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
        hOps.ckaInitA).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
      have hInitB := (fsOp CKAOp.ckaInitB (P' := P4) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
        (Qop := fun _ _ => True)
        (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) .v1 rfl (fun _ _ _ => trivial))
        (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
        hOps.ckaInitB).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
      have hSig0 : SOKw Ans Wd P4 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr MP (.fst (.fst .v0))))
          (fun _ _ => True) 0 :=
        pureAuto0 (idOf := idOf) (B0 := B0) (.fst (.fst .v0)) rfl (fun _ _ _ => trivial)
      dsimp only [mkPartiesE]
      nth_rw 1 [cpa_letE]
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      let p5T : Ty (prngSigAt ℓ Pt) :=
        .prod (.base CKASort.γ) (.prod (.base CKASort.γ)
          (.prod (.base CKASort.sig) (.prod (.sum (.base CKASort.ss) .nat) (.sum (.base CKASort.rs) .nat))))
      refine SessOK.conseq
        (liftReE_letE (Bb := 0)
          (Qb := fun _ (pAB : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)) ×
              Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt))) =>
            FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.1 ∧
            FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.2)
          (liftReE_pair hInitA (liftReE_pair hInitB (liftReE_pair hSig0 (liftReE_pair hSsv0 hRsv0))))
          ?_)
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
      exact pureAutoZero (idOf := idOf) (B0 := B0)
        (Γ' := p5T :: rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)
        h0Fit _ rfl
        (fun ρ5 hp5 _ => by
          rcases ρ5 with _ | ⟨⟨γA0, γB0, σ0, ssB0, rsA0⟩, ρ4⟩
          obtain ⟨_, _, _, hssB, hrsA⟩ := hp5.2
          dsimp only [envHd_cons] at hssB hrsA
          dsimp only [p5T, vpMk, compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval]
          simp only [Env.get_cons_zero]
          refine ⟨⟨le_rfl, (fun _ h => nomatch h), ?_, (fun e he => ?_), ?_⟩,
            ⟨le_rfl, (fun x hx => by injection hx with hEq; exact (hssB x hEq).le),
              (fun _ _ h => nomatch h), (fun _ _ => rfl), le_rfl⟩⟩
          · intro e rs h
            dsimp only at h
            by_cases he0 : e = 0
            · subst he0
              simp only [↓reduceIte] at h
              injection h with hEq
              obtain ⟨hri, hsk⟩ := hrsA rs hEq
              exact ⟨by rw [hri]; norm_num, fun _ hm => by rw [hsk] at hm; nomatch hm⟩
            · simp only [he0, ↓reduceIte] at h
              cases h
          · dsimp only at he ⊢
            simp only [show e ≠ 0 by omega, ↓reduceIte]
          · dsimp only [List.range, List.range.loop, List.map, List.sum, List.foldr]
            simp only [↓reduceIte]
            cases rsA0 with
            | inl r =>
              have hsk := (hrsA r rfl).2
              dsimp only
              rw [hsk]; exact le_rfl
            | inr _ => exact le_rfl)
    let pABE := mkPartiesE (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaInitA .v1)
      (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaInitB .v1)
      (.fst (.fst .v0))
      (.caseOpt (.fst reg0E) (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitSender (.fst (.snd (.fst .v0)))))
        (.inr .v0))
      (.caseOpt (.fst reg0E)
        (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitReceiver (.fst (.snd (.fst .v0)))))
        (.inr .v0))
    have hGsInit : SOKw Ans Wd P4 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (cGsInitE (vpT := mVpTyAt ℓ Pt) (.fst pABE) (.snd pABE) .v3)))
        (fun _ g => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
          (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) g)
        (2 * (6300000 + 2 * (4 * L * 3250000))) := by
      dsimp only [cGsInitE, cGsMk]
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      rw [cpa_fst, cpa_snd]
      refine SessOK.conseq
        (liftReE_pair (B₂ := 0)
          (Qb := fun ρM rest =>
            rest = (envHd (envTl (envTl (envTl ρM))),
              false, ((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ)), (none : Option ℕ),
              ([] : List ((mapTy (fSortCKA ℓ Pt) cRecTy).denote)),
              ([] : List (Bool × ℕ × ℕ)),
              (fun (_ : ℕ) (_ : ℕ) => false, fun (_ : ℕ) (_ : ℕ) => false),
              (fun (_ : ℕ) => (0 : ℕ), fun (_ : ℕ) => (0 : ℕ)),
              ([] : List ℕ), ([] : List (Bool × ℕ))))
          (liftReE_pair (liftReE_fst hPAB) (liftReE_snd hPAB))
          ?_)
        (fun _ h => h)
        (fun ρM ⟨⟨vA, vB⟩, rest⟩ _ ⟨⟨⟨_, ⟨hvA, _⟩, hg11⟩, ⟨_, ⟨_, hvB⟩, hg12⟩⟩, hRestEq⟩ => by
          dsimp only at hg11 hg12 hRestEq ⊢
          rw [hRestEq, hg11, hg12]
          exact gsOK_init (fSort := fSortCKA ℓ Pt) (vpT := mVpTyAt ℓ Pt)
            (epCap := epCap) (idxCap := idxCap) (maxAccCap := maxAccCap)
            (RecOK := FsRecOK ℓ q n Pt) _ _ _ hvA hvB)
        (by omega)
      exact pureAutoZero (idOf := idOf) (B0 := B0)
        (Γ' := rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)
        (P' := P4) h0Fit _ rfl
        (fun ρM _ _ => by rcases ρM with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; rfl)
    have hInitRet : SOKw Ans Wd P4 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (esMk (vpT := mVpTyAt ℓ Pt) (hsT := mbHsTyAt ℓ Pt)
              (cGsInitE (vpT := mVpTyAt ℓ Pt) (.fst pABE) (.snd pABE) .v3)
              (.snd reg0E)
              (.bool false))))
        (fun _ (es : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mbEsTyAt ℓ Pt))) =>
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
            (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) es.1 ∧
          MbBucketPrefix ℓ w Pt 1 1 (es.2.1.1, es.2.1.2.1, es.2.1.2.2.1) ∧
          MbBucketBookOK ℓ 0 Pt es.2.1.2.2.2.1)
        (2 * (6300000 + 2 * (4 * L * 3250000)) + 4 * L * 3250000) := by
      dsimp only [esMk]
      nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]
      rw [cpa_snd]
      refine SessOK.conseq
        (liftReE_pair hGsInit (liftReE_pair (B₂ := 0) (Qb := fun _ _ => True) (liftReE_snd hReg4) ?_))
        (fun _ h => h)
        (fun _ _ _ ⟨hGs, ⟨_, ⟨_, hh2⟩, hy21⟩, _⟩ => by rw [hy21]; exact ⟨hGs, hh2.1, hh2.2⟩)
        (by omega)
      exact pureAuto0 (idOf := idOf) (B0 := B0)
        (Γ' := rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)
        (P' := P4) (Q' := fun _ _ => True) (.bool false) rfl (fun _ _ _ => trivial)
    exact SubstSrcOK.conseq
      (SubstSrcOK.ret_fsPure henv4 rfl hInitRet
        (fun ρ4 hp4 _ => by
          rcases ρ4 with _ | ⟨⟨⟨_, h1⟩, r3⟩, _ | ⟨⟨kc, r2⟩, _ | ⟨⟨kr, r1⟩, _ | ⟨⟨b0, r0⟩, ρ⟩⟩⟩⟩
          refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans
              ((auxVar_fsFst _ _).trans (hAux _ hp4.1.1.1.1)))), ?_⟩
          erw [env_eval_fsFst, env_eval_fsFst, env_eval_fsFst, env_eval_fsFst]
          exact ⟨hp4.2.2.1, hp4.2.2.2.1⟩)
        (fun ρ4 _ hp4 _ ⟨hGs, hP, hB⟩ => by
          rcases ρ4 with _ | ⟨⟨⟨_, h1⟩, r3⟩, _⟩
          exact ⟨hGs, hP, hB, hp4.2.2.2.2⟩))
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨hGs, hP, hB, hR⟩, hv⟩ => ⟨hv.1, hGs, hv.1.2.1, hP, hB, hR⟩) (initBucket_work_le L)

end HelpersBody

end BucketSubroutines

/-! ## §3. Concrete `#59` `RouterQueryCert` (`Fits w sIdx`) & `FsOuterRouterBudget` (Shared via `OuterDFFsRouterSOK`) -/

section ConcreteRouterCert

abbrev fsRouterMacroQBudget := @OuterDFFsRouterSOK.fsRouterMacroQBudget

private abbrev fsMultiRouterBudget_of_slotHeadroom_u :=
  @OuterDFFsRouterSOK.fsMultiRouterBudget_of_slotHeadroom_fits

/-- Concrete `RouterQueryCert` for `#59` (`B_fs_u`), delegating directly to
`OuterDFFsRouterSOK.routerQueryCert_concrete_fits`. -/
abbrev routerQueryCert_concrete_u := @OuterDFFsRouterSOK.routerQueryCert_concrete_fits

/-- Concrete `FsOuterRouterBudget` for `#59` (`B_fs_u`), delegating directly to
`OuterDFFsRouterSOK.fsOuterRouterBudget_holds`. -/
abbrev fsOuterRouterBudget_holds_u := @OuterDFFsRouterSOK.fsOuterRouterBudget_holds

end ConcreteRouterCert

/-! ## §4. Full `FsHooksSubstSOK` Assembly (`hooksFSMultiDFBucketPaperModeC`) & Regime A/B Real-Hook Witnesses -/

section HooksBundleAssembly

open Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK (FsChalAnsOK FsHookStepInv
  fsChalAnsOK_opCap fsHookStepInv_hr01 fsHookStepInv_hr12 fsMultiDFBucketFsSendC_substSrcOK
  fsMultiDFBucketModeRevealC_substSrcOK fsMultiDFBucketPaperFsRecvC_substSrcOK)

private theorem hooksFSMultiDFBucketPaperModeC_substSOK_of_certs
    {ℓ w n q uMax : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w} {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage_u : ℕ} {stage la gMain par : Bool} {tL : Option ℕ} {sIdx qep' qR B0 L Δcka Δbucket qep : ℕ}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {tblPre tblPost sesPre sesPost cntPre cntPost u0 : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {qB : FSHdrTag → ℕ} (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hK : Fits w (fsAuthCapK ℓ)) (hL1Fit : Fits w (L + 1)) (hqep1Fit : Fits w (qep + 1))
    (htHFit : Fits w (healEpoch tL)) (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (hRegCapFit : Fits w ((L - 1) * (qep + 1) + L)) (hsIdxFit : Fits w sIdx)
    (hEpDelta : Fits w (epCap + (2 + Δcka))) (htbl : tblPre + 1 ≤ tblPost) (hTblFit : Fits w tblPost)
    (hses : sesPre + 1 ≤ sesPost)
    (hCntStep : cntPre + 1 ≤ cntPost) (hCntLtL : cntPre < L) (hCntFit : Fits w cntPost)
    (hu2 : u0 + 2 ≤ uMax) (hu60 : u0 + 2 < 2 ^ 60)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    (htcStep : tcPre + 1 ≤ tcPost) (htcLeEp : tcPost ≤ epCap)
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hscStep : scPre + 1 ≤ scPost) (hsc60 : scPost < 2 ^ 60)
    (hskStep : skPre + maxForwardJumps ≤ skPost) (hskBound : skPre ≤ (q + 2) * 50000) (hBAcc : B0 ≤ maxAccCap)
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) :
    FsHooksSubstSOK (idOf := idOf) hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0
      (hooksFSMultiDFBucketPaperModeC L B0 Δcka Δbucket qep gMain tL par la)
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      (FsHookStepInv (ℓ := ℓ) (w := w) (MbBucketPrefix ℓ w Pt tblPre sesPre) RInv cntPre u0)
      (FsHookStepInv (ℓ := ℓ) (w := w) (MbBucketPrefix ℓ w Pt tblPost sesPost) RInv cntPre u0)
      (FsHookStepInv (ℓ := ℓ) (w := w) (MbBucketPrefix ℓ w Pt tblPost sesPost) RInv cntPost (u0 + 2))
      (L * 100000000 + 60000000)
      (qB .cs + max (qB .tr) (qB .ch) + (240000 * ℓ + 1200000000))
      (L * 20000000 + 30000000)
      (max (489 * n + 65000 * ℓ + 159000000000) (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij)))
      (qB .cs) where
  hr01 := fsHookStepInv_hr01 fun _ hp => hp.mono (le_trans (Nat.le_succ _) htbl) (le_trans (Nat.le_succ _) hses)
  hr12 := fsHookStepInv_hr12 (Nat.le_of_succ_le hCntStep) (Nat.le_add_right u0 2) hu2 hRMono
  tc_step := htcStep
  tc_le_ep := htcLeEp
  sc_step := hscStep
  sc_lt60 := hsc60
  sk_step := hskStep
  commit_eq := fun _ _ _ _ _ => rfl
  startSend_ok := by
    intro Γ Δ envMap rExpr hE ctxE pE tE γE σE ccoinsE P hwEnv hrWire
      hhNo hctxNo hpNo htNo hγNo hσNo hcNo hAux hPre
    have hTbl1Fit : Fits w (tblPre + 1) := fits_mono htbl hTblFit
    refine (fsMultiDFBucketPaperStartSendC_substSrcOK (qep' := qep')
      (RInv := RInv) (tblCap := tblPre) (sesCap := sesPre) (cntCap := cntPre) (u := u0)
      hw64 hPt hOps hWs hWqPt hL1Fit hqep1Fit
      htHFit htLFit hRegCapFit hTbl1Fit envMap rExpr hE ctxE pE tE γE σE ccoinsE
      hwEnv hrWire hhNo hctxNo hpNo htNo hγNo hσNo hcNo hAux
      (fun ρ hp hρ => by
        have hp0 := hPre ρ hp hρ
        dsimp only at hp0 ⊢
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at hp0
        exact hp0)).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨hInv, hPost⟩ =>
        ⟨fsHookStepInv_hr01 (fun _ hp => hp.mono htbl hses) _ _ hInv, hPost⟩)
      le_rfl
  fsSend_ok := by
    intro Γ Δ envMap rExpr hE ctxE pE tE vE hdrE mE pairE P hwEnv hrWire
      hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux hPre
    refine (fsMultiDFBucketFsSendC_substSrcOK (laAux := la) (qep' := qep')
      (epCap := epCap) (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used)
      (tcPre := tcPre) (scPre := scPre) (skPre := skPre)
      (HPrefix1 := MbBucketPrefix ℓ w Pt tblPost sesPost)
      hc hAns hOps hK hsIdxFit hEpDelta hPt
      hscStep hsc60 hCntStep hCntFit hu2 hu60 hRMono
      envMap rExpr hE ctxE pE tE vE hdrE mE pairE
      hwEnv hrWire hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux
      (fun ρ hp hρ => by
        have hp0 := hPre ρ hp hρ
        dsimp only at hp0 ⊢
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at hp0
        exact hp0)).conseq
      (fun _ h => h) (fun _ _ _ h => h)
      (Nat.add_le_add_left (fsSendOpWork_le ℓ) _)
  startRecv_ok := by
    intro Γ Δ envMap rExpr hE ctxE pE tE γE σE tnE P hwEnv hrWire hhNo hctxNo hpNo htNo hγNo hσNo htnNo hAux hPre
    have hTbl1Fit : Fits w (tblPre + 1) := fits_mono htbl hTblFit
    refine (fsMultiDFBucketPaperModeStartRecvC_substSrcOK (gMain := gMain) (qep' := qep')
      (RInv := RInv) (tblCap := tblPre) (sesCap := sesPre) (cntCap := cntPre) (u := u0)
      hw64 hOps hWs hL1Fit hqep1Fit htHFit
      htLFit hRegCapFit hTbl1Fit envMap rExpr hE ctxE pE tE γE σE tnE
      hwEnv hrWire hhNo hctxNo hpNo htNo hγNo hσNo htnNo hAux
      (fun ρ hp hρ => by
        have hp0 := hPre ρ hp hρ
        dsimp only at hp0 ⊢
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at hp0
        exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2.1,
          hp0.2.2.2.2.2.1, hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1⟩)).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨hInv, hPost⟩ =>
        ⟨fsHookStepInv_hr01 (fun _ hp => hp.mono htbl hses) _ _ hInv, hPost⟩)
      le_rfl
  fsRecv_ok := by
    intro Γ Δ envMap rExpr hE ctxE pE tE vE hdrE ctE recE P hwEnv hrWire
      hhNo hctxNo hpNo htNo hvNo hhdrNo hctNo hrecNo hAux hPre
    have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
    refine (fsMultiDFBucketPaperFsRecvC_substSrcOK (laAux := la) (qep' := qep') (Δcka := Δcka)
      (epCap := epCap) (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used)
      (tcPre := tcPre) (scPre := scPre) (skPre := skPre)
      (HPrefix1 := MbBucketPrefix ℓ w Pt tblPost sesPost)
      hc hAns hOps hw64 hℓ hLFit hsIdxFit hEpDelta
      hBAcc huAcc hCapAcc hAcc192 hCntLtL (Nat.le_of_succ_le hCntStep) hu2 hRMono
      envMap rExpr hE ctxE pE tE vE hdrE ctE recE
      hwEnv hrWire hhNo hctxNo hpNo htNo hvNo hhdrNo hctNo hrecNo hAux
      (fun ρ hp hρ => by
        have hp0 := hPre ρ hp hρ
        dsimp only at hp0 ⊢
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at hp0
        exact hp0)).conseq
      (fun _ h => h)
      (fun ρ yr _ hPost => by
        dsimp only at hPost ⊢
        rw [compilePureAuxExpr_fsLite_eq_fsPure]
        exact hPost)
      (max_le_max (fsRecvOpWork_le hw64) le_rfl)
  reveal_ok := by
    intro Γ Δ envMap rExpr hE ctxE pE vpE P hwEnv hrWire hhNo hctxNo hpNo hvpNo hAux hPre
    have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
    have hscPre60 : scPre < 2 ^ 60 := lt_of_lt_of_le (Nat.lt_of_succ_le hscStep) (Nat.le_of_lt hsc60)
    refine (fsMultiDFBucketModeRevealC_substSrcOK (gMain := gMain) (laAux := la) (qep' := qep')
      (epCap := epCap) (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used)
      (tcPre := tcPre) (scPre := scPre) (skPre := skPre)
      (HPrefix0 := MbBucketPrefix ℓ w Pt tblPre sesPre)
      (HPrefix1 := MbBucketPrefix ℓ w Pt tblPost sesPost)
      hc hAns hw192 hLFit hsIdxFit htHFit hPt
      htcBound htc60 hscPre60 hskBound
      (fun _ hp => hp.mono (le_trans (Nat.le_succ _) htbl) (le_trans (Nat.le_succ _) hses))
      (Nat.le_of_succ_le hCntStep) hu2 hRMono
      envMap rExpr hE ctxE pE vpE hwEnv hrWire hhNo hctxNo hpNo hvpNo hAux
      (fun ρ hp hρ => by
        have hp0 := hPre ρ hp hρ
        dsimp only at hp0 ⊢
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at hp0
        exact hp0)).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨hInv, hOut, _⟩ => ⟨hInv, hOut⟩)
      le_rfl

/-- **Byte-cap-free `FsHooksSubstSOK` on the real bucket-mode hooks
`hooksFSMultiDFBucketPaperModeC L B0 Δcka Δbucket qep gMain tL par la`** (`#59`, `SESS-ODF-9`).

Discharges `RouterQueryCert` (`routerQueryCert_concrete_u`), `FsChalAnsOK` (`fsChalAnsOK_opCap`),
`FsMultiOpCerts` (`fsMultiOpCerts_deliverEC`), `Wd` sampler bounds (`fsSamplerBounds_opCap`), and
`RouterBoundedInv` monotonicity (`routerBoundedInv_mono`) internally, with **zero byte caps** in
its statement. -/
theorem hooksFSMultiDFBucketPaperModeC_substSOK
    {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) {stage_u : ℕ} (stage la gMain par : Bool) (tL : Option ℕ)
    {sIdx qep' qR B0 L Δcka Δbucket qep : ℕ}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {tblPre tblPost sesPre sesPost cntPre cntPost u0 : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
    (hB0Fit : Fits w (B0 + maxForwardJumps)) (hL1Fit : Fits w (L + 1)) (hqep1Fit : Fits w (qep + 1))
    (htHFit : Fits w (healEpoch tL)) (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (hRegCapFit : Fits w ((L - 1) * (qep + 1) + L)) (hsIdxFit : Fits w sIdx)
    (hEpDelta : Fits w (epCap + (2 + Δcka))) (htbl : tblPre + 1 ≤ tblPost) (hTblFit : Fits w tblPost)
    (hses : sesPre + 1 ≤ sesPost)
    (hCntStep : cntPre + 1 ≤ cntPost) (hCntLtL : cntPre < L) (hCntFit : Fits w cntPost) (hu2 : u0 + 2 ≤ 2 * q + 2)
    (htcStep : tcPre + 1 ≤ tcPost) (htcLeEp : tcPost ≤ epCap)
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hscStep : scPre + 1 ≤ scPost) (hsc60 : scPost < 2 ^ 60)
    (hskStep : skPre + maxForwardJumps ≤ skPost) (hskBound : skPre ≤ (q + 2) * 50000) (hBAcc : B0 ≤ maxAccCap)
    (huAcc : (2 * q + 2) * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) :
    let hw0 := pos_of_ge64 hw64
    let Ans := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
    let Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W
    let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
    let qB := fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) ℓ w n q qR Pt idOf
    FsHooksSubstSOK (idOf := idOf) hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0
      (hooksFSMultiDFBucketPaperModeC L B0 Δcka Δbucket qep gMain tL par la)
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      (FsHookStepInv (ℓ := ℓ) (w := w) (MbBucketPrefix ℓ w Pt tblPre sesPre) RInv cntPre u0)
      (FsHookStepInv (ℓ := ℓ) (w := w) (MbBucketPrefix ℓ w Pt tblPost sesPost) RInv cntPre u0)
      (FsHookStepInv (ℓ := ℓ) (w := w) (MbBucketPrefix ℓ w Pt tblPost sesPost) RInv cntPost (u0 + 2))
      (L * 100000000 + 60000000)
      (qB .cs + max (qB .tr) (qB .ch) + (240000 * ℓ + 1200000000))
      (L * 20000000 + 30000000)
      (max (489 * n + 65000 * ℓ + 159000000000) (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij)))
      (qB .cs) := by
  intro hw0 Ans Wd RInv qB
  have hc := routerQueryCert_concrete_u idOf stage la hw64 hw192 hq32 hqR hsIdxFit hSlot hPt hfin
  have hAns := fsChalAnsOK_opCap (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
  have hOps := fsMultiOpCerts_deliverEC (q := q) hw0 hw64 hw192 hPt hfin idOf B0 hB0Fit
    (deliverEC_headroom_of_slot hSlot)
  obtain ⟨hWs, hWqPt⟩ := fsSamplerBounds_opCap hw64 hw192 hPt hfin
  have hK : Fits w (fsAuthCapK ℓ) :=
    (fsMultiRouterBudget_of_slotHeadroom_u hw64 hq32 hqR hsIdxFit hSlot).1.fits_cap
  have hu60 : u0 + 2 < 2 ^ 60 := by omega
  exact hooksFSMultiDFBucketPaperModeC_substSOK_of_certs hc hAns hOps hWs hWqPt
    hw64 hw192 hℓ hPt hK hL1Fit hqep1Fit htHFit htLFit hRegCapFit hsIdxFit hEpDelta
    htbl hTblFit hses hCntStep hCntLtL hCntFit hu2 hu60
    (fun _ _ _ hu huM hr => routerBoundedInv_mono hu huM hr)
    htcStep htcLeEp htcBound htc60 hscStep hsc60 hskStep hskBound
    hBAcc huAcc hCapAcc hAcc192

end HooksBundleAssembly

end Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK
