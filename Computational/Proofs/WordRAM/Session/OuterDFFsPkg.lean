/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK  -- proof-setup: allow-public-import FsMultiOpCerts, SubstSrcOK, and router invariants appear in exported signatures
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2  -- proof-setup: allow-public-import redFSAuthDFShiftedPaperMultiGenProg appears in exported signatures
public import Computational.Proofs.WordRAM.Session.ChallSimDFInst  -- proof-setup: allow-public-import OuterDFBudgetOK / outerDFParams / SessAdvUnliftSimHoles appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fsQC appears in exported RouterHooks.Sound witness signatures
public import Computational.Proofs.WordRAM.Session.RouterMacroCerts  -- proof-setup: allow-public-import RouterHooks and maxWNat appear in exported witness signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
import Computational.Proofs.WordRAM.Session.OuterDFFsAdapters
public import Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK  -- proof-setup: allow-public-import FsHooksSubstSOK appears in exported witness signatures
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK
public import Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK  -- proof-setup: allow-public-import pos_of_ge64, fsRouterOpW, fsRouterMacroQBudget, and FsShiftedStepInv appear in exported witness signatures
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.RedFSAuthPosts
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOK  -- proof-setup: allow-public-import RouterBoundedInv appears in exported witness signatures
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK

/-!
# Leaf `#56` (`SESS-ODF-6`): Shifted Multi-FS `DeliverForge` (`B_fs2` & `B_fs3`) (`OuterDFFsPkg`)

**Not trusted.** Proves `DFPkgFs` and `SessAdvUnliftSimHoles` for both shifted multi-session
FS-AEAD `DeliverForge` reductions of `v1SessionRedsHaltedClamped`:
* `B_fs2`: `(v1SessionRedsHaltedClamped …).B_fs stage la j (some (t - 2)) t` for `t ∈ Ico 2 (qep + 3)`,
* `B_fs3`: `(v1SessionRedsHaltedClamped …).B_fs stage la j (some (t - 3)) t` for `t ∈ Ico 3 (qep + 3)`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaRrTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (partyEnc)
open CryptoGames.SM.Construction (Header Mode finishFSMultiE fsMultiCacheEntryTy fsMultiCommitC
  fsMultiEsTy fsMultiFsRecvC fsMultiFsSendC fsMultiHsBook fsMultiHsCache fsMultiHsEmptyE
  fsMultiHsLfWin fsMultiHsMk fsMultiHsSessions fsMultiHsSetCache fsMultiHsSetSessions
  fsMultiHsSetTable fsMultiHsTable fsMultiHsTy fsMultiRevealC fsMultiSessBookTy fsMultiStartRecvC
  fsMultiStartSendC fsMultiVpTy fsTableEntryTy fsaeadMultiHeaderAdIface hooksFSMultiC
  initFSMultiEStateC lookupMultiFC regSessMultiE regSessOptMultiE rootFSMultiC sessionsAppendOneE
  sessionsIdxOfE sessionsLenE sessionsMemE tableLookupE)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy authOutE cGsInitE cGsMk cGsTy cRecTy esAbort
  esG esH esMk esTy implECDFShiftedPaperGen implECShiftedPaperGen mkPartiesE modeCfgEC vpMk)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG FsG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase BV256 Comp CostedReduction Env Expr FSAEADTag
  IdKey Iface Ops PlainT PtT Sig Ty UniformSamplerTag Var atomicFig8Ops atomicPureOps
  atomicSessionOps atomicSig ckaStT fig8SmCodecDF fsRecvStT fsSendStT fsaeadHeaderIface lctT lpubT)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsPkg

open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
  (redFSAuthDFShiftedDir2PaperMultiProg redFSAuthDFShiftedPaperMultiGenProg redFSAuthDFShiftedPaperMultiProg)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA fig8SrcQDFT fig8SrcRDFT)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro fig8CkaOpsShallow
  fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic
  evalEnvMap evalEnvMap_liftEnv1 evalEnvMap_liftEnvFst exprWk1 fsMultiPureAuxBundle
  fsaeadMultiAtomicIface liftEnv1 liftEnvFst routerQueryMacro routerStTy substExpr toFsTag)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48 sessSendMaxF8 sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal adaptRDFVal
  fig8AdaptRDF_match_and_outBound sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK authOutE_sessOK
  gsOK_init gs_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiOpCerts SubstSrcOK.ret_noOp
  ckaCodecDF dfPkgFs_of_compileFsMultiDFAtomic envInitTop2 envTop3 fsMultiOpCerts_opCap prngSigAt)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsOuterQPost FsOuterQPre FsOuterRouterBudget FsRecOK FsRecvMsgOK FsSendCtOK FsSendMsgOK FsVpInv SubstSrcOK.caseOpt_fsPure SubstSrcOK.caseOpt_noOp_fs SubstSrcOK.caseSum_noOp_fs SubstSrcOK.ite_fsPure SubstSrcOK.ite_noOp_fs SubstSrcOK.of_false SubstSrcOK.ret_fsPure compilePureAuxExpr_fsMulti_eq_fsPure fsOuterStepOverhead fsRecvByteCap fsSendByteCap outerDFQin_df_unpack outerDFQin_dl_unpack outerDFQin_ij_unpack outerDFQin_tr_unpack sessionsAppendOneE_sessOK sessionsIdxOfE_sessOK sessionsLenE_sessOK sessionsMemE_sessOK tableLookupE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_cons liftReE_eqN liftReE_fst liftReE_inl liftReE_inr liftReE_ite
  liftReE_letE liftReE_lt liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_pair
  liftReE_snd liftReE_some liftReE_tconst liftReE_tget liftReE_tset liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead valFitsW_pt)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primQueryBnd_fs_opCap
  primQueryBnd_of_sessDynKit_opCap sessOpByteCap sessOpByteCap_eq shiftedBfsRecvOpCap
  shiftedBfsSendOpCap shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps pureAux_op)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_fs2 outerDFHCost_B_fs3)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgFs OuterDFBudgetOK outerDFQinOf)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFParams outerDFXF outerDFXI
  outerDFXS outerPrimCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_succ env_get_zero
  exprFitsW_of_isWireOnly isWireOnly isWireOnly_liftEnv1 isWireOnly_liftEnvFst noOpExpr
  noOpExpr_of_isWireOnly)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (SubstSrcOK.sample_bv256_fsMulti
  SubstSrcOK.sample_pt_fsMulti fsAuthCapIn fsAuthCapK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

/-! ## §1. Caps, `FitsBytesHead`, Concrete `FsMultiOpCerts`, & `SubstSrcOK` Sampler / `ValFitsW` Helpers -/

open Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK (FsShiftedBookOK FsShiftedPrefix
  FsShiftedStepInv auxVar_fsFst finishFSMultiE_substSrcOK fits_of_lt64 fsMultiOpCerts_concrete
  fsMultiRouterBudget_of_slotHeadroom fsMultiStartRecvC_substSrcOK fsMultiStartSendC_substSrcOK
  fsOuterRouterBudget_holds fsRouterMacroQBudget fsRouterOpW fsShiftedStepInv_mono_tbl
  initFSMultiEStateC_substSrcOK mBookTyAt mEsTyAt mHsTyAt mVpTyAt pos_of_ge64 ret_noOp_fs
  routerHooks_fs_sound routerQueryCert_concrete substSrcOK_withValFitsW_conseq)
export Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK (routerHooks_fs_sound)

section ConcreteHooksAndCorrupt

open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap_wk1 exprWk1_eval)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (fig8DFROutBound_inl_none
  fig8DFROutBound_inr_inl_none fig8DFROutBound_inr_inr_none)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (exprFitsW_cAfterCorrShiftedE
  exprFitsW_cCorrAllowedPaperE exprFitsW_corrDoomE exprFitsW_leakDoomE exprFitsW_orE
  exprFitsW_pGet exprOps_false_cAfterCorrShiftedE exprOps_false_cCorrAllowedPaperE
  exprOps_false_corrDoomE exprOps_false_leakDoomE)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (gsOK_cAfterCorrShiftedE)
open Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK (FsChalAnsOK
  fsBookStrongTblOK_mono fsChalAnsOK_opCap fsMultiFsRecvC_substSrcOK fsMultiFsSendC_substSrcOK
  fsMultiRevealC_substSrcOK)
open Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK (FsHooksSubstSOK
  SubstSrcOK.bind_fs SubstSrcOK.caseOpt_noOp_fs' SubstSrcOK.ite_noOp_fs' SubstSrcOK.le_work
  compilePureAuxExpr_fsLite_eq_fsPure fsPureLite noOpExpr_of_exprOps_false)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterHooks RouterStInv maxWNat)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (RouterBoundedInv
  baseSampBounds_sessDynKit routerBoundedInv_init)
open _root_.CryptoGames.SM (isSomeE orE otherE pGet)
open CryptoGames.SM.Engine (cAfterCorrShiftedE cCorrAllowedPaperE cGsEpoch cGsIdx cGsSt cGsWin
  corrDoomE corrECShiftedPaper esSetAbort leakDoomE vpTcur vpTcurNat)

private theorem eop_fs {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    (h : noOpExpr e = true := by
      simp [esG, esH, esAbort, otherE, isSomeE, pGet, cGsEpoch, cGsIdx, cGsSt, cGsWin,
        vpTcurNat, vpTcur, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, noOpExpr]) :
    ExprOps (fun _ => False) e :=
  OuterDFFsSubroutinesSOK.exprOps_false_of_noOpExpr e h

private theorem fsSend_work_cap_le (ℓ : ℕ) :
    2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ) ≤ 240000 * ℓ + 1200000000 := by
  have hc18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  dsimp only [shiftedBfsSendOpCap, fsSendByteCap]
  rw [hc18]; omega

private theorem fsRecv_work_cap_bound {ℓ w n cap : ℕ} (hw64 : 64 ≤ w) (hcap : 9 * cap ≤ 2 * n + 36 * ℓ + 4194304) :
    shiftedBfsRecvOpCap ℓ w cap ≤ 490 * n + 65000 * ℓ + 159000000000 := by
  have hw : (cap + 8) / w ≤ (cap + 8) / 64 := Nat.div_le_div_left hw64 (by decide)
  have hd32 : 32 * (cap / 32) ≤ cap := Nat.mul_div_le cap 32
  have hd64 : 64 * ((cap + 8) / 64) ≤ cap + 8 := Nat.mul_div_le (cap + 8) 64
  have hm : max 873 873 = 873 := rfl
  dsimp only [shiftedBfsRecvOpCap]
  rw [hm]
  linarith

private theorem fsRecv_work_cap_le {ℓ w n : ℕ} (hw64 : 64 ≤ w) :
    shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n) ≤ 490 * n + 65000 * ℓ + 159000000000 := by
  refine fsRecv_work_cap_bound hw64 ?_
  have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have hd9 := Nat.mul_div_le (2 * n + 36 * ℓ + 2 ^ 22) 9
  dsimp only [fsRecvByteCap]
  rw [hc22] at hd9 ⊢
  exact hd9

/-- Concrete `FsHooksSubstSOK` instantiation for the real `#56` multi-session hooks
`hooksFSMultiC (q + 1) ((q + 1) * (maxForwardJumps + 1)) Δcka ⟨authH, some (l - 1), tStar⟩ false la`
at step `m < q` (with zero `fsSendByteCap` / `fsRecvByteCap` / `ramWireMax` dependence in the
statement). -/
theorem hooksFSMultiC_substSOK {ℓ w n q qR sIdx qep' Δcka l tStar m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) (stage authH la : Bool) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (_hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2) (hsIdx : sIdx < q) (hm : m < q)
    (hΔ : Δcka ≤ 2) (hl : l ≤ 2 * q + 8) (htStar : tStar ≤ 2 * q + 8)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    let hw0 := pos_of_ge64 hw64
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let qB := fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf
    let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
    FsHooksSubstSOK (idOf := idOf) hw0
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W
      n q 0 stage la sIdx qep' qR B0
      (hooksFSMultiC (q + 1) B0 Δcka ⟨authH, some (l - 1), tStar⟩ false la)
      (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
      (m + 1) (m + 2) m (m + 1) (m * maxForwardJumps) ((m + 1) * maxForwardJumps)
      (FsShiftedStepInv ℓ w Pt RInv (2 * m + 1) m (2 * m))
      (FsShiftedStepInv ℓ w Pt RInv (2 * m + 2) m (2 * m))
      (FsShiftedStepInv ℓ w Pt RInv (2 * m + 2) (m + 1) (2 * m + 2))
      ((q + 1) * 100000000 + 60000000)
      (qB .cs + max (qB .tr) (qB .ch) + (240000 * ℓ + 1200000000))
      ((q + 1) * 20000000 + 30000000)
      (max (490 * n + 65000 * ℓ + 159000000000) (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij)))
      (qB .cs) := by
  intro hw0 B0 qB RInv
  have hmf : maxForwardJumps = 25000 := rfl
  have hB0Fit : Fits w (B0 + maxForwardJumps) := fits_of_lt64 hw64 (by dsimp only [B0]; rw [hmf]; nlinarith)
  have hOps := fsMultiOpCerts_concrete hw64 hw192 hSlot hPt hfin idOf hB0Fit
  have hc := routerQueryCert_concrete idOf stage la hw64 hw192 hq32 hqR hsIdx hSlot hPt hfin
  have hAns := fsChalAnsOK_opCap (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
  obtain ⟨hBK, _⟩ := fsMultiRouterBudget_of_slotHeadroom hw64 hq32 hqR hsIdx hSlot
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by omega)
  let hBnd := primQueryBnd_fs_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capNat := fsCapNat) hw0 hw64 hw192 (fsAnsCap ℓ q n) hfin hPt768
  have hWqPt : (sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W.q
      (.inr (.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000 := by
    dsimp only [fsQC]
    exact (hBnd.ok_samplePt ()).trans (by
      change hBnd.qSamplePt ≤ 3100000
      dsimp only [hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
      omega)
  have hWs : (sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W.s
      (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6 :=
    (baseSampBounds_sessDynKit hw64 hw192 RAMMacros.none hfin
      (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).w256
  have h60 : (2 : ℕ) ^ 60 = 1152921504606846976 := by norm_num
  have hqBound : q < 2147471147 := by norm_num at hq32; omega
  have hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄,
      u₁ ≤ u₂ → u₂ ≤ 2 * q + 2 → RInv u₁ r0 → RInv u₂ r0 :=
    fun _ _ _ hu _ h => ⟨by omega, RouterStInv.mono le_rfl hu le_rfl h.2⟩
  have hLFit : Fits w (q + 1) := fits_of_lt64 hw64 (by omega)
  have hL1Fit : Fits w (q + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hsIdxFit : Fits w sIdx := fits_of_lt64 hw64 (by omega)
  have htStarFit : Fits w (⟨authH, some (l - 1), tStar⟩ : Mode).tStar :=
    fits_of_lt64 hw64 (by dsimp only [Mode.tStar]; omega)
  have htHFit : Fits w (⟨authH, some (l - 1), tStar⟩ : Mode).tH :=
    fits_of_lt64 hw64 (by dsimp only [Mode.tH, CryptoGames.SM.Construction.healEpoch]; omega)
  have hTbl1Fit : Fits w (2 * m + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpDelta : Fits w (2 * q + 8 + (2 + Δcka)) := fits_of_lt64 hw64 (by omega)
  refine
    { hr01 := fun _ _ h => fsShiftedStepInv_mono_tbl (Nat.le_succ _) h
      hr12 := fun _ _ h =>
        ⟨h.1, h.2.1, fsBookStrongTblOK_mono (Nat.le_succ _) h.2.2.1,
          hRMono (Nat.le_add_right _ 2) (by omega) h.2.2.2⟩
      tc_step := le_rfl
      tc_le_ep := by omega
      sc_step := le_rfl
      sc_lt60 := by rw [h60]; omega
      sk_step := by rw [hmf]; omega
      commit_eq := fun _ _ _ _ _ => rfl
      startSend_ok := ?_
      fsSend_ok := ?_
      startRecv_ok := ?_
      fsRecv_ok := ?_
      reveal_ok := ?_ }
  · intro _ _ envMap rExpr hE ctxE pE tE γE σE ccoinsE _ hwEnv hrWire
      hhNo hctxNo hpNo htNo hγNo hσNo hcNo hAux hPre
    exact fsMultiStartSendC_substSrcOK hw64 hPt hOps hWs hWqPt hL1Fit htStarFit htHFit hTbl1Fit
      envMap rExpr hE ctxE pE tE γE σE ccoinsE hwEnv hrWire hhNo hctxNo hpNo htNo hγNo hσNo hcNo
      hAux (fun ρ hp hρ => by
        have h := hPre ρ hp hρ
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at h
        exact h)
  · intro _ _ envMap rExpr hE ctxE pE tE vE hdrE mE pairE _ hwEnv hrWire
      hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux hPre
    have hSendCap := fsSend_work_cap_le ℓ
    exact (fsMultiFsSendC_substSrcOK (epCap := 2 * q + 8) (idxCap := m + 1) (maxAccCap := 2 ^ 60) (used := 2 * m)
      (tcPre := m + 1) (scPre := m) (scPost := m + 1) (skPre := m * maxForwardJumps)
      (cntPre := m) (cntPost := m + 1) (u0 := 2 * m)
      (HPrefix1 := FsShiftedPrefix (2 * m + 2))
      hc hAns hOps hBK.fits_cap hsIdxFit hEpDelta hPt
      le_rfl (by rw [h60]; omega) le_rfl (fits_of_lt64 hw64 (by omega))
      (by omega) (by rw [h60]; omega) hRMono
      envMap rExpr hE ctxE pE tE vE hdrE mE pairE hwEnv hrWire
      hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux
      (fun ρ hp hρ => by
        have h := hPre ρ hp hρ
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at h
        exact h)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.add_le_add_left hSendCap _)
  · intro _ _ envMap rExpr hE ctxE pE tE γE σE tnE _ hwEnv hrWire
      hhNo hctxNo hpNo htNo hγNo hσNo htnNo hAux hPre
    exact fsMultiStartRecvC_substSrcOK hw64 hOps hWs hL1Fit htStarFit hTbl1Fit
      envMap rExpr hE ctxE pE tE γE σE tnE hwEnv hrWire hhNo hctxNo hpNo htNo hγNo hσNo htnNo
      hAux (fun ρ hp hρ => by
        have h := hPre ρ hp hρ
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩)
  · intro _ _ envMap rExpr hE ctxE pE tE vE hdrE ctE recE _ hwEnv hrWire
      hhNo hctxNo hpNo htNo hvNo hhdrNo hctNo hrecNo hAux hPre
    have hRecvCap := fsRecv_work_cap_le (ℓ := ℓ) (n := n) hw64
    exact (fsMultiFsRecvC_substSrcOK (epCap := 2 * q + 8) (idxCap := m + 1) (maxAccCap := 2 ^ 60) (used := 2 * m)
      (tcPre := m + 1) (scPre := m) (skPre := m * maxForwardJumps)
      (cntPre := m) (cntPost := m + 1) (u0 := 2 * m)
      (HPrefix1 := FsShiftedPrefix (2 * m + 2))
      hc hAns hOps hw64 _hℓ hLFit hsIdxFit hEpDelta
      (by dsimp only [B0]; rw [hmf, h60]; omega)
      (by rw [hmf, h60]; omega)
      (by dsimp only [fsCapNat]; norm_num)
      (by norm_num)
      (by omega) (Nat.le_succ _) (by omega) hRMono
      envMap rExpr hE ctxE pE tE vE hdrE ctE recE hwEnv hrWire
      hhNo hctxNo hpNo htNo hvNo hhdrNo hctNo hrecNo hAux
      (fun ρ hp hρ => by
        have h := hPre ρ hp hρ
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at h
        exact h)).conseq (fun _ h => h)
      (fun _ _ _ hy => by
        simp only [compilePureAuxExpr_fsLite_eq_fsPure]
        exact hy)
      (max_le_max hRecvCap le_rfl)
  · intro _ _ envMap rExpr hE ctxE pE vpE _ hwEnv hrWire hhNo hctxNo hpNo hvpNo hAux hPre
    exact (fsMultiRevealC_substSrcOK (epCap := 2 * q + 8) (idxCap := m + 1) (maxAccCap := 2 ^ 60) (used := 2 * m)
      (tcPre := m + 1) (scPre := m) (skPre := m * maxForwardJumps)
      (cntPre := m) (cntPost := m + 1) (u0 := 2 * m)
      (HPrefix0 := FsShiftedPrefix (2 * m + 1))
      (HPrefix1 := FsShiftedPrefix (2 * m + 2))
      hc hAns hw192 hLFit hsIdxFit htStarFit hPt
      (by omega) (by rw [h60]; omega) (by rw [h60]; omega) (by rw [hmf]; omega)
      (fun _ hp => Nat.le_trans hp (Nat.le_succ _))
      (Nat.le_succ _) (by omega) hRMono
      envMap rExpr hE ctxE pE vpE hwEnv hrWire hhNo hctxNo hpNo hvpNo hAux
      (fun ρ hp hρ => by
        have h := hPre ρ hp hρ
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at h
        exact h)).conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl

/-- Match-preserving `SubstSrcOK` for `corrECShiftedPaper` on `hooksFSMultiC`: threads the
above-cutoff `vrTbl` `none` property `(∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)`
from `fsMultiRevealC_substSrcOK` directly into `fig8AdaptRDF_match_and_outBound`. -/
private theorem corrECShiftedPaper_match_substSrcOK
    {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage la laAux : Bool} {mo : Mode}
    {sIdx qep' qR B0 L l uMax epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      tblCap cntPre cntPost u0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
      (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (π : Policy)
    (hw192 : w ≤ 192) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hLFit : Fits w L) (hlFit : Fits w l) (hsIdxFit : Fits w sIdx) (htStarFit : Fits w mo.tStar)
    (hEp1Fit : Fits w (epCap + 1)) (hU1Fit : Fits w (used + 1))
    (hPiStarFit : Fits w π.tStar) (hPiTLFit : ∀ x, π.tL = some x → Fits w x) (hlCap : l - 1 ≤ epCap)
    (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000)
    (htcStep : tcPre ≤ tcPost) (hscStep : scPre ≤ scPost) (hskStep : skPre ≤ skPost)
    (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    {Δqa : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (esTy (mVpTyAt ℓ Pt) (mHsTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool) {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hesNo : noOpExpr esE = true) (hpNo : noOpExpr pE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      FsShiftedStepInv ℓ w Pt RInv tblCap cntPre u0 ((compilePureAuxExpr MP esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
        ((compilePureAuxExpr MP esE).eval ρM).1) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P
      (corrECShiftedPaper (hooksFSMultiC L B0 Δqa mo laAux la) L l π esE pE)
      (fun _ yr =>
        FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntPost (u0 + 2) yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
        (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none))
      (qB .cs) := by
  let HR0 := FsShiftedStepInv ℓ w Pt RInv tblCap cntPre u0
  let HR2 := FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntPost (u0 + 2)
  have hStepIdle : ∀ h r, HR0 h r → HR2 h r := fun _ _ h =>
    ⟨h.1, h.2.1.trans (Nat.le_succ _), fsBookStrongTblOK_mono hCnt h.2.2.1,
      hRMono (Nat.le_add_right u0 2) hu2 h.2.2.2⟩
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono htcStep hscStep hskStep
  have hGsIdle : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy (mVpTyAt ℓ Pt))).denote),
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl (Nat.le_succ _) hVpMono
  dsimp only [corrECShiftedPaper, hooksFSMultiC]
  refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 (qB .cs + max 0 0))) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun _ tup =>
      HR0 tup.1.1.2.1 tup.2 ∧
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.1.1.1)
    (OuterDFFsSubroutinesSOK.SubstSrcOK.ret_noOp_fs_mp hwEnv hrWire _
      (by simp only [noOpExpr, hesNo, hpNo, Bool.and_self])
      (fun ρ hp hρ => by
        have h := hPre ρ hp hρ
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at h
        exact ⟨h.1, h.2.1⟩)
      (fun ρ hp hρ => by
        have h := hPre ρ hp hρ
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at h
        exact h.2.2))
    ?_
  refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _
    (by
      simp only [orE, esAbort, cGsWin, noOpExpr, Expr.v0, Bool.and_true, Bool.true_and]
      exact noOpExpr_of_exprOps_false _
        (exprOps_false_cCorrAllowedPaperE L (s := esG (.fst .v0)) (p := .snd .v0) eop_fs eop_fs))
    (fun _ _ _ => exprFitsW_orE trivial
      (exprFitsW_orE trivial (exprFitsW_cCorrAllowedPaperE _ L hLFit _ _ _ trivial trivial)))
    ?_ ?_
  · exact OuterDFFsSubroutinesSOK.SubstSrcOK.ret_noOp_fs_mp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
        exact ⟨hStepIdle _ _ hp1.1.2.1, hGsIdle _ hp1.1.2.2,
          fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
  · refine SubstSrcOK.ite_noOp_fs' (isWireOnly_liftEnvFst hwEnv) _
      (by
        simp only [orE, noOpExpr, Bool.and_true, Bool.and_eq_true]
        exact ⟨noOpExpr_of_exprOps_false _ (exprOps_false_leakDoomE L π eop_fs
              (exprOps_false_cAfterCorrShiftedE L l eop_fs eop_fs)),
          noOpExpr_of_exprOps_false _ (exprOps_false_corrDoomE π eop_fs eop_fs)⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
        exact exprFitsW_orE
          (exprFitsW_leakDoomE _ L π _ _ _ hLFit hPiStarFit hPiTLFit trivial
            (exprFitsW_cAfterCorrShiftedE _ L l hLFit hlFit hEp1Fit hU1Fit _ _ _ hp1.1.2.2 trivial trivial))
          (exprFitsW_corrDoomE _ π _ _ _ hPiStarFit hPiTLFit trivial trivial))
      ?_ ?_
    · exact OuterDFFsSubroutinesSOK.SubstSrcOK.ret_noOp_fs_mp (isWireOnly_liftEnvFst hwEnv) rfl _ rfl
        (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
          exact ⟨hStepIdle _ _ hp1.1.1.2.1, hGsIdle _ hp1.1.1.2.2,
            fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
    · refine SubstSrcOK.bind_fs
        (Qa := fun _ yr1 => HR2 yr1.1.2 yr1.2 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr1.1.1)) ∧
          (∀ st, yr1.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none))
        (fsMultiRevealC_substSrcOK (HPrefix0 := FsShiftedPrefix tblCap) (HPrefix1 := FsShiftedPrefix (tblCap + 1))
          hc hAns hw192 hLFit hsIdxFit htStarFit hPt
          htcBound htc60 hsc60 hskBound
          (fun _ hp => Nat.le_trans hp (Nat.le_succ _)) hCnt hu2 hRMono
          _ (.snd (.var .zero)) _ _ _ _ (isWireOnly_liftEnvFst hwEnv) rfl
          rfl rfl rfl rfl
          (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1))
          (fun ρ1 hp1 _ => by
            rcases ρ1 with _ | ⟨⟨tup, r0⟩, _⟩
            have hGs0 := hp1.1.1.2.2
            exact ⟨trivial, trivial, trivial,
              by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact exprFitsW_pGet trivial trivial,
              hp1.1.1.2.1, hGs0, hGs0.vpP tup.2⟩))
        ?_
      refine SubstSrcOK.caseOpt_noOp_fs' (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) _ rfl
        (fun _ _ _ => trivial) ?_ ?_
      · exact OuterDFFsSubroutinesSOK.SubstSrcOK.ret_noOp_fs_mp
          (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨⟨yr1, rOut⟩, _ | ⟨⟨tup, r0⟩, _⟩⟩
            exact ⟨hp2.1.2.1, hGsIdle _ hp2.1.1.1.1.2.2, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
      · exact OuterDFFsSubroutinesSOK.SubstSrcOK.ret_noOp_fs_mp
          (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv))) rfl _
          (by
            simp only [esMk, esAbort, noOpExpr, Expr.v0, Expr.v1, Expr.v2, Bool.and_true, Bool.true_and]
            exact noOpExpr_of_exprOps_false _
              (exprOps_false_cAfterCorrShiftedE L l (s := esG (.fst .v2)) (p := .snd .v2) eop_fs eop_fs))
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨stOut, _ | ⟨⟨yr1, rOut⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
            exact ⟨trivial, exprFitsW_cAfterCorrShiftedE _ L l hLFit hlFit hEp1Fit hU1Fit _ _ _
                hp3.1.1.1.1.2.2 trivial trivial,
              trivial, trivial⟩)
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨stOut, _ | ⟨⟨yr1, rOut⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
            have hGs0 := hp3.1.1.1.1.2.2
            have hEq : yr1.1 = some stOut := hp3.2
            have hOut : Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some stOut))) := by
              have h0 := hp3.1.2.2.1
              simp only [envHd_cons, envTl_cons] at h0
              rw [hEq] at h0; exact h0
            have hNone : ∀ k > stOut.2.2.2.2.2.2, stOut.2.2.2.1 k = none := hp3.1.2.2.2 stOut hEq
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
            refine ⟨hp3.1.2.1, ?_, hOut, fun st hst => by
              injection hst with hst'; subst hst'; exact hNone⟩
            dsimp only [esMk, compilePureAuxExpr, Expr.eval]
            exact (gsOK_cAfterCorrShiftedE (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
              L l hlCap _ _ _ hGs0).mono le_rfl le_rfl le_rfl le_rfl hVpMono)

end ConcreteHooksAndCorrupt

/-! ## §3.3. 6-Arm `implECDFShiftedPaperGen` Dispatch & `shiftedMultiGen_dfPkgFs` -/

section ShiftedEngineAndPkg

open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap_wk1 exprWk1_eval)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK (fsBookStrongTblOK_mono
  fsChalAnsOK_opCap)
open Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK (FsHooksSubstSOK
  SubstSrcOK.bind_fs challEC_noChall_substSrcOK
  compilePureAuxExpr_fsLite_eq_fsPure deliverEC_substSrcOK deliverForgeECGen_substSrcOK fsPureLite
  injectECGen_substSrcOK transmitEC_substSrcOK)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterStInv maxWNat)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (RouterBoundedInv
  baseSampBounds_sessDynKit routerBoundedInv_init)

/-- Reachability invariant at remaining query fuel `k ≤ q` (`m := q - k` queries processed). -/
@[expose] def FsShiftedReach (ℓ w n q maxSkip : ℕ) (Pt : Type) [BitCodec Pt]
    (idOf : Party → IdentityKey) (k : ℕ)
    (s : (((mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)).denote × (IdentityKey × IdentityKey)) ×
      (routerStTy ℓ Pt).denote)) : Prop :=
  let m := q - k
  ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)) s.1.1 ∧
  s.1.2 = (idOf .A, idOf .B) ∧
  ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) s.2 ∧
  GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
    (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxSkip)) (FsRecOK ℓ q n Pt) s.1.1.1 ∧
  FsShiftedStepInv ℓ w Pt
    (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
    (2 * m + 1) m (2 * m) s.1.1.2.1 s.2


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {idOf : Party → IdentityKey}

local notation "rQMacro" => routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem le_work_fs
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 : ℕ}
 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
 {t : Ty (prngSigAt ℓ Pt)}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (aFig8Ops) Δ u}
 {rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt)}
 {P : Env Δ → Prop}
 {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ t}
 {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
 {B B' : ℕ}
 (hB : B ≤ B')
 (h : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
 (rQMacro stage la sIdx qR)
 envMap rExpr P c Q B) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (rQMacro stage la sIdx qR)
      envMap rExpr P c Q B' :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB

private theorem le_work_fs_inl
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 : ℕ}
 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
 {t : Ty (prngSigAt ℓ Pt)}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (aFig8Ops) Δ u}
 {rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt)}
 {P : Env Δ → Prop}
 {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ t}
 {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
 {B' : ℕ}
 (h : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
 (rQMacro stage la sIdx qR)
 envMap rExpr P c Q (0 + ((0 + (B' + 0)) + 0))) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (rQMacro stage la sIdx qR)
      envMap rExpr P c Q B' :=
  le_work_fs (by simp only [Nat.zero_add, Nat.add_zero]; exact le_rfl) h

private theorem le_work_fs_inr
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 : ℕ}
 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
 {t : Ty (prngSigAt ℓ Pt)}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (aFig8Ops) Δ u}
 {rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt)}
 {P : Env Δ → Prop}
 {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ t}
 {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
 {B' : ℕ}
 (h : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
 (rQMacro stage la sIdx qR)
 envMap rExpr P c Q (0 + (B' + 0))) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (rQMacro stage la sIdx qR)
      envMap rExpr P c Q B' :=
  le_work_fs (by simp only [Nat.zero_add, Nat.add_zero]; exact le_rfl) h

private theorem step_send_le_outerDFXS {qB : FSHdrTag → ℕ}
 (hBdg : FsOuterRouterBudget ℓ n q qB) :
    ((q + 1) * 100000000 + 60000000) + max 65000 (qB .cs + max (qB .tr) (qB .ch) + (240000 * ℓ + 1200000000)) ≤
      outerDFXS ℓ n q := by
  have h18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have h35 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  have h42 : (2 : ℕ) ^ 42 = 4398046511104 := by norm_num
  dsimp only [FsOuterRouterBudget, fsOuterStepOverhead] at hBdg
  rw [h18, h35] at hBdg
  dsimp only [outerDFXS] at hBdg ⊢
  rw [h20, h42] at hBdg ⊢
  omega

private theorem step_recv_le_outerDFXS {m : ℕ} {qB : FSHdrTag → ℕ}
 (_hℓ : ℓ < 10 ^ 6) (hm : m < q) (hBdg : FsOuterRouterBudget ℓ n q qB) :
    2 * ((2 * m) * 375000000) + 3250000 +
      (((q + 1) * 20000000 + 30000000) + max (490 * n + 65000 * ℓ + 159000000000)
          (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij))) +
      (400 * ℓ + 12000000) ≤ outerDFXS ℓ n q := by
  have h18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have h35 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  have h42 : (2 : ℕ) ^ 42 = 4398046511104 := by norm_num
  dsimp only [FsOuterRouterBudget, fsOuterStepOverhead] at hBdg
  rw [h18, h35] at hBdg
  dsimp only [outerDFXS] at hBdg ⊢
  rw [h20, h42] at hBdg ⊢
  have hdl : max (qB .dl) (qB .ij) ≤ max (max (qB .tr) (qB .ch)) (max (qB .dl) (qB .ij)) := Nat.le_max_right _ _
  have hbranch1 : 2 * ((2 * m) * 375000000) + 3250000 +
        (((q + 1) * 20000000 + 30000000) + (490 * n + 65000 * ℓ + 159000000000)) +
        (400 * ℓ + 12000000) ≤
      600 * n + 1048576 * ℓ + 4398046511104 * (q + 2) := by linarith
  have hbranch2 : 2 * ((2 * m) * 375000000) + 3250000 +
        (((q + 1) * 20000000 + 30000000) + (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij))) +
        (400 * ℓ + 12000000) ≤
      600 * n + 1048576 * ℓ + 4398046511104 * (q + 2) := by linarith
  cases le_total (490 * n + 65000 * ℓ + 159000000000)
      (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij)) with
  | inl h => rw [Nat.max_eq_right h]; exact hbranch2
  | inr h => rw [Nat.max_eq_left h]; exact hbranch1

private theorem step_dl_le_outerDFXS {m : ℕ} {qB : FSHdrTag → ℕ}
 (hℓ : ℓ < 10 ^ 6) (hm : m < q) (hBdg : FsOuterRouterBudget ℓ n q qB) :
    (2 * m) * 375000000 + (((q + 1) * 20000000 + 30000000) + max (490 * n + 65000 * ℓ + 159000000000)
          (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij))) +
      (400 * ℓ + 12000000) ≤ outerDFXS ℓ n q :=
  (by omega : (2 * m) * 375000000 + (((q + 1) * 20000000 + 30000000) + max (490 * n + 65000 * ℓ + 159000000000)
          (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij))) +
      (400 * ℓ + 12000000) ≤
    2 * ((2 * m) * 375000000) + 3250000 +
      (((q + 1) * 20000000 + 30000000) + max (490 * n + 65000 * ℓ + 159000000000)
          (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij))) +
      (400 * ℓ + 12000000)).trans (step_recv_le_outerDFXS hℓ hm hBdg)

private theorem step_ij_le_outerDFXS {m : ℕ} {qB : FSHdrTag → ℕ}
 (hℓ : ℓ < 10 ^ 6) (hm : m < q) (hBdg : FsOuterRouterBudget ℓ n q qB) :
    (2 * m) * 375000000 + (((q + 1) * 20000000 + 30000000) + max (490 * n + 65000 * ℓ + 159000000000)
          (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij))) ≤ outerDFXS ℓ n q :=
  (Nat.le_add_right _ (400 * ℓ + 12000000)).trans (step_dl_le_outerDFXS hℓ hm hBdg)

private theorem step_corr_le_outerDFXS {qB : FSHdrTag → ℕ}
 (hBdg : FsOuterRouterBudget ℓ n q qB) :
    qB .cs ≤ outerDFXS ℓ n q :=
  (by
    omega : qB .cs ≤
    ((q + 1) * 100000000 + 60000000) +
      max 65000 (qB .cs + max (qB .tr) (qB .ch) + (240000 * ℓ + 1200000000))).trans
    (step_send_le_outerDFXS hBdg)

private theorem step_df_le_outerDFXS {m : ℕ} {qB : FSHdrTag → ℕ}
 (hℓ : ℓ < 10 ^ 6) (hm : m < q) (hBdg : FsOuterRouterBudget ℓ n q qB) :
    2 * ((2 * m) * 375000000) + 3250000 +
      (((q + 1) * 20000000 + 30000000) + max (490 * n + 65000 * ℓ + 159000000000)
          (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij))) ≤ outerDFXS ℓ n q :=
  (Nat.le_add_right _ (400 * ℓ + 12000000)).trans (step_recv_le_outerDFXS hℓ hm hBdg)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem adaptRDF_arm0
 (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote)
 (hr : ∃ r1, r₂ = .inl (.inl (.inl (.inl (.inl r1)))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)) :
    Fig8DFRMatch tq (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) ∧
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) := by
  rcases hr with ⟨r1, hrEq, hOut⟩
  exact fig8AdaptRDF_match_and_outBound tq r₂
    (fun _ hEq => by
      rw [hrEq] at hEq
      injection hEq with h1; injection h1 with h2; injection h2 with h3
      injection h3 with h4; injection h4 with h5; rw [h5] at hOut; exact hOut)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem adaptRDF_arm1
 (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote)
 (hr : ∃ r1, r₂ = .inl (.inl (.inl (.inl (.inr r1)))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)) :
    Fig8DFRMatch tq (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) ∧
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) := by
  rcases hr with ⟨r1, hrEq, hOut⟩
  exact fig8AdaptRDF_match_and_outBound tq r₂
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by
      rw [hrEq] at hEq
      injection hEq with h1; injection h1 with h2; injection h2 with h3
      injection h3 with h4; injection h4 with h5; rw [h5] at hOut; exact hOut)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem adaptRDF_arm2
 (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote)
 (hr : ∃ r1, r₂ = .inl (.inl (.inl (.inr r1))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))) :
    Fig8DFRMatch tq (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) ∧
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) := by
  rcases hr with ⟨r1, hrEq, hOut⟩
  exact fig8AdaptRDF_match_and_outBound tq r₂
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
    (fun _ hEq => by
      rw [hrEq] at hEq
      injection hEq with h1; injection h1 with h2; injection h2 with h3
      injection h3 with h4; rw [h4] at hOut; exact hOut)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem adaptRDF_arm3
 (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote)
 (hr : ∃ r1, r₂ = .inl (.inl (.inr r1)) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))) :
    Fig8DFRMatch tq (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) ∧
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) := by
  rcases hr with ⟨r1, hrEq, hOut⟩
  exact fig8AdaptRDF_match_and_outBound tq r₂
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by
      rw [hrEq] at hEq
      injection hEq with h1; injection h1 with h2; injection h2 with h3
      rw [h3] at hOut; exact hOut)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem adaptRDF_arm4
 (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote)
 (hr : ∃ r1, r₂ = .inl (.inr r1) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr r1)) ∧
 (∀ st, r1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)) :
    Fig8DFRMatch tq (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) ∧
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) := by
  rcases hr with ⟨r1, hrEq, hOut, hNone⟩
  exact fig8AdaptRDF_match_and_outBound tq r₂
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
    (fun st hEq => by
      rw [hrEq] at hEq
      injection hEq with h1; injection h1 with h2
      rw [h2] at hOut; exact ⟨hNone st h2, hOut⟩)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem adaptRDF_arm5
 (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote)
 (hr : ∃ r1, r₂ = .inr r1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))) :
    Fig8DFRMatch tq (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) ∧
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) := by
  rcases hr with ⟨r1, hrEq, hOut⟩
  exact fig8AdaptRDF_match_and_outBound tq r₂
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
    (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq) (fun _ hEq => by
      rw [hrEq] at hEq
      injection hEq with h1; rw [h1] at hOut; exact hOut)

end AutoVars

private abbrev ImplECDFStepGoal
    {ℓ w n q : ℕ} (qR sIdx qep_c Δcka l tStar k : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idOf : Party → IdentityKey) (stage authH la : Bool) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
    (tq : (Fig8DFG Pt ℓ).Domain) : Prop :=
  let hw0 := pos_of_ge64 hw64
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (qep_c + 1) qR B0 ($ᵗ (BitVec 256))
  let R : OuterDFFsAdapters.FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0 :=
    redFSAuthDFShiftedPaperMultiGenProg (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l tStar authH la
  ∃ SrcOut : (fig8SrcRDFT ℓ Pt).denote → Prop,
    (∀ r₂, SrcOut r₂ → Fig8DFRMatch tq (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
        (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq))) ∧
    SubstSrcOK K decT hw0 (aEnc ℓ Pt)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W
      M (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la sIdx qR)
      (Γ := [R.σ, (ckaCodecDF ℓ Pt).Q])
      (envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTy (fSortCKA ℓ Pt) R.σ) (b := fig8SrcQDFT ℓ Pt)
        (d := .prod IdKey IdKey) (x := .prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey))
        (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))
      (.snd (.var .zero))
      (fun ρ =>
        FsShiftedReach ℓ w n q maxForwardJumps Pt idOf (k + 1)
          (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧
        (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
      R.handle
      (fun _ v =>
        FsShiftedReach ℓ w n q maxForwardJumps Pt idOf k ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
        SrcOut v.1.1)
      (outerDFXS ℓ n q)

private def sumFst {S : Sig} : Ty S → Ty S
  | .sum a _ => a
  | t => t

private def sumSnd {S : Sig} : Ty S → Ty S
  | .sum _ b => b
  | t => t


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {idOf : Party → IdentityKey}

local notation "rQMacro" => routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem hw_fsFst {O₂ : Ops (sSig)}
 (a : Ty (prngSigAt ℓ Pt)) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u}
 (hw : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) u),
      isWireOnly (liftEnvFst (rStTy := routerStTy ℓ Pt) envMap v) = true :=
  isWireOnly_liftEnvFst hw

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem hw_fs1 {O₂ : Ops (sSig)}
 (a : Ty (prngSigAt ℓ Pt)) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u}
 (hw : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) u),
      isWireOnly (liftEnv1 envMap v) = true :=
  isWireOnly_liftEnv1 hw

private theorem caseSum_inl_noOp_fs
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 : ℕ}
 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
 {a b t : Ty (prngSigAt ℓ Pt)}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (aFig8Ops) Δ u}
 {rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt)}
 (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
 {P : Env Δ → Prop}
 (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum a b))
 {x₀ : (mapTy (fSortCKA ℓ Pt) a).denote}
 {l : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (a :: Γ) t}
 {r : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (b :: Γ) t}
 {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
 {B : ℕ}
 (heNo : noOpExpr e = true)
 (heFit : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc)
 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
 (evalEnvMap envMap ρ))
 (heEq : ∀ ρ, P ρ →
 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
 (evalEnvMap envMap ρ) = .inl x₀)
 (hl : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
 (rQMacro stage la sIdx qR)
 (Γ := a :: Γ) (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) a) envMap) (exprWk1 rExpr)
 (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ) => P (envTl ρ') ∧ envHd ρ' = x₀)
 l (fun ρ' y => Q (envTl ρ') y) B) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (rQMacro stage la sIdx qR)
      envMap rExpr P (.caseSum e l r) Q B :=
  (SubstSrcOK.caseSum_noOp_fs hwEnv e heNo heFit (hl.conseq
      (fun ρ' ⟨hp, hEq⟩ => ⟨hp, by rw [heEq _ hp] at hEq; injection hEq with h; exact h.symm⟩)
      (fun _ _ _ h => h) le_rfl)
    (SubstSrcOK.of_false (B := 0) _ (fun ρ' ⟨hp, hEq⟩ => by rw [heEq _ hp] at hEq; cases hEq))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.max_zero B).le

private theorem caseSum_inr_noOp_fs
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 : ℕ}
 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
 {a b t : Ty (prngSigAt ℓ Pt)}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (aFig8Ops) Δ u}
 {rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt)}
 (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
 {P : Env Δ → Prop}
 (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum a b))
 {x₀ : (mapTy (fSortCKA ℓ Pt) b).denote}
 {l : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (a :: Γ) t}
 {r : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ (b :: Γ) t}
 {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
 {B : ℕ}
 (heNo : noOpExpr e = true)
 (heFit : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc)
 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
 (evalEnvMap envMap ρ))
 (heEq : ∀ ρ, P ρ →
 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
 (evalEnvMap envMap ρ) = .inr x₀)
 (hr : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
 (rQMacro stage la sIdx qR)
 (Γ := b :: Γ) (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) b) envMap) (exprWk1 rExpr)
 (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) b :: Δ) => P (envTl ρ') ∧ envHd ρ' = x₀)
 r (fun ρ' y => Q (envTl ρ') y) B) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e')
      (rQMacro stage la sIdx qR)
      envMap rExpr P (.caseSum e l r) Q B :=
  (SubstSrcOK.caseSum_noOp_fs hwEnv e heNo heFit
    (SubstSrcOK.of_false (B := 0) _ (fun ρ' ⟨hp, hEq⟩ => by rw [heEq _ hp] at hEq; cases hEq))
    (hr.conseq (fun ρ' ⟨hp, hEq⟩ => ⟨hp, by rw [heEq _ hp] at hEq; injection hEq with h; exact h.symm⟩)
      (fun _ _ _ h => h) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_max B).le

end AutoVars

local macro "step_inl " hw:term " => " hEq:term : tactic =>
  `(tactic| (apply caseSum_inl_noOp_fs; { exact $hw }; { rfl }; { intro _ _ _; trivial }; { exact $hEq }))

local macro "step_inr " hw:term " => " hEq:term : tactic =>
  `(tactic| (apply caseSum_inr_noOp_fs; { exact $hw }; { rfl }; { intro _ _ _; trivial }; { exact $hEq }))

local macro "finish_ret " hw:term " => " hQ:term : tactic =>
  `(tactic| (apply ret_noOp_fs; { exact $hw }; { simp [isWireOnly, exprWk1, RedFSAuthBody.isWireOnly_renameM] }; { rfl }; { intro _ _ _; exact ⟨trivial, trivial⟩ }; { exact $hQ }))


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sEnc" => aEnc ℓ Pt

private theorem implECDF_arms01
 {qR sIdx qep_c Δcka l tStar k : ℕ}
 (idOf : Party → IdentityKey) (stage authH la : Bool)
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hqR : qR ≤ 2 * q + 2) (hsIdx : sIdx < q) (hk : k < q)
 (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6)
 (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
 (pos_of_ge64 hw64))
 (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
 (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
 (tq : (Fig8DFG Pt ℓ).Domain) (hQin : outerDFQinOf Pt ℓ w n tq)
 (htq : (∃ x, tq = .inl (.inl (.inl (.inl (.inl x))))) ∨ (∃ x, tq = .inl (.inl (.inl (.inl (.inr x)))))) :
    ImplECDFStepGoal qR sIdx qep_c Δcka l tStar k C K Dh encPt encT decT lam idOf
      stage authH la hw64 hw192 hfin tq := by
  unfold ImplECDFStepGoal
  intro hw0 B0 M R
  let m := q - (k + 1)
  have hm : m < q := by omega
  have hmk : q - k = m + 1 := by omega
  have hmf : maxForwardJumps = 25000 := rfl
  have hB0Fit : Fits w (B0 + maxForwardJumps) := fits_of_lt64 hw64 (by dsimp only [B0]; rw [hmf]; nlinarith)
  have hOps := fsMultiOpCerts_concrete hw64 hw192 hSlot hPt hfin idOf hB0Fit
  have hBdg := fsOuterRouterBudget_holds (n := n) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (lam := lam) idOf hw64 hℓ hqR
  obtain ⟨hBK, _⟩ := fsMultiRouterBudget_of_slotHeadroom hw64 hq32 hqR hsIdx hSlot
  have hHk := hooksFSMultiC_substSOK (qep' := qep_c + 1) (Δcka := Δcka) (l := l) (tStar := tStar)
    (m := m) idOf stage authH la hw64 hw192 hℓ hq32 hqR hsIdx hm hΔ
    (by omega) (by omega) hSlot hPt hfin
  have h2Fit : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hLFit : Fits w (q + 1) := fits_of_lt64 hw64 (by omega)
  have hQepFit : Fits w (qep_c + 1) := fits_of_lt64 hw64 (by omega)
  have hEp1Fit : Fits w (2 * q + 8 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpDFit : Fits w (2 * q + 8 + (2 + Δcka)) := fits_of_lt64 hw64 (by omega)
  have hIdx1Fit : Fits w (m + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hU1Fit : Fits w (2 * m + 1) := fits_of_lt64 hw64 (by omega)
  have hU2Fit : Fits w (2 * m + 2) := fits_of_lt64 hw64 (by omega)
  let pol : Policy := (⟨true, some (l - 1), tStar⟩ : Mode).policy
  have hPolStar : Fits w pol.tStar := fits_of_lt64 hw64 (by dsimp only [pol, Mode.policy]; omega)
  have hPolTL : ∀ x, pol.tL = some x → Fits w x := by
    intro x hx; dsimp only [pol, Mode.policy] at hx; injection hx with h; subst h
    exact fits_of_lt64 hw64 (by omega)
  let cfg := modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) ⟨true, some (l - 1), tStar⟩
  let env0 := envTop3 (O := aFig8Ops) (a := mapTy (fSortCKA ℓ Pt) R.σ) (b := fig8SrcQDFT ℓ Pt)
    (d := .prod IdKey IdKey) (x := .prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey))
    (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)
  have hw0Env : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      [R.σ, (ckaCodecDF ℓ Pt).Q]) u), isWireOnly (env0 v) = true :=
    OuterDFFsAdapters.isWireOnly_envTop3
  let qT0 : Ty (prngSigAt ℓ Pt) := (ckaCodecDF ℓ Pt).Q
  let qT1 := sumFst qT0
  let qT2 := sumFst qT1
  let qT3 := sumFst qT2
  let qT4 := sumFst qT3
  have hw1 := hw_fsFst (.prod R.σ qT0) hw0Env
  have hw2 := hw_fs1 qT1 hw1
  have hw2p := hw_fsFst (.prod R.σ qT1) hw2
  have hw3 := hw_fs1 qT2 hw2p
  have hw4 := hw_fs1 qT3 hw3
  have hw5 := hw_fs1 qT4 hw4
  rcases htq with ⟨⟨p, ⟨pub, msg⟩, rOpt⟩, rfl⟩ | ⟨⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, rOpt⟩, rfl⟩
  · -- Arm 0: `.transmit`
    have hUnp := outerDFQin_tr_unpack hBK.fits_cap p pub msg rOpt hQin
    refine ⟨fun r₂ => ∃ r1, r₂ = .inl (.inl (.inl (.inl (.inl r1)))) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1),
      adaptRDF_arm0 _, ?_⟩
    refine substSrcOK_withValFitsW_conseq (M := M) (t := .prod (ckaCodecDF ℓ Pt).R R.σ) (rStTy := routerStTy ℓ Pt)
      (fun _ v =>
        FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
          (2 * m + 2) (m + 1) (2 * m + 2) v.1.2.2.1 v.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1 + 1) (2 ^ 60) (2 * m + 2)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
          (FsRecOK ℓ q n Pt) v.1.2.1 ∧
        (∃ r1, v.1.1 = .inl (.inl (.inl (.inl (.inl r1)))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)))
      ?_ ?_ (step_send_le_outerDFXS hBdg)
    · dsimp only [R, redFSAuthDFShiftedPaperMultiGenProg, implECDFShiftedPaperGen, implECShiftedPaperGen]
      apply le_work_fs_inl
      · refine SubstSrcOK.bind_fs (Qa := fun ρ tup =>
            tup.1 = ((envHd ρ).1, adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc
              (.inl (.inl (.inl (.inl (.inl (p, (pub, msg), rOpt)))))))) ∧
            tup.2 = (envHd ρ).2)
          (ret_noOp_fs hw0Env rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
            (fun ρ hp _ => by
              rcases ρ with _ | ⟨⟨es, r0⟩, _ | ⟨⟨q0, _⟩, _ | ⟨⟨aux, _⟩, _⟩⟩⟩
              exact ⟨Prod.ext rfl hp.2.1, rfl⟩)) ?_
        step_inl hw1 => (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]; exact congrArg Prod.snd hp1.2.1)
        refine SubstSrcOK.bind_fs (Qa := fun _ yr =>
            FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
            GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1 + 1) (2 ^ 60) (2 * m + 2)
              (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
              (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
            (∃ r1, yr.1.1 = .inl (.inl (.inl (.inl r1))) ∧
              Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1))) ?_ ?_
        · refine SubstSrcOK.bind_fs (Qa := fun ρ2 tup1 =>
              tup1.1 = ((envHd (envTl ρ2)).1.1, envHd ρ2) ∧
              tup1.2 = (envHd (envTl ρ2)).2)
            (by finish_ret hw2 => (fun ρ2 _ _ => by
                rcases ρ2 with _ | ⟨qBase, _ | ⟨⟨tup0, r0⟩, _⟩⟩
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                exact ⟨rfl, rfl⟩)) ?_
          step_inl hw2p => (fun ρ2p hp2p => by rcases ρ2p with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; rw [evalEnvMap_liftEnvFst]; exact (congrArg Prod.snd hp2p.2.1).trans hp2p.1.2)
          step_inl hw3 => (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact congrArg id hp3.2)
          step_inl hw4 => (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact congrArg id hp4.2)
          step_inl hw5 => (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact congrArg id hp5.2)
          have hw6 := hw_fs1 (sumFst qT4) hw5
          refine SubstSrcOK.bind_fs (Qa := fun _ yr =>
              FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
              GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1 + 1) (2 ^ 60) (2 * m + 2)
                (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
                (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
              Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl yr.1.1)) ?_ (by
            finish_ret (isWireOnly_liftEnvFst hw6) => (fun ρ7 hp7 _ => by
                rcases ρ7 with _ | ⟨⟨⟨r1, es'⟩, rOut⟩, _⟩
                exact ⟨hp7.2.1, hp7.2.2.1, ⟨r1, rfl, hp7.2.2.2⟩⟩))
          refine transmitEC_substSrcOK hOps hHk pol hℓ hPt h2Fit hLFit hQepFit hEp1Fit hEpDFit hIdx1Fit
            hU2Fit hPolStar hPolTL (by omega) (by omega) (by omega) _ _ _ _ ?_ ?_ rfl rfl ?_ ?_
          · exact hw6
          · simp [isWireOnly, exprWk1, RedFSAuthBody.isWireOnly_renameM]
          · intro ρ6 hp6
            rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ0⟩⟩⟩⟩⟩⟩⟩
            rcases ρ0 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨aux, _⟩, _⟩⟩⟩
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            exact hp6.1.1.1.1.1.1.1.2.2
          · intro ρ6 hp6 _
            rcases ρ6 with _ | ⟨arg, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup1, r1⟩, _ | ⟨_, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩⟩⟩⟩⟩⟩
            have hReach := hp6.1.1.1.1.1.1.1.1
            have htup0 := hp6.1.1.1.1.1.1.2
            have htup1 := hp6.1.1.1.1.2
            have harg : arg = (partyEnc p, (ReductionDsl.lpubV pub, msg), rOpt) := hp6.2
            subst harg
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
            simp only [envTl_cons, envHd_cons] at hReach htup0 htup1
            have hrEq : r1 = (envHd ρ0).2 := htup1.2.trans htup0.2
            have hesEq : tup1.1 = (envHd ρ0).1 := (congrArg Prod.fst htup1.1).trans (congrArg Prod.fst htup0.1)
            refine ⟨trivial, trivial, ?_, ?_, hUnp.1⟩
            · simp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval,
                RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]
              exact hReach.2.2.2.2
            · simp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval,
                RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq]
              exact hReach.2.2.2.1
        · finish_ret (isWireOnly_liftEnvFst hw2) => (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨⟨⟨r0, es'⟩, rOut⟩, _⟩
              rcases hp3.2.2.2 with ⟨r1, hr1, hOut⟩
              exact ⟨hp3.2.1, hp3.2.2.1, ⟨r1, congrArg Sum.inl hr1, hOut⟩⟩)
    · intro _ v _ ⟨⟨hStep, hGs, hOut⟩, hv⟩
      dsimp only [FsShiftedReach]; rw [hmk]
      exact ⟨⟨hv.1.2, rfl, hv.2, hGs.mono le_rfl le_rfl le_rfl le_rfl (fun _ h => h),
        fsShiftedStepInv_mono_tbl (by omega) hStep⟩, hOut⟩
  · -- Arm 1: `.challenge` (no-challenge config: `0` work!)
    refine ⟨fun r₂ => ∃ r1, r₂ = .inl (.inl (.inl (.inl (.inr r1)))) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1),
      adaptRDF_arm1 _, ?_⟩
    refine substSrcOK_withValFitsW_conseq (M := M) (t := .prod (ckaCodecDF ℓ Pt).R R.σ) (rStTy := routerStTy ℓ Pt)
      (fun _ v =>
        FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
          (2 * m + 1) m (2 * m) v.1.2.2.1 v.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps))
          (FsRecOK ℓ q n Pt) v.1.2.1 ∧
        (∃ r1, v.1.1 = .inl (.inl (.inl (.inl (.inr r1)))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)))
      ?_ ?_ (Nat.zero_le _)
    · dsimp only [R, redFSAuthDFShiftedPaperMultiGenProg, implECDFShiftedPaperGen, implECShiftedPaperGen]
      apply le_work_fs_inl
      refine SubstSrcOK.bind_fs (Qa := fun ρ tup =>
          tup.1 = ((envHd ρ).1, adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc
            (.inl (.inl (.inl (.inl (.inr (p, (pub0, m0), (pub1, m1), rOpt)))))))) ∧
          tup.2 = (envHd ρ).2)
        (ret_noOp_fs hw0Env rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ hp _ => by
            rcases ρ with _ | ⟨⟨es, r0⟩, _ | ⟨⟨q0, _⟩, _ | ⟨⟨aux, _⟩, _⟩⟩⟩
            exact ⟨Prod.ext rfl hp.2.1, rfl⟩)) ?_
      step_inl hw1 => (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]; exact congrArg Prod.snd hp1.2.1)
      refine SubstSrcOK.bind_fs (Qa := fun _ yr =>
          FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 1) m (2 * m) yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps))
            (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          (∃ r1, yr.1.1 = .inl (.inl (.inl (.inr r1))) ∧
            Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1))) ?_ ?_
      · refine SubstSrcOK.bind_fs (Qa := fun ρ2 tup1 =>
            tup1.1 = ((envHd (envTl ρ2)).1.1, envHd ρ2) ∧
            tup1.2 = (envHd (envTl ρ2)).2)
          (by finish_ret hw2 => (fun ρ2 _ _ => by
              rcases ρ2 with _ | ⟨qBase, _ | ⟨⟨tup0, r0⟩, _⟩⟩
              rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
              exact ⟨rfl, rfl⟩)) ?_
        step_inl hw2p => (fun ρ2p hp2p => by rcases ρ2p with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; rw [evalEnvMap_liftEnvFst]; exact (congrArg Prod.snd hp2p.2.1).trans hp2p.1.2)
        step_inl hw3 => (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact congrArg id hp3.2)
        step_inl hw4 => (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact congrArg id hp4.2)
        step_inr hw5 => (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact congrArg id hp5.2)
        have hw6 := hw_fs1 (sumSnd qT4) hw5
        refine SubstSrcOK.bind_fs (Qa := fun _ yr =>
            FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 1) m (2 * m) yr.1.2.2.1 yr.2 ∧
            GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
              (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps))
              (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
            Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl yr.1.1)) ?_ (by
          finish_ret (isWireOnly_liftEnvFst hw6) => (fun ρ7 hp7 _ => by
              rcases ρ7 with _ | ⟨⟨⟨r1, es'⟩, rOut⟩, _⟩
              exact ⟨hp7.2.1, hp7.2.2.1, ⟨r1, rfl, hp7.2.2.2⟩⟩))
        refine challEC_noChall_substSrcOK (hooksFSMultiC (q + 1) B0 Δcka ⟨authH, some (l - 1), tStar⟩ false la)
          cfg pol (fun _ => rfl) h2Fit hQepFit hEp1Fit hEpDFit hU1Fit (by omega)
          _ _ _ _ ?_ ?_ rfl rfl ?_
        · exact hw6
        · simp [isWireOnly, exprWk1, RedFSAuthBody.isWireOnly_renameM]
        · intro ρ6 hp6 _
          rcases ρ6 with _ | ⟨arg, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup1, r1⟩, _ | ⟨_, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩⟩⟩⟩⟩⟩
          have hReach := hp6.1.1.1.1.1.1.1.1
          have htup0 := hp6.1.1.1.1.1.1.2
          have htup1 := hp6.1.1.1.1.2
          simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
          simp only [envTl_cons, envHd_cons] at hReach htup0 htup1
          have hrEq : r1 = (envHd ρ0).2 := htup1.2.trans htup0.2
          have hesEq : tup1.1 = (envHd ρ0).1 := (congrArg Prod.fst htup1.1).trans (congrArg Prod.fst htup0.1)
          refine ⟨trivial, trivial, ?_, ?_⟩
          · simp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval,
              RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]
            exact hReach.2.2.2.2
          · simp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval,
              RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq]
            exact hReach.2.2.2.1
      · finish_ret (isWireOnly_liftEnvFst hw2) => (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨⟨⟨r0, es'⟩, rOut⟩, _⟩
            rcases hp3.2.2.2 with ⟨r1, hr1, hOut⟩
            exact ⟨hp3.2.1, hp3.2.2.1, ⟨r1, congrArg Sum.inl hr1, hOut⟩⟩)
    · intro _ v _ ⟨⟨hStep, hGs, hOut⟩, hv⟩
      dsimp only [FsShiftedReach]; rw [hmk]
      have hVpMono : ∀ vp, FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps) vp →
          FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps) vp :=
        fun _ h => h.mono (Nat.le_succ _) (Nat.le_succ _) (by rw [hmf]; nlinarith)
      exact ⟨⟨hv.1.2, rfl, hv.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) hVpMono,
        fsShiftedStepInv_mono_tbl (by omega) (hHk.hr12 _ _ (hHk.hr01 _ _ hStep))⟩, hOut⟩

private theorem implECDF_arms23
 {qR sIdx qep_c Δcka l tStar k : ℕ}
 (idOf : Party → IdentityKey) (stage authH la : Bool)
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hqR : qR ≤ 2 * q + 2) (hsIdx : sIdx < q) (hk : k < q)
 (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6)
 (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
 (pos_of_ge64 hw64))
 (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
 (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
 (tq : (Fig8DFG Pt ℓ).Domain) (hQin : outerDFQinOf Pt ℓ w n tq)
 (htq : (∃ x, tq = .inl (.inl (.inl (.inr x)))) ∨ (∃ x, tq = .inl (.inl (.inr x)))) :
    ImplECDFStepGoal qR sIdx qep_c Δcka l tStar k C K Dh encPt encT decT lam idOf
      stage authH la hw64 hw192 hfin tq := by
  unfold ImplECDFStepGoal
  intro _hw0 B0 M R
  let m := q - (k + 1)
  have hm : m < q := by omega
  have hmk : q - k = m + 1 := by omega
  have hmf : maxForwardJumps = 25000 := rfl
  have hB0Fit : Fits w (B0 + maxForwardJumps) := fits_of_lt64 hw64 (by dsimp only [B0]; rw [hmf]; nlinarith)
  have hOps := fsMultiOpCerts_concrete hw64 hw192 hSlot hPt hfin idOf hB0Fit
  have hBdg := fsOuterRouterBudget_holds (n := n) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (lam := lam) idOf hw64 hℓ hqR
  obtain ⟨_, hBIn72⟩ := fsMultiRouterBudget_of_slotHeadroom hw64 hq32 hqR hsIdx hSlot
  have hInFit : Fits w (fsAuthCapIn ℓ n) := fits_mono (Nat.le_add_right _ 72) hBIn72.fits_cap
  have hHk := hooksFSMultiC_substSOK (qep' := qep_c + 1) (Δcka := Δcka) (l := l) (tStar := tStar)
    (m := m) idOf stage authH la hw64 hw192 hℓ hq32 hqR hsIdx hm hΔ
    (by omega) (by omega) hSlot hPt hfin
  have h2Fit : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hL1Fit : Fits w (q + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hQep1Fit : Fits w (qep_c + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpFit : Fits w (2 * q + 8) := fits_of_lt64 hw64 (by omega)
  have hEpD2Fit : Fits w (2 * q + 8 + (2 + Δcka) + 2) := fits_of_lt64 hw64 (by omega)
  have htStarFit : Fits w tStar := fits_of_lt64 hw64 (by omega)
  have hSkipFit : Fits w (2 ^ 60 + maxForwardJumps + 1) := fits_of_lt64 hw64 (by rw [hmf]; norm_num)
  let cfg := modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) ⟨true, some (l - 1), tStar⟩
  have hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true := by
    intro Γ' e he; simp [cfg, modeCfgEC, noOpExpr, he]
  have hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM := by
    intro Γ' e ρM he; exact ⟨he, htStarFit⟩
  let env0 := envTop3 (O := aFig8Ops) (a := mapTy (fSortCKA ℓ Pt) R.σ) (b := fig8SrcQDFT ℓ Pt)
    (d := .prod IdKey IdKey) (x := .prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey))
    (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)
  have hw0Env : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      [R.σ, (ckaCodecDF ℓ Pt).Q]) u), isWireOnly (env0 v) = true :=
    OuterDFFsAdapters.isWireOnly_envTop3
  let qT0 : Ty (prngSigAt ℓ Pt) := (ckaCodecDF ℓ Pt).Q
  let qT1 := sumFst qT0
  let qT2 := sumFst qT1
  let qT3 := sumFst qT2
  have hw1 := hw_fsFst (.prod R.σ qT0) hw0Env
  have hw2 := hw_fs1 qT1 hw1
  have hw2p := hw_fsFst (.prod R.σ qT1) hw2
  have hw3 := hw_fs1 qT2 hw2p
  rcases htq with ⟨⟨p, c⟩, rfl⟩ | ⟨⟨p, c⟩, rfl⟩
  · -- Arm 2: `.deliver`
    have hw4 := hw_fs1 qT3 hw3
    have hUnp := outerDFQin_dl_unpack hInFit hPt p c hQin
    refine ⟨fun r₂ => ∃ r1, r₂ = .inl (.inl (.inl (.inr r1))) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1)),
      adaptRDF_arm2 _, ?_⟩
    refine substSrcOK_withValFitsW_conseq (M := M) (t := .prod (ckaCodecDF ℓ Pt).R R.σ) (rStTy := routerStTy ℓ Pt)
      (fun _ v =>
        FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
          (2 * m + 2) (m + 1) (2 * m + 2) v.1.2.2.1 v.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
          (FsRecOK ℓ q n Pt) v.1.2.1 ∧
        (∃ r1, v.1.1 = .inl (.inl (.inl (.inr r1))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))))
      ?_ ?_ (step_dl_le_outerDFXS hℓ hm hBdg)
    · dsimp only [R, redFSAuthDFShiftedPaperMultiGenProg, implECDFShiftedPaperGen, implECShiftedPaperGen]
      apply le_work_fs_inl
      · refine SubstSrcOK.bind_fs (Qa := fun ρ tup =>
            tup.1 = ((envHd ρ).1, adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc (.inl (.inl (.inl (.inr (p, c))))))) ∧
            tup.2 = (envHd ρ).2)
          (ret_noOp_fs hw0Env rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
            (fun ρ hp _ => by
              rcases ρ with _ | ⟨⟨es, r0⟩, _ | ⟨⟨q0, _⟩, _ | ⟨⟨aux, _⟩, _⟩⟩⟩
              exact ⟨Prod.ext rfl hp.2.1, rfl⟩)) ?_
        step_inl hw1 => (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]; exact congrArg Prod.snd hp1.2.1)
        refine SubstSrcOK.bind_fs (Qa := fun _ yr =>
            FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
            GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
              (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
              (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
            (∃ r1, yr.1.1 = .inl (.inl (.inr r1)) ∧
              Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1)))) ?_ ?_
        · refine SubstSrcOK.bind_fs (Qa := fun ρ2 tup1 =>
              tup1.1 = ((envHd (envTl ρ2)).1.1, envHd ρ2) ∧
              tup1.2 = (envHd (envTl ρ2)).2)
            (by finish_ret hw2 => (fun ρ2 _ _ => by
                rcases ρ2 with _ | ⟨qBase, _ | ⟨⟨tup0, r0⟩, _⟩⟩
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                exact ⟨rfl, rfl⟩)) ?_
          step_inl hw2p => (fun ρ2p hp2p => by rcases ρ2p with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; rw [evalEnvMap_liftEnvFst]; exact (congrArg Prod.snd hp2p.2.1).trans hp2p.1.2)
          step_inl hw3 => (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact congrArg id hp3.2)
          step_inr hw4 => (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact congrArg id hp4.2)
          have hw5 := hw_fs1 (sumSnd qT3) hw4
          refine SubstSrcOK.bind_fs (Qa := fun _ yr =>
              FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
              GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
                (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
                (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
              Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1))) ?_ (by
            finish_ret (isWireOnly_liftEnvFst hw5) => (fun ρ6 hp6 _ => by
                rcases ρ6 with _ | ⟨⟨⟨r1, es'⟩, rOut⟩, _⟩
                exact ⟨hp6.2.1, hp6.2.2.1, ⟨r1, rfl, hp6.2.2.2⟩⟩))
          refine deliverEC_substSrcOK hw64 hℓ hPt hOps cfg hHk h2Fit hL1Fit hEpFit hSkipFit
            _ _ _ _ ?_ ?_ rfl rfl ?_ ?_
          · exact hw5
          · simp [isWireOnly, exprWk1, RedFSAuthBody.isWireOnly_renameM]
          · intro ρ5 hp5
            rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ0⟩⟩⟩⟩⟩⟩
            rcases ρ0 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨aux, _⟩, _⟩⟩⟩
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            exact hp5.1.1.1.1.1.1.2.2
          · intro ρ5 hp5 _
            rcases ρ5 with _ | ⟨arg, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup1, r1⟩, _ | ⟨_, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩⟩⟩⟩⟩
            have hReach := hp5.1.1.1.1.1.1.1
            have htup0 := hp5.1.1.1.1.1.2
            have htup1 := hp5.1.1.1.2
            have harg : arg = (partyEnc p, (c.1.1, c.1.2), ReductionDsl.lctV c.2) := hp5.2
            subst harg
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
            simp only [envTl_cons, envHd_cons] at hReach htup0 htup1
            have hrEq : r1 = (envHd ρ0).2 := htup1.2.trans htup0.2
            have hesEq : tup1.1 = (envHd ρ0).1 := (congrArg Prod.fst htup1.1).trans (congrArg Prod.fst htup0.1)
            refine ⟨trivial, trivial, ?_, ?_, hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2⟩
            · simp only [compilePureAuxExpr, mapVarAux, Expr.v3, Expr.eval,
                RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]
              exact hReach.2.2.2.2
            · simp only [compilePureAuxExpr, mapVarAux, Expr.v3, Expr.eval,
                RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq]
              exact hReach.2.2.2.1
        · finish_ret (isWireOnly_liftEnvFst hw2) => (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨⟨⟨r0, es'⟩, rOut⟩, _⟩
              rcases hp3.2.2.2 with ⟨r1, hr1, hOut⟩
              exact ⟨hp3.2.1, hp3.2.2.1, ⟨r1, congrArg Sum.inl hr1, hOut⟩⟩)
    · intro _ v _ ⟨⟨hStep, hGs, hOut⟩, hv⟩
      dsimp only [FsShiftedReach]; rw [hmk]
      exact ⟨⟨hv.1.2, rfl, hv.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h),
        fsShiftedStepInv_mono_tbl (by omega) hStep⟩, hOut⟩
  · -- Arm 3: `.inject`
    have hUnp := outerDFQin_ij_unpack hInFit hPt p c hQin
    refine ⟨fun r₂ => ∃ r1, r₂ = .inl (.inl (.inr r1)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1)),
      adaptRDF_arm3 _, ?_⟩
    refine substSrcOK_withValFitsW_conseq (M := M) (t := .prod (ckaCodecDF ℓ Pt).R R.σ) (rStTy := routerStTy ℓ Pt)
      (fun _ v =>
        FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
          (2 * m + 2) (m + 1) (2 * m + 2) v.1.2.2.1 v.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
          (FsRecOK ℓ q n Pt) v.1.2.1 ∧
        (∃ r1, v.1.1 = .inl (.inl (.inr r1)) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))))
      ?_ ?_ (step_ij_le_outerDFXS hℓ hm hBdg)
    · dsimp only [R, redFSAuthDFShiftedPaperMultiGenProg, implECDFShiftedPaperGen, implECShiftedPaperGen]
      apply le_work_fs_inl
      · refine SubstSrcOK.bind_fs (Qa := fun ρ tup =>
            tup.1 = ((envHd ρ).1, adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc (.inl (.inl (.inr (p, c)))))) ∧
            tup.2 = (envHd ρ).2)
          (ret_noOp_fs hw0Env rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
            (fun ρ hp _ => by
              rcases ρ with _ | ⟨⟨es, r0⟩, _ | ⟨⟨q0, _⟩, _ | ⟨⟨aux, _⟩, _⟩⟩⟩
              exact ⟨Prod.ext rfl hp.2.1, rfl⟩)) ?_
        step_inl hw1 => (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]; exact congrArg Prod.snd hp1.2.1)
        refine SubstSrcOK.bind_fs (Qa := fun _ yr =>
            FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
            GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
              (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
              (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
            (∃ r1, yr.1.1 = .inl (.inr r1) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1)))) ?_ ?_
        · refine SubstSrcOK.bind_fs (Qa := fun ρ2 tup1 =>
              tup1.1 = ((envHd (envTl ρ2)).1.1, envHd ρ2) ∧
              tup1.2 = (envHd (envTl ρ2)).2)
            (by finish_ret hw2 => (fun ρ2 _ _ => by
                rcases ρ2 with _ | ⟨qBase, _ | ⟨⟨tup0, r0⟩, _⟩⟩
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                exact ⟨rfl, rfl⟩)) ?_
          step_inl hw2p => (fun ρ2p hp2p => by rcases ρ2p with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; rw [evalEnvMap_liftEnvFst]; exact (congrArg Prod.snd hp2p.2.1).trans hp2p.1.2)
          step_inr hw3 => (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact congrArg id hp3.2)
          have hw4 := hw_fs1 (sumSnd qT2) hw3
          refine SubstSrcOK.bind_fs (Qa := fun _ yr =>
              FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
              GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
                (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
                (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
              Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1))) ?_ (by
            finish_ret (isWireOnly_liftEnvFst hw4) => (fun ρ5 hp5 _ => by
                rcases ρ5 with _ | ⟨⟨⟨r1, es'⟩, rOut⟩, _⟩
                exact ⟨hp5.2.1, hp5.2.2.1, ⟨r1, rfl, hp5.2.2.2⟩⟩))
          refine injectECGen_substSrcOK (!authH) hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk
            h2Fit hL1Fit hQep1Fit hEpD2Fit htStarFit
            _ _ _ _ ?_ ?_ rfl rfl ?_ ?_
          · exact hw4
          · simp [isWireOnly, exprWk1, RedFSAuthBody.isWireOnly_renameM]
          · intro ρ4 hp4
            rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ0⟩⟩⟩⟩⟩
            rcases ρ0 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨aux, _⟩, _⟩⟩⟩
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            exact hp4.1.1.1.1.1.2.2
          · intro ρ4 hp4 _
            rcases ρ4 with _ | ⟨arg, _ | ⟨_, _ | ⟨⟨tup1, r1⟩, _ | ⟨_, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩⟩⟩⟩
            have hReach := hp4.1.1.1.1.1.1
            have htup0 := hp4.1.1.1.1.2
            have htup1 := hp4.1.1.2
            have harg : arg = (partyEnc p, (c.1.1, c.1.2), ReductionDsl.lctV c.2) := hp4.2
            subst harg
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
            simp only [envTl_cons, envHd_cons] at hReach htup0 htup1
            have hrEq : r1 = (envHd ρ0).2 := htup1.2.trans htup0.2
            have hesEq : tup1.1 = (envHd ρ0).1 := (congrArg Prod.fst htup1.1).trans (congrArg Prod.fst htup0.1)
            refine ⟨trivial, trivial, ?_, ?_, hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2⟩
            · simp only [compilePureAuxExpr, mapVarAux, Expr.v2, Expr.eval,
                RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]
              exact hReach.2.2.2.2
            · simp only [compilePureAuxExpr, mapVarAux, Expr.v2, Expr.eval,
                RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq]
              exact hReach.2.2.2.1
        · finish_ret (isWireOnly_liftEnvFst hw2) => (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨⟨⟨r0, es'⟩, rOut⟩, _⟩
              rcases hp3.2.2.2 with ⟨r1, hr1, hOut⟩
              exact ⟨hp3.2.1, hp3.2.2.1, ⟨r1, congrArg Sum.inl hr1, hOut⟩⟩)
    · intro _ v _ ⟨⟨hStep, hGs, hOut⟩, hv⟩
      dsimp only [FsShiftedReach]; rw [hmk]
      exact ⟨⟨hv.1.2, rfl, hv.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h),
        fsShiftedStepInv_mono_tbl (by omega) hStep⟩, hOut⟩

private theorem implECDF_arms45
 {qR sIdx qep_c Δcka l tStar k : ℕ}
 (idOf : Party → IdentityKey) (stage authH la : Bool)
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hqR : qR ≤ 2 * q + 2) (hsIdx : sIdx < q) (hk : k < q)
 (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6)
 (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
 (pos_of_ge64 hw64))
 (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
 (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
 (tq : (Fig8DFG Pt ℓ).Domain) (hQin : outerDFQinOf Pt ℓ w n tq)
 (htq : (∃ p, tq = .inl (.inr p)) ∨ (∃ x, tq = .inr x)) :
    ImplECDFStepGoal qR sIdx qep_c Δcka l tStar k C K Dh encPt encT decT lam idOf
      stage authH la hw64 hw192 hfin tq := by
  unfold ImplECDFStepGoal
  intro hw0 B0 M R
  let m := q - (k + 1)
  have hm : m < q := by omega
  have hmk : q - k = m + 1 := by omega
  have hmf : maxForwardJumps = 25000 := rfl
  have hB0Fit : Fits w (B0 + maxForwardJumps) := fits_of_lt64 hw64 (by dsimp only [B0]; rw [hmf]; nlinarith)
  have hOps := fsMultiOpCerts_concrete hw64 hw192 hSlot hPt hfin idOf hB0Fit
  have hc := routerQueryCert_concrete idOf stage la hw64 hw192 hq32 hqR hsIdx hSlot hPt hfin
  have hBdg := fsOuterRouterBudget_holds (n := n) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (lam := lam) idOf hw64 hℓ hqR
  have hAns := fsChalAnsOK_opCap (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
  obtain ⟨_, hBIn72⟩ := fsMultiRouterBudget_of_slotHeadroom hw64 hq32 hqR hsIdx hSlot
  have hInFit : Fits w (fsAuthCapIn ℓ n) := fits_mono (Nat.le_add_right _ 72) hBIn72.fits_cap
  have hHk := hooksFSMultiC_substSOK (qep' := qep_c + 1) (Δcka := Δcka) (l := l) (tStar := tStar)
    (m := m) idOf stage authH la hw64 hw192 hℓ hq32 hqR hsIdx hm hΔ
    (by omega) (by omega) hSlot hPt hfin
  have h2Fit : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hLFit : Fits w (q + 1) := fits_of_lt64 hw64 (by omega)
  have hL1Fit : Fits w (q + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hQep1Fit : Fits w (qep_c + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hEp1Fit : Fits w (2 * q + 8 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpD2Fit : Fits w (2 * q + 8 + (2 + Δcka) + 2) := fits_of_lt64 hw64 (by omega)
  have hU1Fit : Fits w (2 * m + 1) := fits_of_lt64 hw64 (by omega)
  have hlFit : Fits w l := fits_of_lt64 hw64 (by omega)
  have hsIdxFit : Fits w sIdx := fits_of_lt64 hw64 (by omega)
  have htStarFit : Fits w tStar := fits_of_lt64 hw64 (by omega)
  let pol : Policy := (⟨true, some (l - 1), tStar⟩ : Mode).policy
  have hPolStar : Fits w pol.tStar := fits_of_lt64 hw64 (by dsimp only [pol, Mode.policy]; omega)
  have hPolTL : ∀ x, pol.tL = some x → Fits w x := by
    intro x hx; dsimp only [pol, Mode.policy] at hx; injection hx with h; subst h
    exact fits_of_lt64 hw64 (by omega)
  let cfg := modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) ⟨true, some (l - 1), tStar⟩
  have hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true := by
    intro Γ' e he; simp [cfg, modeCfgEC, noOpExpr, he]
  have hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM := by
    intro Γ' e ρM he; exact ⟨he, htStarFit⟩
  let env0 := envTop3 (O := aFig8Ops) (a := mapTy (fSortCKA ℓ Pt) R.σ) (b := fig8SrcQDFT ℓ Pt)
    (d := .prod IdKey IdKey) (x := .prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey))
    (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)
  have hw0Env : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      [R.σ, (ckaCodecDF ℓ Pt).Q]) u), isWireOnly (env0 v) = true :=
    OuterDFFsAdapters.isWireOnly_envTop3
  let qT0 : Ty (prngSigAt ℓ Pt) := (ckaCodecDF ℓ Pt).Q
  let qT1 := sumFst qT0
  have hw1 := hw_fsFst (.prod R.σ qT0) hw0Env
  rcases htq with ⟨p, rfl⟩ | ⟨⟨p, c0, c1⟩, rfl⟩
  · -- Arm 4: `.corrupt`
    have hw2 := hw_fs1 qT1 hw1
    have hw2p := hw_fsFst (.prod R.σ qT1) hw2
    refine ⟨fun r₂ => ∃ r1, r₂ = .inl (.inr r1) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr r1)) ∧
      (∀ st, r1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none),
      adaptRDF_arm4 _, ?_⟩
    refine substSrcOK_withValFitsW_conseq (M := M) (t := .prod (ckaCodecDF ℓ Pt).R R.σ) (rStTy := routerStTy ℓ Pt)
      (fun _ v =>
        FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
          (2 * m + 2) (m + 1) (2 * m + 2) v.1.2.2.1 v.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m + 1)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
          (FsRecOK ℓ q n Pt) v.1.2.1 ∧
        (∃ r1, v.1.1 = .inl (.inr r1) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr r1)) ∧
          (∀ st, r1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)))
      ?_ ?_ (step_corr_le_outerDFXS hBdg)
    · dsimp only [R, redFSAuthDFShiftedPaperMultiGenProg, implECDFShiftedPaperGen, implECShiftedPaperGen]
      apply le_work_fs_inl
      · refine SubstSrcOK.bind_fs (Qa := fun ρ tup =>
            tup.1 = ((envHd ρ).1, adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc (.inl (.inr p)))) ∧
            tup.2 = (envHd ρ).2)
          (ret_noOp_fs hw0Env rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
            (fun ρ hp _ => by
              rcases ρ with _ | ⟨⟨es, r0⟩, _ | ⟨⟨q0, _⟩, _ | ⟨⟨aux, _⟩, _⟩⟩⟩
              exact ⟨Prod.ext rfl hp.2.1, rfl⟩)) ?_
        step_inl hw1 => (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]; exact congrArg Prod.snd hp1.2.1)
        refine SubstSrcOK.bind_fs (Qa := fun _ yr =>
            FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
            GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m + 1)
              (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
              (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
            (∃ r1, yr.1.1 = .inr r1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr r1)) ∧
              (∀ st, r1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none))) ?_ ?_
        · refine SubstSrcOK.bind_fs (Qa := fun ρ2 tup1 =>
              tup1.1 = ((envHd (envTl ρ2)).1.1, envHd ρ2) ∧
              tup1.2 = (envHd (envTl ρ2)).2)
            (by finish_ret hw2 => (fun ρ2 _ _ => by
                rcases ρ2 with _ | ⟨qBase, _ | ⟨⟨tup0, r0⟩, _⟩⟩
                rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
                exact ⟨rfl, rfl⟩)) ?_
          step_inr hw2p => (fun ρ2p hp2p => by rcases ρ2p with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; rw [evalEnvMap_liftEnvFst]; exact (congrArg Prod.snd hp2p.2.1).trans hp2p.1.2)
          have hw3 := hw_fs1 (sumSnd qT1) hw2p
          have hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ 2 * q + 2 →
              RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2) u₁ r0 →
              RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2) u₂ r0 :=
            fun _ _ _ hu _ h => ⟨by omega, RouterStInv.mono le_rfl hu le_rfl h.2⟩
          refine SubstSrcOK.bind_fs (Qa := fun _ yr =>
              FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
              GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m + 1)
                (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
                (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
              Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
              (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)) ?_ (by
            finish_ret (isWireOnly_liftEnvFst hw3) => (fun ρ4 hp4 _ => by
                rcases ρ4 with _ | ⟨⟨⟨r1, es'⟩, rOut⟩, _⟩
                exact ⟨hp4.2.1, hp4.2.2.1, ⟨r1, rfl, hp4.2.2.2.1, hp4.2.2.2.2⟩⟩))
          refine corrECShiftedPaper_match_substSrcOK
            (used := 2 * m) (tcPre := m + 1) (scPre := m) (skPre := m * maxForwardJumps)
            (tblCap := 2 * m + 1) (cntPre := m) (u0 := 2 * m)
            hc hAns pol hw192 hPt hLFit hlFit hsIdxFit
            (fits_of_lt64 hw64 (by dsimp only [Mode.tStar]; omega))
            hEp1Fit hU1Fit hPolStar hPolTL (by omega)
            (by omega) (by omega) (by omega) (by rw [hmf]; nlinarith)
            (Nat.le_succ _) (Nat.le_succ _) (by rw [hmf]; nlinarith)
            (Nat.le_succ _) (by omega) hRMono
            _ _ _ _ ?_ ?_ rfl rfl ?_ ?_
          · exact hw3
          · simp [isWireOnly, exprWk1, RedFSAuthBody.isWireOnly_renameM]
          · intro ρ3 hp3
            rcases ρ3 with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ0⟩⟩⟩⟩
            rcases ρ0 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨aux, _⟩, _⟩⟩⟩
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            exact hp3.1.1.1.1.2.2
          · intro ρ3 hp3 _
            rcases ρ3 with _ | ⟨arg, _ | ⟨⟨tup1, r1⟩, _ | ⟨_, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩⟩⟩
            have hReach := hp3.1.1.1.1.1
            have htup0 := hp3.1.1.1.2
            have htup1 := hp3.1.2
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
            simp only [envTl_cons, envHd_cons] at hReach htup0 htup1
            have hrEq : r1 = (envHd ρ0).2 := htup1.2.trans htup0.2
            have hesEq : tup1.1 = (envHd ρ0).1 := (congrArg Prod.fst htup1.1).trans (congrArg Prod.fst htup0.1)
            refine ⟨trivial, trivial, ?_, ?_⟩
            · simp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval,
                RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]
              exact hReach.2.2.2.2
            · simp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval,
                RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq]
              exact hReach.2.2.2.1
        · finish_ret (isWireOnly_liftEnvFst hw2) => (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨⟨⟨r0, es'⟩, rOut⟩, _⟩
              rcases hp3.2.2.2 with ⟨r1, hr1, hOut, hNone⟩
              exact ⟨hp3.2.1, hp3.2.2.1, ⟨r1, congrArg Sum.inl hr1, hOut, hNone⟩⟩)
    · intro _ v _ ⟨⟨hStep, hGs, hOut⟩, hv⟩
      dsimp only [FsShiftedReach]; rw [hmk]
      exact ⟨⟨hv.1.2, rfl, hv.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h),
        fsShiftedStepInv_mono_tbl (by omega) hStep⟩, hOut⟩
  · -- Arm 5: `.deliverForge`
    have hUnp := outerDFQin_df_unpack hInFit hPt p c0 c1 hQin
    refine ⟨fun r₂ => ∃ r1, r₂ = .inr r1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1)),
      adaptRDF_arm5 _, ?_⟩
    refine substSrcOK_withValFitsW_conseq (M := M) (t := .prod (ckaCodecDF ℓ Pt).R R.σ) (rStTy := routerStTy ℓ Pt)
      (fun _ v =>
        FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
          (2 * m + 2) (m + 1) (2 * m + 2) v.1.2.2.1 v.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
          (FsRecOK ℓ q n Pt) v.1.2.1 ∧
        (∃ r1, v.1.1 = .inr r1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))))
      ?_ ?_ (step_df_le_outerDFXS hℓ hm hBdg)
    · dsimp only [R, redFSAuthDFShiftedPaperMultiGenProg, implECDFShiftedPaperGen]
      apply le_work_fs_inr
      · refine SubstSrcOK.bind_fs (Qa := fun ρ tup =>
            tup.1 = ((envHd ρ).1, adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc (.inr (p, c0, c1)))) ∧
            tup.2 = (envHd ρ).2)
          (ret_noOp_fs hw0Env rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
            (fun ρ hp _ => by
              rcases ρ with _ | ⟨⟨es, r0⟩, _ | ⟨⟨q0, _⟩, _ | ⟨⟨aux, _⟩, _⟩⟩⟩
              exact ⟨Prod.ext rfl hp.2.1, rfl⟩)) ?_
        step_inr hw1 => (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]; exact congrArg Prod.snd hp1.2.1)
        have hw2f := hw_fs1 (sumSnd qT0) hw1
        refine SubstSrcOK.bind_fs (Qa := fun _ yr =>
            FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
            GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
              (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
              (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
            Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1))) ?_ (by
          finish_ret (isWireOnly_liftEnvFst hw2f) => (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨⟨⟨r1, es'⟩, rOut⟩, _⟩
              exact ⟨hp3.2.1, hp3.2.2.1, ⟨r1, rfl, hp3.2.2.2⟩⟩))
        refine deliverForgeECGen_substSrcOK (!authH) hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk
          h2Fit hL1Fit hQep1Fit hEpD2Fit htStarFit
          _ _ _ _ ?_ ?_ rfl rfl ?_ ?_
        · exact hw2f
        · simp [isWireOnly, exprWk1, RedFSAuthBody.isWireOnly_renameM]
        · intro ρ2 hp2
          rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, ρ0⟩⟩
          rcases ρ0 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨aux, _⟩, _⟩⟩⟩
          simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          exact hp2.1.1.2.2
        · intro ρ2 hp2 _
          rcases ρ2 with _ | ⟨arg, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩
          have hReach := hp2.1.1.1
          have htup := hp2.1.2
          have harg : arg = (partyEnc p, ((c0.1.1, c0.1.2), ReductionDsl.lctV c0.2),
              ((c1.1.1, c1.1.2), ReductionDsl.lctV c1.2)) := hp2.2
          subst harg
          simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
          simp only [envTl_cons, envHd_cons] at hReach htup
          have hrEq : r1 = (envHd ρ0).2 := htup.2
          have hesEq : tup.1 = (envHd ρ0).1 := congrArg Prod.fst htup.1
          refine ⟨trivial, trivial, ?_, ?_, hUnp.1.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2.1, hUnp.2.2.2.2⟩
          · simp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval,
              RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]
            exact hReach.2.2.2.2
          · simp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval,
              RedFSAuthBody.env_get_succ, RedFSAuthBody.env_get_zero, envTl_cons, envHd_cons, hesEq]
            exact hReach.2.2.2.1
    · intro _ v _ ⟨⟨hStep, hGs, hOut⟩, hv⟩
      dsimp only [FsShiftedReach]; rw [hmk]
      exact ⟨⟨hv.1.2, rfl, hv.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h),
        fsShiftedStepInv_mono_tbl (by omega) hStep⟩, hOut⟩

/-- Single-step `SubstSrcOK` for `R.handle` (`implECDFShiftedPaperGen`) on
`redFSAuthDFShiftedPaperMultiGenProg`, establishing `FsShiftedReach k`, `Fig8DFRMatch`, and
`Fig8DFROutBound` within `outerDFXS ℓ n q`. -/
private theorem implECDFShiftedPaperGen_substSrcOK
 {qR sIdx qep_c Δcka l tStar k : ℕ}
 (idOf : Party → IdentityKey) (stage authH la : Bool)
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hqR : qR ≤ 2 * q + 2) (hsIdx : sIdx < q) (hk : k < q)
 (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6)
 (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
 (pos_of_ge64 hw64))
 (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
 (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
 (tq : (Fig8DFG Pt ℓ).Domain) (hQin : outerDFQinOf Pt ℓ w n tq) :
    ImplECDFStepGoal qR sIdx qep_c Δcka l tStar k C K Dh encPt encT decT lam idOf
      stage authH la hw64 hw192 hfin tq := by
  rcases tq with (((((x0 | x1) | x2) | x3) | x4) | x5)
  · exact implECDF_arms01 idOf stage authH la hw64 hw192 hℓ hq32 hqR hsIdx hk hΔ hqep hl htStar
      hSlot hPt hfin _ hQin (.inl ⟨x0, rfl⟩)
  · exact implECDF_arms01 idOf stage authH la hw64 hw192 hℓ hq32 hqR hsIdx hk hΔ hqep hl htStar
      hSlot hPt hfin _ hQin (.inr ⟨x1, rfl⟩)
  · exact implECDF_arms23 idOf stage authH la hw64 hw192 hℓ hq32 hqR hsIdx hk hΔ hqep hl htStar
      hSlot hPt hfin _ hQin (.inl ⟨x2, rfl⟩)
  · exact implECDF_arms23 idOf stage authH la hw64 hw192 hℓ hq32 hqR hsIdx hk hΔ hqep hl htStar
      hSlot hPt hfin _ hQin (.inr ⟨x3, rfl⟩)
  · exact implECDF_arms45 idOf stage authH la hw64 hw192 hℓ hq32 hqR hsIdx hk hΔ hqep hl htStar
      hSlot hPt hfin _ hQin (.inl ⟨x4, rfl⟩)
  · exact implECDF_arms45 idOf stage authH la hw64 hw192 hℓ hq32 hqR hsIdx hk hΔ hqep hl htStar
      hSlot hPt hfin _ hQin (.inr ⟨x5, rfl⟩)

end AutoVars

/-- Unified `DFPkgFs` constructor for `compileFsMultiDFAtomic … (redFSAuthDFShiftedPaperMultiGenProg …)`
covering both `B_fs2` (`Δcka = 0, authH = false, l = t - 1`) and `B_fs3` (`Δcka = 1, authH = true,
l = t - 2`). -/
private noncomputable def shiftedMultiGen_dfPkgFs
    {ℓ w n qep q qep_c Δcka l tStar j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (stage authH la : Bool)
    (hj : j < q) (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j (qep_c + 1)
        (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
        (redFSAuthDFShiftedPaperMultiGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1))
          Δcka (qep_c + 1) maxForwardJumps l tStar authH la)) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hw64 := hWin.1
  have hw192 := hWin.2
  have hmf : maxForwardJumps = 25000 := rfl
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let qR := min (2 * q) (q + 2)
  have hqR : qR ≤ 2 * q + 2 := (Nat.min_le_right _ _).trans (by omega)
  have hGuard : j ≤ (qep_c + 1 + 2) * B0 + B0 * B0 ∧ qR ≤ B0 := by
    refine ⟨?_, ?_⟩
    · have : j ≤ B0 := by dsimp only [B0]; rw [hmf]; nlinarith
      nlinarith
    · dsimp only [qR, B0]; rw [hmf]; omega
  let Ans := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
  let hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      Ans :=
    fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat)
      (capMax := outerPrimCap ℓ) hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n)
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
  have hB0Fit : Fits w (B0 + maxForwardJumps) := fits_of_lt64 hw64 (by dsimp only [B0]; rw [hmf]; nlinarith)
  have hOps := fsMultiOpCerts_concrete hw64 hw192 hSlot hPt hfin idOf hB0Fit
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by omega)
  let hBnd := primQueryBnd_fs_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capNat := fsCapNat) hw0 hw64 hw192 (fsAnsCap ℓ q n) hfin hPt768
  have hWqPt : (sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W.q
      (.inr (.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000 := by
    dsimp only [fsQC]
    exact (hBnd.ok_samplePt ()).trans (by
      change hBnd.qSamplePt ≤ 3100000
      dsimp only [hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
      omega)
  have hWs := (baseSampBounds_sessDynKit hw64 hw192 RAMMacros.none hfin
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).w256
  let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
  refine dfPkgFs_of_compileFsMultiDFAtomic hWin hℓ hW hLaw C K idOf Dh encPt encT decT lam
    stage la j (qep_c + 1) qR B0 _ hGuard
    (rSt := RInv 0)
    (routerBoundedInv_init (fsAuthCapK ℓ) (2 * q + 2)) (FsShiftedReach ℓ w n q maxForwardJumps Pt idOf)
    (fun _ _ _ hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩) (bInit := (q + 1) * 70000000 + 40000000)
    (by
      have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      have h32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
      dsimp only [outerDFXI]; rw [h20, h32]; omega)
    ?_ ?_ ?_
  · -- `hInit`
    intro _ _ _ _ _
    dsimp only [redFSAuthDFShiftedPaperMultiGenProg]
    have hEnvW := OuterDFFsAdapters.isWireOnly_envInitTop2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
    refine substSrcOK_withValFitsW_conseq
      (M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (qep_c + 1) qR B0 ($ᵗ (BitVec 256)))
      (t := .prod .unit (mEsTyAt ℓ Pt)) (rStTy := routerStTy ℓ Pt)
      (fun _ v =>
        ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)) v.1.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) 1 (2 ^ 60) 0
          (FsVpInv (ℓ := ℓ) (Pt := Pt) 1 0 0) (FsRecOK ℓ q n Pt) v.1.2.1 ∧
        FsShiftedStepInv ℓ w Pt RInv 1 0 0 v.1.2.2.1 v.2)
      ?_ ?_ (Nat.add_zero ((q + 1) * 70000000 + 40000000)).le
    · exact SubstSrcOK.bind_fs
        (Qa := fun _ yr =>
          ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)) yr.1 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) 1 (2 ^ 60) 0
            (FsVpInv (ℓ := ℓ) (Pt := Pt) 1 0 0) (FsRecOK ℓ q n Pt) yr.1.1 ∧
          FsShiftedStepInv ℓ w Pt RInv 1 0 0 yr.1.2.1 yr.2)
        ((initFSMultiEStateC_substSrcOK (n := n) (q := q) (epCap := 2 * q + 8) (idxCap := 1) (maxAccCap := 2 ^ 60)
          hw64 hPt hOps hWs hWqPt
          (fits_of_lt64 hw64 (by omega))
          (fits_of_lt64 hw64 (by dsimp only [Mode.tStar]; omega))
          (fits_of_lt64 hw64 (by dsimp only [Mode.tH, CryptoGames.SM.Construction.healEpoch]; omega))
          (L := q + 1) (mo := ⟨authH, some (l - 1), tStar⟩) (RInv := RInv) (Γ := [.unit])
          (envInitTop2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt))
          (.snd (.var .zero)) hEnvW rfl
          (fun ρ hp => by
            rcases ρ with _ | ⟨_, _ | ⟨⟨aux, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
            exact hp.1)
          (fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hp.2)).conseq (fun _ h => h)
          (fun _ _ _ ⟨hf, hg, hs⟩ =>
            ⟨hf, hg.mono le_rfl le_rfl le_rfl le_rfl (fun _ hv => hv.mono (by omega) le_rfl le_rfl), hs⟩)
          le_rfl)
        (ret_noOp_fs (isWireOnly_liftEnvFst hEnvW) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨yr, rOut⟩, _⟩; exact hp1.2))
    · intro _ v _ ⟨⟨hFitEs, hGs, hStep⟩, hv⟩
      dsimp only [FsShiftedReach]
      rw [Nat.sub_self]
      exact ⟨hFitEs, rfl, hv.2, hGs, hStep⟩
  · -- `hStep`
    intro k hk tq hQin
    exact implECDFShiftedPaperGen_substSrcOK idOf stage authH la hw64 hw192 hℓ hq32 hqR hj hk
      hΔ hqep hl htStar hSlot hPt hfin tq hQin
  · -- `hFin`
    intro _ _ _ _ _ _ _ M' Ad'
    let Rfin : OuterDFFsAdapters.FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      redFSAuthDFShiftedPaperMultiGenProg (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l tStar authH la
    dsimp only [redFSAuthDFShiftedPaperMultiGenProg]
    let envFin := envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)) (b := .bool)
      (d := .prod IdKey IdKey) (x := (compilePureAuxRed M' Ad' Rfin).σ)
      (y := .bool) (rStTy := routerStTy ℓ Pt)
    have hEnvW : ∀ ⦃u⦄ v, isWireOnly (envFin (u := u) v) = true := OuterDFFsAdapters.isWireOnly_envTop3
    exact (finishFSMultiE_substSrcOK (idOf := idOf) (stage := stage) (la := la) (sIdx := j)
      (qep' := qep_c + 1) (qR := qR) (B0 := B0) (L := q + 1) (Δ := 2 + Δcka)
      (pol := (⟨true, some (l - 1), tStar⟩ : Mode).policy)
      (fits_of_lt64 hw64 (by norm_num))
      (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by dsimp only [Mode.policy]; omega))
      (fun x hx => by
        dsimp only [Mode.policy] at hx; injection hx with h; subst h
        exact ⟨fits_of_lt64 hw64 (by omega), fits_of_lt64 hw64 (by omega), fits_of_lt64 hw64 (by omega)⟩)
      (Γ := [mEsTyAt ℓ Pt, .bool]) envFin (.snd (.var .zero)) (.var .zero) hEnvW rfl rfl
      (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)

end ShiftedEngineAndPkg

/-! ## §4. Leaf `#56` (`SESS-ODF-6`) Exports -/

section Leaf56Exports

open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (redFSAuthDFCasePaperMultiAtomicProg
  redFSAuthDFShiftedDir2PaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.LinkSlices (sharedWF_fs)
open Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK (dummyFig8SmDFRed_dfPkgFs)
open Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK (FsHooksSubstSOK)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterHooks maxWNat)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (RouterBoundedInv)
open CryptoVerification.E2E (v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)

private noncomputable def paper_B_fs2_dfPkgFs
    {ℓ w n qep q qep_c t j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (stage la : Bool)
    (hqep : qep_c ≤ q + 4) (ht2 : 2 ≤ t) (ht : t < (qep_c + 1) + 2) (hj : j < q) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
        stage la j (min (2 * q) (q + 2)) q (qep_c + 1) (some (t - 2)) t) := by
  have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨ht2, rfl⟩
  dsimp only [redFSAuthDFCasePaperMultiAtomicProg]
  simp only [hc]
  have hcond : t ≤ (qep_c + 1) + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2 := by omega
  have heq : redFSAuthDFShiftedDir2PaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
      stage la j (min (2 * q) (q + 2)) q (qep_c + 1) t =
      compileFsMultiDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (qep_c + 1)
        (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
        (redFSAuthDFShiftedDir2PaperMultiProg
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) (qep_c + 1) maxForwardJumps (t - 1) t la) := by
    unfold redFSAuthDFShiftedDir2PaperMultiAtomicProg
    dsimp only
    split_ifs
    rfl
  rw [heq]
  exact shiftedMultiGen_dfPkgFs hWin hℓ hq32 hW hLaw hPt C K (idsOf idA idB) Dh encPt encT decT lam
    stage false la hj (by decide) hqep (by omega) (by omega)

private noncomputable def paper_B_fs3_dfPkgFs
    {ℓ w n qep q qep_c t j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (stage la : Bool)
    (hqep : qep_c ≤ q + 4) (ht3 : 3 ≤ t) (ht : t < (qep_c + 1) + 2) (hj : j < q) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
        stage la j (min (2 * q) (q + 2)) q (qep_c + 1) (some (t - 3)) t) := by
  have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
  have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨ht3, rfl⟩
  dsimp only [redFSAuthDFCasePaperMultiAtomicProg]
  simp only [hne, hc, ↓reduceIte]
  have hcond : t ≤ (qep_c + 1) + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2 := by omega
  have heq : redFSAuthDFShiftedPaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
      stage la j (min (2 * q) (q + 2)) q (qep_c + 1) t =
      compileFsMultiDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (qep_c + 1)
        (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
        (redFSAuthDFShiftedPaperMultiProg
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps (t - 2) t la) := by
    unfold redFSAuthDFShiftedPaperMultiAtomicProg
    dsimp only
    split_ifs
    rfl
  rw [heq]
  exact shiftedMultiGen_dfPkgFs hWin hℓ hq32 hW hLaw hPt C K (idsOf idA idB) Dh encPt encT decT lam
    stage true la hj (by decide) hqep (by omega) (by omega)

/-- **`#56` `SESS-ODF-6` (`B_fs`, shifted `t - 2`) `DFPkgFs`**. -/
noncomputable def dfPkg_B_fs2 {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 2)) t) := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    let ⟨_, hk, hp⟩ := hPtF; fun p => (hp p).le.trans hk
  rw [Finset.mem_Ico] at ht
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_fs2_dfPkgFs hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam stage la hq ht.1 ht.2 hj
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions, clampDFFsRed]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_fs2_dfPkgFs hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam
        stage la le_rfl ht.1 hc hj
    · exact dummyFig8SmDFRed_dfPkgFs hWin hℓ hW hLaw C K Dh encPt encT decT lam

/-- **`#56` `SESS-ODF-6` (`B_fs`, shifted `t - 3`) `DFPkgFs`**. -/
noncomputable def dfPkg_B_fs3 {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 3)) t) := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    let ⟨_, hk, hp⟩ := hPtF; fun p => (hp p).le.trans hk
  rw [Finset.mem_Ico] at ht
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_fs3_dfPkgFs hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam stage la hq ht.1 ht.2 hj
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions, clampDFFsRed]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_fs3_dfPkgFs hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam
        stage la le_rfl ht.1 hc hj
    · exact dummyFig8SmDFRed_dfPkgFs hWin hℓ hW hLaw C K Dh encPt encT decT lam

end Leaf56Exports

end Computational.Proofs.WordRAM.Session.OuterDFFsPkg
