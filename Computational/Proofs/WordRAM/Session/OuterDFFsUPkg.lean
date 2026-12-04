/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK  -- proof-setup: allow-public-import FsMultiOpCerts, SubstSrcOK, and router invariants appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import redFSAuthDFPaperMultiBucketModeProg appears in exported signatures
public import Computational.Proofs.WordRAM.Session.ChallSimDFInst  -- proof-setup: allow-public-import OuterDFBudgetOK / outerDFParams / SessAdvUnliftSimHoles appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fsQC appears in exported witness signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK  -- proof-setup: allow-public-import FsHooksSubstSOK appears in exported witness signatures
public import Computational.Proofs.WordRAM.Session.RouterMacroCerts  -- proof-setup: allow-public-import RouterHooks and maxWNat appear in exported witness signatures
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOK  -- proof-setup: allow-public-import RouterBoundedInv appears in exported witness signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
import Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.RedFSAuthPosts
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Leaf `#59` (`SESS-ODF-9`): Bucket Multi-FS `DeliverForge` (`B_fs_u`) (`OuterDFFsUPkg`)

**Not trusted.** Proves `DFPkgFs` and `SessAdvUnliftSimHoles` for the coin-averaged `(tL, par)`-bucket
multi-session FS-AEAD `DeliverForge` reduction family
`(v1SessionRedsHaltedClamped …).B_fs_u stage la j tL par t`.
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
open CryptoGames.SM (admissibleLastLeakGuesses healedByE isSomeE leN orE pGet partyEnc
  senderOfE validGuessE)
open CryptoGames.SM.Construction (Header bucketModeHandleDFPaperC bucketParPaperAuthCfgEC
  fsMultiDFBucketEsTy fsMultiDFBucketHsLfWin fsMultiDFBucketHsTy fsMultiDFBucketModeRevealC
  fsMultiDFBucketRedEsTy fsMultiVpTy fsaeadMultiHeaderAdIface healEpoch
  hooksFSMultiDFBucketPaperModeC initFSMultiDFBucketPaperEStateC isHonestHdrMultiDFBucketE
  redFSAuthDFPaperMultiBucketModeProg
  redFSAuthDFPaperMultiBucketModeProgGen validGuessBucketParPaperE)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cAfterCorrE cAuthOKE cCorrAllowedPaperE
  cEpMgmtE cGsEpoch cGsIdx cGsSt cGsTy cGsWin cRecTy cRecordE deliverEC deliverForgeEC esAbort
  esG esH esMk esTy injectEC optNatLit vSendC vpTcur vpTcurNat)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (Fig8DFG FsG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase Comp CostedReduction Env Expr IdKey Iface Ops
  Sig Ty UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig
  fig8SmCodecDF fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsUPkg

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters
  fSortCKA fig8SrcQDFT fig8SrcRDFT)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic evalEnvMap
  evalEnvMap_liftEnv1 evalEnvMap_liftEnvFst exprWk1 exprWk1_eval fsMultiPureAuxBundle
  fsaeadMultiAtomicIface liftEnv1 liftEnvFst routerQueryMacro routerStTy substExpr toFsTag)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed coinBranchRed
  redFSAuthDFPaperMultiBucketAtomicProg redFSAuthDFPaperMultiBucketAtomicProg_eq_compile renSkip1)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48 sessionClassesAbs sharedWF_fs)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal adaptRDFVal
  fig8AdaptRDF_match_and_outBound sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound
  fig8DFROutBound_inl_none fig8DFROutBound_inr_inl_none fig8DFROutBound_inr_inr_none)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK exprFitsW_cAuthOKE
  exprFitsW_cCorrAllowedPaperE exprFitsW_cEpMgmtE exprFitsW_cRecordE exprFitsW_healedByE
  exprFitsW_isSomeE exprFitsW_orE exprFitsW_pGet exprOps_false_cAuthOKE
  exprOps_false_cCorrAllowedPaperE exprOps_false_cEpMgmtE exprOps_false_cRecordE)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (exprFitsW_cAfterCorrE
  exprOps_false_cAfterCorrE gsOK_cAfterCorrE gsOK_cEpMgmtE gsOK_cRecordE)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiCkaDFRed FsMultiOpCerts
  ckaCodecDF ckaCoinBranchDFRed_finish_substSrcOK ckaCoinBranchDFRed_handle_substSrcOK
  ckaCoinBranchDFRed_init_substSrcOK dfPkgFs_of_compileFsMultiDFAtomic envInitTop2 envTop3
  isWireOnly_envInitTop2 isWireOnly_envTop3 mapRenAux mapTyCKA prngSigAt)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsOuterQPost FsOuterQPre
  FsOuterRouterBudget FsRecOK FsRecvMsgOK FsSendCtOK FsSendMsgOK FsVpInv
  SubstSrcOK.caseSum_noOp_fs SubstSrcOK.of_false SubstSrcOK.ret_fsPure
  compilePureAuxExpr_fsMulti_eq_fsPure fig8DFROutBound_arm0_of_fsSendCtOK
  fsOuterStepOverhead fsRecvByteCap fsSendByteCap isHonestHdrMultiDFBucketE_sessOK
  outerDFQin_df_unpack outerDFQin_dl_unpack outerDFQin_ij_unpack outerDFQin_tr_unpack)
open Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK (FsChalAnsOK FsHookStepInv
  dummyFig8SmDFRed_dfPkgFs fsBookStrongTblOK_mono fsChalAnsOK_opCap
  fsMultiDFBucketModeRevealC_substSrcOK)
open Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK (FsHooksSubstSOK
  SubstSrcOK.bind_fs SubstSrcOK.caseOpt_noOp_fs' SubstSrcOK.ite_noOp_fs' SubstSrcOK.le_work
  SubstSrcOK.ret_noOp_fs auxVar_fs1 auxVar_fsFst compilePureAuxExpr_fsLite_eq_fsPure
  deliverEC_substSrcOK deliverForgeEC_substSrcOK exprOps_false_of_noOpExpr fsMultiOpCerts_deliverEC
  fsPureLite injectEC_substSrcOK noOpExpr_of_exprOps_false vSendC_substSrcOK)
open Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK (MbBucketPrefix
  MbBucketStepInv deliverEC_headroom_of_slot fits_bucketRegCap fits_bucketSIdx fits_of_lt64
  fsOuterRouterBudget_holds_u fsSamplerBounds_opCap hooksFSMultiDFBucketPaperModeC_substSOK
  initFSMultiDFBucketPaperEStateC_substSrcOK mVpTyAt mbEsTyAt mbHsTyAt pos_of_ge64
  routerBoundedInv_mono routerQueryCert_concrete_u)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_add liftReE_and liftReE_bool
  liftReE_eqN liftReE_fst liftReE_inl liftReE_inr liftReE_ite liftReE_nat liftReE_not
  liftReE_pair liftReE_snd liftReE_some liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primQueryBnd_fs_opCap
  primQueryBnd_opCap_eqs)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_fs_u)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgFs OuterDFBudgetOK outerDFParamsAt outerDFQinOf)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFParams outerDFXF outerDFXI
  outerDFXS outerPrimCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_succ env_get_zero
  exprFitsW_of_isWireOnly isWireOnly isWireOnly_liftEnv1 isWireOnly_liftEnvFst noOpExpr)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn fsAuthCapIn fsAuthCapK)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterHooks maxWNat)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (RouterBoundedInv
  baseSampBounds_sessDynKit routerBoundedInv_init)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

/-! ## §1. Pure Bucket Guards, Combinators, & `bucketModeFinish_substSrcOK` -/

section PureGuardsAndFinish

private abbrev mbRedEsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiDFBucketRedEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev ckaQTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) := (ckaCodecDF ℓ Pt).Q

private abbrev ckaRTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) := (ckaCodecDF ℓ Pt).R

private abbrev v8 {S : Sig} {O : Ops S} {t0 t1 t2 t3 t4 t5 t6 t7 a : Ty S} {Γ : List (Ty S)} :
    Expr O (t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: a :: Γ) a :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

private abbrev v9 {S : Sig} {O : Ops S} {t0 t1 t2 t3 t4 t5 t6 t7 t8 a : Ty S} {Γ : List (Ty S)} :
    Expr O (t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: t8 :: a :: Γ) a :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} {S : Sig} {O : Ops S}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

private theorem isWire_fsFst
 {a : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
 {Δ : List (Ty (sSig))}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (aFig8Ops) Δ u}
 (hw : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) u),
      isWireOnly (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) a) (rStTy := routerStTy ℓ Pt) envMap v) =
      true :=
  isWireOnly_liftEnvFst hw

private theorem isWire_fs1
 {a : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
 {Δ : List (Ty (sSig))}
 {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
 Expr (aFig8Ops) Δ u}
 (hw : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) u),
      isWireOnly (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) a) envMap v) = true :=
  isWireOnly_liftEnv1 hw

private theorem evalEnvMap_liftEnv1_eq {a : Ty S} {Γ Δ : List (Ty S)}
 (f : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (ρ : Env (a :: Δ)) :
    evalEnvMap (liftEnv1 f) ρ = .cons (envHd ρ) (evalEnvMap f (envTl ρ)) := by
  rcases ρ with _ | ⟨_, _⟩
  simp only [evalEnvMap_liftEnv1, envHd_cons, envTl_cons]

private theorem evalEnvMap_liftEnvFst_eq {a rStTy : Ty S}
 {Γ Δ : List (Ty S)} (f : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (ρ : Env (.prod a rStTy :: Δ)) :
    evalEnvMap (liftEnvFst f) ρ = .cons (envHd ρ).1 (evalEnvMap f (envTl ρ)) := by
  rcases ρ with _ | ⟨⟨_, _⟩, _⟩
  simp only [evalEnvMap_liftEnvFst, envHd_cons, envTl_cons]

private theorem exprWk1_eval_eq {a u : Ty S} {Δ : List (Ty S)}
 (e : Expr O Δ u) (ρ : Env (a :: Δ)) :
    (exprWk1 e).eval ρ = e.eval (envTl ρ) := by
  rcases ρ with _ | ⟨_, _⟩
  exact exprWk1_eval e _ _

private theorem sessOK_withValFitsW {ι : Type} {T : OracleSpec ι}
 {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
 {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
 {Q : Env Γ → t.denote → Prop} {B : ℕ}
 (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W P cm (fun ρ y => Q ρ y ∧ ValFitsW w enc t y) B where
  fits := h.fits
  post ρ hp hρ y hy := ⟨h.post ρ hp hρ y hy, h.valFitsW hp hρ hy⟩
  dyn := h.dyn

end AutoVars


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {idOf : Party → IdentityKey}

local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem SubstSrcOK.withValFitsW
 {ιW : Type} {W : OracleSpec ιW}
 {I : Iface (sSig) (unifSpec + W)} {hw0 : 0 < w}
 {enc : (b : (sSig).Base) → (sSig).den b → List Bool}
 {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {Wd : SiteD (aSessOps)
 (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
 {I₁ : Iface S₁ T₁} {I₂ : Iface (sSig) T₁} {auxT rStTy : Ty (sSig)}
 {M : PureAuxBundle S₁ (sSig) O₁ (aFig8Ops) I₁ I₂ auxT}
 {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (sSig))},
 Expr (aFig8Ops) Δ (I₂.smp.sDom s) →
 Comp (aFig8Ops) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
 {qImpl : (g : I₂.Tag) → Comp (aFig8Ops) (withAtomicSmp I)
 [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
 {Γ : List (Ty S₁)} {Δ : List (Ty (sSig))} {t : Ty S₁}
 {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
 Expr (aFig8Ops) Δ u}
 {rExpr : Expr (aFig8Ops) Δ rStTy}
 {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
 {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
 (h : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q B) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c
      (fun ρ v => Q ρ v ∧ ValFitsW w enc (.prod (mapTy M.fSort t) rStTy) v) B :=
  .direct (.direct (sessOK_withValFitsW h.sessOK))

omit [BitCodec Pt] [SampleableType Pt] in
private theorem noOpExpr_bucketParPaperInjectFullE {B0 : ℕ}
 {Γ' : List (Ty (prngSigAt ℓ Pt))}
 (Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
 (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
 (ht : noOpExpr tE = true) :
    noOpExpr ((bucketParPaperAuthCfgEC Δbucket tL par :
      ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)).injectFullE tE) = true := by
  dsimp only [bucketParPaperAuthCfgEC]
  cases tL <;> cases par <;>
    (simp [validGuessBucketParPaperE, validGuessE, healedByE, leN, optNatLit,
      senderOfE, Expr.v0, Expr.v1, noOpExpr]; exact ht)

private theorem exprFitsW_bucketParPaperInjectFullE {B0 Δbucket : ℕ}
 (hw64 : 64 ≤ w) {tL : Option ℕ} (par : Bool)
 (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
 {Γ : List (Ty (prngSigAt ℓ Pt))}
 (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
 (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
 (ht : exprFitsW w (sEnc)
 (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tE)
 ρM) :
    exprFitsW w (sEnc)
      (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        ((bucketParPaperAuthCfgEC Δbucket tL par :
          ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)).injectFullE tE)) ρM := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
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
  dsimp only [bucketParPaperAuthCfgEC]
  refine ⟨hHeal, trivial, ?_⟩
  cases par <;> (dsimp only [MP, compilePureAuxExpr, Expr.eval, ↓reduceIte]; exact ⟨⟨h2, ht⟩, h1⟩)


/-- `0`-work `SubstSrcOK` for `(redFSAuthDFPaperMultiBucketModeProg …).finish`. -/
private theorem bucketModeFinish_substSrcOK
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la gMain par : Bool} {tL : Option ℕ}
 {sIdx qep' qR B0 L Δcka Δbucket qep maxSkip : ℕ}
 (h2Fit : Fits w 2) (hLFit : Fits w L)
 (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w (2 + Δcka) ∧ Fits w (x + (2 + Δcka)))
 {Δ : List (Ty (sSig))}
 (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, .bool]) u →
 Expr (aFig8Ops) Δ u)
 (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
 {P : Env Δ → Prop}
 (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
 (hrWire : isWireOnly rExpr = true) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := [mbRedEsTyAt ℓ Pt, .bool])
      envMap rExpr P
      (redFSAuthDFPaperMultiBucketModeProg L B0 Δcka Δbucket qep maxSkip gMain la tL par :
        FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).finish
      (fun _ _ => True) 0 := by
  dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen]
  refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 0)) (by omega) ?_
  refine SubstSrcOK.bind_fs (Qa := fun _ _ => True)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)) ?_
  refine SubstSrcOK.ite_noOp_fs' (isWire_fsFst hwEnv) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWire_fsFst hwEnv) rfl _ rfl
      (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  · refine SubstSrcOK.caseOpt_noOp_fs' (isWire_fsFst hwEnv) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWire_fsFst hwEnv) rfl _ rfl
        (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    · exact SubstSrcOK.ret_noOp_fs (isWire_fs1 (isWire_fsFst hwEnv)) rfl _
        (by
          simp only [noOpExpr, esAbort, cGsWin, esG, Expr.v0, Expr.v1, Bool.and_true, Bool.true_and]
          exact noOpExpr_of_exprOps_false _
            (exprOps_false_cAuthOKE L (2 + Δcka) (by cases tL <;> simp [optNatLit, ExprOps]) trivial
              (exprOps_false_of_noOpExpr _ rfl)))
        (fun ρ2 _ _ => ⟨⟨trivial, trivial⟩, exprFitsW_cAuthOKE (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0)
            L (2 + Δcka) h2Fit hLFit (optNatLit tL) .v0 (esG (.fst .v1))
            (evalEnvMap (liftEnv1 (liftEnvFst envMap)) ρ2)
            (by cases tL with | none => exact trivial | some x => exact (htLFit x rfl).1)
            trivial trivial
            (fun x hx => by
              cases tL with
              | none => cases hx
              | some x0 =>
                dsimp only [optNatLit, compilePureAuxExpr, Expr.eval] at hx
                injection hx with hEq; subst hEq
                exact (htLFit x0 rfl).2)⟩)
        (fun _ _ _ => trivial)



end AutoVars

end PureGuardsAndFinish

/-! ## §2. 6-Arm `bucketModeHandleDFPaperC` Dispatch (`SubstSrcOK` ≤ `outerDFXS ℓ n q`) -/

section BucketModeHandle


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {idOf : Party → IdentityKey}

local notation "lRE" => liftReE C K Dh encPt encT decT lam
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "rQMacro" => routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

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

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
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

private abbrev sendArgTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))

private abbrev mbStepTupTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod (mbEsTyAt ℓ Pt) (.prod (.opt .nat) (ckaQTyAt ℓ Pt))

private abbrev mbSendOutTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod (.opt (.prod (mVpTyAt ℓ Pt) (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
    (mbHsTyAt ℓ Pt)

/-- Post-`vSendC` `.caseOpt (.fst .v0)` continuation of `bucketModeTransmit_substSrcOK` (`0` work),
factored over an abstract lifted context so `cRecordE` never sits under nested `Env.casesOn`. -/
private theorem bucketModeTransmitPost_substSrcOK
 {stage_u : ℕ}
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 L Δ : ℕ}
 {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
 (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) (mbHsTyAt ℓ Pt)}
 {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
 {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote → (routerStTy ℓ Pt).denote → Prop}
 {B_ss B_fs B_sr B_fr B_rv : ℕ}
 (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
 epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
 HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
 (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
 (h1Fit : Fits w 1) (hEpDFit : Fits w (epCap + Δ))
 (hIdx1Fit : Fits w (idxCap + 1)) (hU2Fit : Fits w (used + 2))
 (hEpLt60 : epCap < 2 ^ 60) (hIdxMa : idxCap + 1 ≤ maxAccCap)
 (hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
 FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v)
 (hGsIdle : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy (mVpTyAt ℓ Pt))).denote),
 GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
 (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
 GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2)
 (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s)
 {u1 u2 u3 u4 u5 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
 {Δ₃ : List (Ty (sSig))}
 (env3 : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
 (mbSendOutTyAt ℓ Pt :: cGsTy (mVpTyAt ℓ Pt) :: sendArgTyAt ℓ Pt ::
 u1 :: u2 :: u3 :: u4 :: u5 :: mbStepTupTyAt ℓ Pt :: Γ)) u →
 Expr (aFig8Ops) Δ₃ u)
 (rExpr3 : Expr (aFig8Ops) Δ₃ (routerStTy ℓ Pt))
 {P₃ : Env Δ₃ → Prop}
 (hw3 : ∀ ⦃u⦄ v, isWireOnly (env3 (u := u) v) = true)
 (hr3 : isWireOnly rExpr3 = true)
 (hPre3 : ∀ ρ3, P₃ ρ3 →
 let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
 let ρM := evalEnvMap env3 ρ3
 let yr0 := ρM.get .zero
 let s1 := ρM.get (.succ .zero)
 let pmr := ρM.get (.succ (.succ .zero))
 let es0 := (compilePureAuxExpr MP (.fst (v8 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (mbSendOutTyAt ℓ Pt :: cGsTy (mVpTyAt ℓ Pt) :: sendArgTyAt ℓ Pt ::
 u1 :: u2 :: u3 :: u4 :: u5 :: mbStepTupTyAt ℓ Pt :: Γ)
 (mbStepTupTyAt ℓ Pt)))).eval ρM
 HR2 yr0.2 (rExpr3.eval ρ3) ∧
 (∀ s2 hdr ct, yr0.1 = some (s2, hdr, ct) → FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
 hdr.1 ≤ tcPost ∧ FsSendCtOK ℓ q n Pt ct) ∧
 GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
 (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧
 GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
 (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s1 ∧
 FsSendMsgOK ℓ Pt pmr.2.1) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      (t := .prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))
      env3 rExpr3 P₃
      (.caseOpt (.fst .v0) (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none)))))
          (.pair (esMk (esG (.fst v8)) (.snd .v0) (.bool true)) (.fst (.snd v8)))))
        (.ret (.pair (.inl (.inl (.inl (.inl (.inl (.some (.snd .v0))))))) (.pair (esMk
              (cRecordE L Δ .v2 (.fst .v3) (.fst .v0) (.pair (.pair (.fst .v3)
                  (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
                  (.pair (.fst (.snd .v3)) (.snd .v0)))
                (.bool false))
              (.snd .v1)
              (esAbort (.fst v9)))
            (.fst (.snd v9))))))
      (fun _ yr =>
        HR2 yr.1.2.1.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1.1 ∧
        (∃ r1, yr.1.1 = .inl (.inl (.inl (.inl (.inl r1)))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)))
      (max 0 0) := by
  let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
  refine SubstSrcOK.caseOpt_noOp_fs' hw3 _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs hw3 hr3 _ rfl
      (fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩)
      (fun ρ3 hp3 _ => by
        obtain ⟨hHR2, _, hGs0, _, _⟩ := hPre3 ρ3 hp3.1
        exact ⟨hHR2, hGsIdle _ hGs0, ⟨none, rfl, fig8DFROutBound_inl_none w n q⟩⟩)
  · exact SubstSrcOK.ret_noOp_fs (isWire_fs1 hw3) (by
        simp [exprWk1, hr3, Computational.Proofs.WordRAM.Session.RedFSAuthBody.isWireOnly_renameM]) _
      (by
        simp only [noOpExpr, esMk, esAbort, Expr.v0, Expr.v1, Expr.v2, Expr.v3, v9, Bool.and_true, Bool.true_and]
        exact noOpExpr_of_exprOps_false _
          (exprOps_false_cRecordE L Δ (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)
            (exprOps_false_of_noOpExpr _ rfl)
            (exprOps_false_of_noOpExpr _ rfl)
            (exprOps_false_of_noOpExpr _ rfl)))
      (fun ρ4 hp4 _ => by
        obtain ⟨_, _, _, hs1OK, _⟩ := hPre3 (envTl ρ4) hp4.1
        let ρM := evalEnvMap env3 (envTl ρ4)
        have hIdxFit : Fits w ((if (ρM.get (.succ (.succ .zero))).1 then (ρM.get (.succ .zero)).2.2.2.2.1.2
              else (ρM.get (.succ .zero)).2.2.2.2.1.1) + 1) :=
          fits_mono (Nat.succ_le_succ (hs1OK.idxP (ρM.get (.succ (.succ .zero))).1)) hIdx1Fit
        rw [evalEnvMap_liftEnv1_eq]
        exact ⟨trivial, ⟨exprFitsW_cRecordE MP L Δ _ _ _ _ _ _ trivial trivial trivial
            ⟨⟨trivial, exprFitsW_pGet trivial trivial,
              ⟨exprFitsW_pGet trivial trivial, h1Fit, hIdxFit⟩⟩, trivial, trivial⟩
            trivial hs1OK hEpDFit hU2Fit,
            trivial, trivial⟩,
          trivial⟩)
      (fun ρ4 hp4 _ => by
        obtain ⟨hHR2, hSomeSpec, _, hs1OK, hmOK⟩ := hPre3 (envTl ρ4) hp4.1
        let x0 := envHd ρ4
        obtain ⟨hst'Inv, hhdrLe, hctOK⟩ := hSomeSpec x0.1 (x0.2.1.1, x0.2.1.2) x0.2.2 hp4.2
        let ρM := evalEnvMap env3 (envTl ρ4)
        have hIdx1 : (if (ρM.get (.succ (.succ .zero))).1 then (ρM.get (.succ .zero)).2.2.2.2.1.2
             else (ρM.get (.succ .zero)).2.2.2.2.1.1) + 1 ≤ idxCap + 1 :=
          Nat.succ_le_succ (hs1OK.idxP (ρM.get (.succ (.succ .zero))).1)
        rw [evalEnvMap_liftEnv1_eq, exprWk1_eval_eq]
        refine ⟨hHR2, ?_, ⟨some x0.2, rfl, fig8DFROutBound_arm0_of_fsSendCtOK (Pt := Pt) x0.2.1.2 hℓ
              (lt_of_le_of_lt (hhdrLe.trans hHk.tc_le_ep) hEpLt60) hPt hctOK⟩⟩
        exact gsOK_cRecordE MP L Δ _ _ _ _ _ _ hs1OK hVpMono (Nat.le_succ _) hst'Inv ⟨hmOK, hctOK⟩
          (hs1OK.epP (ρM.get (.succ (.succ .zero))).1) hIdx1 (hIdx1.trans hIdxMa))

/-- Arm 0 (`.transmit`) inner body of `bucketModeHandleDFPaperC` (`B_ss + max 65000 B_fs` work),
invoked at context `sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ`. -/
private theorem bucketModeTransmit_substSrcOK
 {stage_u : ℕ}
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la : Bool} {sIdx qep' qR B0 L Δ qep : ℕ}
 {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
 (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
 {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
 (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) (mbHsTyAt ℓ Pt)}
 {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
 {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote → (routerStTy ℓ Pt).denote → Prop}
 {B_ss B_fs B_sr B_fr B_rv : ℕ}
 (hHk : FsHooksSubstSOK hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0 hk
 epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
 HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv)
 (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
 (h2Fit : Fits w 2) (hQepFit : Fits w qep)
 (hEp1Fit : Fits w (epCap + 1)) (hEpDFit : Fits w (epCap + Δ))
 (hIdx1Fit : Fits w (idxCap + 1)) (hU2Fit : Fits w (used + 2))
 (hQepCap : qep ≤ epCap) (hEpLt60 : epCap < 2 ^ 60) (hIdxMa : idxCap + 1 ≤ maxAccCap)
 {t1 t2 t3 t4 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
 {Δctx : List (Ty (sSig))}
 (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
 (sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ)) u →
 Expr (aFig8Ops) Δctx u)
 (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
 {P : Env Δctx → Prop}
 (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
 (hrWire : isWireOnly rExpr = true)
 (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
 (sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ)) =
 (idOf .A, idOf .B))
 (hPre : ∀ ρ, P ρ →
 let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
 let ρM := evalEnvMap envMap ρ
 let es0 := (compilePureAuxExpr MP (.fst (Expr.v5 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ)
 (mbStepTupTyAt ℓ Pt)))).eval ρM
 let x := (compilePureAuxExpr MP (Expr.v0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ)
 (sendArgTyAt ℓ Pt))).eval ρM
 HR0 es0.2.1 (rExpr.eval ρ) ∧
 GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
 (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧
 FsSendMsgOK ℓ Pt x.2.1) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      (t := .prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))
      envMap rExpr P
      (Comp.bind (.ret .v0) (.ite (orE (esAbort (.fst .v6)) (cGsWin (esG (.fst .v6))))
          (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) (.pair (.fst .v6) (.fst (.snd .v6)))))
          (.caseOpt (cEpMgmtE Δ qep (esG (.fst .v6)) (.fst .v0) (isSomeE (.snd (.snd .v0))))
            (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) (.pair (.fst .v6) (.fst (.snd .v6)))))
            (.bind (vSendC hk (esH (.fst .v7)) .v0 (.fst .v1)
                (pGet (cGsSt .v0) (.fst .v1)) (.fst (.snd .v1)) .none (.snd (.snd .v1)))
              (.caseOpt (.fst .v0) (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none)))))
                  (.pair (esMk (esG (.fst v8)) (.snd .v0) (.bool true)) (.fst (.snd v8)))))
                (.ret (.pair (.inl (.inl (.inl (.inl (.inl (.some (.snd .v0))))))) (.pair (esMk
                      (cRecordE L Δ .v2 (.fst .v3) (.fst .v0) (.pair (.pair (.fst .v3)
                          (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
                          (.pair (.fst (.snd .v3)) (.snd .v0)))
                        (.bool false))
                      (.snd .v1)
                      (esAbort (.fst v9)))
                    (.fst (.snd v9))))))))))
      (fun _ yr =>
        HR2 yr.1.2.1.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1.1 ∧
        (∃ r1, yr.1.1 = .inl (.inl (.inl (.inl (.inl r1)))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)))
      (B_ss + max 65000 B_fs) := by
  let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
  have h1Fit : Fits w 1 := fits_mono (by omega) h2Fit
  have hTcFit : Fits w tcPost := fits_mono (hHk.tc_le_ep.trans (Nat.le_succ _)) hEp1Fit
  have hU1Fit : Fits w (used + 1) := fits_mono (Nat.succ_le_succ (Nat.le_succ _)) hU2Fit
  have hVpMono : ∀ v, FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre v →
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost v :=
    fun _ hv => hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step)
      ((Nat.le_add_right _ _).trans hHk.sk_step)
  have hGsIdle : ∀ (s : (mapTy (fSortCKA ℓ Pt) (cGsTy (mVpTyAt ℓ Pt))).denote),
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) s →
      GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2)
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) hVpMono
  refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 ((B_ss + max 65000 B_fs) + max 0 0))) (by omega) ?_
  refine SubstSrcOK.bind_fs
    (Qa := fun ρ pmr =>
      let ρM := evalEnvMap envMap ρ
      let es0 := (compilePureAuxExpr MP (.fst (Expr.v5 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ)
          (mbStepTupTyAt ℓ Pt)))).eval ρM
      HR0 es0.2.1 pmr.2 ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
        (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧
      FsSendMsgOK ℓ Pt pmr.1.2.1)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ rfl (fun _ _ _ => trivial) (fun ρ hp _ => hPre ρ hp)) ?_
  refine SubstSrcOK.ite_noOp_fs' (isWire_fsFst hwEnv) _ rfl (fun _ _ _ => exprFitsW_orE trivial trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (isWire_fsFst hwEnv) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨pmr, r0⟩, ρ⟩
        rw [evalEnvMap_liftEnvFst]
        exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.2.1),
          hGsIdle _ hp1.1.2.2.1, ⟨none, rfl, fig8DFROutBound_inl_none w n q⟩⟩)
  · refine SubstSrcOK.caseOpt_noOp_fs' (isWire_fsFst hwEnv) _
      (noOpExpr_of_exprOps_false _ (exprOps_false_cEpMgmtE Δ qep (exprOps_false_of_noOpExpr _ rfl)
          (exprOps_false_of_noOpExpr _ rfl)
          (exprOps_false_of_noOpExpr _ rfl)))
      (fun ρ1 hp1 hfit_ => by
        clear hfit_
        rcases ρ1 with _ | ⟨⟨pmr, r0⟩, ρ⟩
        rw [evalEnvMap_liftEnvFst]
        exact exprFitsW_cEpMgmtE _ Δ qep _ _ _ _ trivial trivial (exprFitsW_isSomeE trivial)
          hp1.1.2.2.1 h2Fit hQepFit hEp1Fit hEpDFit hU1Fit)
      ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWire_fsFst hwEnv) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ1 hp1 hfit_ => by
          clear hfit_
          rcases ρ1 with _ | ⟨⟨pmr, r0⟩, ρ⟩
          rw [evalEnvMap_liftEnvFst]
          exact ⟨hHk.hr12 _ _ (hHk.hr01 _ _ hp1.1.1.2.1),
            hGsIdle _ hp1.1.1.2.2.1, ⟨none, rfl, fig8DFROutBound_inl_none w n q⟩⟩)
    · have hInv2 : ∀ (ρ2 : Env (mapTy (fSortCKA ℓ Pt) (cGsTy (mVpTyAt ℓ Pt)) ::
          .prod (mapTy (fSortCKA ℓ Pt) (sendArgTyAt ℓ Pt)) (routerStTy ℓ Pt) :: Δctx)),
          (((P (envTl (envTl ρ2)) ∧ (let ρM := evalEnvMap envMap (envTl (envTl ρ2))
               let es0 := (compilePureAuxExpr MP
                 (.fst (Expr.v5 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                   (sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ)
                   (mbStepTupTyAt ℓ Pt)))).eval ρM
               HR0 es0.2.1 (envHd (envTl ρ2)).2 ∧
               GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
                 (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧
               FsSendMsgOK ℓ Pt (envHd (envTl ρ2)).1.2.1)) ∧
            (compilePureAuxExpr MP (orE (esAbort (.fst .v6)) (cGsWin (esG (.fst .v6))))).eval
              (evalEnvMap (liftEnvFst envMap) (envTl ρ2)) = false) ∧
            (compilePureAuxExpr MP (cEpMgmtE Δ qep (esG (.fst .v6)) (.fst .v0) (isSomeE (.snd (.snd .v0))))).eval
              (evalEnvMap (liftEnvFst envMap) (envTl ρ2)) = some (envHd ρ2)) →
          let es0 := (compilePureAuxExpr MP
            (.fst (Expr.v5 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
              (sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ)
              (mbStepTupTyAt ℓ Pt)))).eval (evalEnvMap envMap (envTl (envTl ρ2)))
          HR0 es0.2.1 (envHd (envTl ρ2)).2 ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
            (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) (envHd ρ2) ∧
          FsSendMsgOK ℓ Pt (envHd (envTl ρ2)).1.2.1 ∧
          (compilePureAuxExpr MP (.fst (Expr.v7 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
              (cGsTy (mVpTyAt ℓ Pt) :: sendArgTyAt ℓ Pt ::
                sendArgTyAt ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTyAt ℓ Pt :: Γ)
              (mbStepTupTyAt ℓ Pt)))).eval (evalEnvMap (liftEnv1 (liftEnvFst envMap)) ρ2) = es0 := by
        intro ρ2 hp2
        rcases ρ2 with _ | ⟨s1, _ | ⟨⟨pmr, r0⟩, ρ⟩⟩
        have hGs0 := hp2.1.1.2.2.1
        have hs1Spec := gsOK_cEpMgmtE MP Δ qep hQepCap _ _ _ _
          (by simp only [envTl_cons, evalEnvMap_liftEnvFst]; exact hGs0) s1 hp2.2
        refine ⟨hp2.1.1.2.1, hGs0, hs1Spec.1, hp2.1.1.2.2.2, ?_⟩
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        rfl
      refine SubstSrcOK.bind_fs
        (Qa := fun _ yr1 =>
          HR2 yr1.1.2 yr1.2 ∧
          (∀ s2 hdr ct, yr1.1.1 = some (s2, hdr, ct) → FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost s2 ∧
            hdr.1 ≤ tcPost ∧ FsSendCtOK ℓ q n Pt ct))
        (vSendC_substSrcOK hOps hHk h2Fit hTcFit _ (exprWk1 (.snd (.var .zero)))
          _ _ _ _ _ _ _ (isWire_fs1 (isWire_fsFst hwEnv)) rfl rfl rfl rfl
          (by simp [pGet, cGsSt, noOpExpr, Expr.v0, Expr.v1]) rfl rfl rfl
          (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1)))
          (fun ρ2 hp2 hfit_ => by
            clear hfit_
            obtain ⟨hHR0, _, hs1OK, hmOK, hesEq⟩ := hInv2 ρ2 hp2
            rcases ρ2 with _ | ⟨s1, _ | ⟨⟨pmr, r0⟩, ρ⟩⟩
            have hs1Vp : FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre
                (if pmr.1 then s1.1.2 else s1.1.1) := hs1OK.vpP pmr.1
            dsimp only
            exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial,
              trivial, trivial, trivial,
              by
                change HR0
                  ((compilePureAuxExpr MP
                    (.fst (Expr.v7 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
                      (mbStepTupTyAt ℓ Pt)))).eval
                    (evalEnvMap (liftEnv1 (liftEnvFst envMap)) (Env.cons s1 (Env.cons (pmr, r0) ρ)))).2.1 r0
                rw [hesEq]; exact hHR0,
              by rw [evalEnvMap_liftEnv1]; exact hs1OK,
              by rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact hs1Vp,
              by rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact hmOK,
              rfl⟩))
        (bucketModeTransmitPost_substSrcOK hHk hℓ hPt h1Fit hEpDFit hIdx1Fit hU2Fit hEpLt60 hIdxMa
          hVpMono hGsIdle _ _ (isWire_fsFst (isWire_fs1 (isWire_fsFst hwEnv))) rfl
          (fun ρ3 hp3 => by
            rcases ρ3 with _ | ⟨⟨yr1, r1⟩, ρ2⟩
            obtain ⟨_, hGs0, hs1OK, hmOK, hesEq⟩ := hInv2 ρ2 hp3.1
            dsimp only
            rw [evalEnvMap_liftEnvFst]
            refine ⟨hp3.2.1, hp3.2.2, ?_, ?_, ?_⟩
            · change GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
                (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
                ((compilePureAuxExpr MP
                  (.fst (Expr.v7 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _
                    (mbStepTupTyAt ℓ Pt)))).eval
                  (evalEnvMap (liftEnv1 (liftEnvFst envMap)) ρ2)).1
              rw [hesEq]; exact hGs0
            · rw [evalEnvMap_liftEnv1_eq]; exact hs1OK
            · rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq]; exact hmOK))

private abbrev mbInjOutTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod (.opt (ckaRrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (mbEsTyAt ℓ Pt)

private abbrev mbRecvArgTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod .bool (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))

/-- Arm 3 (`.inject`) post-`injectEC` `.ret` continuation (`3250000` work via
`isHonestHdrMultiDFBucketE_sessOK`). -/
private theorem bucketModeInjectRet_substSrcOK
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la gMain : Bool} {sIdx qep' qR B0 epCap idxCap maxAccCap used tcPre scPre skPre
 tcPost scPost skPost : ℕ}
 {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
 (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
 {HR2 : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote → (routerStTy ℓ Pt).denote → Prop}
 (h1Fit : Fits w 1) (hTc1Fit : Fits w (tcPre + 1))
 {t1 t2 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
 {Δctx : List (Ty (sSig))}
 (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
 (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)) u →
 Expr (aFig8Ops) Δctx u)
 (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
 {P : Env Δctx → Prop}
 (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
 (hrWire : isWireOnly rExpr = true)
 (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
 (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)) =
 (idOf .A, idOf .B))
 (hPre : ∀ ρ, P ρ →
 let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
 let ρM := evalEnvMap envMap ρ
 let yr := (compilePureAuxExpr MP (Expr.v0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)
 (mbInjOutTyAt ℓ Pt))).eval ρM
 let es0 := (compilePureAuxExpr MP (.fst (Expr.v4 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)
 (mbStepTupTyAt ℓ Pt)))).eval ρM
 GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
 (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1 ∧
 HR2 yr.2.2.1 (rExpr.eval ρ) ∧
 GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
 (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.2.1 ∧
 Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1))) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      (t := .prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))
      envMap rExpr P
      (.ret (.pair (.inl (.inl (.inr (.fst .v0)))) (.pair (.snd .v0) (.ite
            (.and (.and (.not (cGsWin (esG (.fst .v4)))) (cGsWin (esG (.snd .v0)))) (orE (.bool gMain)
                (.and (.eqN (.fst (.fst (.snd .v1)))
                    (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1)))
                  (.not (isHonestHdrMultiDFBucketE (esH (.fst .v4)) (.fst (.snd .v1)))))))
            (.some (.fst (.fst (.snd .v1))))
            (.fst (.snd .v4))))))
      (fun _ yr =>
        HR2 yr.1.2.1.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1.1 ∧
        (∃ r1, yr.1.1 = .inl (.inl (.inr r1)) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))))
      3250000 := by
  let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)) →
      Prop := fun ρM =>
    ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)) =
      (idOf .A, idOf .B) ∧
    GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
      (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
      ((compilePureAuxExpr MP (.fst (Expr.v4 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)
          (mbStepTupTyAt ℓ Pt)))).eval ρM).1
  have hHon := isHonestHdrMultiDFBucketE_sessOK hOps (P := P₀) (esH (.fst .v4)) (.fst (.snd .v1)) (fun _ h => h.1)
    (pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
      (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP (esH (.fst .v4)) trivial
      (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
      (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP (.fst (.snd .v1)) trivial
      (fun _ _ _ => trivial) (fun _ _ _ => trivial))
  have hEqEp := pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
    (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP
    (.eqN (.fst (.fst (.snd .v1))) (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1))) (by
      simp [vpTcurNat, pGet, cGsSt, esG, Expr.v0, Expr.v1, Expr.v4, ExprOps]) (fun ρM h _ => by
      have hv := h.2.vpP ((compilePureAuxExpr MP
        (.fst (Expr.v1 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)
          (mbRecvArgTyAt ℓ Pt)))).eval ρM)
      refine ⟨trivial, exprFitsW_pGet trivial trivial, h1Fit, ?_⟩
      exact fits_mono (Nat.succ_le_succ hv.1) hTc1Fit)
    (fun _ _ _ => trivial)
  have hCond : SOKw Ans Wd P₀ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
          (.and (.and (.not (cGsWin (esG (.fst .v4)))) (cGsWin (esG (.snd .v0)))) (orE (.bool gMain)
              (.and (.eqN (.fst (.fst (.snd .v1)))
                  (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1)))
                (.not (isHonestHdrMultiDFBucketE (esH (.fst .v4)) (.fst (.snd .v1)))))))))
      (fun _ _ => True) 3250000 := by
    have hLeft := pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
      (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP
      (.and (.not (cGsWin (esG (.fst .v4)))) (cGsWin (esG (.snd .v0))))
      (by simp [cGsWin, esG, Expr.v0, Expr.v4, ExprOps])
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
    have hForged := liftReE_and (Qa := fun _ _ => True) hEqEp (liftReE_not (Qa := fun _ _ => True) hHon)
    have hOr : SOKw Ans Wd P₀ (lRE (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP (orE (.bool gMain)
              (.and (.eqN (.fst (.fst (.snd .v1)))
                  (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1)))
                (.not (isHonestHdrMultiDFBucketE (esH (.fst .v4)) (.fst (.snd .v1))))))))
        (fun _ _ => True) 3250000 := by
      dsimp only [orE, compilePureAuxExpr]
      exact (liftReE_ite (Q := fun _ _ => True) (liftReE_bool _ gMain)
        ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le 3250000))
        (hForged.conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    exact (liftReE_and (Qa := fun _ _ => True) hLeft hOr).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hWinEp := (liftReE_ite (Q := fun _ _ => True) hCond
    (pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
      (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP
      (.some (.fst (.fst (.snd .v1)))) trivial
      (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
      (A := Ans) (Wd := Wd) (P := P₀) (Q := fun _ _ => True) MP
      (.fst (.snd .v4)) trivial
      (fun _ _ _ => trivial) (fun _ _ _ => trivial))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le
  have hOutE := pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
    (A := Ans) (Wd := Wd) (P := P₀)
    (Q := fun ρM y => y = .inl (.inl (.inr ((compilePureAuxExpr MP
      (.fst (Expr.v0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)
        (mbInjOutTyAt ℓ Pt)))).eval ρM)))) MP
    (.inl (.inl (.inr (.fst .v0))) : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)
      (ckaRTyAt ℓ Pt))
    trivial
    (fun _ _ _ => trivial) (fun _ _ _ => rfl)
  have hEsE := pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
    (A := Ans) (Wd := Wd) (P := P₀)
    (Q := fun ρM y => y = (compilePureAuxExpr MP
      (.snd (Expr.v0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (mbInjOutTyAt ℓ Pt :: mbRecvArgTyAt ℓ Pt :: t1 :: t2 :: mbStepTupTyAt ℓ Pt :: Γ)
        (mbInjOutTyAt ℓ Pt)))).eval ρM) MP
    (.snd .v0) trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)
  exact SubstSrcOK.ret_fsPure hwEnv hrWire
    ((liftReE_pair hOutE (liftReE_pair hEsE hWinEp)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
    (fun ρ hp _ => ⟨hAux ρ hp, (hPre ρ hp).1⟩) (fun ρ yr hp _ ⟨hOutEq, hEsEq, _⟩ => by
      obtain ⟨_, hHR, hGs, hBnd⟩ := hPre ρ hp
      rw [hEsEq]
      exact ⟨hHR, hGs, ⟨_, hOutEq, hBnd⟩⟩)

/-- Arm 4 (`.corrupt`) inner body of `bucketModeHandleDFPaperC` (`qB .cs` work). -/
private theorem bucketModeCorrupt_substSrcOK
 {uMax : ℕ}
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la gMain : Bool} {tL : Option ℕ}
 {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
 cntPre cntPost u0 : ℕ}
 {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
 {qB : FSHdrTag → ℕ}
 (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
 (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
 (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
 (hw192 : w ≤ 192) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
 (hLFit : Fits w L) (hsIdxFit : Fits w sIdx) (htHFit : Fits w (healEpoch tL))
 (hU1Fit : Fits w (used + 1))
 (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
 (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000)
 (htcStep : tcPre ≤ tcPost) (hscStep : scPre ≤ scPost) (hskStep : skPre ≤ skPost)
 {HPrefix0 HPrefix1 : _ → Prop}
 (hPref : ∀ p, HPrefix0 p → HPrefix1 p)
 (hCnt : cntPre ≤ cntPost) (hu2 : u0 + 2 ≤ uMax)
 (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
 {t1 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
 {Δctx : List (Ty (sSig))}
 (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.bool :: t1 :: mbStepTupTyAt ℓ Pt :: Γ)) u →
 Expr (aFig8Ops) Δctx u)
 (rExpr : Expr (aFig8Ops) Δctx (routerStTy ℓ Pt))
 {P : Env Δctx → Prop}
 (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
 (hrWire : isWireOnly rExpr = true)
 (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get
 (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.bool :: t1 :: mbStepTupTyAt ℓ Pt :: Γ)) =
 (idOf .A, idOf .B))
 (hPre : ∀ ρ, P ρ →
 let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
 let ρM := evalEnvMap envMap ρ
 let es0 := (compilePureAuxExpr MP (.fst (Expr.v2 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (.bool :: t1 :: mbStepTupTyAt ℓ Pt :: Γ) (mbStepTupTyAt ℓ Pt)))).eval ρM
 FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 es0.2.1 (rExpr.eval ρ) ∧
 GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
 (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) es0.1) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      (t := .prod (ckaRTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))
      envMap rExpr P
      (.ite (orE (esAbort (.fst .v2))
          (orE (cGsWin (esG (.fst .v2))) (.not (cCorrAllowedPaperE L (esG (.fst .v2)) .v0))))
        (.ret (.pair (.inl (.inr .none)) (.pair (.fst .v2) (.fst (.snd .v2)))))
        (.bind (fsMultiDFBucketModeRevealC L gMain la tL
            (esH (.fst .v2)) (esG (.fst .v2)) .v0 (pGet (cGsSt (esG (.fst .v2))) .v0))
          (.caseOpt (.fst .v0) (.ret (.pair (.inl (.inr .none))
              (.pair (esMk (esG (.fst .v3)) (.snd .v0) (.bool true)) (.fst (.snd .v3)))))
            (.ret (.pair (.inl (.inr (.some .v0))) (.pair
                (esMk (cAfterCorrE L (esG (.fst .v4)) .v2) (.snd .v1) (esAbort (.fst .v4)))
                (.fst (.snd .v4))))))))
      (fun _ yr =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr.1.2.1.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPost scPost skPost) (FsRecOK ℓ q n Pt) yr.1.2.1.1 ∧
        (∃ r1, yr.1.1 = .inl (.inr r1) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr r1)) ∧
          (∀ st, r1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)))
      (qB .cs) := by
  let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
  have hStepIdle : ∀ h r, FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntPre u0 h r →
      FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) h r :=
    fun _ _ h => ⟨h.1, hPref _ h.2.1, fsBookStrongTblOK_mono hCnt h.2.2.1,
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
  refine SubstSrcOK.le_work (B := max 0 (qB .cs + max 0 0)) (by omega) ?_
  refine SubstSrcOK.ite_noOp_fs' hwEnv _
    (by
      simp only [orE, esAbort, cGsWin, esG, noOpExpr, Expr.v0, Expr.v2, Bool.and_true, Bool.true_and]
      exact noOpExpr_of_exprOps_false _
        (exprOps_false_cCorrAllowedPaperE L (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)))
    (fun _ _ _ => exprFitsW_orE trivial
      (exprFitsW_orE trivial (exprFitsW_cCorrAllowedPaperE _ L hLFit _ _ _ trivial trivial)))
    ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs hwEnv hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
      (fun ρ hp _ => ⟨hStepIdle _ _ (hPre ρ hp.1).1, hGsIdle _ (hPre ρ hp.1).2,
        ⟨none, rfl, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩⟩)
  · refine SubstSrcOK.bind_fs
      (Qa := fun _ yr1 =>
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost (u0 + 2) yr1.1.2 yr1.2 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr1.1.1)) ∧
        (∀ st, yr1.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none))
      (fsMultiDFBucketModeRevealC_substSrcOK hc hAns hw192 hLFit hsIdxFit htHFit hPt
        htcBound htc60 hsc60 hskBound hPref hCnt hu2 hRMono
        envMap rExpr _ _ _ _ hwEnv hrWire rfl rfl
        rfl (by simp [pGet, cGsSt, esG, noOpExpr, Expr.v0, Expr.v2])
        (fun ρ hp => hAux ρ hp.1)
        (fun ρ hp _ => by
          obtain ⟨hStep0, hGs0⟩ := hPre ρ hp.1
          exact ⟨trivial, trivial, trivial,
            by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact exprFitsW_pGet trivial trivial,
            hStep0, hGs0, hGs0.vpP ((compilePureAuxExpr MP
              (Expr.v0 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                (.bool :: t1 :: mbStepTupTyAt ℓ Pt :: Γ) .bool)).eval (evalEnvMap envMap ρ))⟩))
      ?_
    refine SubstSrcOK.caseOpt_noOp_fs' (isWire_fsFst hwEnv) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact SubstSrcOK.ret_noOp_fs (isWire_fsFst hwEnv) rfl _ rfl
        (fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨⟨yr1, r1⟩, ρ⟩
          rw [evalEnvMap_liftEnvFst]
          exact ⟨hp1.1.2.1, hGsIdle _ (hPre ρ hp1.1.1.1).2,
            ⟨none, rfl, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩⟩)
    · exact SubstSrcOK.ret_noOp_fs (isWire_fs1 (isWire_fsFst hwEnv)) rfl _
        (by
          simp only [noOpExpr, esMk, esAbort, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v4,
            Bool.and_true, Bool.true_and]
          exact noOpExpr_of_exprOps_false _
            (exprOps_false_cAfterCorrE L (exprOps_false_of_noOpExpr _ rfl) (exprOps_false_of_noOpExpr _ rfl)))
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨stOut, _ | ⟨⟨yr1, r1⟩, ρ⟩⟩
          have hGs0 := (hPre ρ hp2.1.1.1).2
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          exact ⟨trivial, ⟨exprFitsW_cAfterCorrE _ L hLFit hU1Fit _ _ _ hGs0 trivial trivial,
              trivial, trivial⟩,
            trivial⟩)
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨stOut, _ | ⟨⟨yr1, r1⟩, ρ⟩⟩
          have hGs0 := (hPre ρ hp2.1.1.1).2
          have hEq : yr1.1 = some stOut := hp2.2
          have hOut : Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some stOut))) := by
            have h0 := hp2.1.2.2.1
            simp only [envHd_cons, envTl_cons] at h0
            rw [hEq] at h0; exact h0
          have hNone : ∀ k > stOut.2.2.2.2.2.2, stOut.2.2.2.1 k = none := hp2.1.2.2.2 stOut hEq
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          refine ⟨hp2.1.2.1, ?_, ⟨some stOut, rfl, hOut, fun st hst => by
            injection hst with h1; subst h1; exact hNone⟩⟩
          dsimp only [esMk, compilePureAuxExpr, Expr.eval]
          exact (gsOK_cAfterCorrE MP L _ _ _ hGs0).mono le_rfl le_rfl le_rfl le_rfl hVpMono)

/-- Mode-independent source-reply predicate for `bucketModeHandleDFPaperC`, shared across both
`gMain = true` (`Main`) and `gMain = false` (`ForgedHdr`) inside `ckaCoinBranchDFRed`. -/

private def bucketSrcOut (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt]
    (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote) : Prop :=
  match tq with
  | .inl (.inl (.inl (.inl (.inl _)))) =>
      ∃ r1, r₂ = .inl (.inl (.inl (.inl (.inl r1)))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)
  | .inl (.inl (.inl (.inl (.inr _)))) =>
      ∃ r1, r₂ = .inl (.inl (.inl (.inl (.inr r1)))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)
  | .inl (.inl (.inl (.inr _))) =>
      ∃ r1, r₂ = .inl (.inl (.inl (.inr r1))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))
  | .inl (.inl (.inr _)) =>
      ∃ r1, r₂ = .inl (.inl (.inr r1)) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))
  | .inl (.inr _) =>
      ∃ r1, r₂ = .inl (.inr r1) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr r1)) ∧
        (∀ st, r1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)
  | .inr _ =>
      ∃ r1, r₂ = .inr r1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))


end AutoVars

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {idOf : Party → IdentityKey}

local notation "rQMacro" => routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem bucketSrcOut_spec
 (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote)
 (hr : bucketSrcOut ℓ w n q Pt tq r₂) :
    Fig8DFRMatch tq (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) ∧
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) := by
  rcases tq with (((((_ | _) | _) | _) | _) | _)
  · rcases hr with ⟨r1, hrEq, hOut⟩
    exact fig8AdaptRDF_match_and_outBound _ r₂
      (fun _ hEq => by
        rw [hrEq] at hEq
        injection hEq with h1; injection h1 with h2; injection h2 with h3
        injection h3 with h4; injection h4 with h5; rw [h5] at hOut; exact hOut)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
  · rcases hr with ⟨r1, hrEq, hOut⟩
    exact fig8AdaptRDF_match_and_outBound _ r₂
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by
        rw [hrEq] at hEq
        injection hEq with h1; injection h1 with h2; injection h2 with h3
        injection h3 with h4; injection h4 with h5; rw [h5] at hOut; exact hOut)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
  · rcases hr with ⟨r1, hrEq, hOut⟩
    exact fig8AdaptRDF_match_and_outBound _ r₂
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by
        rw [hrEq] at hEq
        injection hEq with h1; injection h1 with h2; injection h2 with h3
        injection h3 with h4; rw [h4] at hOut; exact hOut)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
  · rcases hr with ⟨r1, hrEq, hOut⟩
    exact fig8AdaptRDF_match_and_outBound _ r₂
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by
        rw [hrEq] at hEq
        injection hEq with h1; injection h1 with h2; injection h2 with h3
        rw [h3] at hOut; exact hOut)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
  · rcases hr with ⟨r1, hrEq, hOut, hNone⟩
    exact fig8AdaptRDF_match_and_outBound _ r₂
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun st hEq => by
        rw [hrEq] at hEq
        injection hEq with h1; injection h1 with h2
        rw [h2] at hOut; exact ⟨hNone st h2, hOut⟩)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
  · rcases hr with ⟨r1, hrEq, hOut⟩
    exact fig8AdaptRDF_match_and_outBound _ r₂
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by rw [hrEq] at hEq; nomatch hEq)
      (fun _ hEq => by
        rw [hrEq] at hEq
        injection hEq with h1; rw [h1] at hOut; exact hOut)

private theorem bucketModeHandle_arms01
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la gMain par : Bool} {tL : Option ℕ}
 {sIdx qep' qR B0 qep_c Δcka m : ℕ}
 {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
 (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
 (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
 (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
 (hKFit : Fits w (fsAuthCapK ℓ))
 (hm : m < q) (hqep : qep_c ≤ q + 4) (hΔ : Δcka ≤ 2)
 {HPrefix0 HPrefix2 : _ → Prop}
 {HR1 : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote → (routerStTy ℓ Pt).denote → Prop}
 {B_ss B_fs B_sr B_fr B_rv : ℕ}
 (hHk : FsHooksSubstSOK (idOf := idOf) hw0 Ans Wd n q 0 stage la sIdx qep' qR B0
 (hooksFSMultiDFBucketPaperModeC (q + 1) B0 Δcka 4 (qep_c + 1) gMain tL par la)
 (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
 (m + 1) (m + 2) m (m + 1) (m * maxForwardJumps) ((m + 1) * maxForwardJumps)
 (FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv m (2 * m))
 HR1
 (FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2))
 B_ss B_fs B_sr B_fr B_rv)
 (hBsend : B_ss + max 65000 B_fs ≤ outerDFXS ℓ n q)
 {Δ : List (Ty (sSig))}
 (env0 : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) u →
 Expr (aFig8Ops) Δ u)
 (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
 {P : Env Δ → Prop}
 (hw0Env : ∀ ⦃u⦄ v, isWireOnly (env0 (u := u) v) = true)
 (hrWire : isWireOnly rExpr = true)
 (tq : (Fig8DFG Pt ℓ).Domain) (hQin : outerDFQinOf Pt ℓ w n tq)
 (htq : (∃ x, tq = .inl (.inl (.inl (.inl (.inl x))))) ∨ (∃ x, tq = .inl (.inl (.inl (.inl (.inr x))))))
 (hAux : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get
 (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) =
 (idOf .A, idOf .B))
 (hQEq : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (.succ .zero) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
 (hStPre : ∀ ρ, P ρ →
 let stVal := envHd (evalEnvMap env0 ρ)
 FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv m (2 * m) stVal.1.2.1 (rExpr.eval ρ) ∧
 GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
 (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps)) (FsRecOK ℓ q n Pt)
 stVal.1.1) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt])
      env0 rExpr P
      (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps
        gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
      (fun _ v =>
        ValFitsW w (sEnc) (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)) v.1.2 ∧
        ValFitsW w (sEnc) (routerStTy ℓ Pt) v.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1 + 1) (2 ^ 60) (2 * m + 2)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
          (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) v.1.2.1.2.1 v.2 ∧
        bucketSrcOut ℓ w n q Pt tq v.1.1)
      (outerDFXS ℓ n q) := by
  have _ := hq32
  have _ := hqep
  have _ := hΔ
  have _ := hm
  have hmf : maxForwardJumps = 25000 := rfl
  have h2Fit : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hQepFit : Fits w (qep_c + 1) := fits_of_lt64 hw64 (by omega)
  have hEp1Fit : Fits w (2 * q + 8 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpDFit : Fits w (2 * q + 8 + (2 + Δcka)) := fits_of_lt64 hw64 (by omega)
  have hIdx1Fit : Fits w (m + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hU2Fit : Fits w (2 * m + 2) := fits_of_lt64 hw64 (by omega)
  rcases htq with ⟨⟨p, ⟨pub, msg⟩, rOpt⟩, rfl⟩ | ⟨⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, rOpt⟩, rfl⟩
  · -- Arm 0: `.transmit`
    have hUnp := outerDFQin_tr_unpack hKFit p pub msg rOpt hQin
    have hCore : SubstSrcOK K decT hw0 (sEnc) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (rQMacro stage la sIdx qR)
        (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt])
        env0 rExpr P
        (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps
          gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
        (fun _ v =>
          FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) v.1.2.1.2.1 v.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1 + 1) (2 ^ 60) (2 * m + 2)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
            (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
          bucketSrcOut ℓ w n q Pt (.inl (.inl (.inl (.inl (.inl (p, (pub, msg), rOpt)))))) v.1.1)
        (0 + (B_ss + max 65000 B_fs)) := by
      dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
        bucketModeHandleDFPaperC]
      refine SubstSrcOK.bind_fs
        (Qa := fun ρ tup =>
          tup.1 = ((envHd (evalEnvMap env0 ρ)).1, (envHd (evalEnvMap env0 ρ)).2,
            adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inl (p, (pub, msg), rOpt)))))))) ∧
          tup.2 = rExpr.eval ρ)
        (SubstSrcOK.ret_noOp_fs hw0Env hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ hp _ => by
            dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.eval]
            simp only [env_get_zero, env_get_succ]
            exact ⟨congrArg (fun qv => (_, _, qv)) (hQEq ρ hp), trivial⟩))
        ?_
      refine caseSum_inl_noOp_fs (isWire_fsFst hw0Env) (.snd (.snd .v0)) rfl (fun _ _ _ => trivial)
        (fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
          rw [evalEnvMap_liftEnvFst]
          exact congrArg (fun x => x.2.2) hp1.2.1) ?_
      refine caseSum_inl_noOp_fs (isWire_fs1 (isWire_fsFst hw0Env)) .v0 rfl (fun _ _ _ => trivial)
        (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp2.2) ?_
      refine caseSum_inl_noOp_fs (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env))) .v0 rfl (fun _ _ _ => trivial)
        (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp3.2) ?_
      refine caseSum_inl_noOp_fs (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env)))) .v0 rfl
        (fun _ _ _ => trivial)
        (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp4.2) ?_
      refine caseSum_inl_noOp_fs (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env))))) .v0 rfl
        (fun _ _ _ => trivial)
        (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp5.2) ?_
      exact bucketModeTransmit_substSrcOK hOps hHk hℓ hPt h2Fit hQepFit hEp1Fit hEpDFit hIdx1Fit
        hU2Fit (by omega) (by omega) (by omega)
        _ _
        (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env))))))
        rfl
        (fun ρ6 hp6 =>
          (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans
            ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans
              ((auxVar_fsFst _ _).trans (hAux _ hp6.1.1.1.1.1.1)))))))
        (fun ρ6 hp6 => by
          rcases ρ6 with _ | ⟨arg, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩⟩⟩⟩⟩
          have hPre0 := hStPre ρ0 hp6.1.1.1.1.1.1
          have htup := hp6.1.1.1.1.1.2
          simp only [envHd_cons, envTl_cons] at htup
          have harg : arg = (partyEnc p, (ReductionDsl.lpubV pub, msg), rOpt) := hp6.2
          subst harg
          dsimp only
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1,
            evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v5, Expr.eval]
          simp only [exprWk1_eval, env_get_zero, env_get_succ, envHd_cons, envTl_cons]
          rw [congrArg Prod.fst htup.1, htup.2]
          exact ⟨hPre0.1, hPre0.2, hUnp.1⟩)
    exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨hStep, hGs, hOut⟩, hv⟩ => ⟨hv.1.2, hv.2, hGs, hStep, hOut⟩)
      ((by omega : 0 + (B_ss + max 65000 B_fs) ≤ B_ss + max 65000 B_fs).trans hBsend)
  · -- Arm 1: `.challenge` (`0` work)
    have hCore : SubstSrcOK K decT hw0 (sEnc) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (rQMacro stage la sIdx qR)
        (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt])
        env0 rExpr P
        (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps
          gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
        (fun _ v =>
          FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv m (2 * m) v.1.2.1.2.1 v.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps))
            (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
          bucketSrcOut ℓ w n q Pt
            (.inl (.inl (.inl (.inl (.inr (p, (pub0, m0), (pub1, m1), rOpt)))))) v.1.1)
        (0 + 0) := by
      dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
        bucketModeHandleDFPaperC]
      refine SubstSrcOK.bind_fs
        (Qa := fun ρ tup =>
          tup.1 = ((envHd (evalEnvMap env0 ρ)).1, (envHd (evalEnvMap env0 ρ)).2,
            adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc
              (.inl (.inl (.inl (.inl (.inr (p, (pub0, m0), (pub1, m1), rOpt)))))))) ∧
          tup.2 = rExpr.eval ρ)
        (SubstSrcOK.ret_noOp_fs hw0Env hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ hp _ => by
            dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.eval]
            simp only [env_get_zero, env_get_succ]
            exact ⟨congrArg (fun qv => (_, _, qv)) (hQEq ρ hp), trivial⟩))
        ?_
      refine caseSum_inl_noOp_fs (isWire_fsFst hw0Env) (.snd (.snd .v0)) rfl (fun _ _ _ => trivial)
        (fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
          rw [evalEnvMap_liftEnvFst]; exact congrArg (fun x => x.2.2) hp1.2.1) ?_
      refine caseSum_inl_noOp_fs (isWire_fs1 (isWire_fsFst hw0Env)) .v0 rfl (fun _ _ _ => trivial)
        (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp2.2) ?_
      refine caseSum_inl_noOp_fs (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env))) .v0 rfl (fun _ _ _ => trivial)
        (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp3.2) ?_
      refine caseSum_inl_noOp_fs (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env)))) .v0 rfl
        (fun _ _ _ => trivial)
        (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp4.2) ?_
      refine caseSum_inr_noOp_fs (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env))))) .v0 rfl
        (fun _ _ _ => trivial)
        (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp5.2) ?_
      exact SubstSrcOK.ret_noOp_fs
        (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env))))))
        rfl _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ6 hp6 hfit_ => by
          clear hfit_
          rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩⟩⟩⟩⟩
          have hPre0 := hStPre ρ0 hp6.1.1.1.1.1.1
          have htup := hp6.1.1.1.1.1.2
          simp only [envHd_cons, envTl_cons] at htup
          dsimp only
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1,
            evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          simp only [exprWk1_eval, compilePureAuxExpr, mapVarAux, Expr.v5, Expr.eval,
            env_get_zero, env_get_succ, envHd_cons, envTl_cons]
          rw [congrArg Prod.fst htup.1, htup.2]
          exact ⟨hPre0.1, hPre0.2, ⟨none, rfl, fig8DFROutBound_inl_none w n q⟩⟩)
    exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨hStep, hGs, hOut⟩, hv⟩ =>
        ⟨hv.1.2, hv.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega)
            (fun _ h => h.mono (Nat.le_succ _) (Nat.le_succ _) (by rw [hmf]; nlinarith)),
          hHk.hr12 _ _ (hHk.hr01 _ _ hStep), hOut⟩)
      (by omega)

private theorem bucketModeHandle_arms23
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la gMain par : Bool} {tL : Option ℕ}
 {sIdx qep' qR B0 qep_c Δcka m : ℕ}
 {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
 (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
 (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
 (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
 (hInFit : Fits w (fsAuthCapIn ℓ n))
 (htLFit4 : ∀ x, tL = some x → Fits w x ∧ Fits w 4 ∧ Fits w (x + 4))
 (hm : m < q) (hqep : qep_c ≤ q + 4) (hΔ : Δcka ≤ 2)
 {HPrefix0 HPrefix2 : _ → Prop}
 {HR1 : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote → (routerStTy ℓ Pt).denote → Prop}
 {B_ss B_fs B_sr B_fr B_rv : ℕ}
 (hHk : FsHooksSubstSOK (idOf := idOf) hw0 Ans Wd n q 0 stage la sIdx qep' qR B0
 (hooksFSMultiDFBucketPaperModeC (q + 1) B0 Δcka 4 (qep_c + 1) gMain tL par la)
 (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
 (m + 1) (m + 2) m (m + 1) (m * maxForwardJumps) ((m + 1) * maxForwardJumps)
 (FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv m (2 * m))
 HR1
 (FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2))
 B_ss B_fs B_sr B_fr B_rv)
 (hBrecv : 2 * ((2 * m) * 375000000) + 3250000 + (B_sr + B_fr) + (400 * ℓ + 12000000) ≤ outerDFXS ℓ n q)
 {Δ : List (Ty (sSig))}
 (env0 : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) u →
 Expr (aFig8Ops) Δ u)
 (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
 {P : Env Δ → Prop}
 (hw0Env : ∀ ⦃u⦄ v, isWireOnly (env0 (u := u) v) = true)
 (hrWire : isWireOnly rExpr = true)
 (tq : (Fig8DFG Pt ℓ).Domain) (hQin : outerDFQinOf Pt ℓ w n tq)
 (htq : (∃ x, tq = .inl (.inl (.inl (.inr x)))) ∨ (∃ x, tq = .inl (.inl (.inr x))))
 (hAux : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get
 (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) =
 (idOf .A, idOf .B))
 (hQEq : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (.succ .zero) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
 (hStPre : ∀ ρ, P ρ →
 let stVal := envHd (evalEnvMap env0 ρ)
 FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv m (2 * m) stVal.1.2.1 (rExpr.eval ρ) ∧
 GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
 (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps)) (FsRecOK ℓ q n Pt)
 stVal.1.1) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt])
      env0 rExpr P
      (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps
        gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
      (fun _ v =>
        ValFitsW w (sEnc) (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)) v.1.2 ∧
        ValFitsW w (sEnc) (routerStTy ℓ Pt) v.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1 + 1) (2 ^ 60) (2 * m + 2)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
          (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) v.1.2.1.2.1 v.2 ∧
        bucketSrcOut ℓ w n q Pt tq v.1.1)
      (outerDFXS ℓ n q) := by
  have _ := hq32
  have _ := hqep
  have _ := hΔ
  have _ := hm
  have hmf : maxForwardJumps = 25000 := rfl
  have h1Fit : Fits w 1 := fits_of_lt64 hw64 (by norm_num)
  have h2Fit : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hL1Fit : Fits w (q + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hQep1Fit : Fits w (qep_c + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpFit : Fits w (2 * q + 8) := fits_of_lt64 hw64 (by omega)
  have hEpDFit : Fits w (2 * q + 8 + (2 + Δcka)) := fits_of_lt64 hw64 (by omega)
  have hTc1Fit : Fits w (m + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hSkipFit : Fits w (2 ^ 60 + maxForwardJumps + 1) := fits_of_lt64 hw64 (by rw [hmf]; norm_num)
  let cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) := bucketParPaperAuthCfgEC 4 tL par
  have hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true :=
    fun e he => noOpExpr_bucketParPaperInjectFullE 4 tL par e he
  have hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
        ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM :=
    fun e ρM he => exprFitsW_bucketParPaperInjectFullE hw64 par htLFit4 e ρM he
  rcases htq with ⟨⟨p, c⟩, rfl⟩ | ⟨⟨p, c⟩, rfl⟩
  · -- Arm 2: `.deliver`
    have hUnp := outerDFQin_dl_unpack hInFit hPt p c hQin
    have hCore : SubstSrcOK K decT hw0 (sEnc) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (rQMacro stage la sIdx qR)
        (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt])
        env0 rExpr P
        (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps
          gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
        (fun _ v =>
          FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) v.1.2.1.2.1 v.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
            (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
          bucketSrcOut ℓ w n q Pt (.inl (.inl (.inl (.inr (p, c))))) v.1.1)
        (0 + (((2 * m) * 375000000 + (B_sr + B_fr) + (400 * ℓ + 12000000)) + 0)) := by
      dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
        bucketModeHandleDFPaperC]
      refine SubstSrcOK.bind_fs
        (Qa := fun ρ tup =>
          tup.1 = ((envHd (evalEnvMap env0 ρ)).1, (envHd (evalEnvMap env0 ρ)).2,
            adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc (.inl (.inl (.inl (.inr (p, c))))))) ∧
          tup.2 = rExpr.eval ρ)
        (SubstSrcOK.ret_noOp_fs hw0Env hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ hp _ => by
            dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.eval]
            simp only [env_get_zero, env_get_succ]
            exact ⟨congrArg (fun qv => (_, _, qv)) (hQEq ρ hp), trivial⟩))
        ?_
      refine caseSum_inl_noOp_fs (isWire_fsFst hw0Env) (.snd (.snd .v0)) rfl (fun _ _ _ => trivial)
        (fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
          rw [evalEnvMap_liftEnvFst]; exact congrArg (fun x => x.2.2) hp1.2.1) ?_
      refine caseSum_inl_noOp_fs (isWire_fs1 (isWire_fsFst hw0Env)) .v0 rfl (fun _ _ _ => trivial)
        (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp2.2) ?_
      refine caseSum_inl_noOp_fs (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env))) .v0 rfl (fun _ _ _ => trivial)
        (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp3.2) ?_
      refine caseSum_inr_noOp_fs (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env)))) .v0 rfl
        (fun _ _ _ => trivial)
        (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp4.2) ?_
      exact SubstSrcOK.bind_fs
        (Qa := fun _ yr =>
          FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
            (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
        (deliverEC_substSrcOK hw64 hℓ hPt hOps cfg hHk h2Fit hL1Fit hEpFit hSkipFit _ _ _ _
          (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env)))))
          rfl rfl rfl
          (fun ρ5 hp5 =>
            (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans
              ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp5.1.1.1.1.1))))))
          (fun ρ5 hp5 hfit_ => by
            clear hfit_
            rcases ρ5 with _ | ⟨arg, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩⟩⟩⟩
            have hPre0 := hStPre ρ0 hp5.1.1.1.1.1
            have htup := hp5.1.1.1.1.2
            simp only [envHd_cons, envTl_cons] at htup
            have harg : arg = (partyEnc p, (c.1.1, c.1.2), ReductionDsl.lctV c.2) := hp5.2
            subst harg
            dsimp only
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1,
              evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            simp only [exprWk1_eval]
            refine ⟨trivial, trivial, ?_, ?_, hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2⟩
            · dsimp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval]
              simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]
              rw [congrArg Prod.fst htup.1, htup.2]; exact hPre0.1
            · dsimp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval]
              simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]
              rw [congrArg Prod.fst htup.1]; exact hPre0.2))
        (SubstSrcOK.ret_noOp_fs
          (isWire_fsFst (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env))))))
          rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ6 hp6 _ => by
            rcases ρ6 with _ | ⟨⟨yr, rOut⟩, _⟩
            exact ⟨hp6.2.1, hp6.2.2.1, ⟨yr.1, rfl, hp6.2.2.2⟩⟩))
    have hB2 : 0 + (((2 * m) * 375000000 + (B_sr + B_fr) + (400 * ℓ + 12000000)) + 0) ≤ outerDFXS ℓ n q := by
      refine (?_ : 0 + (((2 * m) * 375000000 + (B_sr + B_fr) + (400 * ℓ + 12000000)) + 0) ≤
        2 * ((2 * m) * 375000000) + 3250000 + (B_sr + B_fr) + (400 * ℓ + 12000000)).trans hBrecv
      clear * -
      omega
    exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨hStep, hGs, hOut⟩, hv⟩ =>
        ⟨hv.1.2, hv.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by clear * -; omega) (fun _ h => h), hStep, hOut⟩)
      hB2
  · -- Arm 3: `.inject`
    have hUnp := outerDFQin_ij_unpack hInFit hPt p c hQin
    have hCore : SubstSrcOK K decT hw0 (sEnc) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (rQMacro stage la sIdx qR)
        (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt])
        env0 rExpr P
        (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps
          gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
        (fun _ v =>
          FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) v.1.2.1.2.1 v.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
            (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
          bucketSrcOut ℓ w n q Pt (.inl (.inl (.inr (p, c)))) v.1.1)
        (0 + (((2 * m) * 375000000 + (B_sr + B_fr)) + 3250000)) := by
      dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
        bucketModeHandleDFPaperC]
      refine SubstSrcOK.bind_fs
        (Qa := fun ρ tup =>
          tup.1 = ((envHd (evalEnvMap env0 ρ)).1, (envHd (evalEnvMap env0 ρ)).2,
            adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc (.inl (.inl (.inr (p, c)))))) ∧
          tup.2 = rExpr.eval ρ)
        (SubstSrcOK.ret_noOp_fs hw0Env hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ hp _ => by
            dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.eval]
            simp only [env_get_zero, env_get_succ]
            exact ⟨congrArg (fun qv => (_, _, qv)) (hQEq ρ hp), trivial⟩))
        ?_
      refine caseSum_inl_noOp_fs (isWire_fsFst hw0Env) (.snd (.snd .v0)) rfl (fun _ _ _ => trivial)
        (fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
          rw [evalEnvMap_liftEnvFst]; exact congrArg (fun x => x.2.2) hp1.2.1) ?_
      refine caseSum_inl_noOp_fs (isWire_fs1 (isWire_fsFst hw0Env)) .v0 rfl (fun _ _ _ => trivial)
        (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp2.2) ?_
      refine caseSum_inr_noOp_fs (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env))) .v0 rfl (fun _ _ _ => trivial)
        (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp3.2) ?_
      exact SubstSrcOK.bind_fs
        (Qa := fun _ yr =>
          FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
            (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
        (injectEC_substSrcOK hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit hEpDFit _ _ _ _
          (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env))))
          rfl rfl rfl
          (fun ρ4 hp4 =>
            (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans
              ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp4.1.1.1.1)))))
          (fun ρ4 hp4 hfit_ => by
            clear hfit_
            rcases ρ4 with _ | ⟨arg, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩⟩⟩
            have hPre0 := hStPre ρ0 hp4.1.1.1.1
            have htup := hp4.1.1.1.2
            simp only [envHd_cons, envTl_cons] at htup
            have harg : arg = (partyEnc p, (c.1.1, c.1.2), ReductionDsl.lctV c.2) := hp4.2
            subst harg
            dsimp only
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            simp only [exprWk1_eval]
            refine ⟨trivial, trivial, ?_, ?_, hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2⟩
            · dsimp only [compilePureAuxExpr, mapVarAux, Expr.v3, Expr.eval]
              simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]
              rw [congrArg Prod.fst htup.1, htup.2]; exact hPre0.1
            · dsimp only [compilePureAuxExpr, mapVarAux, Expr.v3, Expr.eval]
              simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]
              rw [congrArg Prod.fst htup.1]; exact hPre0.2))
        (bucketModeInjectRet_substSrcOK (tcPost := m + 2) (scPost := m + 1) (skPost := (m + 1) * maxForwardJumps)
          hOps h1Fit hTc1Fit
          _ _
          (isWire_fsFst (isWire_fs1 (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env)))))
          rfl
          (fun ρ5 hp5 =>
            (auxVar_fsFst _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans
              ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp5.1.1.1.1.1))))))
          (fun ρ5 hp5 => by
            rcases ρ5 with _ | ⟨⟨yr, rOut⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩⟩⟩⟩
            have hPre0 := hStPre ρ0 hp5.1.1.1.1.1
            have htup := hp5.1.1.1.1.2
            have hyr := hp5.2
            simp only [envHd_cons, envTl_cons] at htup hyr
            dsimp only
            rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1,
              evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v4, Expr.eval]
            simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]
            rw [congrArg Prod.fst htup.1]
            exact ⟨hPre0.2, hyr.1, hyr.2.1, hyr.2.2⟩))
    have hB3 : 0 + (((2 * m) * 375000000 + (B_sr + B_fr)) + 3250000) ≤ outerDFXS ℓ n q := by
      refine (?_ : 0 + (((2 * m) * 375000000 + (B_sr + B_fr)) + 3250000) ≤
        2 * ((2 * m) * 375000000) + 3250000 + (B_sr + B_fr) + (400 * ℓ + 12000000)).trans hBrecv
      clear * -
      omega
    exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨hStep, hGs, hOut⟩, hv⟩ =>
        ⟨hv.1.2, hv.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by clear * -; omega) (fun _ h => h), hStep, hOut⟩)
      hB3

private theorem bucketModeHandle_arms45
 {uMax : ℕ}
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la gMain par : Bool} {tL : Option ℕ}
 {sIdx qep' qR B0 qep_c Δcka m : ℕ}
 {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
 {qB : FSHdrTag → ℕ}
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
 (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
 (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
 (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
 (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
 (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
 (hInFit : Fits w (fsAuthCapIn ℓ n))
 (hsIdxFit : Fits w sIdx) (htHFit : Fits w (healEpoch tL))
 (htLFit4 : ∀ x, tL = some x → Fits w x ∧ Fits w 4 ∧ Fits w (x + 4))
 (hm : m < q) (hqep : qep_c ≤ q + 4) (hΔ : Δcka ≤ 2) (hu2 : 2 * m + 2 ≤ uMax)
 (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
 {HPrefix0 HPrefix2 : _ → Prop}
 (hPref02 : ∀ p, HPrefix0 p → HPrefix2 p)
 {HR1 : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote → (routerStTy ℓ Pt).denote → Prop}
 {B_ss B_fs B_sr B_fr B_rv : ℕ}
 (hHk : FsHooksSubstSOK (idOf := idOf) hw0 Ans Wd n q 0 stage la sIdx qep' qR B0
 (hooksFSMultiDFBucketPaperModeC (q + 1) B0 Δcka 4 (qep_c + 1) gMain tL par la)
 (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
 (m + 1) (m + 2) m (m + 1) (m * maxForwardJumps) ((m + 1) * maxForwardJumps)
 (FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv m (2 * m))
 HR1
 (FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2))
 B_ss B_fs B_sr B_fr B_rv)
 (hBrecv : 2 * ((2 * m) * 375000000) + 3250000 + (B_sr + B_fr) + (400 * ℓ + 12000000) ≤ outerDFXS ℓ n q)
 (hBrv : qB .cs ≤ outerDFXS ℓ n q)
 {Δ : List (Ty (sSig))}
 (env0 : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) u →
 Expr (aFig8Ops) Δ u)
 (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
 {P : Env Δ → Prop}
 (hw0Env : ∀ ⦃u⦄ v, isWireOnly (env0 (u := u) v) = true)
 (hrWire : isWireOnly rExpr = true)
 (tq : (Fig8DFG Pt ℓ).Domain) (hQin : outerDFQinOf Pt ℓ w n tq)
 (htq : (∃ p, tq = .inl (.inr p)) ∨ (∃ x, tq = .inr x))
 (hAux : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get
 (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) =
 (idOf .A, idOf .B))
 (hQEq : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (.succ .zero) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
 (hStPre : ∀ ρ, P ρ →
 let stVal := envHd (evalEnvMap env0 ρ)
 FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv m (2 * m) stVal.1.2.1 (rExpr.eval ρ) ∧
 GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
 (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps)) (FsRecOK ℓ q n Pt)
 stVal.1.1) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt])
      env0 rExpr P
      (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps
        gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
      (fun _ v =>
        ValFitsW w (sEnc) (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)) v.1.2 ∧
        ValFitsW w (sEnc) (routerStTy ℓ Pt) v.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1 + 1) (2 ^ 60) (2 * m + 2)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
          (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) v.1.2.1.2.1 v.2 ∧
        bucketSrcOut ℓ w n q Pt tq v.1.1)
      (outerDFXS ℓ n q) := by
  have _ := hq32
  have _ := hqep
  have _ := hΔ
  have _ := hm
  have hmf : maxForwardJumps = 25000 := rfl
  have h2Fit : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hLFit : Fits w (q + 1) := fits_of_lt64 hw64 (by omega)
  have hL1Fit : Fits w (q + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hQep1Fit : Fits w (qep_c + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpDFit : Fits w (2 * q + 8 + (2 + Δcka)) := fits_of_lt64 hw64 (by omega)
  have hU1Fit : Fits w (2 * m + 1) := fits_of_lt64 hw64 (by omega)
  let cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) := bucketParPaperAuthCfgEC 4 tL par
  have hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat),
      noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true :=
    fun e he => noOpExpr_bucketParPaperInjectFullE 4 tL par e he
  have hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
        ρM →
      exprFitsW w (sEnc)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
          (cfg.injectFullE e)) ρM :=
    fun e ρM he => exprFitsW_bucketParPaperInjectFullE hw64 par htLFit4 e ρM he
  rcases htq with ⟨p, rfl⟩ | ⟨⟨p, c0, c1⟩, rfl⟩
  · -- Arm 4: `.corrupt`
    have hCore : SubstSrcOK K decT hw0 (sEnc) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (rQMacro stage la sIdx qR)
        (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt])
        env0 rExpr P
        (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps
          gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
        (fun _ v =>
          FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) v.1.2.1.2.1 v.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m + 1)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
            (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
          bucketSrcOut ℓ w n q Pt (.inl (.inr p)) v.1.1)
        (0 + qB .cs) := by
      dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
        bucketModeHandleDFPaperC]
      refine SubstSrcOK.bind_fs
        (Qa := fun ρ tup =>
          tup.1 = ((envHd (evalEnvMap env0 ρ)).1, (envHd (evalEnvMap env0 ρ)).2,
            adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc (.inl (.inr p)))) ∧
          tup.2 = rExpr.eval ρ)
        (SubstSrcOK.ret_noOp_fs hw0Env hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ hp _ => by
            dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.eval]
            simp only [env_get_zero, env_get_succ]
            exact ⟨congrArg (fun qv => (_, _, qv)) (hQEq ρ hp), trivial⟩))
        ?_
      refine caseSum_inl_noOp_fs (isWire_fsFst hw0Env) (.snd (.snd .v0)) rfl (fun _ _ _ => trivial)
        (fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
          rw [evalEnvMap_liftEnvFst]; exact congrArg (fun x => x.2.2) hp1.2.1) ?_
      refine caseSum_inr_noOp_fs (isWire_fs1 (isWire_fsFst hw0Env)) .v0 rfl (fun _ _ _ => trivial)
        (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact hp2.2) ?_
      exact bucketModeCorrupt_substSrcOK
        (epCap := 2 * q + 8) (idxCap := m + 1) (maxAccCap := 2 ^ 60) (used := 2 * m)
        (tcPre := m + 1) (tcPost := m + 2) (scPre := m) (scPost := m + 1)
        (skPre := m * maxForwardJumps) (skPost := (m + 1) * maxForwardJumps)
        hc hAns hw192 hPt hLFit hsIdxFit htHFit hU1Fit
        (by omega) (by omega) (by omega) (by rw [hmf]; nlinarith)
        (Nat.le_succ _) (Nat.le_succ _) (by rw [hmf]; nlinarith)
        hPref02 (Nat.le_succ _) hu2 hRMono
        _ _ (isWire_fs1 (isWire_fs1 (isWire_fsFst hw0Env)))
        rfl
        (fun ρ3 hp3 =>
          (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))))
        (fun ρ3 hp3 => by
          rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩⟩
          have hPre0 := hStPre ρ0 hp3.1.1.1
          have htup := hp3.1.1.2
          simp only [envHd_cons, envTl_cons] at htup
          dsimp only
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          dsimp only [compilePureAuxExpr, mapVarAux, Expr.v2, Expr.eval]
          simp only [exprWk1_eval, env_get_zero, env_get_succ, envHd_cons, envTl_cons]
          rw [congrArg Prod.fst htup.1, htup.2]
          exact hPre0)
    exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨hStep, hGs, hOut⟩, hv⟩ =>
        ⟨hv.1.2, hv.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h), hStep, hOut⟩)
      ((by omega : 0 + qB .cs ≤ qB .cs).trans hBrv)
  · -- Arm 5: `.deliverForge`
    have hUnp := outerDFQin_df_unpack hInFit hPt p c0 c1 hQin
    have hCore : SubstSrcOK K decT hw0 (sEnc) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (rQMacro stage la sIdx qR)
        (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt])
        env0 rExpr P
        (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps
          gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
        (fun _ v =>
          FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) v.1.2.1.2.1 v.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
            (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
          bucketSrcOut ℓ w n q Pt (.inr (p, c0, c1)) v.1.1)
        (0 + ((2 * ((2 * m) * 375000000) + 3250000 + (B_sr + B_fr)) + 0)) := by
      dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
        bucketModeHandleDFPaperC]
      refine SubstSrcOK.bind_fs
        (Qa := fun ρ tup =>
          tup.1 = ((envHd (evalEnvMap env0 ρ)).1, (envHd (evalEnvMap env0 ρ)).2,
            adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc (.inr (p, c0, c1)))) ∧
          tup.2 = rExpr.eval ρ)
        (SubstSrcOK.ret_noOp_fs hw0Env hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ hp _ => by
            dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.eval]
            simp only [env_get_zero, env_get_succ]
            exact ⟨congrArg (fun qv => (_, _, qv)) (hQEq ρ hp), trivial⟩))
        ?_
      refine caseSum_inr_noOp_fs (isWire_fsFst hw0Env) (.snd (.snd .v0)) rfl (fun _ _ _ => trivial)
        (fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
          rw [evalEnvMap_liftEnvFst]; exact congrArg (fun x => x.2.2) hp1.2.1) ?_
      exact SubstSrcOK.bind_fs
        (Qa := fun _ yr =>
          FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
            (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
            (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1)))
        (deliverForgeEC_substSrcOK hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit hEpDFit
          _ _ _ _ (isWire_fs1 (isWire_fsFst hw0Env))
          rfl rfl rfl
          (fun ρ2 hp2 =>
            (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)))
          (fun ρ2 hp2 hfit_ => by
            clear hfit_
            rcases ρ2 with _ | ⟨arg, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩
            have hPre0 := hStPre ρ0 hp2.1.1
            have htup := hp2.1.2
            simp only [envHd_cons, envTl_cons] at htup
            have harg : arg = (partyEnc p, ((c0.1.1, c0.1.2), ReductionDsl.lctV c0.2),
                ((c1.1.1, c1.1.2), ReductionDsl.lctV c1.2)) := hp2.2
            subst harg
            dsimp only
            rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            simp only [exprWk1_eval]
            refine ⟨trivial, trivial, ?_, ?_, hUnp.1.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2.1, hUnp.2.2.2.2⟩
            · dsimp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval]
              simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]
              rw [congrArg Prod.fst htup.1, htup.2]; exact hPre0.1
            · dsimp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval]
              simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]
              rw [congrArg Prod.fst htup.1]; exact hPre0.2))
        (SubstSrcOK.ret_noOp_fs (isWire_fsFst (isWire_fs1 (isWire_fsFst hw0Env))) rfl _
          (by simp [noOpExpr, cGsWin, esG, Expr.v0, Expr.v1, Expr.v2])
          (fun _ _ _ => ⟨trivial, trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, by split_ifs <;> trivial⟩⟩)
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨⟨yr, rOut⟩, _⟩
            exact ⟨hp3.2.1, hp3.2.2.1, ⟨yr.1, rfl, hp3.2.2.2⟩⟩))
    exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨hStep, hGs, hOut⟩, hv⟩ =>
        ⟨hv.1.2, hv.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h), hStep, hOut⟩)
      ((by
        omega : 0 + ((2 * ((2 * m) * 375000000) + 3250000 + (B_sr + B_fr)) + 0) ≤
        2 * ((2 * m) * 375000000) + 3250000 + (B_sr + B_fr) + (400 * ℓ + 12000000)).trans hBrecv)

/-- Polymorphic 6-arm `SubstSrcOK` for `(redFSAuthDFPaperMultiBucketModeProg …).handle`
(`bucketModeHandleDFPaperC`), establishing `HR2`, `GsOK`, `ValFitsW`, and `bucketSrcOut`
within `outerDFXS ℓ n q`. -/
private theorem bucketModeHandleDFPaperC_substSrcOK
 {uMax : ℕ}
 {hw0 : 0 < w}
 {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la gMain par : Bool} {tL : Option ℕ}
 {sIdx qep' qR B0 qep_c Δcka m : ℕ}
 {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
 {qB : FSHdrTag → ℕ}
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
 (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
 (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
 (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
 (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB)
 (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
 (hKFit : Fits w (fsAuthCapK ℓ)) (hInFit : Fits w (fsAuthCapIn ℓ n))
 (hsIdxFit : Fits w sIdx) (htHFit : Fits w (healEpoch tL))
 (htLFit4 : ∀ x, tL = some x → Fits w x ∧ Fits w 4 ∧ Fits w (x + 4))
 (hm : m < q) (hqep : qep_c ≤ q + 4) (hΔ : Δcka ≤ 2) (hu2 : 2 * m + 2 ≤ uMax)
 (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
 {HPrefix0 HPrefix2 : _ → Prop}
 (hPref02 : ∀ p, HPrefix0 p → HPrefix2 p)
 {HR1 : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote → (routerStTy ℓ Pt).denote → Prop}
 {B_ss B_fs B_sr B_fr B_rv : ℕ}
 (hHk : FsHooksSubstSOK (idOf := idOf) hw0 Ans Wd n q 0 stage la sIdx qep' qR B0
 (hooksFSMultiDFBucketPaperModeC (q + 1) B0 Δcka 4 (qep_c + 1) gMain tL par la)
 (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
 (m + 1) (m + 2) m (m + 1) (m * maxForwardJumps) ((m + 1) * maxForwardJumps)
 (FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv m (2 * m))
 HR1
 (FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2))
 B_ss B_fs B_sr B_fr B_rv)
 (hBsend : B_ss + max 65000 B_fs ≤ outerDFXS ℓ n q)
 (hBrecv : 2 * ((2 * m) * 375000000) + 3250000 + (B_sr + B_fr) + (400 * ℓ + 12000000) ≤ outerDFXS ℓ n q)
 (hBrv : qB .cs ≤ outerDFXS ℓ n q)
 {Δ : List (Ty (sSig))}
 (env0 : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) u →
 Expr (aFig8Ops) Δ u)
 (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
 {P : Env Δ → Prop}
 (hw0Env : ∀ ⦃u⦄ v, isWireOnly (env0 (u := u) v) = true)
 (hrWire : isWireOnly rExpr = true)
 (tq : (Fig8DFG Pt ℓ).Domain) (hQin : outerDFQinOf Pt ℓ w n tq)
 (hAux : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get
 (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) =
 (idOf .A, idOf .B))
 (hQEq : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (.succ .zero) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
 (hStPre : ∀ ρ, P ρ →
 let stVal := envHd (evalEnvMap env0 ρ)
 FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv m (2 * m) stVal.1.2.1 (rExpr.eval ρ) ∧
 GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
 (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps)) (FsRecOK ℓ q n Pt)
 stVal.1.1) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt])
      env0 rExpr P
      (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps
        gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
      (fun _ v =>
        ValFitsW w (sEnc) (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)) v.1.2 ∧
        ValFitsW w (sEnc) (routerStTy ℓ Pt) v.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1 + 1) (2 ^ 60) (2 * m + 2)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps))
          (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
        FsHookStepInv (ℓ := ℓ) (w := w) HPrefix2 RInv (m + 1) (2 * m + 2) v.1.2.1.2.1 v.2 ∧
        bucketSrcOut ℓ w n q Pt tq v.1.1)
      (outerDFXS ℓ n q) := by
  rcases tq with (((((x0 | x1) | x2) | x3) | x4) | x5)
  · exact bucketModeHandle_arms01 hw64 hℓ hq32 hPt hOps hKFit hm hqep hΔ hHk hBsend
      env0 rExpr hw0Env hrWire _ hQin (.inl ⟨x0, rfl⟩) hAux hQEq hStPre
  · exact bucketModeHandle_arms01 hw64 hℓ hq32 hPt hOps hKFit hm hqep hΔ hHk hBsend
      env0 rExpr hw0Env hrWire _ hQin (.inr ⟨x1, rfl⟩) hAux hQEq hStPre
  · exact bucketModeHandle_arms23 hw64 hℓ hq32 hPt hOps hInFit htLFit4 hm hqep hΔ hHk hBrecv
      env0 rExpr hw0Env hrWire _ hQin (.inl ⟨x2, rfl⟩) hAux hQEq hStPre
  · exact bucketModeHandle_arms23 hw64 hℓ hq32 hPt hOps hInFit htLFit4 hm hqep hΔ hHk hBrecv
      env0 rExpr hw0Env hrWire _ hQin (.inr ⟨x3, rfl⟩) hAux hQEq hStPre
  · exact bucketModeHandle_arms45 hw64 hw192 hℓ hq32 hPt hOps hc hAns hInFit hsIdxFit htHFit
      htLFit4 hm hqep hΔ hu2 hRMono hPref02 hHk hBrecv hBrv
      env0 rExpr hw0Env hrWire _ hQin (.inl ⟨x4, rfl⟩) hAux hQEq hStPre
  · exact bucketModeHandle_arms45 hw64 hw192 hℓ hq32 hPt hOps hc hAns hInFit hsIdxFit htHFit
      htLFit4 hm hqep hΔ hu2 hRMono hPref02 hHk hBrecv hBrv
      env0 rExpr hw0Env hrWire _ hQin (.inr ⟨x5, rfl⟩) hAux hQEq hStPre



end AutoVars

end BucketModeHandle

/-! ## §3. Coin-Averaged `ckaCoinBranchDFRed` Reachability & `DFPkgFs` Assembly -/

section BucketCoinBranchAndPkg

private theorem admissibleLastLeakGuesses_some_le {Δ N : ℕ} {tL : Option ℕ}
    (htL : tL ∈ admissibleLastLeakGuesses Δ N) : ∀ x, tL = some x → x ≤ N := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at htL
  rcases htL with rfl | ⟨l, hl, rfl⟩
  · intro _ h; cases h
  · intro x h; injection h with hEq; omega

private theorem fsAuthCap_fits_of_slot {ℓ w n : ℕ} (hw64 : 64 ≤ w)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w) :
    Fits w (fsAuthCapK ℓ) ∧ Fits w (fsAuthCapIn ℓ n) := by
  have _ := hw64
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have h24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
  have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hIn : fsAuthCapIn ℓ n ≤ 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [fsAuthCapIn, sessQueryMaxSlot]
    rw [h23, h24, h25, h16]
    nlinarith
  have hK : fsAuthCapK ℓ ≤ fsAuthCapIn ℓ n := by dsimp only [fsAuthCapK, fsAuthCapIn]; omega
  exact ⟨lt_of_le_of_lt (hK.trans hIn) hSlot, lt_of_le_of_lt hIn hSlot⟩

/-- Per-mode (`gMain = true` or `gMain = false`) reachability invariant after `m = q - k` queries
on `mbRedEsTyAt ℓ Pt × routerStTy ℓ Pt`. -/
private def MbModeReach (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (m : ℕ) (st : (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)).denote) (r : (routerStTy ℓ Pt).denote) : Prop :=
  let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
  ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)) st ∧
  ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r ∧
  GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
    (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps))
    (FsRecOK ℓ q n Pt) st.1.1 ∧
  FsHookStepInv (ℓ := ℓ) (w := w)
    (MbBucketPrefix ℓ w Pt (2 * m + 1) (m + 1)) RInv m (2 * m) st.1.2.1 r

/-- Coin-branched reachability invariant across `Sum.inl` (`gMain = true`) and `Sum.inr`
(`gMain = false`) for `ckaCoinBranchDFRed` (`k` remaining queries, `m = q - k` elapsed). -/
private def MbCoinReach (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (idOf : Party → IdentityKey) (k : ℕ) (s : ((Sum (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)).denote
               (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)).denote ×
           (IdentityKey × IdentityKey)) ×
          (routerStTy ℓ Pt).denote)) : Prop :=
  s.1.2 = (idOf .A, idOf .B) ∧
  match s.1.1 with
  | .inl st => MbModeReach ℓ w n q Pt (q - k) st s.2
  | .inr st => MbModeReach ℓ w n q Pt (q - k) st s.2


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [SampleableType Pt] in
private theorem mbCoinReach_fits
 (idOf : Party → IdentityKey) (k : ℕ)
 (s : ((Sum (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)).denote (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)).denote ×
 (IdentityKey × IdentityKey)) ×
 (routerStTy ℓ Pt).denote))
 (_hk : k ≤ q)
 (hs : MbCoinReach ℓ w n q Pt idOf k s) :
    ValFitsW w (sEnc) (mapTyCKA ℓ Pt (.sum (mbRedEsTyAt ℓ Pt) (mbRedEsTyAt ℓ Pt))) s.1.1 ∧
    s.1.2 = (idOf .A, idOf .B) ∧
    ValFitsW w (sEnc) (routerStTy ℓ Pt) s.2 := by
  rcases hs with ⟨hId, hMode⟩
  cases hSum : s.1.1 with
  | inl st =>
    rw [hSum] at hMode
    exact ⟨hMode.1, hId, hMode.2.1⟩
  | inr st =>
    rw [hSum] at hMode
    exact ⟨hMode.1, hId, hMode.2.1⟩

/-- Single-mode `(redFSAuthDFPaperMultiBucketModeProg …).init` `SubstSrcOK` in
`(q + 1) * 70000000 + 40000000` work, establishing `MbModeReach ℓ w n q Pt 0`. -/
private theorem bucketModeInit_substSrcOK
 {idOf : Party → IdentityKey} {hw0 : 0 < w}
 {Ans : AnsPred
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
 {stage la gMain par : Bool} {tL : Option ℕ}
 {sIdx qep' qR B0 Δcka qep_c : ℕ}
 {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
 (hw64 : 64 ≤ w)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hqep : qep_c ≤ q + 4)
 (htL : ∀ x, tL = some x → x ≤ qep_c + 2)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
 (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
 (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
 {Δ : List (Ty (sSig))}
 (envMap : ∀ ⦃u⦄, Var [.unit, .prod IdKey IdKey] u → Expr (aFig8Ops) Δ u)
 (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
 {P : Env Δ → Prop}
 (hwEnv : ∀ ⦃u⦄ (v : Var [.unit, .prod IdKey IdKey] u), isWireOnly (envMap v) = true)
 (hrWire : isWireOnly rExpr = true)
 (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get
 (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) =
 (idOf .A, idOf .B))
 (hR0 : ∀ ρ, P ρ → RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2) 0 (rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := [.unit])
      envMap rExpr P
      (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps
        gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).init
      (fun _ v => MbModeReach ℓ w n q Pt 0 v.1.2 v.2)
      ((q + 1) * 70000000 + 40000000) := by
  let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
  have htHLe : healEpoch tL ≤ q + 8 := by
    cases h : tL with
    | none => dsimp only [healEpoch]; omega
    | some x => have := htL x h; dsimp only [healEpoch]; omega
  dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen]
  have hCore : SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := [.unit])
      envMap rExpr P
      (Comp.bind (initFSMultiDFBucketPaperEStateC (q + 1) 4 (qep_c + 1) tL par (.bool false))
        (.ret (.pair .unit (.pair .v0 .none))))
      (fun _ (v : (Ty.prod (.prod .unit (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)))
          (routerStTy ℓ Pt)).denote) =>
        ValFitsW w (sEnc) (mapTy (fSortCKA ℓ Pt) (mbEsTyAt ℓ Pt)) v.1.2.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) 1 (2 ^ 60) 0
          (FsVpInv (ℓ := ℓ) (Pt := Pt) 1 0 0) (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
        MbBucketStepInv ℓ w Pt RInv 1 1 0 0 v.1.2.1.2.1 v.2)
      (((q + 1) * 70000000 + 40000000) + 0) :=
    SubstSrcOK.bind_fs
      (Qa := fun _ yr =>
        ValFitsW w (sEnc) (mapTy (fSortCKA ℓ Pt) (mbEsTyAt ℓ Pt)) yr.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) 1 (2 ^ 60) 0
          (FsVpInv (ℓ := ℓ) (Pt := Pt) 1 0 0) (FsRecOK ℓ q n Pt) yr.1.1 ∧
        MbBucketStepInv ℓ w Pt RInv 1 1 0 0 yr.1.2.1 yr.2)
      ((initFSMultiDFBucketPaperEStateC_substSrcOK (n := n) (q := q)
        (stage := stage) (la := la) (sIdx := sIdx) (qep' := qep') (qR := qR) (B0 := B0)
        (L := q + 1) (Δbucket := 4) (qep := qep_c + 1) (tL := tL) (par := par)
        (epCap := 2 * q + 8) (idxCap := 1) (maxAccCap := 2 ^ 60) (Γ := [.unit])
        hw64 hPt hOps hWs hWqPt
        (fits_of_lt64 hw64 (by omega))
        (fits_of_lt64 hw64 (by omega))
        (fits_of_lt64 hw64 (by omega))
        (fun x hx => ⟨fits_of_lt64 hw64 (by have := htL x hx; omega), fits_of_lt64 hw64 (by norm_num),
          fits_of_lt64 hw64 (by have := htL x hx; omega)⟩)
        (fits_bucketRegCap hw64 hq32 le_rfl (by omega))
        envMap rExpr hwEnv hrWire hAux (fun ρ hp _ => hR0 ρ hp)).conseq (fun _ h => h)
        (fun _ _ _ ⟨hf, hg, hs⟩ =>
          ⟨hf, hg.mono le_rfl le_rfl le_rfl le_rfl (fun _ hv => hv.mono (by omega) le_rfl le_rfl), hs⟩)
        le_rfl)
      (SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨yr, rOut⟩, _⟩; exact hp1.2))
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ v _ ⟨⟨_hFitEs, hGs, hStep⟩, hv⟩ => ⟨hv.1.2, hv.2, hGs, hStep⟩) (Nat.add_zero _).le

/-- Single-mode `(redFSAuthDFPaperMultiBucketModeProg …).handle` `SubstSrcOK` in `outerDFXS ℓ n q`
work, advancing `MbModeReach … m` to `MbModeReach … (m + 1)` with `bucketSrcOut`. -/
private theorem bucketModeStep_substSrcOK
 {qep' qR sIdx qep_c m : ℕ}
 (idOf : Party → IdentityKey) (stage la gMain par : Bool) (tL : Option ℕ)
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hqR : qR ≤ 2 * q + 2) (hsIdxFit : Fits w sIdx)
 (hm : m < q) (hqep : qep_c ≤ q + 4)
 (htL : ∀ x, tL = some x → x ≤ qep_c + 2)
 (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
 (pos_of_ge64 hw64))
 (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
 (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
 {Δ : List (Ty (sSig))}
 (env0 : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) u →
 Expr (aFig8Ops) Δ u)
 (rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt))
 {P : Env Δ → Prop}
 (hw0Env : ∀ ⦃u⦄ v, isWireOnly (env0 (u := u) v) = true)
 (hrWire : isWireOnly rExpr = true)
 (tq : (Fig8DFG Pt ℓ).Domain) (hQin : outerDFQinOf Pt ℓ w n tq)
 (hAux : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get
 (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) =
 (idOf .A, idOf .B))
 (hQEq : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (.succ .zero) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
 (hReachPre : ∀ ρ, P ρ → MbModeReach ℓ w n q Pt m (envHd (evalEnvMap env0 ρ)) (rExpr.eval ρ)) :
    let hw0 := pos_of_ge64 hw64
    let Ans := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
    let Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W
    let B0 := (q + 1) * (maxForwardJumps + 1)
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt])
      env0 rExpr P
      (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps
        gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
      (fun _ v => MbModeReach ℓ w n q Pt (m + 1) v.1.2 v.2 ∧ bucketSrcOut ℓ w n q Pt tq v.1.1)
      (outerDFXS ℓ n q) := by
  have hmf : maxForwardJumps = 25000 := rfl
  have hcap : fsCapNat = 2 ^ 58 - 1 := rfl
  have hq31 : q + 1 ≤ 2 ^ 31 := by omega
  have hq32' : 2 * q + 2 ≤ 2 ^ 32 := by omega
  have htHLe : healEpoch tL ≤ q + 8 := by
    cases h : tL with
    | none => dsimp only [healEpoch]; omega
    | some x => have := htL x h; dsimp only [healEpoch]; omega
  have hB0Fit : Fits w ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps) :=
    fits_of_lt64 hw64 (by rw [hmf]; nlinarith)
  have hL1Fit : Fits w (q + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hqep1Fit : Fits w (qep_c + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have htHFit : Fits w (healEpoch tL) := fits_of_lt64 hw64 (by omega)
  have htLFit4 : ∀ x, tL = some x → Fits w x ∧ Fits w 4 ∧ Fits w (x + 4) :=
    fun x hx => ⟨fits_of_lt64 hw64 (by have := htL x hx; omega), fits_of_lt64 hw64 (by norm_num),
      fits_of_lt64 hw64 (by have := htL x hx; omega)⟩
  have hRegCapFit : Fits w ((q + 1 - 1) * (qep_c + 1 + 1) + (q + 1)) :=
    fits_bucketRegCap hw64 hq32 le_rfl (by omega)
  have hEpDelta : Fits w (2 * q + 8 + (2 + 1)) := fits_of_lt64 hw64 (by omega)
  have htbl : (2 * m + 1) + 1 ≤ 2 * (m + 1) + 1 := by omega
  have hTblFit : Fits w (2 * (m + 1) + 1) := fits_of_lt64 hw64 (by omega)
  have hCntLtL : m < q + 1 := by omega
  have hCntFit : Fits w (m + 1) := fits_of_lt64 hw64 (by omega)
  have hu2 : 2 * m + 2 ≤ 2 * q + 2 := by omega
  have htcLeEp : m + 2 ≤ 2 * q + 8 := by omega
  have htcBound : m + 1 ≤ 2 * q + 6 := by omega
  have hm60 : m + 1 < 2 ^ 60 :=
    lt_of_lt_of_le (by omega : m + 1 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by decide))
  have hskStep : m * maxForwardJumps + maxForwardJumps ≤ (m + 1) * maxForwardJumps := by rw [hmf]; omega
  have hskBound : m * maxForwardJumps ≤ (q + 2) * 50000 := by rw [hmf]; omega
  have hBAcc : (q + 1) * (maxForwardJumps + 1) ≤ 2 ^ 60 :=
    (Nat.mul_le_mul hq31 (by rw [hmf]; decide : maxForwardJumps + 1 ≤ 2 ^ 15)).trans (by decide)
  have huAcc : (2 * q + 2) * (maxForwardJumps + 1) ≤ 2 ^ 60 :=
    (Nat.mul_le_mul hq32' (by rw [hmf]; decide : maxForwardJumps + 1 ≤ 2 ^ 15)).trans (by decide)
  have hCapAcc : fsCapNat ≤ 2 ^ 60 := by
    rw [hcap]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by decide : 58 ≤ 60))
  have hAcc192 : 2 ^ 60 < 2 ^ 192 := Nat.pow_lt_pow_right (by decide) (by decide)
  obtain ⟨hKFit, hInFit⟩ := fsAuthCap_fits_of_slot hw64 hSlot
  intro hw0 Ans Wd B0
  have hc := routerQueryCert_concrete_u idOf stage la hw64 hw192 hq32 hqR hsIdxFit hSlot
    hPt hfin
  have hAns := fsChalAnsOK_opCap (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
  have hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23) := by
    dsimp only [Wd, fsQC]
    exact fsMultiOpCerts_deliverEC (q := q) hw0 hw64 hw192 hPt hfin idOf B0 hB0Fit
      (deliverEC_headroom_of_slot hSlot)
  have hBdg := fsOuterRouterBudget_holds_u (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) (w := w) (n := n) idOf hw64 hℓ hqR
  have hHk := hooksFSMultiDFBucketPaperModeC_substSOK idOf (stage_u := 0) stage la gMain par tL
    (sIdx := sIdx) (qep' := qep') (qR := qR) (B0 := B0) (L := q + 1) (Δcka := 1) (Δbucket := 4)
    (qep := qep_c + 1) (epCap := 2 * q + 8) (idxCap := m + 1) (maxAccCap := 2 ^ 60)
    (used := 2 * m) (tcPre := m + 1) (tcPost := m + 2) (scPre := m) (scPost := m + 1)
    (skPre := m * maxForwardJumps) (skPost := (m + 1) * maxForwardJumps)
    (tblPre := 2 * m + 1) (tblPost := 2 * (m + 1) + 1) (sesPre := m + 1) (sesPost := m + 2)
    (cntPre := m) (cntPost := m + 1) (u0 := 2 * m)
    hw64 hw192 hℓ hq32 hqR hSlot hPt hfin hB0Fit
    hL1Fit hqep1Fit htHFit htLFit4 hRegCapFit hsIdxFit hEpDelta
    htbl hTblFit le_rfl le_rfl hCntLtL hCntFit hu2
    le_rfl htcLeEp htcBound hm60 le_rfl hm60 hskStep hskBound
    hBAcc huAcc hCapAcc hAcc192
  have hSendLe := step_send_le_outerDFXS hBdg
  have hRecvLe :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left (max_le_max (Nat.add_le_add_right
              (Nat.add_le_add_right (Nat.mul_le_mul_right n (by decide : 489 ≤ 490)) (65000 * ℓ)) 159000000000)
            le_rfl)
          ((q + 1) * 20000000 + 30000000))
        (2 * ((2 * m) * 375000000) + 3250000))
      (400 * ℓ + 12000000)).trans
      (step_recv_le_outerDFXS hℓ hm hBdg)
  have hRvLe :=
    ((((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_max_right 65000 _)).trans (Nat.le_add_left _ _)).trans hSendLe
  exact (bucketModeHandleDFPaperC_substSrcOK hw64 hw192 hℓ hq32 hPt hOps hc hAns
    hKFit hInFit hsIdxFit htHFit htLFit4
    hm hqep (by decide) hu2
    (fun _ _ _ hu huM hr => routerBoundedInv_mono hu huM hr)
    (fun _ hp => hp.mono (Nat.le_add_right _ 2) (Nat.le_succ _)) hHk hSendLe hRecvLe hRvLe
    env0 rExpr hw0Env hrWire tq hQin hAux hQEq
    (fun ρ hp => ⟨(hReachPre ρ hp).2.2.2, (hReachPre ρ hp).2.2.1⟩)).conseq (fun _ h => h)
    (fun _ _ _ ⟨hFitSt, hFitR, hGs, hStep, hOut⟩ => ⟨⟨hFitSt, hFitR, hGs, hStep⟩, hOut⟩) le_rfl

end AutoVars

/-- Coin-averaged `DFPkgFs` for `compileFsMultiDFAtomic … (ckaCoinBranchDFRed … Rtrue Rfalse)`. -/
private noncomputable def bucketCoinBranch_dfPkgFs
    {ℓ w n qep q qep_c sIdx xDI xDS xDF : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la par : Bool) (tL : Option ℕ) (hsIdxGuard : sIdx ≤ (qep_c + 1 + 2) * ((q + 1) * (maxForwardJumps + 1)))
    (hsIdxFit : Fits w sIdx) (hqep : qep_c ≤ q + 4) (htL : ∀ x, tL = some x → x ≤ qep_c + 2)
    (hxDI : outerDFXI ℓ q ≤ xDI) (hxDS : outerDFXS ℓ n q ≤ xDS) (hxDF : outerDFXF ≤ xDF) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la sIdx (qep_c + 1)
        (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
        (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1))
          (redFSAuthDFPaperMultiBucketModeProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4
            (qep_c + 1) maxForwardJumps true la tL par)
          (redFSAuthDFPaperMultiBucketModeProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4
            (qep_c + 1) maxForwardJumps false la tL par))) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hw64 := hWin.1
  have hw192 := hWin.2
  have hmf : maxForwardJumps = 25000 := rfl
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let qR := min (2 * q) (q + 2)
  have hqR : qR ≤ 2 * q + 2 := (Nat.min_le_right _ _).trans (by omega)
  have hGuard : sIdx ≤ (qep_c + 1 + 2) * B0 + B0 * B0 ∧ qR ≤ B0 :=
    ⟨hsIdxGuard.trans (Nat.le_add_right _ _), by dsimp only [qR, B0]; rw [hmf]; omega⟩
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
  have hOps := fsMultiOpCerts_deliverEC (q := q) hw0 hw64 hw192 hPt hfin idOf B0 hB0Fit
    (deliverEC_headroom_of_slot hSlot)
  obtain ⟨hWs, hWqPt⟩ := fsSamplerBounds_opCap hw64 hw192 hPt hfin
  let Rtrue : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0 :=
    redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps true la tL par
  let Rfalse : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0 :=
    redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps false la tL par
  let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
  refine dfPkgFs_of_compileFsMultiDFAtomic hWin hℓ hW hLaw C K idOf Dh encPt encT decT lam
    stage la sIdx (qep_c + 1) qR B0
    (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse) hGuard (rSt := RInv 0)
    (routerBoundedInv_init (fsAuthCapK ℓ) (2 * q + 2)) (MbCoinReach ℓ w n q Pt idOf) (mbCoinReach_fits idOf)
    (bInit := 6 + ((q + 1) * 70000000 + 40000000))
    ((by
      have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      have h32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
      dsimp only [outerDFXI]; rw [h20, h32]; omega :
        2 ^ 20 + (6 + ((q + 1) * 70000000 + 40000000)) ≤ outerDFXI ℓ q).trans hxDI)
    ?_ ?_ ?_
  · -- `hInit` (`ckaCoinBranchDFRed_init_substSrcOK`)
    have hEnvW := isWireOnly_envInitTop2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
    exact ckaCoinBranchDFRed_init_substSrcOK
      (hw0 := hw0) (hw64 := hw64) (hw192 := hw192) (Ans := Ans) (hfin := hfin)
      (qc := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      stage la sIdx (qep_c + 1) qR B0 Rtrue Rfalse hEnvW rfl
      (Qtrue := fun _ v => MbModeReach ℓ w n q Pt 0 v.1.2 v.2)
      (Qfalse := fun _ v => MbModeReach ℓ w n q Pt 0 v.1.2 v.2)
      (fun env' r' P' hw' hr' hEq =>
        (bucketModeInit_substSrcOK (gMain := true) hw64 hq32 hqep htL hPt hOps hWs hWqPt env' r' hw' hr'
          (fun ρ' hp' => by
            obtain ⟨ρ, hp, hev, _⟩ := hEq ρ' hp'
            rw [hev]
            rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
            exact hp.1)
          (fun ρ' hp' => by
            obtain ⟨ρ, hp, _, hrv⟩ := hEq ρ' hp'
            rw [hrv]
            rcases ρ with _ | ⟨⟨_, _⟩, _⟩
            exact hp.2)).conseq
          (fun _ h => h) (fun _ _ _ hv _ _ _ _ => hv) le_rfl)
      (fun env' r' P' hw' hr' hEq =>
        (bucketModeInit_substSrcOK (gMain := false) hw64 hq32 hqep htL hPt hOps hWs hWqPt env' r' hw' hr'
          (fun ρ' hp' => by
            obtain ⟨ρ, hp, hev, _⟩ := hEq ρ' hp'
            rw [hev]
            rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
            exact hp.1)
          (fun ρ' hp' => by
            obtain ⟨ρ, hp, _, hrv⟩ := hEq ρ' hp'
            rw [hrv]
            rcases ρ with _ | ⟨⟨_, _⟩, _⟩
            exact hp.2)).conseq
          (fun _ h => h) (fun _ _ _ hv _ _ _ _ => hv) le_rfl)
      (fun _ v _ hv => ⟨rfl, by dsimp only [MbCoinReach]; rw [Nat.sub_self]; exact hv⟩)
      (fun _ v _ hv => ⟨rfl, by dsimp only [MbCoinReach]; rw [Nat.sub_self]; exact hv⟩)
  · -- `hStep` (`ckaCoinBranchDFRed_handle_substSrcOK`)
    intro k hk tq hQin
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (qep_c + 1) qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let R := ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse
    let envMap := envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTyCKA ℓ Pt R.σ) (b := fig8SrcQDFT ℓ Pt)
      (d := .prod IdKey IdKey) (x := (compilePureAuxRed M Ad R).σ)
      (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)
    have hEnvW := isWireOnly_envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTyCKA ℓ Pt R.σ) (b := fig8SrcQDFT ℓ Pt)
      (d := .prod IdKey IdKey) (x := (compilePureAuxRed M Ad R).σ)
      (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)
    have hmLt : q - (k + 1) < q := by omega
    have hmStep : q - (k + 1) + 1 = q - k := by omega
    refine ⟨bucketSrcOut ℓ w n q Pt tq, bucketSrcOut_spec tq, ?_⟩
    have hBoth := ckaCoinBranchDFRed_handle_substSrcOK stage la sIdx (qep_c + 1) qR B0 Rtrue Rfalse
      hEnvW (rExpr := .snd (.var .zero)) rfl
      (P := fun ρ =>
        MbCoinReach ℓ w n q Pt idOf (k + 1) (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧
        (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
      (Qtrue := fun _ v => MbModeReach ℓ w n q Pt (q - (k + 1) + 1) v.1.2 v.2 ∧ bucketSrcOut ℓ w n q Pt tq v.1.1)
      (Qfalse := fun _ v => MbModeReach ℓ w n q Pt (q - (k + 1) + 1) v.1.2 v.2 ∧ bucketSrcOut ℓ w n q Pt tq v.1.1)
      (Q := fun _ v =>
        MbCoinReach ℓ w n q Pt idOf k ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
        bucketSrcOut ℓ w n q Pt tq v.1.1)
      (bucketModeStep_substSrcOK idOf stage la true par tL hw64 hw192 hℓ hq32 hqR hsIdxFit
        hmLt hqep htL hSlot hPt hfin _ _
        (fun ⦃_⦄ _ => isWireOnly_liftEnv1 hEnvW _) rfl
        tq hQin
        (fun ρ' hp' => by
          rcases ρ' with _ | ⟨st, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨aux, _⟩, _⟩⟩⟩⟩
          exact hp'.1.2.2)
        (fun ρ' hp' => by
          rcases ρ' with _ | ⟨st, _ | ⟨⟨_, _⟩, _ | ⟨⟨q0, _⟩, _⟩⟩⟩
          exact hp'.1.2.1)
        (fun ρ' hp' => by
          rcases ρ' with _ | ⟨st, _ | ⟨⟨s0, r0⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          have hCoin := hp'.1.1.2
          have hEq : s0 = .inl st := hp'.2
          rw [hEq] at hCoin
          exact hCoin))
      (bucketModeStep_substSrcOK idOf stage la false par tL hw64 hw192 hℓ hq32 hqR hsIdxFit
        hmLt hqep htL hSlot hPt hfin _ _
        (fun ⦃_⦄ _ => isWireOnly_liftEnv1 hEnvW _) rfl
        tq hQin
        (fun ρ' hp' => by
          rcases ρ' with _ | ⟨st, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨aux, _⟩, _⟩⟩⟩⟩
          exact hp'.1.2.2)
        (fun ρ' hp' => by
          rcases ρ' with _ | ⟨st, _ | ⟨⟨_, _⟩, _ | ⟨⟨q0, _⟩, _⟩⟩⟩
          exact hp'.1.2.1)
        (fun ρ' hp' => by
          rcases ρ' with _ | ⟨st, _ | ⟨⟨s0, r0⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          have hCoin := hp'.1.1.2
          have hEq : s0 = .inr st := hp'.2
          rw [hEq] at hCoin
          exact hCoin))
      (fun _ v _ ⟨hMode, hOut⟩ => ⟨⟨rfl, by dsimp only [MbCoinReach]; rwa [← hmStep]⟩, hOut⟩)
      (fun _ v _ ⟨hMode, hOut⟩ => ⟨⟨rfl, by dsimp only [MbCoinReach]; rwa [← hmStep]⟩, hOut⟩)
    dsimp only [fsQC] at hBoth
    exact hBoth.conseq (fun _ h => h) (fun _ _ _ h => h) hxDS
  · -- `hFin` (`ckaCoinBranchDFRed_finish_substSrcOK`)
    intro k _hk
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (qep_c + 1) qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let R := ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse
    have hEnvW := isWireOnly_envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTyCKA ℓ Pt R.σ) (b := .bool) (d := .prod IdKey IdKey)
      (x := (compilePureAuxRed M Ad R).σ) (y := .bool) (rStTy := routerStTy ℓ Pt)
    have htLFit3 : ∀ x, tL = some x → Fits w x ∧ Fits w (2 + 1) ∧ Fits w (x + (2 + 1)) :=
      fun x hx => ⟨fits_of_lt64 hw64 (by have := htL x hx; omega), fits_of_lt64 hw64 (by norm_num),
        fits_of_lt64 hw64 (by have := htL x hx; omega)⟩
    exact (ckaCoinBranchDFRed_finish_substSrcOK stage la sIdx (qep_c + 1) qR B0 Rtrue Rfalse hEnvW (bFin := 0)
      (bucketModeFinish_substSrcOK (fits_of_lt64 hw64 (by norm_num)) (fits_of_lt64 hw64 (by omega)) htLFit3 _ _
        (fun ⦃_⦄ v => isWireOnly_liftEnv1 hEnvW _)
        rfl)
      (bucketModeFinish_substSrcOK (fits_of_lt64 hw64 (by norm_num)) (fits_of_lt64 hw64 (by omega)) htLFit3 _ _
        (fun ⦃_⦄ v => isWireOnly_liftEnv1 hEnvW _)
        rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) ((Nat.zero_le outerDFXF).trans hxDF)

end BucketCoinBranchAndPkg

/-! ## §4. Leaf `#59` (`SESS-ODF-9`) Exports -/

section Leaf59Exports

private noncomputable def paper_B_fs_u_dfPkgFs
    {ℓ w n qep q qep_c t j xDI xDS xDF : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la par : Bool) (tL : Option ℕ) (hqep : qep_c ≤ q + 4)
    (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep_c + 1) + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) ((qep_c + 1) + 2)) (hj : j < q)
    (hxDI : outerDFXI ℓ q ≤ xDI) (hxDS : outerDFXS ℓ n q ≤ xDS) (hxDF : outerDFXF ≤ xDF) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_fs_u
        stage la j tL par t) := by
  rw [Finset.mem_Ico] at ht
  have htL_le : ∀ x, tL = some x → x ≤ qep_c + 2 := admissibleLastLeakGuesses_some_le htL
  have hMin : min (qep_c + 1) (q + 11) = qep_c + 1 := Nat.min_eq_left (by omega)
  have hCond : healEpoch tL ≤ t ∧ t ≤ min (qep_c + 1) (q + 11) + 3 ∧ j < q :=
    ⟨ht.1, by rw [hMin]; omega, hj⟩
  dsimp only [v1SessionRedsPaper]
  rw [ite_eq_left hCond]
  have hComp := redFSAuthDFPaperMultiBucketAtomicProg_eq_compile ℓ Pt C Dh encPt encT
    (idsOf idA idB) lam stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep_c + 1) tL par
    (fun x hx => by rw [hMin]; exact (htL_le x hx).trans (by omega)) ((Nat.min_le_right _ _).trans (by omega))
  rw [hComp, hMin]
  have hmf : maxForwardJumps = 25000 := rfl
  have hsIdxGuard : q * (t - healEpoch tL) + j ≤ (qep_c + 1 + 2) * ((q + 1) * (maxForwardJumps + 1)) := by
    have htd : t - healEpoch tL ≤ qep_c + 2 := by omega
    have hmul : q * (t - healEpoch tL) ≤ q * (qep_c + 2) := Nat.mul_le_mul_left q htd
    rw [hmf]
    nlinarith
  exact bucketCoinBranch_dfPkgFs hWin hℓ hq32 hW hLaw hPt C K (idsOf idA idB) Dh encPt encT
    decT lam stage la par tL hsIdxGuard
    (fits_bucketSIdx hWin.1 hq32 (by omega) hj) hqep htL_le hxDI hxDS hxDF

/-- **Parametric `DFPkgFs` for `#59` (`B_fs_u`)** at arbitrary `(xDI, xDS, xDF)`. -/
noncomputable def dfPkg_B_fs_u_at {ℓ w n qep q xDI xDS xDF : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (hxDI : outerDFXI ℓ q ≤ xDI) (hxDS : outerDFXS ℓ n q ≤ xDS) (hxDF : outerDFXF ≤ xDF) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t) := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    let ⟨_, hk, hp⟩ := hPtF; fun p => (hp p).le.trans hk
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_fs_u_dfPkgFs hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam
      stage la par tL hq htL ht hj hxDI hxDS hxDF
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_fs_u_dfPkgFs hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam
        stage la par tL le_rfl hc.1 hc.2 hj hxDI hxDS hxDF
    · exact dummyFig8SmDFRed_dfPkgFs hWin hℓ hW hLaw C K Dh encPt encT decT lam

/-- **`#59` `SESS-ODF-9` (`B_fs_u`) `DFPkgFs`**. -/
noncomputable def dfPkg_B_fs_u {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t) :=
  dfPkg_B_fs_u_at hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam
    tL htL par t ht j hj stage la le_rfl le_rfl le_rfl

end Leaf59Exports

end Computational.Proofs.WordRAM.Session.OuterDFFsUPkg
