/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore  -- proof-setup: allow-public-import DynOuterDFTightExtra and sessChalQDomWhere appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynBFs and dynBFsU appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fsaeadHeaderWireBij appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fsAnsCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fsChalAnsA_opCap and sessOpAnsCap appear in exported signatures
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.AutoSessBankedQDom
import Computational.Proofs.WordRAM.Session.BankedSessionSpecs
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtraFsSubs
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFFsAdapters
import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK
import Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFFsPkg
import Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK
import Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK
import Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.RedFSAuthReach
import Computational.Proofs.WordRAM.Session.RouterQuerySessOK
import Computational.Proofs.WordRAM.Session.RouterSubstExt

/-!
# Tight `DynOuterDFTightExtra` Closers for `#56 B_fs` & `#59 B_fs_u` (`BankedSessionSpecsS4DFTightExtraFs`)

**Not trusted.** Closes `BankedSessionSpecsS4DFCore.DynOuterDFTightExtra` for the two multi-session
router `DeliverForge` reductions in `#22` Session slice `s4`:

* `#56 B_fs` (`dynBFs_tightExtra`),
* `#59 B_fs_u` (`dynBFsU_tightExtra`).
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (Header Mode bucketModeHandleDFPaperC bucketParPaperAuthCfgEC
  fsMultiDFBucketPaperModeStartRecvC fsMultiDFBucketPaperStartSendC fsMultiStartRecvC
  fsMultiStartSendC fsaeadMultiHeaderAdIface healEpoch hooksFSMultiC
  hooksFSMultiDFBucketPaperModeC initFSMultiDFBucketPaperEStateC initFSMultiEStateC
  redFSAuthDFPaperMultiBucketModeProg redFSAuthDFPaperMultiBucketModeProgGen)
open CryptoGames.SM.Engine (ConfigEC Policy cGsTy cGsWin esG implECDFShiftedPaperGen
  implECShiftedPaperGen modeCfgEC)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq
  v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (Fig8DFG FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase Comp CostedReduction Env Expr GameCodec IdKey
  Iface Ops Sig Ty UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig fig8SmCodecDF
  fsaeadHeaderIface liftRen)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtraFs

open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
  (redFSAuthDFShiftedDir2PaperMultiProg redFSAuthDFShiftedPaperMultiGenProg
    redFSAuthDFShiftedPaperMultiProg)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callAdaptR callAdaptR_eval
  callPureMacroAux compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters fSortCKA
  fig8AdaptQDF fig8AdaptRDF fig8SplitIn fig8SrcQDFT fig8SrcRDFT)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic envFst2
  envId1 evalEnvMap evalEnvMap_liftEnv1 evalEnvMap_liftEnvFst exprWk1 exprWk1_eval expr_renameM_eval
  fsMultiPureAuxBundle fsaeadMultiAtomicIface initRouterStExpr liftEnv1 liftEnvFst routerQueryMacro
  routerStTy substExpr substExpr_eval substQueryComp substQueryRed)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed coinBranchRed
  redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiBucketAtomicProg_eq_compile
  redFSAuthDFShiftedDir2PaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg renSkip1)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_mono wireQDom_of_queriesIn)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessBankedQDom (Fig8DFTightOut GsuppQDom
  GsuppQDom.bind GsuppQDom.ret IdOuterDFTightExtra IdOuterDFTightExtra.of_eq
  IdOuterDFTightExtra.to_elimDynRed SubstGsuppQDom SubstGsuppQDom.bind SubstGsuppQDom.caseSum_noOp
  SubstGsuppQDom.conseq SubstGsuppQDom.of_false SubstGsuppQDom.ret_noOp
  compQTagsB compQTagsB_compilePureAuxComp compQTagsB_renameM compQTagsB_routerQueryMacro_csCr
  compQTagsB_substQueryComp csCrFsTagB csCrHdrTagB exprOps_inlOpsE_false fig8DFTightOut_adaptRDF
  fig8DFTightOut_arm0_none IdOuterDFTightExtra.of_dummyFig8SmDFRed qFree_of_exprOps_false
  queriesIn_liftReC sessChalQDomWhere_fs_cr sessChalQDomWhere_fs_cs sessFig8DFQPred_df_cts
  sessFig8DFQPred_dl_ct sessFig8DFQPred_ij_ct sessFig8DFQPred_tr_msgOK)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (sessFig8DFAnsCap sessFig8DFQPred
  sessFsQPred sessQueryMaxFs)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore (DynOuterDFTightExtra
  sessChalQDomWhere sessFig8DFQPred_to_outerDFQinOf)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtraFsSubs (
  bucketModeCorrupt_tight_gsuppQDom bucketModeInjectRet_tight_gsuppQDom
  bucketModeTransmit_tight_gsuppQDom challEC_noChall_tight_gsuppQDom ckaPsTyAt ckaQTyAt
  ckaHdrCtTyAt ckaRrTyAt corrECShiftedPaper_tight_gsuppQDom deliverEC_tight_gsuppQDom
  deliverForgeECGen_tight_gsuppQDom deliverForgeEC_tight_gsuppQDom
  exprFitsW_bucketParPaperInjectFullE_local fsMultiDFBucketFsSendC_qDom
  fsMultiDFBucketPaperFsRecvC_qDom fsMultiFsRecvC_qDom fsMultiFsSendC_qDom
  injectECGen_tight_gsuppQDom injectEC_tight_gsuppQDom mbInjOutTyAt mbRedEsTyAt mbStepTupTyAt
  noOpExpr_bucketParPaperInjectFullE_local transmitEC_tight_gsuppQDom)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFsExt_inst dynBFsU
  dynBFsUExt_inst)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree SessOK.liftRe_bind
  SessOK.liftRe_ret liftReC_ret_of_qFree liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmRTSer)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal adaptRDFVal
  fig8AdaptQDF_eval_eq fig8AdaptRDF_eval_eq sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiCkaDFRed FsMultiOpCerts
  SubstSrcOK.withValFitsW ckaCodecDF ckaCoinBranchDFRed_init_substSrcOK envInitTop2 envTop3
  isWireOnly_envInitTop2 isWireOnly_envTop3 mapRenAux mapTyCKA outerDFQinOf_valFitsW prngSigAt
  substOK_compilePureAuxDFRed_init substQueryComp_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsRecOK FsVpInv fsRecvByteCap
  fsSendByteCap outerDFQin_df_unpack outerDFQin_dl_unpack outerDFQin_ij_unpack)
open Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK (FsHookStepInv fsChalAnsOK_opCap
  fsMultiHdrIface)
open Computational.Proofs.WordRAM.Session.OuterDFFsPkg (FsShiftedReach hooksFSMultiC_substSOK)
open Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK (FsShiftedStepInv auxVar_fsFst
  fits_of_lt64 fsMultiOpCerts_concrete fsMultiRouterBudget_of_slotHeadroom
  fsShiftedStepInv_mono_tbl initFSMultiEStateC_substSrcOK mEsTyAt mHsTyAt mVpTyAt pos_of_ge64
  routerQueryCert_concrete substSrcOK_withValFitsW_conseq)
open Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK (SubstSrcOK.bind_fs
  SubstSrcOK.ret_noOp_fs auxVar_fs1 exprOps_false_of_noOpExpr fsMultiOpCerts_deliverEC)
open Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK (MbBucketPrefix MbBucketStepInv
  deliverEC_headroom_of_slot fits_bucketRegCap fits_bucketSIdx fsSamplerBounds_opCap
  hooksFSMultiDFBucketPaperModeC_substSOK initFSMultiDFBucketPaperEStateC_substSrcOK mbEsTyAt
  mbHsTyAt routerBoundedInv_mono routerQueryCert_concrete_u)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (valFitsW_idKey)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primQueryBnd_fs_opCap
  primQueryBnd_of_sessDynKit_opCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFQinOf)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerPrimCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_succ env_get_zero
  exprFitsW_of_isWireOnly exprWork_fig8SplitIn_le isWireOnly isWireOnly_envFst2 isWireOnly_liftEnv1
  isWireOnly_liftEnvFst isWireOnly_renameM isWireOnly_substExpr noOpExpr noOpExpr_of_isWireOnly)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (fsAuthCapIn fsAuthCapK)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (RouterBoundedInv
  baseSampBounds_sessDynKit routerBoundedInv_init)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

section TightMultiFsEngine

attribute [local irreducible] sessReSampFn WireQDom gsupp

/-! ## §1. `SubstGsuppQDom` Renaming & Value-Guided `caseSum` Dispatchers -/

private theorem liftRen_comp_eq_local {S : Sig} {Γ₁ Γ₂ Γ₃ : List (Ty S)} {a : Ty S}
    {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u}
    {ξ₃ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u} (h : ∀ ⦃u⦄ (v : Var Γ₁ u), ξ₂ (ξ₁ v) = ξ₃ v) :
    ∀ ⦃u⦄ (v : Var (a :: Γ₁) u), liftRen ξ₂ (liftRen ξ₁ v) = liftRen ξ₃ v
  | _, .zero => rfl
  | _, .succ v => congrArg Var.succ (h v)

private theorem expr_renameM_comp_eq_local {S : Sig} {O : Ops S} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S} {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u}
      {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u} {ξ₃ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u},
      (∀ ⦃u⦄ (v : Var Γ₁ u), ξ₂ (ξ₁ v) = ξ₃ v) → (e : Expr O Γ₁ t) →
      (e.renameM ξ₁).renameM ξ₂ = e.renameM ξ₃
  | _, _, _, _, _, _, _, h, .var v => congrArg Expr.var (h v)
  | _, _, _, _, _, _, _, _, .unit | _, _, _, _, _, _, _, _, .bool _
  | _, _, _, _, _, _, _, _, .nat _ | _, _, _, _, _, _, _, _, .none
  | _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, h, .fst a | _, _, _, _, _, _, _, h, .snd a
  | _, _, _, _, _, _, _, h, .inl a | _, _, _, _, _, _, _, h, .inr a
  | _, _, _, _, _, _, _, h, .some a | _, _, _, _, _, _, _, h, .not a
  | _, _, _, _, _, _, _, h, .len a | _, _, _, _, _, _, _, h, .op _ a
  | _, _, _, _, _, _, _, h, .mulK _ a | _, _, _, _, _, _, _, h, .divK _ a
  | _, _, _, _, _, _, _, h, .modK _ a | _, _, _, _, _, _, _, h, .tconst a => by
      simp [Expr.renameM, expr_renameM_comp_eq_local h a]
  | _, _, _, _, _, _, _, h, .pair a b | _, _, _, _, _, _, _, h, .add a b
  | _, _, _, _, _, _, _, h, .sub a b | _, _, _, _, _, _, _, h, .lt a b
  | _, _, _, _, _, _, _, h, .eqN a b | _, _, _, _, _, _, _, h, .and a b
  | _, _, _, _, _, _, _, h, .cons a b | _, _, _, _, _, _, _, h, .take a b
  | _, _, _, _, _, _, _, h, .appendL _ a b | _, _, _, _, _, _, _, h, .tget a b => by
      simp [Expr.renameM, expr_renameM_comp_eq_local h a, expr_renameM_comp_eq_local h b]
  | _, _, _, _, _, _, _, h, .ite a b c | _, _, _, _, _, _, _, h, .tset a b c => by
      simp [Expr.renameM, expr_renameM_comp_eq_local h a, expr_renameM_comp_eq_local h b,
        expr_renameM_comp_eq_local h c]
  | _, _, _, _, _, _, _, h, .letE a b | _, _, _, _, _, _, _, h, .findB _ a b
  | _, _, _, _, _, _, _, h, .anyB _ a b | _, _, _, _, _, _, _, h, .mapB _ a b => by
      simp [Expr.renameM, expr_renameM_comp_eq_local h a,
        expr_renameM_comp_eq_local (liftRen_comp_eq_local h) b]
  | _, _, _, _, _, _, _, h, .caseOpt a b c => by
      simp [Expr.renameM, expr_renameM_comp_eq_local h a, expr_renameM_comp_eq_local h b,
        expr_renameM_comp_eq_local (liftRen_comp_eq_local h) c]
  | _, _, _, _, _, _, _, h, .caseSum a b c => by
      simp [Expr.renameM, expr_renameM_comp_eq_local h a,
        expr_renameM_comp_eq_local (liftRen_comp_eq_local h) b,
        expr_renameM_comp_eq_local (liftRen_comp_eq_local h) c]
  | _, _, _, _, _, _, _, h, .foldrB _ a b c => by
      simp [Expr.renameM, expr_renameM_comp_eq_local h a, expr_renameM_comp_eq_local h b,
        expr_renameM_comp_eq_local (liftRen_comp_eq_local (liftRen_comp_eq_local h)) c]

private theorem comp_renameM_comp_eq_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S} {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u}
      {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u} {ξ₃ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u},
      (∀ ⦃u⦄ (v : Var Γ₁ u), ξ₂ (ξ₁ v) = ξ₃ v) → (c : Comp O I Γ₁ t) →
      (c.renameM ξ₁).renameM ξ₂ = c.renameM ξ₃
  | _, _, _, _, _, _, _, h, .ret e => congrArg Comp.ret (expr_renameM_comp_eq_local h e)
  | _, _, _, _, _, _, _, h, .sample s e => congrArg (Comp.sample s) (expr_renameM_comp_eq_local h e)
  | _, _, _, _, _, _, _, h, .query g e => congrArg (Comp.query g) (expr_renameM_comp_eq_local h e)
  | _, _, _, _, _, _, _, h, .bind c k =>
      congrArg₂ Comp.bind (comp_renameM_comp_eq_local h c)
        (comp_renameM_comp_eq_local (liftRen_comp_eq_local h) k)
  | _, _, _, _, _, _, _, h, .ite b c d => by
      simp [Comp.renameM, expr_renameM_comp_eq_local h b, comp_renameM_comp_eq_local h c,
        comp_renameM_comp_eq_local h d]
  | _, _, _, _, _, _, _, h, .caseOpt e n s => by
      simp [Comp.renameM, expr_renameM_comp_eq_local h e, comp_renameM_comp_eq_local h n,
        comp_renameM_comp_eq_local (liftRen_comp_eq_local h) s]
  | _, _, _, _, _, _, _, h, .caseSum e l r => by
      simp [Comp.renameM, expr_renameM_comp_eq_local h e,
        comp_renameM_comp_eq_local (liftRen_comp_eq_local h) l,
        comp_renameM_comp_eq_local (liftRen_comp_eq_local h) r]
  | _, _, _, _, _, _, _, h, .iter n e body | _, _, _, _, _, _, _, h, .findM n e body
  | _, _, _, _, _, _, _, h, .anyM n e body | _, _, _, _, _, _, _, h, .mapM n e body => by
      simp [Comp.renameM, expr_renameM_comp_eq_local h e,
        comp_renameM_comp_eq_local (liftRen_comp_eq_local h) body]
  | _, _, _, _, _, _, _, h, .consumeFirstM K l p mk => by
      simp [Comp.renameM, expr_renameM_comp_eq_local h l,
        comp_renameM_comp_eq_local (liftRen_comp_eq_local h) p,
        expr_renameM_comp_eq_local (liftRen_comp_eq_local h) mk]
  | _, _, _, _, _, _, _, h, .foldM K l z f => by
      simp [Comp.renameM, expr_renameM_comp_eq_local h l, expr_renameM_comp_eq_local h z,
        comp_renameM_comp_eq_local (liftRen_comp_eq_local (liftRen_comp_eq_local h)) f]

private theorem mapRenAux_mapVarAux_local {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) :
    ∀ {Γ Γ' : List (Ty S₁)} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) {u : Ty S₁} (v : Var Γ u),
      mapRenAux f auxT ren (mapVarAux f auxT v) = mapVarAux f auxT (ren v)
  | _ :: _, _, _, _, .zero => rfl
  | _ :: _, _, ren, _, .succ v => mapRenAux_mapVarAux_local f auxT (fun ⦃_⦄ w => ren (.succ w)) v

private theorem mapRenAux_auxVar_local {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) :
    ∀ {Γ Γ' : List (Ty S₁)} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u),
      mapRenAux f auxT ren (auxVar f auxT Γ) = auxVar f auxT Γ'
  | [], _, _ => rfl
  | _ :: _, _, ren => mapRenAux_auxVar_local f auxT (fun ⦃_⦄ w => ren (.succ w))

private theorem mapRenAux_succ_right_local {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (a : Ty S₁) :
    ∀ {Γ Γ' : List (Ty S₁)} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) {u : Ty S₂}
      (v : Var (mapCtx f auxT Γ) u),
      mapRenAux f auxT (fun ⦃_⦄ w => Var.succ (u := a) (ren w)) v =
        Var.succ (u := mapTy f a) (mapRenAux f auxT ren v)
  | [], _, _, _, .zero => rfl
  | _ :: _, _, _, _, .zero => rfl
  | _ :: _, _, ren, _, .succ v =>
      mapRenAux_succ_right_local f auxT a (fun ⦃_⦄ w => ren (.succ w)) v

private theorem mapRenAux_liftRen_local {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {Γ Γ' : List (Ty S₁)} {a : Ty S₁} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    mapRenAux f auxT (liftRen (a := a) ren) = liftRen (mapRenAux f auxT ren) := by
  funext u v; cases v with
  | zero => rfl
  | succ v => exact mapRenAux_succ_right_local f auxT a ren v

private theorem compilePureAuxExpr_rename_local {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ Γ' : List (Ty S₁)} {t : Ty S₁} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (e : Expr O₁ Γ t),
      compilePureAuxExpr M (e.renameM ren) =
        (compilePureAuxExpr M e).renameM (mapRenAux M.fSort auxT ren)
  | _, _, _, ren, .var v => by
      dsimp only [Expr.renameM, compilePureAuxExpr]
      exact (congrArg Expr.var (mapRenAux_mapVarAux_local M.fSort auxT ren v)).symm
  | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ren, .fst a | _, _, _, ren, .snd a | _, _, _, ren, .inl a | _, _, _, ren, .inr a
  | _, _, _, ren, .some a | _, _, _, ren, .not a | _, _, _, ren, .len a
  | _, _, _, ren, .mulK _ a | _, _, _, ren, .divK _ a | _, _, _, ren, .modK _ a
  | _, _, _, ren, .tconst a => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename_local M ren a]
  | _, _, _, ren, .op o a => by
      dsimp only [Expr.renameM, compilePureAuxExpr, callPureMacroAux]
      refine congrArg₂ Expr.letE (compilePureAuxExpr_rename_local M ren a)
        ((expr_renameM_comp_eq_local ?_ (M.opMacro o)).symm)
      intro u v; rcases v with _ | _ | ⟨⟨⟩⟩
      · rfl
      · exact congrArg Var.succ (mapRenAux_auxVar_local M.fSort auxT ren)
  | _, _, _, ren, .pair a b | _, _, _, ren, .add a b | _, _, _, ren, .sub a b
  | _, _, _, ren, .lt a b | _, _, _, ren, .eqN a b | _, _, _, ren, .and a b
  | _, _, _, ren, .cons a b | _, _, _, ren, .take a b | _, _, _, ren, .appendL _ a b
  | _, _, _, ren, .tget a b => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename_local M ren a,
        compilePureAuxExpr_rename_local M ren b]
  | _, _, _, ren, .ite a b c | _, _, _, ren, .tset a b c => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename_local M ren a,
        compilePureAuxExpr_rename_local M ren b, compilePureAuxExpr_rename_local M ren c]
  | _, _, _, ren, .letE a b | _, _, _, ren, .findB _ a b | _, _, _, ren, .anyB _ a b
  | _, _, _, ren, .mapB _ a b => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename_local M ren a,
        compilePureAuxExpr_rename_local M (liftRen ren) b, mapRenAux_liftRen_local]
  | _, _, _, ren, .caseOpt a b c => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename_local M ren a,
        compilePureAuxExpr_rename_local M ren b, compilePureAuxExpr_rename_local M (liftRen ren) c,
        mapRenAux_liftRen_local]
  | _, _, _, ren, .caseSum a b c => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename_local M ren a,
        compilePureAuxExpr_rename_local M (liftRen ren) b,
        compilePureAuxExpr_rename_local M (liftRen ren) c, mapRenAux_liftRen_local]
  | _, _, _, ren, .foldrB _ a b c => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename_local M ren a,
        compilePureAuxExpr_rename_local M ren b,
        compilePureAuxExpr_rename_local M (liftRen (liftRen ren)) c, mapRenAux_liftRen_local]

private theorem compilePureAuxComp_rename_local {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ Γ' : List (Ty S₁)} {t : Ty S₁} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (c : Comp O₁ I₁ Γ t),
      compilePureAuxComp M (c.renameM ren) =
        (compilePureAuxComp M c).renameM (mapRenAux M.fSort auxT ren)
  | _, _, _, ren, .ret e => congrArg Comp.ret (compilePureAuxExpr_rename_local M ren e)
  | _, _, _, ren, .sample s e => by
      dsimp only [Comp.renameM, compilePureAuxComp, callMacroAux]
      refine congrArg₂ Comp.bind (congrArg Comp.ret (compilePureAuxExpr_rename_local M ren e))
        ((comp_renameM_comp_eq_local ?_ (M.sampMacro s)).symm)
      intro u v; rcases v with _ | _ | ⟨⟨⟩⟩
      · rfl
      · exact congrArg Var.succ (mapRenAux_auxVar_local M.fSort auxT ren)
  | _, _, _, ren, .query g e => by
      dsimp only [Comp.renameM, compilePureAuxComp, callMacroAux]
      refine congrArg₂ Comp.bind (congrArg Comp.ret (compilePureAuxExpr_rename_local M ren e))
        ((comp_renameM_comp_eq_local ?_ (M.queryMacro g)).symm)
      intro u v; rcases v with _ | _ | ⟨⟨⟩⟩
      · rfl
      · exact congrArg Var.succ (mapRenAux_auxVar_local M.fSort auxT ren)
  | _, _, _, ren, .bind c k => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxComp_rename_local M ren c,
        compilePureAuxComp_rename_local M (liftRen ren) k, mapRenAux_liftRen_local]
  | _, _, _, ren, .ite b c d => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename_local M ren b,
        compilePureAuxComp_rename_local M ren c, compilePureAuxComp_rename_local M ren d]
  | _, _, _, ren, .caseOpt e n s => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename_local M ren e,
        compilePureAuxComp_rename_local M ren n, compilePureAuxComp_rename_local M (liftRen ren) s,
        mapRenAux_liftRen_local]
  | _, _, _, ren, .caseSum e l r => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename_local M ren e,
        compilePureAuxComp_rename_local M (liftRen ren) l,
        compilePureAuxComp_rename_local M (liftRen ren) r, mapRenAux_liftRen_local]
  | _, _, _, ren, .iter n e body | _, _, _, ren, .findM n e body
  | _, _, _, ren, .anyM n e body | _, _, _, ren, .mapM n e body => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename_local M ren e,
        compilePureAuxComp_rename_local M (liftRen ren) body, mapRenAux_liftRen_local]
  | _, _, _, ren, .consumeFirstM K l p mk => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename_local M ren l,
        compilePureAuxComp_rename_local M (liftRen ren) p,
        compilePureAuxExpr_rename_local M (liftRen ren) mk, mapRenAux_liftRen_local]
  | _, _, _, ren, .foldM K l z f => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename_local M ren l,
        compilePureAuxExpr_rename_local M ren z,
        compilePureAuxComp_rename_local M (liftRen (liftRen ren)) f, mapRenAux_liftRen_local]

private theorem substGsuppQDom_renameM {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {Post : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u)
    {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt) Γ t}
    (h : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (fun ⦃_⦄ v => envMap (mapRenAux (fSortCKA ℓ Pt) (.prod IdKey IdKey) ren v)) rExpr P c Post) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P (c.renameM ren) Post := by
  unfold SubstGsuppQDom at h ⊢
  erw [compilePureAuxComp_rename_local, substQueryComp_renameM]
  exact h

/-- Value-guided `caseSum` rule that splits `val₀` outside `SubstGsuppQDom`, propagates `EnvFitsW`,
and passes `envHd ρ1 = x` directly to the live branch. -/
private theorem caseSum_envFits_val {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) {P : Env Δ → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum a b)) (he : noOpExpr e = true)
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (val₀ : (mapTy (fSortCKA ℓ Pt) (.sum a b)).denote)
    (hVal : ∀ ρ, P ρ → (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval (evalEnvMap envMap ρ) = val₀)
    (hValFit : ∀ ρ, P ρ → ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (.sum a b)) val₀)
    {lC : Comp _ (fsMultiHdrIface ℓ Pt) (a :: Γ) t} {rC : Comp _ (fsMultiHdrIface ℓ Pt) (b :: Γ) t}
    {Post : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
    (hl : ∀ x, val₀ = .inl x → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ1 => P (envTl ρ1) ∧ EnvFitsW w (aEnc ℓ Pt) ρ1 ∧ envHd ρ1 = x) lC (fun ρ1 y => Post (envTl ρ1) y))
    (hr : ∀ x, val₀ = .inr x → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ1 => P (envTl ρ1) ∧ EnvFitsW w (aEnc ℓ Pt) ρ1 ∧ envHd ρ1 = x) rC (fun ρ1 y => Post (envTl ρ1) y)) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P (.caseSum e lC rC) Post := by
  cases hV : val₀ with
  | inl x =>
      exact SubstGsuppQDom.caseSum_noOp hwEnv e he
        ((hl x hV).conseq (fun ρ1 ⟨hp, hEq⟩ => by
          rcases ρ1 with _ | ⟨y, ρ⟩
          have hE := ((hVal ρ hp).trans hV).symm.trans hEq
          injection hE with hxy; subst hxy
          have hf := hValFit ρ hp; rw [hV] at hf
          exact ⟨hp, ⟨hf, hEnv ρ hp⟩, rfl⟩) (fun _ _ _ h => h))
        (SubstGsuppQDom.of_false _ fun ρ1 ⟨hp, hEq⟩ => by rw [hVal _ hp, hV] at hEq; cases hEq)
  | inr x =>
      exact SubstGsuppQDom.caseSum_noOp hwEnv e he
        (SubstGsuppQDom.of_false _ fun ρ1 ⟨hp, hEq⟩ => by rw [hVal _ hp, hV] at hEq; cases hEq)
        ((hr x hV).conseq (fun ρ1 ⟨hp, hEq⟩ => by
          rcases ρ1 with _ | ⟨y, ρ⟩
          have hE := ((hVal ρ hp).trans hV).symm.trans hEq
          injection hE with hxy; subst hxy
          have hf := hValFit ρ hp; rw [hV] at hf
          exact ⟨hp, ⟨hf, hEnv ρ hp⟩, rfl⟩) (fun _ _ _ h => h))

/-- Value-guided 5-way left-nested `caseSum` dispatcher with automatic `EnvFitsW` propagation. -/
private theorem caseSum5_envFits_val {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {a0 a1 a2 a3 a4 t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) {P : Env Δ → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.sum (.sum (.sum a0 a1) a2) a3) a4))
    (he : noOpExpr e = true) (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (val₀ : (mapTy (fSortCKA ℓ Pt) (.sum (.sum (.sum (.sum a0 a1) a2) a3) a4)).denote)
    (hVal : ∀ ρ, P ρ → (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval (evalEnvMap envMap ρ) = val₀)
    (hValFit : ∀ ρ, P ρ → ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (.sum (.sum (.sum (.sum a0 a1) a2) a3) a4)) val₀)
    {c0 : Comp _ (fsMultiHdrIface ℓ Pt) (a0 :: .sum a0 a1 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: Γ) t}
    {c1 : Comp _ (fsMultiHdrIface ℓ Pt) (a1 :: .sum a0 a1 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: Γ) t}
    {c2 : Comp _ (fsMultiHdrIface ℓ Pt) (a2 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: Γ) t}
    {c3 : Comp _ (fsMultiHdrIface ℓ Pt) (a3 :: .sum (.sum (.sum a0 a1) a2) a3 :: Γ) t}
    {c4 : Comp _ (fsMultiHdrIface ℓ Pt) (a4 :: Γ) t}
    {Post : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
    (h0 : ∀ x, val₀ = .inl (.inl (.inl (.inl x))) → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 envMap)))) (exprWk1 (exprWk1 (exprWk1 (exprWk1 rExpr))))
      (fun ρ4 => P (envTl (envTl (envTl (envTl ρ4)))) ∧ EnvFitsW w (aEnc ℓ Pt) ρ4 ∧ envHd ρ4 = x) c0
      (fun ρ4 y => Post (envTl (envTl (envTl (envTl ρ4)))) y))
    (h1 : ∀ x, val₀ = .inl (.inl (.inl (.inr x))) → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 envMap)))) (exprWk1 (exprWk1 (exprWk1 (exprWk1 rExpr))))
      (fun ρ4 => P (envTl (envTl (envTl (envTl ρ4)))) ∧ EnvFitsW w (aEnc ℓ Pt) ρ4 ∧ envHd ρ4 = x) c1
      (fun ρ4 y => Post (envTl (envTl (envTl (envTl ρ4)))) y))
    (h2 : ∀ x, val₀ = .inl (.inl (.inr x)) → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 (liftEnv1 (liftEnv1 envMap))) (exprWk1 (exprWk1 (exprWk1 rExpr)))
      (fun ρ3 => P (envTl (envTl (envTl ρ3))) ∧ EnvFitsW w (aEnc ℓ Pt) ρ3 ∧ envHd ρ3 = x) c2
      (fun ρ3 y => Post (envTl (envTl (envTl ρ3))) y))
    (h3 : ∀ x, val₀ = .inl (.inr x) → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 (liftEnv1 envMap)) (exprWk1 (exprWk1 rExpr))
      (fun ρ2 => P (envTl (envTl ρ2)) ∧ EnvFitsW w (aEnc ℓ Pt) ρ2 ∧ envHd ρ2 = x) c3
      (fun ρ2 y => Post (envTl (envTl ρ2)) y))
    (h4 : ∀ x, val₀ = .inr x → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ1 => P (envTl ρ1) ∧ EnvFitsW w (aEnc ℓ Pt) ρ1 ∧ envHd ρ1 = x) c4
      (fun ρ1 y => Post (envTl ρ1) y)) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (.caseSum e (.caseSum .v0 (.caseSum .v0 (.caseSum .v0 c0 c1) c2) c3) c4) Post := by
  refine caseSum_envFits_val hwEnv e he hEnv val₀ hVal hValFit (fun s3 hs3 => ?_) h4
  refine caseSum_envFits_val (isWireOnly_liftEnv1 hwEnv) .v0 rfl (fun _ h => h.2.1) s3
    (fun ρ1 h => by rcases ρ1 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact h.2.2)
    (fun ρ1 h => by rcases ρ1 with _ | ⟨_, _⟩; have hf := hValFit _ h.1; rw [hs3] at hf; exact hf)
    (fun s2 hs2 => ?_)
    (fun x hx => (h3 x (hs3.trans (congrArg Sum.inl hx))).conseq (fun _ h => ⟨h.1.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h))
  refine caseSum_envFits_val (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv)) .v0 rfl (fun _ h => h.2.1) s2
    (fun ρ2 h => by rcases ρ2 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact h.2.2)
    (fun ρ2 h => by rcases ρ2 with _ | ⟨_, _⟩; have hf := hValFit _ h.1.1; rw [hs3, hs2] at hf; exact hf)
    (fun s1 hs1 => ?_)
    (fun x hx => (h2 x (hs3.trans (congrArg Sum.inl (hs2.trans (congrArg Sum.inl hx))))).conseq (fun _ h => ⟨h.1.1.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h))
  exact caseSum_envFits_val (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv))) .v0 rfl
    (fun _ h => h.2.1) s1
    (fun ρ3 h => by rcases ρ3 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact h.2.2)
    (fun ρ3 h => by rcases ρ3 with _ | ⟨_, _⟩; have hf := hValFit _ h.1.1.1; rw [hs3, hs2, hs1] at hf; exact hf)
    (fun x hx => (h0 x (hs3.trans (congrArg Sum.inl (hs2.trans (congrArg Sum.inl (hs1.trans (congrArg Sum.inl hx))))))).conseq
      (fun _ h => ⟨h.1.1.1.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h))
    (fun x hx => (h1 x (hs3.trans (congrArg Sum.inl (hs2.trans (congrArg Sum.inl (hs1.trans (congrArg Sum.inl hx))))))).conseq
      (fun _ h => ⟨h.1.1.1.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h))

/-- Value-guided 6-way left-nested `caseSum` dispatcher with automatic `EnvFitsW` propagation. -/
private theorem caseSum6_envFits_val {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {a0 a1 a2 a3 a4 a5 t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) {P : Env Δ → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.sum (.sum (.sum (.sum a0 a1) a2) a3) a4) a5))
    (he : noOpExpr e = true) (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (val₀ : (mapTy (fSortCKA ℓ Pt) (.sum (.sum (.sum (.sum (.sum a0 a1) a2) a3) a4) a5)).denote)
    (hVal : ∀ ρ, P ρ → (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval (evalEnvMap envMap ρ) = val₀)
    (hValFit : ∀ ρ, P ρ → ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (.sum (.sum (.sum (.sum (.sum a0 a1) a2) a3) a4) a5)) val₀)
    {c0 : Comp _ (fsMultiHdrIface ℓ Pt) (a0 :: .sum a0 a1 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: .sum (.sum (.sum (.sum a0 a1) a2) a3) a4 :: Γ) t}
    {c1 : Comp _ (fsMultiHdrIface ℓ Pt) (a1 :: .sum a0 a1 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: .sum (.sum (.sum (.sum a0 a1) a2) a3) a4 :: Γ) t}
    {c2 : Comp _ (fsMultiHdrIface ℓ Pt) (a2 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: .sum (.sum (.sum (.sum a0 a1) a2) a3) a4 :: Γ) t}
    {c3 : Comp _ (fsMultiHdrIface ℓ Pt) (a3 :: .sum (.sum (.sum a0 a1) a2) a3 :: .sum (.sum (.sum (.sum a0 a1) a2) a3) a4 :: Γ) t}
    {c4 : Comp _ (fsMultiHdrIface ℓ Pt) (a4 :: .sum (.sum (.sum (.sum a0 a1) a2) a3) a4 :: Γ) t}
    {c5 : Comp _ (fsMultiHdrIface ℓ Pt) (a5 :: Γ) t}
    {Post : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
    (h0 : ∀ x, val₀ = .inl (.inl (.inl (.inl (.inl x)))) → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 envMap))))) (exprWk1 (exprWk1 (exprWk1 (exprWk1 (exprWk1 rExpr)))))
      (fun ρ5 => P (envTl (envTl (envTl (envTl (envTl ρ5))))) ∧ EnvFitsW w (aEnc ℓ Pt) ρ5 ∧ envHd ρ5 = x) c0
      (fun ρ5 y => Post (envTl (envTl (envTl (envTl (envTl ρ5))))) y))
    (h1 : ∀ x, val₀ = .inl (.inl (.inl (.inl (.inr x)))) → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 envMap))))) (exprWk1 (exprWk1 (exprWk1 (exprWk1 (exprWk1 rExpr)))))
      (fun ρ5 => P (envTl (envTl (envTl (envTl (envTl ρ5))))) ∧ EnvFitsW w (aEnc ℓ Pt) ρ5 ∧ envHd ρ5 = x) c1
      (fun ρ5 y => Post (envTl (envTl (envTl (envTl (envTl ρ5))))) y))
    (h2 : ∀ x, val₀ = .inl (.inl (.inl (.inr x))) → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 envMap)))) (exprWk1 (exprWk1 (exprWk1 (exprWk1 rExpr))))
      (fun ρ4 => P (envTl (envTl (envTl (envTl ρ4)))) ∧ EnvFitsW w (aEnc ℓ Pt) ρ4 ∧ envHd ρ4 = x) c2
      (fun ρ4 y => Post (envTl (envTl (envTl (envTl ρ4)))) y))
    (h3 : ∀ x, val₀ = .inl (.inl (.inr x)) → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 (liftEnv1 (liftEnv1 envMap))) (exprWk1 (exprWk1 (exprWk1 rExpr)))
      (fun ρ3 => P (envTl (envTl (envTl ρ3))) ∧ EnvFitsW w (aEnc ℓ Pt) ρ3 ∧ envHd ρ3 = x) c3
      (fun ρ3 y => Post (envTl (envTl (envTl ρ3))) y))
    (h4 : ∀ x, val₀ = .inl (.inr x) → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 (liftEnv1 envMap)) (exprWk1 (exprWk1 rExpr))
      (fun ρ2 => P (envTl (envTl ρ2)) ∧ EnvFitsW w (aEnc ℓ Pt) ρ2 ∧ envHd ρ2 = x) c4
      (fun ρ2 y => Post (envTl (envTl ρ2)) y))
    (h5 : ∀ x, val₀ = .inr x → SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
      (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ1 => P (envTl ρ1) ∧ EnvFitsW w (aEnc ℓ Pt) ρ1 ∧ envHd ρ1 = x) c5
      (fun ρ1 y => Post (envTl ρ1) y)) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 envMap rExpr P
      (.caseSum e (.caseSum .v0 (.caseSum .v0 (.caseSum .v0 (.caseSum .v0 c0 c1) c2) c3) c4) c5) Post := by
  refine caseSum_envFits_val hwEnv e he hEnv val₀ hVal hValFit (fun s4 hs4 => ?_) h5
  exact caseSum5_envFits_val (isWireOnly_liftEnv1 hwEnv) .v0 rfl (fun _ h => h.2.1) s4
    (fun ρ1 h => by rcases ρ1 with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; exact h.2.2)
    (fun ρ1 h => by rcases ρ1 with _ | ⟨_, _⟩; have hf := hValFit _ h.1; rw [hs4] at hf; exact hf)
    (fun x hx => (h0 x (hs4.trans (congrArg Sum.inl hx))).conseq (fun _ h => ⟨h.1.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h))
    (fun x hx => (h1 x (hs4.trans (congrArg Sum.inl hx))).conseq (fun _ h => ⟨h.1.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h))
    (fun x hx => (h2 x (hs4.trans (congrArg Sum.inl hx))).conseq (fun _ h => ⟨h.1.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h))
    (fun x hx => (h3 x (hs4.trans (congrArg Sum.inl hx))).conseq (fun _ h => ⟨h.1.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h))
    (fun x hx => (h4 x (hs4.trans (congrArg Sum.inl hx))).conseq (fun _ h => ⟨h.1.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h))

/-! ## §2. One-Shot `idOuterDFTightExtra_of_compileFsMultiDFAtomic` Bridge -/

private theorem liftQFree_of_isWireOnly_fs {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t} (hw : isWireOnly e = true) :
    LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam e :=
  qFree_of_exprOps_false _ _ (exprOps_inlOpsE_false _ (exprOps_inlOpsE_false _
    (exprOps_false_of_noOpExpr _ (noOpExpr_of_isWireOnly _ hw))))

private theorem wireQDom_liftReC_of_csCrFsTagB {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ t)
    (hc : compQTagsB csCrFsTagB c = true) (ρ : Env Γ) :
    WireQDom (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 c) ρ) := by
  refine wireQDom_mono _ (fun g x hg => ?_)
    (wireQDom_of_queriesIn _ (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 c) ρ
      (queriesIn_liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 csCrFsTagB c hc))
  rcases g with _ | (_ | g₀)
  · trivial
  · trivial
  · cases g₀ <;> first
      | (simp [csCrFsTagB] at hg; done)
      | (dsimp only [reSampI, sessBaseIface, fsaeadHeaderIface, Ty.denote] at x; cases x; exact sessChalQDomWhere_fs_cs)
      | (dsimp only [reSampI, sessBaseIface, fsaeadHeaderIface, Ty.denote] at x; cases x; exact sessChalQDomWhere_fs_cr)

private theorem liftEnvFst3_comp_wkTop3 {S : Sig} {O : Ops S} {a b d x y rStTy : Ty S} :
    (fun ⦃u⦄ (v : Var [a, b, d] u) =>
      (liftEnvFst (a := a) (rStTy := rStTy) (liftEnvFst (a := b) (rStTy := rStTy)
        (liftEnvFst (a := d) (rStTy := rStTy) (envFst2 (O := O) (a := x) (b := y) (r := rStTy)))))
        (((fun ⦃_⦄ v => match v with
          | .zero => .zero | .succ .zero => .succ .zero | .succ (.succ .zero) => .succ (.succ .zero)
          | .succ (.succ (.succ w)) => nomatch w) : ∀ ⦃u⦄, Var [a, b, d] u → Var [a, b, d, x, y] u) v)) =
    envTop3 (O := O) (a := a) (b := b) (d := d) (x := x) (y := y) (rStTy := rStTy) := by
  funext u v; rcases v with _ | _ | _ | ⟨⟨⟩⟩ <;> rfl

private theorem idOuterDF_handleG_aux {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {qep' qR B0 : ℕ} (opMacro : _) (sampMacro : _) (queryMacro : _)
    (mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s))
    (qImpl : (g : FSHdrTag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      [(fsaeadMultiAtomicIface ℓ Pt qep' qR B0).dom g, routerStTy ℓ Pt]
      (.prod ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).cod g) (routerStTy ℓ Pt)))
    (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Reach : ℕ → (((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote) → Prop)
    (hFits : ∀ k s, k ≤ q → Reach k s →
      ValFitsW w (aEnc ℓ Pt) (mapTyCKA ℓ Pt R.σ) s.1.1 ∧ s.1.2 = (idOf .A, idOf .B) ∧ ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) s.2)
    (hStep : ∀ (k : ℕ), k < q → ∀ (tq : (Fig8DFG Pt ℓ).Domain), sessFig8DFQPred ℓ n tq →
      let hw0 := pos_of_ramWordWindow hWin
      let Ans := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      let M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsMultiHdrIface ℓ Pt) (fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (.prod IdKey IdKey) :=
        { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro, queryMacro := queryMacro }
      let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
      ∃ SrcOut : (fig8SrcRDFT ℓ Pt).denote → Prop,
        (∀ r₂, SrcOut r₂ → ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤ sessFig8DFAnsCap ℓ q n tq) ∧
        GsuppQDom (I := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
            (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
          Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
          (fun (ρ : Env [.prod (mapTyCKA ℓ Pt R.σ) (routerStTy ℓ Pt), .prod (fig8SrcQDFT ℓ Pt) (routerStTy ℓ Pt),
              .prod (.prod IdKey IdKey) (routerStTy ℓ Pt), .prod (compilePureAuxRed M Ad R).σ (routerStTy ℓ Pt), (fig8SmCodecDF ℓ Pt).Q]) =>
            EnvFitsW w (aEnc ℓ Pt) ρ ∧ Reach (k + 1) (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
            (envHd (envTl ρ)).1 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧ (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
          (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              mapSamp qImpl (envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
                (a := mapTyCKA ℓ Pt R.σ) (b := fig8SrcQDFT ℓ Pt) (d := .prod IdKey IdKey)
                (x := (compilePureAuxRed M Ad R).σ) (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))
              (.snd (.var .zero)) (compilePureAuxComp M R.handle)))
          (fun _ (v : (Ty.prod (mapTy M.fSort (.prod (ckaCodecDF ℓ Pt).R R.σ)) (routerStTy ℓ Pt)).denote) =>
            Reach k ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let Ans := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
    let M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsMultiHdrIface ℓ Pt) (fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (.prod IdKey IdKey) :=
      { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro, queryMacro := queryMacro }
    let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let Rsub := substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (initRouterStExpr ℓ Pt C Dh encPt encT lam) mapSamp qImpl (compilePureAuxRed M Ad R)
    ∀ k tq (s : Rsub.σ.denote), k < q → sessFig8DFQPred ℓ n tq → Reach (k + 1) s →
      GsuppQDom (I := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
        (fun (ρ : Env [Rsub.σ, (fig8SmCodecDF ℓ Pt).Q]) => ρ = .cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Rsub.handle)
        (fun _ (v : (Ty.prod (fig8SmCodecDF ℓ Pt).R Rsub.σ).denote) =>
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧ Reach k v.2) := by
  intro hw0 Ans M Ad Rsub
  have hAuxFits : ValFitsW w (aEnc ℓ Pt) (.prod IdKey IdKey) (idOf .A, idOf .B) :=
    ⟨valFitsW_idKey hWin.1 (idOf .A), valFitsW_idKey hWin.1 (idOf .B)⟩
  intro k tq s hk htq hs
  obtain ⟨SrcOut, hOut, hCore⟩ := hStep k hk tq htq
  obtain ⟨hs1Fits, hsAux, hs2Fits⟩ := hFits (k + 1) s (by omega) hs
  have hsFits : ValFitsW w (aEnc ℓ Pt) (.prod (.prod (mapTyCKA ℓ Pt R.σ) (.prod IdKey IdKey)) (routerStTy ℓ Pt)) s :=
    ⟨⟨hs1Fits, hsAux.symm ▸ hAuxFits⟩, hs2Fits⟩
  have hq2Fits : ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc tq) :=
    outerDFQinOf_valFitsW hWin hℓ hW tq (sessFig8DFQPred_to_outerDFQinOf hWin htq)
  let e0 := envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := (compilePureAuxRed M Ad R).σ) (b := (fig8SmCodecDF ℓ Pt).Q) (r := routerStTy ℓ Pt)
  let e1 := liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt) e0
  let e2 := liftEnvFst (a := fig8SrcQDFT ℓ Pt) (rStTy := routerStTy ℓ Pt) e1
  let e3 := liftEnvFst (a := mapTy M.fSort R.σ) (rStTy := routerStTy ℓ Pt) e2
  let e4 := liftEnvFst (a := mapTy M.fSort (.prod (ckaCodecDF ℓ Pt).R R.σ)) (rStTy := routerStTy ℓ Pt) e3
  have hE1 : ∀ ⦃u⦄ v, isWireOnly (e1 (u := u) v) = true := isWireOnly_liftEnvFst isWireOnly_envFst2
  have hE4 : ∀ ⦃u⦄ v, isWireOnly (e4 (u := u) v) = true := isWireOnly_liftEnvFst (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hE1))
  have hwAdaptQ : isWireOnly (substExpr e1 (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)))) = true :=
    isWireOnly_substExpr e1 hE1 _ (Bool.and_eq_true_iff.2 ⟨rfl, (isWireOnly_renameM _ (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)).trans rfl⟩)
  have hwAdaptQPair : isWireOnly (.pair (substExpr e1 (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)))) (.snd (.var .zero))) = true :=
    Bool.and_eq_true_iff.2 ⟨hwAdaptQ, rfl⟩
  have hwAdaptRPair : isWireOnly (.pair (substExpr e4 (.pair (.letE (.fst (.var .zero)) (callAdaptR (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)))
      (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))) (.snd (.var .zero))) = true :=
    Bool.and_eq_true_iff.2 ⟨isWireOnly_substExpr e4 hE4 _ (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2
      ⟨rfl, (isWireOnly_renameM _ (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)).trans rfl⟩, rfl⟩), rfl⟩
  have hEnvEq := liftEnvFst3_comp_wkTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    (a := mapTy M.fSort R.σ) (b := fig8SrcQDFT ℓ Pt) (d := .prod IdKey IdKey)
    (x := (compilePureAuxRed M Ad R).σ) (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)
  dsimp only [Rsub, substQueryRed, compilePureAuxRed, Ad, ckaDFToFig8Adapters, Comp.wkTop3, substQueryComp]
  rw [LiftReC.liftReC_bind]
  refine GsuppQDom.bind (Qa := fun _ (v : (Ty.prod (.prod (fig8SmCodecDF ℓ Pt).R (compilePureAuxRed M Ad R).σ) (routerStTy ℓ Pt)).denote) =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧ Reach k (v.1.2, v.2)) ?_ ?_
  · rw [LiftReC.liftReC_bind]
    refine GsuppQDom.bind (Qa := fun _ a1 => a1 = (s.1.2, s.2)) ?_ ?_
    · rw [liftReC_ret_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ rfl]
      exact GsuppQDom.ret _ fun ρ hρ => by subst hρ; rw [liftReX_eval]; rfl
    rw [LiftReC.liftReC_bind]
    refine GsuppQDom.bind (Qa := fun _ qa1 => qa1 = (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq), s.2) ∧
        ValFitsW w (aEnc ℓ Pt) (fig8SrcQDFT ℓ Pt) (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))) ?_ ?_
    · erw [liftReC_ret_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ (liftQFree_of_isWireOnly_fs hwAdaptQPair)]
      exact GsuppQDom.ret _ fun ρ1 hρ1 => by
        rcases ρ1 with _ | ⟨a1, ρ0⟩; obtain ⟨hρ0, ha1⟩ := hρ1; simp only [envHd_cons, envTl_cons] at hρ0 ha1
        subst hρ0; subst ha1; erw [liftReX_eval]
        have hρ1Fits : EnvFitsW w (aEnc ℓ Pt) (.cons (t := .prod (.prod IdKey IdKey) (routerStTy ℓ Pt)) (s.1.2, s.2) (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) :=
          ⟨⟨hsAux.symm ▸ hAuxFits, hs2Fits⟩, hsFits, hq2Fits, trivial⟩
        have hEvQ : ∀ qv : (fig8SmCodecDF ℓ Pt).Q.denote,
            (substExpr e1 (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)))).eval (.cons (s.1.2, s.2) (.cons s (.cons qv .nil))) = adaptQDFVal qv := fun qv => by
          rw [substExpr_eval]; dsimp only [Expr.eval, Expr.wkTop1]
          exact (expr_renameM_eval _ (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) _).trans (fig8AdaptQDF_eval_eq C Dh encPt encT lam qv)
        have hQaFits := exprFitsW_val w (aEnc ℓ Pt) _ _ hρ1Fits (exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ hwAdaptQ _)
        erw [hEvQ] at hQaFits; exact ⟨Prod.ext (hEvQ _) rfl, hQaFits⟩
    rw [LiftReC.liftReC_bind]
    refine GsuppQDom.bind (Qa := fun _ sr1 => sr1 = (s.1.1, s.2)) ?_ ?_
    · rw [liftReC_ret_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ rfl]
      exact GsuppQDom.ret _ fun ρ2 hρ2 => by
        rcases ρ2 with _ | ⟨qa1, _ | ⟨a1, ρ0⟩⟩; obtain ⟨⟨hρ0, ha1⟩, hqa1, _⟩ := hρ2
        simp only [envHd_cons, envTl_cons] at hρ0 ha1 hqa1; subst hρ0; subst ha1; subst hqa1; rw [liftReX_eval]; rfl
    rw [LiftReC.liftReC_bind]
    refine GsuppQDom.bind (Qa := fun _ (out : (Ty.prod (mapTy M.fSort (.prod (ckaCodecDF ℓ Pt).R R.σ)) (routerStTy ℓ Pt)).denote) =>
        Reach k ((out.1.2, (idOf .A, idOf .B)), out.2) ∧ SrcOut out.1.1) ?_ ?_
    · erw [substQueryComp_renameM (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        mapSamp qImpl e3 (.snd (.var .zero)) _ (compilePureAuxComp M R.handle), hEnvEq]
      exact hCore.conseq (fun ρ3 hρ3 => by
        rcases ρ3 with _ | ⟨sr1, _ | ⟨qa1, _ | ⟨a1, ρ0⟩⟩⟩
        obtain ⟨⟨⟨hρ0, ha1⟩, hqa1, hqaFits⟩, hsr1⟩ := hρ3
        subst hρ0; subst ha1; subst hqa1; subst hsr1
        exact ⟨⟨⟨hs1Fits, hs2Fits⟩, ⟨hqaFits, hs2Fits⟩, ⟨hsAux.symm ▸ hAuxFits, hs2Fits⟩, hsFits, hq2Fits, trivial⟩, hs, rfl, hsAux⟩)
        (fun _ _ _ h => h)
    erw [liftReC_ret_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ (liftQFree_of_isWireOnly_fs hwAdaptRPair)]
    refine GsuppQDom.ret _ fun ρ4 hρ4 => ?_
    rcases ρ4 with _ | ⟨⟨out, rs4⟩, _ | ⟨sr1, _ | ⟨qa1, _ | ⟨a1, ρ0⟩⟩⟩⟩
    obtain ⟨⟨⟨⟨hρ0, ha1⟩, hqa1, _⟩, hsr1⟩, hReachK, hSrc⟩ := hρ4
    simp only [envHd_cons, envTl_cons] at hρ0 ha1 hqa1 hsr1 hReachK hSrc
    subst hρ0; subst ha1; subst hqa1; subst hsr1
    erw [liftReX_eval]; dsimp only [Expr.eval]; erw [substExpr_eval]
    dsimp only [e4, e3, e2, e1, e0]
    erw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst, evalEnvMap_liftEnvFst]
    have hE0 : ∀ qv : (fig8SmCodecDF ℓ Pt).Q.denote,
        evalEnvMap (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := (compilePureAuxRed M Ad R).σ) (b := (fig8SmCodecDF ℓ Pt).Q) (r := routerStTy ℓ Pt))
          (.cons s (.cons qv .nil)) = .cons s.1 (.cons qv .nil) := fun _ => rfl
    erw [hE0]
    have hev : ∀ qv : (fig8SmCodecDF ℓ Pt).Q.denote,
        (callAdaptR (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)).eval
          (.cons out.1 (.cons out (.cons s.1.1 (.cons (adaptQDFVal qv) (.cons s.1.2 (.cons s.1 (.cons qv .nil))))))) = adaptRDFVal out.1 qv := fun qv =>
      (callAdaptR_eval (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) out.1 out s.1.1 (adaptQDFVal qv) s.1.2 s.1 qv).trans
        (fig8AdaptRDF_eval_eq C Dh encPt encT lam out.1 qv)
    dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
    rw [hev, hsAux]; exact ⟨hOut out.1 hSrc, hReachK⟩
  · rw [liftReC_ret_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ rfl]
    exact GsuppQDom.ret _ fun ρ1 hρ1 => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; erw [liftReX_eval]; exact hρ1.2

private theorem idOuterDFTightExtra_of_compileFsMultiDFAtomic {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (sIdx qep' qR B0 : ℕ) (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    (hGuard : sIdx ≤ (qep' + 2) * B0 + B0 * B0 ∧ qR ≤ B0)
    (hInitTag : compQTagsB csCrHdrTagB R.init = true) (hFinTag : compQTagsB csCrHdrTagB R.finish = true)
    {rSt : (routerStTy ℓ Pt).denote → Prop} (hInitR : rSt (fun _ => (false, none), fun _ => (false, none)))
    (Reach : ℕ → (((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote) → Prop)
    (hFits : ∀ k s, k ≤ q → Reach k s →
      ValFitsW w (aEnc ℓ Pt) (mapTyCKA ℓ Pt R.σ) s.1.1 ∧ s.1.2 = (idOf .A, idOf .B) ∧ ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) s.2)
    {bInit : ℕ}
    (hInit :
      let hw0 := pos_of_ramWordWindow hWin
      let Ans := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      let hfin : GsuppFiniteAll
          (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
            (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)) Ans :=
        fun {_} => fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat) (capMax := outerPrimCap ℓ) hLaw
          (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n) (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
      let qc := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        (Γ := [.unit]) (envInitTop2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt))
        (.snd (.var .zero))
        (fun ρ : Env [.prod .unit (routerStTy ℓ Pt), .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
            .prod (.prod .unit (.prod IdKey IdKey)) (routerStTy ℓ Pt), .unit] =>
          (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ rSt (envHd ρ).2)
        R.init (fun _ (v : (Ty.prod (.prod .unit (mapTyCKA ℓ Pt R.σ)) (routerStTy ℓ Pt)).denote) =>
          Reach q ((v.1.2, (idOf .A, idOf .B)), v.2)) bInit)
    (hStep : ∀ (k : ℕ), k < q → ∀ (tq : (Fig8DFG Pt ℓ).Domain), sessFig8DFQPred ℓ n tq →
      let hw0 := pos_of_ramWordWindow hWin
      let Ans := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
      let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
      ∃ SrcOut : (fig8SrcRDFT ℓ Pt).denote → Prop,
        (∀ r₂, SrcOut r₂ → ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤ sessFig8DFAnsCap ℓ q n tq) ∧
        SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 (Γ := [R.σ, (ckaCodecDF ℓ Pt).Q])
          (envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTyCKA ℓ Pt R.σ) (b := fig8SrcQDFT ℓ Pt)
            (d := .prod IdKey IdKey) (x := (compilePureAuxRed M Ad R).σ) (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))
          (.snd (.var .zero))
          (fun (ρ : Env [.prod (mapTyCKA ℓ Pt R.σ) (routerStTy ℓ Pt), .prod (fig8SrcQDFT ℓ Pt) (routerStTy ℓ Pt),
              .prod (.prod IdKey IdKey) (routerStTy ℓ Pt), .prod (compilePureAuxRed M Ad R).σ (routerStTy ℓ Pt), (fig8SmCodecDF ℓ Pt).Q]) =>
            EnvFitsW w (aEnc ℓ Pt) ρ ∧ Reach (k + 1) (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
            (envHd (envTl ρ)).1 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧ (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
          R.handle (fun _ v => Reach k ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1)) :
    IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la sIdx qep' qR B0 R) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hP : ℓ < 10 ^ 6 ∧ sIdx ≤ (qep' + 2) * B0 + B0 * B0 ∧ qR ≤ B0 := ⟨hℓ, hGuard.1, hGuard.2⟩
  dsimp only [compileFsMultiDFAtomic]; rw [ite_eq_left hP]
  let Ans := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
  have hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat) :=
    fun {_} => fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n) (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
  let qc := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  have hInitSOK := substOK_compilePureAuxDFRed_init (hw0 := hw0) (hw64 := hWin.1) (hw192 := hWin.2)
    stage la sIdx qep' qR B0 R (exprWork_fig8SplitIn_le hWin.1 hWin.2 hfin qc idOf) hInitR hInit
  have hHandle := idOuterDF_handleG_aux hWin hℓ hW C K idOf Dh encPt encT decT lam
    M.opMacro M.sampMacro M.queryMacro (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR) R Reach hFits hStep
  have hMapSampTag : ∀ s {Δ} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s)),
      compQTagsB csCrFsTagB (Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) = true := fun _ {_} _ => rfl
  have hQImplTag : ∀ g, csCrHdrTagB g = true → compQTagsB csCrFsTagB (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR g) = true :=
    fun g hg => compQTagsB_routerQueryMacro_csCr C Dh encPt encT idOf lam stage la sIdx qR g hg
  refine ⟨Reach, ?_, fun k tq s hk htq hs => (hHandle k tq s hk htq hs _ rfl).2, ?_,
    fun k tq s hk htq hs => (hHandle k tq s hk htq hs _ rfl).1, ?_⟩
  · have ⟨_, hFull⟩ : ∃ B, SessOK (I := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        w (aEnc ℓ Pt) (fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
        (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W (fun _ => True)
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (Comp.bind (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
            (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
            (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
            envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam) (compilePureAuxRed M Ad R).init)
            (.ret (.pair (.fst (.fst .v0)) (.pair (.snd (.fst .v0)) (.snd .v0))))))
        (fun _ (u : (Ty.prod .unit (.prod (compilePureAuxRed M Ad R).σ (routerStTy ℓ Pt))).denote) => Reach q u.2) B := by
      refine ⟨_, SessOK.liftRe_bind (Bk := 0) hInitSOK ?_⟩
      exact SessOK.liftRe_ret _ rfl
        (fun _ _ _ => by simp only [exprFitsW, Expr.v0]; exact ⟨trivial, trivial, trivial⟩)
        (by rintro (_ | ⟨⟨⟨_, _⟩, _⟩, _⟩) hp _; simp only [Expr.v0, Expr.eval, Env.get_cons_zero, envHd_cons] at *; exact hp.2)
        (fun _ _ _ => by simp [exprWork, Expr.v0])
    intro v hv
    rw [show (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        (compilePureAuxRed M Ad R)).init =
      Comp.bind (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam) (compilePureAuxRed M Ad R).init)
        (.ret (.pair (.fst (.fst .v0)) (.pair (.snd (.fst .v0)) (.snd .v0)))) from rfl] at hv
    exact hFull.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv
  · apply wireQDom_liftReC_of_csCrFsTagB
    dsimp only [substQueryRed, compQTagsB]
    erw [compQTagsB_substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      csCrHdrTagB csCrFsTagB hMapSampTag hQImplTag envId1 _ (compilePureAuxRed M Ad R).init
      (by dsimp only [compilePureAuxRed, Comp.wkTop2, compQTagsB]
          rw [compQTagsB_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) csCrHdrTagB,
            compQTagsB_compilePureAuxComp M csCrHdrTagB csCrHdrTagB (fun s => by cases s <;> rfl) (fun g hg => by cases g <;> exact hg) R.init hInitTag]; rfl)]
    rfl
  · intro _ s b _ _
    apply wireQDom_liftReC_of_csCrFsTagB
    dsimp only [substQueryRed, compQTagsB]
    erw [compQTagsB_substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      csCrHdrTagB csCrFsTagB hMapSampTag hQImplTag envFst2 (.snd (.var .zero)) (compilePureAuxRed M Ad R).finish
      (by dsimp only [compilePureAuxRed, Comp.wkTop3, compQTagsB]
          rw [compQTagsB_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) csCrHdrTagB,
            compQTagsB_compilePureAuxComp M csCrHdrTagB csCrHdrTagB (fun s => by cases s <;> rfl) (fun g hg => by cases g <;> exact hg) R.finish hFinTag]; rfl)]
    rfl

private def shiftedTightSrcOut (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt]
    (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote) : Prop :=
  match tq with
  | .inl (.inl (.inl (.inl (.inl _)))) => ∃ r1, r₂ = .inl (.inl (.inl (.inl (.inl r1)))) ∧ Fig8DFTightOut w n q (.inl r1)
  | .inl (.inl (.inl (.inl (.inr _)))) => ∃ r1, r₂ = .inl (.inl (.inl (.inl (.inr r1)))) ∧ Fig8DFTightOut w n q (.inl r1)
  | .inl (.inl (.inl (.inr _))) => ∃ r1, r₂ = .inl (.inl (.inl (.inr r1))) ∧ Fig8DFTightOut w n q (.inr (.inl r1))
  | .inl (.inl (.inr _)) => ∃ r1, r₂ = .inl (.inl (.inr r1)) ∧ Fig8DFTightOut w n q (.inr (.inl r1))
  | .inl (.inr _) => ∃ r1, r₂ = .inl (.inr r1) ∧ Fig8DFTightOut w n q (.inr (.inr r1))
  | .inr _ => ∃ r1, r₂ = .inr r1 ∧ Fig8DFTightOut w n q (.inr (.inl r1))

private theorem shiftedTightSrcOut_spec {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote) (hr : shiftedTightSrcOut ℓ w n q Pt tq r₂) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤ sessFig8DFAnsCap ℓ q n tq := by
  rcases tq with (((((_ | _) | _) | _) | _) | _) <;> rcases hr with ⟨r1, rfl, hOut⟩ <;>
    exact fig8DFTightOut_adaptRDF (q := q) (n := n) _ _
      (fun _ _ ht hc => by first | (cases hc; exact hOut) | cases ht)
      (fun _ _ ht hc => by first | (cases hc; exact hOut) | cases ht)
      (fun _ _ ht hc => by first | (cases hc; exact hOut) | cases ht)
      (fun _ _ ht hc => by first | (cases hc; exact hOut) | cases ht)
      (fun _ _ ht hc => by first | (cases hc; exact hOut) | cases ht)
      (fun _ _ ht hc => by first | (cases hc; exact hOut) | cases ht)

/-! ## §3. `#56` (`implECDFShiftedPaperGen`) Unified Tight 6-Arm Dispatch & `IdOuterDFTightExtra` -/

private theorem csCrHdrTagB_startSend_multi {ℓ L B0 : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} (mo : Mode) {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mHsTyAt ℓ Pt))
    (ctxX : Expr _ Γ' (cGsTy (mVpTyAt ℓ Pt))) (pX : Expr _ Γ' .bool) (tX : Expr _ Γ' .nat)
    (γX : Expr _ Γ' (.base .γ)) (σX : Expr _ Γ' (.base .sig)) (cX : Expr _ Γ' (.opt (.base .ccoins))) :
    compQTagsB (I := fsMultiHdrIface ℓ Pt) csCrHdrTagB (fsMultiStartSendC L mo hX ctxX pX tX γX σX cX) = true := by
  rcases mo with ⟨_ | _, _ | _, _⟩ <;> rfl

private theorem csCrHdrTagB_startRecv_multi {ℓ L B0 : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} (mo : Mode) (gMain : Bool) {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mHsTyAt ℓ Pt))
    (ctxX : Expr _ Γ' (cGsTy (mVpTyAt ℓ Pt))) (pX : Expr _ Γ' .bool) (tX : Expr _ Γ' .nat)
    (γX : Expr _ Γ' (.base .γ)) (σX : Expr _ Γ' (.base .sig)) (pkX : Expr _ Γ' (.base .t)) :
    compQTagsB (I := fsMultiHdrIface ℓ Pt) csCrHdrTagB (fsMultiStartRecvC L mo gMain hX ctxX pX tX γX σX pkX) = true := by
  cases gMain <;> rcases mo with ⟨_ | _, _ | _, _⟩ <;> rfl

private theorem csCrHdrTagB_init_multi {ℓ L B0 Δcka qep' maxSkip l tStar : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} (authH la : Bool) :
    compQTagsB csCrHdrTagB (redFSAuthDFShiftedPaperMultiGenProg L B0 Δcka qep' maxSkip l tStar authH la :
      FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).init = true := by
  cases authH <;> rfl

set_option maxHeartbeats 800000 in
private theorem implECDFShiftedPaperGen_tight_gsuppQDom
    {ℓ w n q qR sIdx qep_c Δcka l tStar k : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) (stage authH la : Bool)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hqR : qR ≤ 2 * q + 2) (hsIdx : sIdx < q) (hk : k < q)
    (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (env0 : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hw0Env : ∀ ⦃u⦄ v, isWireOnly (env0 (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (tq : (Fig8DFG Pt ℓ).Domain) (htq : sessFig8DFQPred ℓ n tq)
    (hAux : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) = (idOf .A, idOf .B))
    (hQEq : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (.succ .zero) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
    (hQ0Fits : ∀ ρ, P ρ → ValFitsW w (aEnc ℓ Pt) (fig8SrcQDFT ℓ Pt) (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq)))
    (hReachPre : ∀ ρ, P ρ → FsShiftedReach ℓ w n q maxForwardJumps Pt idOf (k + 1) ((envHd (evalEnvMap env0 ρ), (idOf .A, idOf .B)), rExpr.eval ρ)) :
    let hw0 := pos_of_ge64 hw64
    let B0 := (q + 1) * (maxForwardJumps + 1)
    SubstGsuppQDom (n := n) hw0
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      stage la sIdx (qep_c + 1) qR B0 (Γ := [mEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) env0 rExpr P
      (redFSAuthDFShiftedPaperMultiGenProg (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l tStar authH la : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
      (fun _ v => FsShiftedReach ℓ w n q maxForwardJumps Pt idOf k ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ shiftedTightSrcOut ℓ w n q Pt tq v.1.1) := by
  intro hw0 B0
  let m := q - (k + 1)
  have hm : m < q := by omega
  have hmk : q - k = m + 1 := by omega
  have hmf : maxForwardJumps = 25000 := rfl
  have h60 : (2 : ℕ) ^ 60 = 1152921504606846976 := by norm_num
  have hWin : RAMWordWindow w := ⟨hw64, hw192⟩
  have hQin : outerDFQinOf Pt ℓ w n tq := sessFig8DFQPred_to_outerDFQinOf hWin htq
  have hB0Fit : Fits w (B0 + maxForwardJumps) := fits_of_lt64 hw64 (by dsimp only [B0]; rw [hmf]; nlinarith)
  have hOps := fsMultiOpCerts_concrete hw64 hw192 hSlot hPt hfin idOf hB0Fit
  have hc := routerQueryCert_concrete idOf stage la hw64 hw192 hq32 hqR hsIdx hSlot hPt hfin
  have hAns := fsChalAnsOK_opCap (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
  obtain ⟨_, hBIn72⟩ := fsMultiRouterBudget_of_slotHeadroom hw64 hq32 hqR hsIdx hSlot
  have hInFit : Fits w (fsAuthCapIn ℓ n) := fits_mono (Nat.le_add_right _ 72) hBIn72.fits_cap
  have hHk := hooksFSMultiC_substSOK (qep' := qep_c + 1) (Δcka := Δcka) (l := l) (tStar := tStar) (m := m) idOf stage authH la hw64 hw192 hℓ hq32 hqR hsIdx hm hΔ (by omega) (by omega) hSlot hPt hfin
  have h2Fit : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hLFit : Fits w (q + 1) := fits_of_lt64 hw64 (by omega)
  have hL1Fit : Fits w (q + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hlFit : Fits w l := fits_of_lt64 hw64 (by omega)
  have hsIdxFit : Fits w sIdx := fits_of_lt64 hw64 (by omega)
  have htStarFit : Fits w tStar := fits_of_lt64 hw64 (by omega)
  have hQepFit : Fits w (qep_c + 1) := fits_of_lt64 hw64 (by omega)
  have hQep1Fit : Fits w (qep_c + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpFit : Fits w (2 * q + 8) := fits_of_lt64 hw64 (by omega)
  have hEp1Fit : Fits w (2 * q + 8 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpDFit : Fits w (2 * q + 8 + (2 + Δcka)) := fits_of_lt64 hw64 (by omega)
  have hEpD2Fit : Fits w (2 * q + 8 + (2 + Δcka) + 2) := fits_of_lt64 hw64 (by omega)
  have hIdx1Fit : Fits w (m + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hU1Fit : Fits w (2 * m + 1) := fits_of_lt64 hw64 (by omega)
  have hU2Fit : Fits w (2 * m + 2) := fits_of_lt64 hw64 (by omega)
  have hSkipFit : Fits w (2 ^ 60 + maxForwardJumps + 1) := fits_of_lt64 hw64 (by rw [hmf]; norm_num)
  let pol : Policy := (⟨true, some (l - 1), tStar⟩ : Mode).policy
  have hPolStar : Fits w pol.tStar := fits_of_lt64 hw64 (by dsimp only [pol, Mode.policy]; omega)
  have hPolTL : ∀ x, pol.tL = some x → Fits w x := by
    intro x hx; dsimp only [pol, Mode.policy] at hx; injection hx with h; subst h; exact fits_of_lt64 hw64 (by omega)
  let cfg := modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) ⟨true, some (l - 1), tStar⟩
  have hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat), noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true :=
    fun _ he => by simp [cfg, modeCfgEC, noOpExpr, he]
  have hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (cfg.injectFullE e)) ρM := fun _ _ he => ⟨he, htStarFit⟩
  have hSsTag : ∀ {Γ'} (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mHsTyAt ℓ Pt)) ctxX pX tX γX σX cX,
      compQTagsB csCrHdrTagB ((hooksFSMultiC (q + 1) B0 Δcka ⟨authH, some (l - 1), tStar⟩ false la).startSend hX ctxX pX tX γX σX cX) = true :=
    fun hX ctxX pX tX γX σX cX => csCrHdrTagB_startSend_multi _ hX ctxX pX tX γX σX cX
  have hSrTag : ∀ {Γ'} (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mHsTyAt ℓ Pt)) ctxX pX tX γX σX pkX,
      compQTagsB csCrHdrTagB ((hooksFSMultiC (q + 1) B0 Δcka ⟨authH, some (l - 1), tStar⟩ false la).startRecv hX ctxX pX tX γX σX pkX) = true :=
    fun hX ctxX pX tX γX σX pkX => csCrHdrTagB_startRecv_multi _ false hX ctxX pX tX γX σX pkX
  let q0Val : (mapTy (fSortCKA ℓ Pt) (ckaQTyAt ℓ Pt)).denote := adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq)
  dsimp only [redFSAuthDFShiftedPaperMultiGenProg, implECDFShiftedPaperGen, implECShiftedPaperGen]
  refine SubstGsuppQDom.bind
    (Qa := fun ρ tup => (tup.1 = (envHd (evalEnvMap env0 ρ), q0Val) ∧ tup.2 = rExpr.eval ρ) ∧
      ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (mEsTyAt ℓ Pt) (ckaQTyAt ℓ Pt))) (routerStTy ℓ Pt)) tup)
    (SubstGsuppQDom.ret_noOp hw0Env hrWire _ rfl (fun ρ hp => by
      obtain ⟨hEsFit, _, hRFit, _, _⟩ := hReachPre ρ hp
      dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.eval]; rw [hQEq ρ hp]
      simp only [env_get_zero]; exact ⟨⟨rfl, trivial⟩, ⟨hEsFit, hQ0Fits ρ hp⟩, hRFit⟩)) ?_
  have hw1 := isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod (mEsTyAt ℓ Pt) (ckaQTyAt ℓ Pt))) (rStTy := routerStTy ℓ Pt) hw0Env
  refine caseSum_envFits_val hw1 (.snd .v0) rfl (by rintro (_ | ⟨_, _⟩) hp1; exact ⟨hp1.2.2, hEnv _ hp1.1⟩) q0Val
    (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]; exact congrArg Prod.snd hp1.2.1.1)
    (fun ρ1 hp1 => hQ0Fits _ hp1.1) (fun qBase hqBase => ?_) (fun dfArg hdfArg => ?_)
  · -- Arms 0..4 (`inl qBase`)
    refine SubstGsuppQDom.bind
      (a := .prod (.sum (.sum (.sum (.sum (.opt (ckaHdrCtTyAt ℓ Pt)) (.opt (ckaHdrCtTyAt ℓ Pt))) (.opt (ckaRrTyAt ℓ Pt))) (.opt (ckaRrTyAt ℓ Pt))) (.opt (ckaPsTyAt ℓ Pt))) (mEsTyAt ℓ Pt))
      (Qa := fun _ yr => FsShiftedReach ℓ w n q maxForwardJumps Pt idOf k ((yr.1.2, (idOf .A, idOf .B)), yr.2) ∧
        shiftedTightSrcOut ℓ w n q Pt tq (.inl yr.1.1)) ?_
      (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 hw1)) rfl _ rfl (fun ρ3 hp3 => by
        rcases ρ3 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]; exact hp3.2))
    refine SubstGsuppQDom.bind
      (Qa := fun (ρ2 : Env (_ :: .prod (mapTy (fSortCKA ℓ Pt) (.prod (mEsTyAt ℓ Pt) (ckaQTyAt ℓ Pt))) (routerStTy ℓ Pt) :: Δ)) tup1 =>
        (tup1.1 = ((envHd (envTl ρ2)).1.1, envHd ρ2) ∧ tup1.2 = (envHd (envTl ρ2)).2) ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (mEsTyAt ℓ Pt) _)) (routerStTy ℓ Pt)) tup1) ?_ ?_
    · exact SubstGsuppQDom.ret_noOp (isWireOnly_liftEnv1 hw1) rfl (.pair (.fst .v1) .v0) rfl (fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨qb, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
        exact ⟨⟨rfl, rfl⟩, ⟨hp2.1.2.2.1.1, hp2.2.1.1⟩, hp2.1.2.2.2⟩)
    let qBaseT := CryptoGames.CKA.ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
      (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    have hw2p := isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod (mEsTyAt ℓ Pt) qBaseT)) (rStTy := routerStTy ℓ Pt)
      (isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) qBaseT) hw1)
    refine caseSum5_envFits_val hw2p (.snd .v0) rfl (by rintro (_ | ⟨_, _⟩) hp3; exact ⟨hp3.2.2, hp3.1.2.1⟩) qBase
      (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; rw [evalEnvMap_liftEnvFst]; exact (congrArg Prod.snd hp3.2.1.1).trans hp3.1.2.2)
      (fun ρ3 hp3 => by have hf : ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (ckaQTyAt ℓ Pt)) q0Val := hQ0Fits _ hp3.1.1.1; rw [hqBase] at hf; exact hf)
      (fun arg harg => ?_) (fun arg harg => ?_) (fun arg harg => ?_) (fun arg harg => ?_) (fun arg harg => ?_)
    · -- Arm 0 (`transmit`)
      have hQ0 : q0Val = .inl (.inl (.inl (.inl (.inl arg)))) := hqBase.trans (congrArg Sum.inl harg)
      dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at hQ0
      rcases tq with (((((⟨p, ⟨pub, msg⟩, rOpt⟩ | _) | _) | _) | _) | _) <;> cases hQ0
      refine SubstGsuppQDom.bind
        (a := .prod (.opt (ckaHdrCtTyAt ℓ Pt)) (mEsTyAt ℓ Pt))
        (Qa := fun _ yr => (FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1 + 1) (2 ^ 60) (2 * m + 2) (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps)) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaHdrCtTyAt ℓ Pt)) (mEsTyAt ℓ Pt))) (routerStTy ℓ Pt)) yr) ∧ Fig8DFTightOut w n q (.inl yr.1.1))
        (transmitEC_tight_gsuppQDom hOps hHk hSsTag (fsMultiFsSendC_qDom (laAux := la) (Δcka := Δcka) hPt)
          pol hℓ hPt h2Fit hLFit hQepFit hEp1Fit hEpDFit hIdx1Fit hU2Fit hPolStar hPolTL (by omega) (by rw [h60]; omega) (by rw [h60]; omega)
          _ _ (.fst .v4) .v0 (fun _ h => h.2.1) (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw2p)))) rfl rfl rfl
          (fun ρ6 hp6 => (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp6.1.1.1.1))))))))
          (fun ρ6 hp6 => by
            rcases ρ6 with _ | ⟨x, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup1, r1⟩, _ | ⟨_, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩⟩⟩⟩⟩⟩
            have hReach := hReachPre ρ0 hp6.1.1.1.1
            have hrEq : r1 = rExpr.eval ρ0 := hp6.1.2.1.2.trans hp6.1.1.1.2.1.2
            have hesEq : tup1.1 = envHd (evalEnvMap env0 ρ0) := (congrArg Prod.fst hp6.1.2.1.1).trans (congrArg Prod.fst hp6.1.1.1.2.1.1)
            have hx : x = _ := hp6.2.2; subst hx
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
            exact ⟨trivial, trivial, by simp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]; exact hReach.2.2.2.2,
              by simp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq]; exact hReach.2.2.2.1,
              sessFig8DFQPred_tr_msgOK htq⟩))
        (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw2p))))) rfl _ rfl (fun ρ7 hp7 => by
          rcases ρ7 with _ | ⟨⟨⟨r1, _⟩, _⟩, _⟩; obtain ⟨⟨hStep, hGs, hVf⟩, hT⟩ := hp7.2; rw [evalEnvMap_liftEnvFst]
          dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, FsShiftedReach]; rw [hmk]
          exact ⟨⟨hVf.1.2, rfl, hVf.2, hGs.mono le_rfl le_rfl le_rfl le_rfl (fun _ h => h), fsShiftedStepInv_mono_tbl (by omega) hStep⟩, ⟨r1, rfl, hT⟩⟩))
    · -- Arm 1 (`chall`)
      have hQ0 : q0Val = .inl (.inl (.inl (.inl (.inr arg)))) := hqBase.trans (congrArg Sum.inl harg)
      dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at hQ0
      rcases tq with (((((_ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, rOpt⟩) | _) | _) | _) | _) <;> cases hQ0
      refine SubstGsuppQDom.bind
        (a := .prod (.opt (ckaHdrCtTyAt ℓ Pt)) (mEsTyAt ℓ Pt))
        (Qa := fun _ yr => (FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 1) m (2 * m) yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m) (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps)) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaHdrCtTyAt ℓ Pt)) (mEsTyAt ℓ Pt))) (routerStTy ℓ Pt)) yr) ∧ Fig8DFTightOut w n q (.inl yr.1.1))
        (challEC_noChall_tight_gsuppQDom (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W)
          (hooksFSMultiC (q + 1) B0 Δcka ⟨authH, some (l - 1), tStar⟩ false la) cfg pol (fun _ => rfl) h2Fit hQepFit hEp1Fit hEpDFit hU1Fit (by omega)
          _ _ _ _ (fun _ h => h.2.1) (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw2p)))) rfl rfl rfl
          (fun ρ6 hp6 => by
            rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup1, r1⟩, _ | ⟨_, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩⟩⟩⟩⟩⟩
            have hReach := hReachPre ρ0 hp6.1.1.1.1
            have hrEq : r1 = rExpr.eval ρ0 := hp6.1.2.1.2.trans hp6.1.1.1.2.1.2
            have hesEq : tup1.1 = envHd (evalEnvMap env0 ρ0) := (congrArg Prod.fst hp6.1.2.1.1).trans (congrArg Prod.fst hp6.1.1.1.2.1.1)
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
            exact ⟨trivial, trivial, by simp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]; exact hReach.2.2.2.2,
              by simp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq]; exact hReach.2.2.2.1⟩))
        (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw2p))))) rfl _ rfl (fun ρ7 hp7 => by
          rcases ρ7 with _ | ⟨⟨⟨r1, _⟩, _⟩, _⟩; obtain ⟨⟨hStep, hGs, hVf⟩, hT⟩ := hp7.2; rw [evalEnvMap_liftEnvFst]
          dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, FsShiftedReach]; rw [hmk]
          exact ⟨⟨hVf.1.2, rfl, hVf.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h.mono (Nat.le_succ _) (Nat.le_succ _) (by rw [hmf]; nlinarith)),
            fsShiftedStepInv_mono_tbl (by omega) (hHk.hr12 _ _ (hHk.hr01 _ _ hStep))⟩, ⟨r1, rfl, hT⟩⟩))
    · -- Arm 2 (`deliver`)
      have hQ0 : q0Val = .inl (.inl (.inl (.inr arg))) := hqBase.trans (congrArg Sum.inl harg)
      dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at hQ0
      rcases tq with (((((_ | _) | ⟨p, c⟩) | _) | _) | _) <;> cases hQ0
      have hUnp := outerDFQin_dl_unpack hInFit hPt p c hQin
      have hWireC := sessFig8DFQPred_dl_ct htq
      refine SubstGsuppQDom.bind
        (a := .prod (.opt (ckaRrTyAt ℓ Pt)) (mEsTyAt ℓ Pt))
        (Qa := fun _ yr => (FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m) (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps)) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaRrTyAt ℓ Pt)) (mEsTyAt ℓ Pt))) (routerStTy ℓ Pt)) yr) ∧ Fig8DFTightOut w n q (.inr (.inl yr.1.1)))
        (deliverEC_tight_gsuppQDom hw64 hℓ hPt hOps cfg hHk hSrTag (fsMultiFsRecvC_qDom (laAux := la) (L := q + 1) (B0 := B0) (Δcka := Δcka))
          h2Fit hL1Fit hEpFit hSkipFit _ _ _ _ (fun _ h => h.2.1) (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw2p))) rfl rfl rfl
          (fun ρ5 hp5 => (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp5.1.1.1.1)))))))
          (fun ρ5 hp5 => by
            rcases ρ5 with _ | ⟨x, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup1, r1⟩, _ | ⟨_, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩⟩⟩⟩⟩
            have hReach := hReachPre ρ0 hp5.1.1.1.1
            have hrEq : r1 = rExpr.eval ρ0 := hp5.1.2.1.2.trans hp5.1.1.1.2.1.2
            have hesEq : tup1.1 = envHd (evalEnvMap env0 ρ0) := (congrArg Prod.fst hp5.1.2.1.1).trans (congrArg Prod.fst hp5.1.1.1.2.1.1)
            have hx : x = _ := hp5.2.2; subst hx
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
            exact ⟨trivial, trivial, by simp only [compilePureAuxExpr, mapVarAux, Expr.v3, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]; exact hReach.2.2.2.2,
              by simp only [compilePureAuxExpr, mapVarAux, Expr.v3, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq]; exact hReach.2.2.2.1,
              hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2, by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, ReductionDsl.fig8CtV]; exact hWireC.2.2⟩))
        (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw2p)))) rfl _ rfl (fun ρ6 hp6 => by
          rcases ρ6 with _ | ⟨⟨⟨r1, _⟩, _⟩, _⟩; obtain ⟨⟨hStep, hGs, hVf⟩, hT⟩ := hp6.2; rw [evalEnvMap_liftEnvFst]
          dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, FsShiftedReach]; rw [hmk]
          exact ⟨⟨hVf.1.2, rfl, hVf.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h), fsShiftedStepInv_mono_tbl (by omega) hStep⟩, ⟨r1, rfl, hT⟩⟩))
    · -- Arm 3 (`inject`)
      have hQ0 : q0Val = .inl (.inl (.inr arg)) := hqBase.trans (congrArg Sum.inl harg)
      dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at hQ0
      rcases tq with (((((_ | _) | _) | ⟨p, c⟩) | _) | _) <;> cases hQ0
      have hUnp := outerDFQin_ij_unpack hInFit hPt p c hQin
      have hWireC := sessFig8DFQPred_ij_ct htq
      refine SubstGsuppQDom.bind
        (a := .prod (.opt (ckaRrTyAt ℓ Pt)) (mEsTyAt ℓ Pt))
        (Qa := fun _ yr => (FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m) (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps)) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaRrTyAt ℓ Pt)) (mEsTyAt ℓ Pt))) (routerStTy ℓ Pt)) yr) ∧ Fig8DFTightOut w n q (.inr (.inl yr.1.1)))
        (injectECGen_tight_gsuppQDom (!authH) hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk hSrTag (fsMultiFsRecvC_qDom (laAux := la) (L := q + 1) (B0 := B0) (Δcka := Δcka))
          h2Fit hL1Fit hQep1Fit hEpD2Fit htStarFit _ _ _ _ (fun _ h => h.2.1) (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw2p)) rfl rfl rfl
          (fun ρ4 hp4 => (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp4.1.1.1.1))))))
          (fun ρ4 hp4 => by
            rcases ρ4 with _ | ⟨x, _ | ⟨_, _ | ⟨⟨tup1, r1⟩, _ | ⟨_, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩⟩⟩⟩
            have hReach := hReachPre ρ0 hp4.1.1.1.1
            have hrEq : r1 = rExpr.eval ρ0 := hp4.1.2.1.2.trans hp4.1.1.1.2.1.2
            have hesEq : tup1.1 = envHd (evalEnvMap env0 ρ0) := (congrArg Prod.fst hp4.1.2.1.1).trans (congrArg Prod.fst hp4.1.1.1.2.1.1)
            have hx : x = _ := hp4.2.2; subst hx
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
            exact ⟨trivial, trivial, by simp only [compilePureAuxExpr, mapVarAux, Expr.v2, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]; exact hReach.2.2.2.2,
              by simp only [compilePureAuxExpr, mapVarAux, Expr.v2, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq]; exact hReach.2.2.2.1,
              hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2, by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, ReductionDsl.fig8CtV]; exact hWireC.2.2⟩))
        (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw2p))) rfl _ rfl (fun ρ5 hp5 => by
          rcases ρ5 with _ | ⟨⟨⟨r1, _⟩, _⟩, _⟩; obtain ⟨⟨hStep, hGs, hVf⟩, hT⟩ := hp5.2; rw [evalEnvMap_liftEnvFst]
          dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, FsShiftedReach]; rw [hmk]
          exact ⟨⟨hVf.1.2, rfl, hVf.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h), fsShiftedStepInv_mono_tbl (by omega) hStep⟩, ⟨r1, rfl, hT⟩⟩))
    · -- Arm 4 (`corrupt`)
      have hQ0 : q0Val = .inl (.inr arg) := hqBase.trans (congrArg Sum.inl harg)
      dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at hQ0
      rcases tq with (((((_ | _) | _) | _) | p) | _) <;> cases hQ0
      refine SubstGsuppQDom.bind
        (a := .prod (.opt (ckaPsTyAt ℓ Pt)) (mEsTyAt ℓ Pt))
        (Qa := fun _ yr => (FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m + 1) (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps)) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
          ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaPsTyAt ℓ Pt)) (mEsTyAt ℓ Pt))) (routerStTy ℓ Pt)) yr) ∧ Fig8DFTightOut w n q (.inr (.inr yr.1.1)))
        (corrECShiftedPaper_tight_gsuppQDom (tblCap := 2 * m + 1) (cntPre := m) (cntPost := m + 1) (u0 := 2 * m)
          hc hAns hHk pol hw192 hPt hLFit hlFit hsIdxFit hEp1Fit hU1Fit hPolStar hPolTL
          (by omega) (by omega) (by rw [h60]; omega) (by rw [h60]; omega) (by rw [hmf]; nlinarith) (by omega)
          _ _ _ _ (fun _ h => h.2.1) (isWireOnly_liftEnv1 hw2p) rfl rfl rfl
          (fun ρ3 hp3 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1.1)))))
          (fun ρ3 hp3 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨⟨tup1, r1⟩, _ | ⟨_, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩⟩⟩
            have hReach := hReachPre ρ0 hp3.1.1.1.1
            have hrEq : r1 = rExpr.eval ρ0 := hp3.1.2.1.2.trans hp3.1.1.1.2.1.2
            have hesEq : tup1.1 = envHd (evalEnvMap env0 ρ0) := (congrArg Prod.fst hp3.1.2.1.1).trans (congrArg Prod.fst hp3.1.1.1.2.1.1)
            simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
            exact ⟨trivial, trivial, by simp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]; exact hReach.2.2.2.2,
              by simp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq]; exact hReach.2.2.2.1⟩))
        (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 hw2p)) rfl _ rfl (fun ρ4 hp4 => by
          rcases ρ4 with _ | ⟨⟨⟨r1, _⟩, _⟩, _⟩; obtain ⟨⟨hStep, hGs, hVf⟩, hT⟩ := hp4.2; rw [evalEnvMap_liftEnvFst]
          dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, FsShiftedReach]; rw [hmk]
          exact ⟨⟨hVf.1.2, rfl, hVf.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h), fsShiftedStepInv_mono_tbl (by omega) hStep⟩, ⟨r1, rfl, hT⟩⟩))
  · -- Arm 5 (`deliverForge`)
    dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at hdfArg
    rcases tq with (((((_ | _) | _) | _) | _) | ⟨p, c0, c1⟩) <;> cases hdfArg
    have hUnp := outerDFQin_df_unpack hInFit hPt p c0 c1 hQin
    have hWireDF := sessFig8DFQPred_df_cts htq
    refine SubstGsuppQDom.bind
      (a := .prod (.opt (ckaRrTyAt ℓ Pt)) (mEsTyAt ℓ Pt))
      (Qa := fun _ yr => (FsShiftedStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m) (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps)) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (.prod (.opt (ckaRrTyAt ℓ Pt)) (mEsTyAt ℓ Pt))) (routerStTy ℓ Pt)) yr) ∧ Fig8DFTightOut w n q (.inr (.inl yr.1.1)))
      (deliverForgeECGen_tight_gsuppQDom (!authH) hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk hSrTag (fsMultiFsRecvC_qDom (laAux := la) (L := q + 1) (B0 := B0) (Δcka := Δcka))
        h2Fit hL1Fit hQep1Fit hEpD2Fit htStarFit _ _ _ _ (fun _ h => h.2.1) (isWireOnly_liftEnv1 hw1) rfl rfl rfl
        (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)))
        (fun ρ2 hp2 => by
          rcases ρ2 with _ | ⟨x, _ | ⟨⟨tup0, r0⟩, ρ0⟩⟩
          have hReach := hReachPre ρ0 hp2.1.1
          have hrEq : r0 = rExpr.eval ρ0 := hp2.1.2.1.2
          have hesEq : tup0.1 = envHd (evalEnvMap env0 ρ0) := congrArg Prod.fst hp2.1.2.1.1
          have hx : x = _ := hp2.2.2; subst hx
          simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
          exact ⟨trivial, trivial, by simp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq, hrEq]; exact hReach.2.2.2.2,
            by simp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval, env_get_succ, env_get_zero, envTl_cons, envHd_cons, hesEq]; exact hReach.2.2.2.1,
            hUnp.1.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2.1, hUnp.2.2.2.2,
            by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, ReductionDsl.fig8CtV]; exact hWireDF.2.2.2⟩))
      (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 hw1)) rfl _ rfl (fun ρ3 hp3 => by
        rcases ρ3 with _ | ⟨⟨⟨r1, _⟩, _⟩, _⟩; obtain ⟨⟨hStep, hGs, hVf⟩, hT⟩ := hp3.2; rw [evalEnvMap_liftEnvFst]
        dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, FsShiftedReach]; rw [hmk]
        exact ⟨⟨hVf.1.2, rfl, hVf.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h), fsShiftedStepInv_mono_tbl (by omega) hStep⟩, ⟨r1, rfl, hT⟩⟩))

private theorem shiftedMultiGen_idOuterDFTightExtra {ℓ w n qep q qep_c Δcka l tStar j : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage authH la : Bool) (hj : j < q) (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6) :
    IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j (qep_c + 1) (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
        (redFSAuthDFShiftedPaperMultiGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) Δcka (qep_c + 1) maxForwardJumps l tStar authH la)) := by
  have hw0 := pos_of_ramWordWindow hWin; have hw64 := hWin.1; have hw192 := hWin.2
  have hmf : maxForwardJumps = 25000 := rfl
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  let B0 := (q + 1) * (maxForwardJumps + 1); let qR := min (2 * q) (q + 2)
  have hqR : qR ≤ 2 * q + 2 := (Nat.min_le_right _ _).trans (by omega)
  have hGuard : j ≤ (qep_c + 1 + 2) * B0 + B0 * B0 ∧ qR ≤ B0 :=
    ⟨by have hjB : j ≤ B0 := by dsimp only [B0]; rw [hmf]; nlinarith
        nlinarith,
     by dsimp only [qR, B0]; rw [hmf]; omega⟩
  have hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat) :=
    fun {_} => fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n) (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
  have hB0Fit : Fits w (B0 + maxForwardJumps) := fits_of_lt64 hw64 (by dsimp only [B0]; rw [hmf]; nlinarith)
  have hOps := fsMultiOpCerts_concrete hw64 hw192 hSlot hPt hfin idOf hB0Fit
  let hBnd := primQueryBnd_fs_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capNat := fsCapNat) hw0 hw64 hw192 (fsAnsCap ℓ q n) hfin (fun p => (hPt p).trans (by omega))
  have hWqPt : (sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W.q
      (.inr (.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000 :=
    (hBnd.ok_samplePt ()).trans (by change hBnd.qSamplePt ≤ 3100000; dsimp only [hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega)
  have hWs := (baseSampBounds_sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).w256
  let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
  refine idOuterDFTightExtra_of_compileFsMultiDFAtomic hWin hℓ hW hLaw C K idOf Dh encPt encT decT
    lam stage la j (qep_c + 1) qR B0 _ hGuard (csCrHdrTagB_init_multi authH la) rfl
    (rSt := RInv 0) (routerBoundedInv_init (fsAuthCapK ℓ) (2 * q + 2))
    (FsShiftedReach ℓ w n q maxForwardJumps Pt idOf) (fun _ _ _ hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩)
    (bInit := (q + 1) * 70000000 + 40000000) ?_ ?_
  · dsimp only [redFSAuthDFShiftedPaperMultiGenProg]
    have hEnvW := isWireOnly_envInitTop2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
    refine substSrcOK_withValFitsW_conseq
      (M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (qep_c + 1) qR B0 ($ᵗ (BitVec 256)))
      (t := .prod .unit (mEsTyAt ℓ Pt)) (rStTy := routerStTy ℓ Pt)
      (fun _ v => ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)) v.1.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) 1 (2 ^ 60) 0 (FsVpInv (ℓ := ℓ) (Pt := Pt) 1 0 0) (FsRecOK ℓ q n Pt) v.1.2.1 ∧
        FsShiftedStepInv ℓ w Pt RInv 1 0 0 v.1.2.2.1 v.2)
      (SubstSrcOK.bind_fs
        (Qa := fun _ v =>
          ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)) v.1 ∧
          GsOK (fSortCKA ℓ Pt) (2 * q + 8) 1 (2 ^ 60) 0 (FsVpInv (ℓ := ℓ) (Pt := Pt) 1 0 0) (FsRecOK ℓ q n Pt) v.1.1 ∧
          FsShiftedStepInv ℓ w Pt RInv 1 0 0 v.1.2.1 v.2)
        ((initFSMultiEStateC_substSrcOK (n := n) (q := q) (epCap := 2 * q + 8) (idxCap := 1) (maxAccCap := 2 ^ 60)
          hw64 hPt hOps hWs hWqPt (fits_of_lt64 hw64 (by omega))
          (fits_of_lt64 hw64 (by dsimp only [Mode.tStar]; omega))
          (fits_of_lt64 hw64 (by dsimp only [Mode.tH, healEpoch]; omega))
          (L := q + 1) (mo := ⟨authH, some (l - 1), tStar⟩) (RInv := RInv) (Γ := [.unit])
          (envInitTop2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt))
          (.snd (.var .zero)) hEnvW rfl
          (fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.1)
          (fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hp.2)).conseq (fun _ h => h)
          (fun _ _ _ h => ⟨h.1, h.2.1.mono le_rfl le_rfl le_rfl le_rfl (fun _ hv => hv.mono (by omega) le_rfl le_rfl), h.2.2⟩) le_rfl)
        (SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hEnvW) rfl (.pair .unit .v0) rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2)))
      (fun _ v _ ⟨⟨hFitEs, hGs, hStep⟩, hv⟩ => by dsimp only [FsShiftedReach]; rw [Nat.sub_self]; exact ⟨hFitEs, rfl, hv.2, hGs, hStep⟩)
      (Nat.add_zero _).le
  · intro k hk tq htq
    refine ⟨shiftedTightSrcOut ℓ w n q Pt tq, shiftedTightSrcOut_spec tq, ?_⟩
    exact implECDFShiftedPaperGen_tight_gsuppQDom idOf stage authH la hw64 hw192 hℓ hq32 hqR hj hk
      hΔ hqep hl htStar hSlot hPt hfin _ (.snd (.var .zero)) (fun _ h => h.1) isWireOnly_envTop3 rfl tq htq
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact h.2.2.2)
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact h.2.2.1)
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨⟨q0, _⟩, _⟩⟩; have hf := h.1.2.1.1; have hq : q0 = _ := h.2.2.1; rw [hq] at hf; exact hf)
      (fun ρ h => by rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; rw [h.2.2.2] at h; exact h.2.1)

private theorem paper_B_fs_idOuterDFTightExtra {ℓ w n qep q qep_c t j : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (tL : Option ℕ) (hqep : qep_c ≤ q + 4) (ht : t < (qep_c + 1) + 2) (hj : j < q)
    (hshift : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) :
    IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
        stage la j (min (2 * q) (q + 2)) q (qep_c + 1) tL t) := by
  have hcond : t ≤ (qep_c + 1) + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2 := by omega
  rcases hshift with ⟨ht2, rfl⟩ | ⟨ht3, rfl⟩
  · have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨ht2, rfl⟩
    dsimp only [redFSAuthDFCasePaperMultiAtomicProg]; simp only [hc]
    have heq : redFSAuthDFShiftedDir2PaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (min (2 * q) (q + 2)) q (qep_c + 1) t =
        compileFsMultiDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (qep_c + 1) (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
          (redFSAuthDFShiftedDir2PaperMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) (qep_c + 1) maxForwardJumps (t - 1) t la) := by
      unfold redFSAuthDFShiftedDir2PaperMultiAtomicProg; dsimp only; split_ifs; rfl
    rw [heq]
    exact shiftedMultiGen_idOuterDFTightExtra hWin hℓ hq32 hW hLaw hPt C K (idsOf idA idB) Dh encPt encT decT lam stage false la hj (by decide) hqep (by omega) (by omega)
  · have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
    have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨ht3, rfl⟩
    dsimp only [redFSAuthDFCasePaperMultiAtomicProg]; simp only [hne, hc, ↓reduceIte]
    have heq : redFSAuthDFShiftedPaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (min (2 * q) (q + 2)) q (qep_c + 1) t =
        compileFsMultiDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j (qep_c + 1) (min (2 * q) (q + 2)) ((q + 1) * (maxForwardJumps + 1))
          (redFSAuthDFShiftedPaperMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps (t - 2) t la) := by
      unfold redFSAuthDFShiftedPaperMultiAtomicProg; dsimp only; split_ifs; rfl
    rw [heq]
    exact shiftedMultiGen_idOuterDFTightExtra hWin hℓ hq32 hW hLaw hPt C K (idsOf idA idB) Dh encPt encT decT lam stage true la hj (by decide) hqep (by omega) (by omega)

/-! ## §4. `#59` (`bucketModeHandleDFPaperC` + `ckaCoinBranchDFRed`) Unified Tight `IdOuterDFTightExtra` -/

private theorem csCrHdrTagB_startSend_bucket {ℓ L Δbucket qep B0 : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} (tL : Option ℕ) (par : Bool) {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mbHsTyAt ℓ Pt))
    (ctxX : Expr _ Γ' (cGsTy (mVpTyAt ℓ Pt))) (pX : Expr _ Γ' .bool) (tX : Expr _ Γ' .nat)
    (γX : Expr _ Γ' (.base .γ)) (σX : Expr _ Γ' (.base .sig)) (cX : Expr _ Γ' (.opt (.base .ccoins))) :
    compQTagsB (I := fsMultiHdrIface ℓ Pt) csCrHdrTagB (fsMultiDFBucketPaperStartSendC L Δbucket qep tL par hX ctxX pX tX γX σX cX) = true := by
  cases par <;> cases tL <;> rfl

private theorem csCrHdrTagB_startRecv_bucket {ℓ L Δbucket qep B0 : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} (gMain : Bool) (tL : Option ℕ) (par : Bool) {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mbHsTyAt ℓ Pt))
    (ctxX : Expr _ Γ' (cGsTy (mVpTyAt ℓ Pt))) (pX : Expr _ Γ' .bool) (tX : Expr _ Γ' .nat)
    (γX : Expr _ Γ' (.base .γ)) (σX : Expr _ Γ' (.base .sig)) (pkX : Expr _ Γ' (.base .t)) :
    compQTagsB (I := fsMultiHdrIface ℓ Pt) csCrHdrTagB (fsMultiDFBucketPaperModeStartRecvC L Δbucket qep gMain tL par hX ctxX pX tX γX σX pkX) = true := by
  cases gMain <;> cases par <;> cases tL <;> rfl

private theorem csCrHdrTagB_init_coinBranch_bucket {ℓ L B0 Δcka Δbucket qep maxSkip : ℕ}
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} (la par : Bool) (tL : Option ℕ) :
    compQTagsB csCrHdrTagB (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0
      (redFSAuthDFPaperMultiBucketModeProg L B0 Δcka Δbucket qep maxSkip true la tL par)
      (redFSAuthDFPaperMultiBucketModeProg L B0 Δcka Δbucket qep maxSkip false la tL par)).init = true := by
  dsimp only [ckaCoinBranchDFRed, coinBranchRed, compQTagsB]
  erw [compQTagsB_renameM (I := fsMultiHdrIface ℓ Pt) csCrHdrTagB]; cases par <;> cases tL <;> rfl

private theorem csCrHdrTagB_finish_coinBranch_bucket {ℓ L B0 Δcka Δbucket qep maxSkip : ℕ}
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} (la par : Bool) (tL : Option ℕ) :
    compQTagsB csCrHdrTagB (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0
      (redFSAuthDFPaperMultiBucketModeProg L B0 Δcka Δbucket qep maxSkip true la tL par)
      (redFSAuthDFPaperMultiBucketModeProg L B0 Δcka Δbucket qep maxSkip false la tL par)).finish = true := by
  dsimp only [ckaCoinBranchDFRed, coinBranchRed, compQTagsB]
  erw [compQTagsB_renameM (I := fsMultiHdrIface ℓ Pt) csCrHdrTagB]; rfl

private theorem admissibleLastLeakGuesses_some_le_local {Δ N : ℕ} {tL : Option ℕ}
    (htL : tL ∈ admissibleLastLeakGuesses Δ N) : ∀ x, tL = some x → x ≤ N := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at htL
  rcases htL with rfl | ⟨l, hl, rfl⟩
  · intro _ h; cases h
  · intro x h; injection h with hEq; omega

private theorem fsAuthCap_fits_of_slot_local {ℓ w n : ℕ} (hw64 : 64 ≤ w)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w) :
    Fits w (fsAuthCapK ℓ) ∧ Fits w (fsAuthCapIn ℓ n) := by
  have _ := hw64
  have hIn : fsAuthCapIn ℓ n ≤ 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [fsAuthCapIn, sessQueryMaxSlot]; norm_num at *; nlinarith
  exact ⟨lt_of_le_of_lt ((by dsimp only [fsAuthCapK, fsAuthCapIn]; omega : fsAuthCapK ℓ ≤ fsAuthCapIn ℓ n).trans hIn) hSlot, lt_of_le_of_lt hIn hSlot⟩

private def MbModeReachLocal (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (m : ℕ)
    (st : (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)).denote) (r : (routerStTy ℓ Pt).denote) : Prop :=
  let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
  ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)) st ∧
  ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r ∧
  GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m) (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps)) (FsRecOK ℓ q n Pt) st.1.1 ∧
  FsHookStepInv (ℓ := ℓ) (w := w) (MbBucketPrefix ℓ w Pt (2 * m + 1) (m + 1)) RInv m (2 * m) st.1.2.1 r

private def MbCoinReachLocal (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (idOf : Party → IdentityKey) (k : ℕ)
    (s : ((Sum (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)).denote (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt)).denote ×
      (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote)) : Prop :=
  s.1.2 = (idOf .A, idOf .B) ∧ match s.1.1 with | .inl st => MbModeReachLocal ℓ w n q Pt (q - k) st s.2 | .inr st => MbModeReachLocal ℓ w n q Pt (q - k) st s.2

private theorem bucketModeInit_substSrcOK_local {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage la gMain par : Bool} {tL : Option ℕ} {sIdx qep' qR B0 Δcka qep_c pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqep : qep_c ≤ q + 4) (htL : ∀ x, tL = some x → x ≤ qep_c + 2)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var [.unit, .prod IdKey IdKey] u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var [.unit, .prod IdKey IdKey] u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) = (idOf .A, idOf .B))
    (hR0 : ∀ ρ, P ρ → RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2) 0 (rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := [.unit]) envMap rExpr P
      (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka 4 (qep_c + 1) maxForwardJumps gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).init
      (fun _ v => MbModeReachLocal ℓ w n q Pt 0 v.1.2 v.2) ((q + 1) * 70000000 + 40000000) := by
  let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
  have htHLe : healEpoch tL ≤ q + 8 := by cases h : tL with | none => dsimp only [healEpoch]; omega | some x => have := htL x h; dsimp only [healEpoch]; omega
  dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen]
  have hCore : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := [.unit]) envMap rExpr P
      (Comp.bind (initFSMultiDFBucketPaperEStateC (q + 1) 4 (qep_c + 1) tL par (.bool false)) (.ret (.pair .unit (.pair .v0 .none))))
      (fun _ (v : (Ty.prod (.prod .unit (mapTy (fSortCKA ℓ Pt) (mbRedEsTyAt ℓ Pt))) (routerStTy ℓ Pt)).denote) =>
        ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mbEsTyAt ℓ Pt)) v.1.2.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) 1 (2 ^ 60) 0 (FsVpInv (ℓ := ℓ) (Pt := Pt) 1 0 0) (FsRecOK ℓ q n Pt) v.1.2.1.1 ∧
        MbBucketStepInv ℓ w Pt RInv 1 1 0 0 v.1.2.1.2.1 v.2) (((q + 1) * 70000000 + 40000000) + 0) :=
    SubstSrcOK.bind_fs
      (Qa := fun _ v =>
        ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mbEsTyAt ℓ Pt)) v.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) 1 (2 ^ 60) 0 (FsVpInv (ℓ := ℓ) (Pt := Pt) 1 0 0) (FsRecOK ℓ q n Pt) v.1.1 ∧
        MbBucketStepInv ℓ w Pt RInv 1 1 0 0 v.1.2.1 v.2)
      ((initFSMultiDFBucketPaperEStateC_substSrcOK (n := n) (q := q) (stage := stage) (la := la) (sIdx := sIdx) (qep' := qep') (qR := qR) (B0 := B0)
        (L := q + 1) (Δbucket := 4) (qep := qep_c + 1) (tL := tL) (par := par) (epCap := 2 * q + 8) (idxCap := 1) (maxAccCap := 2 ^ 60) (Γ := [.unit])
        hw64 hPt hOps hWs hWqPt (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
        (fun x hx => ⟨fits_of_lt64 hw64 (by have := htL x hx; omega), fits_of_lt64 hw64 (by norm_num), fits_of_lt64 hw64 (by have := htL x hx; omega)⟩)
        (fits_bucketRegCap hw64 hq32 le_rfl (by omega)) envMap rExpr hwEnv hrWire hAux (fun ρ hp _ => hR0 ρ hp)).conseq (fun _ h => h)
        (fun _ _ _ h => ⟨h.1, h.2.1.mono le_rfl le_rfl le_rfl le_rfl (fun _ hv => hv.mono (by omega) le_rfl le_rfl), h.2.2⟩) le_rfl)
      (SubstSrcOK.ret_noOp_fs (isWireOnly_liftEnvFst hwEnv) rfl (.pair .unit (.pair .v0 .none)) rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2))
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h) (fun _ v _ ⟨⟨_, hGs, hStep⟩, hv⟩ => ⟨hv.1.2, hv.2, hGs, hStep⟩) (Nat.add_zero _).le

set_option maxHeartbeats 800000 in
private theorem bucketModeStep_tight_gsuppQDom {ℓ w n q qep' qR sIdx qep_c m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) (stage la gMain par : Bool) (tL : Option ℕ)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hqR : qR ≤ 2 * q + 2) (hsIdxFit : Fits w sIdx) (hm : m < q) (hqep : qep_c ≤ q + 4)
    (htL : ∀ x, tL = some x → x ≤ qep_c + 2)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (env0 : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hw0Env : ∀ ⦃u⦄ v, isWireOnly (env0 (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (tq : (Fig8DFG Pt ℓ).Domain) (htq : sessFig8DFQPred ℓ n tq)
    (hAux : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) = (idOf .A, idOf .B))
    (hQEq : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (.succ .zero) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
    (hQ0Fits : ∀ ρ, P ρ → ValFitsW w (aEnc ℓ Pt) (fig8SrcQDFT ℓ Pt) (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq)))
    (hReachPre : ∀ ρ, P ρ → MbModeReachLocal ℓ w n q Pt m (envHd (evalEnvMap env0 ρ)) (rExpr.eval ρ)) :
    let hw0 := pos_of_ge64 hw64
    let Ans := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
    let B0 := (q + 1) * (maxForwardJumps + 1)
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 (Γ := [mbRedEsTyAt ℓ Pt, ckaQTyAt ℓ Pt]) env0 rExpr P
      (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps gMain la tL par : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0).handle
      (fun _ v => MbModeReachLocal ℓ w n q Pt (m + 1) v.1.2 v.2 ∧ shiftedTightSrcOut ℓ w n q Pt tq v.1.1) := by
  intro hw0 Ans B0
  let Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W
  have hmf : maxForwardJumps = 25000 := rfl
  have h60 : (2 : ℕ) ^ 60 = 1152921504606846976 := by norm_num
  have hcap : fsCapNat = 2 ^ 58 - 1 := rfl
  have hWin : RAMWordWindow w := ⟨hw64, hw192⟩
  have hQin : outerDFQinOf Pt ℓ w n tq := sessFig8DFQPred_to_outerDFQinOf hWin htq
  have hq31 : q + 1 ≤ 2 ^ 31 := by omega
  have hq32' : 2 * q + 2 ≤ 2 ^ 32 := by omega
  have htHLe : healEpoch tL ≤ q + 8 := by cases h : tL with | none => dsimp only [healEpoch]; omega | some x => have := htL x h; dsimp only [healEpoch]; omega
  have hB0Fit : Fits w (B0 + maxForwardJumps) := fits_of_lt64 hw64 (by dsimp only [B0]; rw [hmf]; nlinarith)
  have h1Fit : Fits w 1 := fits_of_lt64 hw64 (by norm_num)
  have h2Fit : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hLFit : Fits w (q + 1) := fits_of_lt64 hw64 (by omega)
  have hL1Fit : Fits w (q + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hQepFit : Fits w (qep_c + 1) := fits_of_lt64 hw64 (by omega)
  have hQep1Fit : Fits w (qep_c + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have htHFit : Fits w (healEpoch tL) := fits_of_lt64 hw64 (by omega)
  have hEpFit : Fits w (2 * q + 8) := fits_of_lt64 hw64 (by omega)
  have hEp1Fit : Fits w (2 * q + 8 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpDelta : Fits w (2 * q + 8 + (2 + 1)) := fits_of_lt64 hw64 (by omega)
  have hIdx1Fit : Fits w (m + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hU1Fit : Fits w (2 * m + 1) := fits_of_lt64 hw64 (by omega)
  have hU2Fit : Fits w (2 * m + 2) := fits_of_lt64 hw64 (by omega)
  have hSkipFit : Fits w (2 ^ 60 + maxForwardJumps + 1) := fits_of_lt64 hw64 (by rw [hmf]; norm_num)
  have htLFit4 : ∀ x, tL = some x → Fits w x ∧ Fits w 4 ∧ Fits w (x + 4) :=
    fun x hx => ⟨fits_of_lt64 hw64 (by have := htL x hx; omega), fits_of_lt64 hw64 (by norm_num), fits_of_lt64 hw64 (by have := htL x hx; omega)⟩
  have hRegCapFit : Fits w ((q + 1 - 1) * (qep_c + 1 + 1) + (q + 1)) := fits_bucketRegCap hw64 hq32 le_rfl (by omega)
  have hTblFit : Fits w (2 * (m + 1) + 1) := fits_of_lt64 hw64 (by omega)
  have hCntFit : Fits w (m + 1) := fits_of_lt64 hw64 (by omega)
  have hu2 : 2 * m + 2 ≤ 2 * q + 2 := by omega
  have htcBound : m + 1 ≤ 2 * q + 6 := by omega
  have hm60 : m + 1 < 2 ^ 60 := lt_of_lt_of_le (by omega : m + 1 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by decide))
  have hskBound : m * maxForwardJumps ≤ (q + 2) * 50000 := by rw [hmf]; omega
  obtain ⟨_, hInFit⟩ := fsAuthCap_fits_of_slot_local hw64 hSlot
  have hc := routerQueryCert_concrete_u idOf stage la hw64 hw192 hq32 hqR hsIdxFit hSlot hPt hfin
  have hAns := fsChalAnsOK_opCap (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
  have hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23) := by
    dsimp only [Wd, fsQC]; exact fsMultiOpCerts_deliverEC (q := q) hw0 hw64 hw192 hPt hfin idOf B0 hB0Fit (deliverEC_headroom_of_slot hSlot)
  have hHk := hooksFSMultiDFBucketPaperModeC_substSOK idOf (stage_u := 0) stage la gMain par tL
    (sIdx := sIdx) (qep' := qep') (qR := qR) (B0 := B0) (L := q + 1) (Δcka := 1) (Δbucket := 4)
    (qep := qep_c + 1) (epCap := 2 * q + 8) (idxCap := m + 1) (maxAccCap := 2 ^ 60)
    (used := 2 * m) (tcPre := m + 1) (tcPost := m + 2) (scPre := m) (scPost := m + 1)
    (skPre := m * maxForwardJumps) (skPost := (m + 1) * maxForwardJumps)
    (tblPre := 2 * m + 1) (tblPost := 2 * (m + 1) + 1) (sesPre := m + 1) (sesPost := m + 2)
    (cntPre := m) (cntPost := m + 1) (u0 := 2 * m)
    hw64 hw192 hℓ hq32 hqR hSlot hPt hfin hB0Fit hL1Fit hQep1Fit htHFit htLFit4 hRegCapFit hsIdxFit hEpDelta
    (by omega) hTblFit le_rfl le_rfl (by omega) hCntFit hu2 le_rfl (by omega) htcBound hm60 le_rfl hm60
    (by rw [hmf]; omega) hskBound
    ((Nat.mul_le_mul hq31 (by rw [hmf]; decide : maxForwardJumps + 1 ≤ 2 ^ 15)).trans (by decide))
    ((Nat.mul_le_mul hq32' (by rw [hmf]; decide : maxForwardJumps + 1 ≤ 2 ^ 15)).trans (by decide))
    (by rw [hcap]; exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by decide : 58 ≤ 60)))
    (Nat.pow_lt_pow_right (by decide) (by decide))
  let cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) := bucketParPaperAuthCfgEC 4 tL par
  have hInjNo : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat), noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true :=
    fun e he => noOpExpr_bucketParPaperInjectFullE_local 4 tL par e he
  have hInjFit : ∀ {Γ'} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat) (ρM : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')),
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e) ρM →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (cfg.injectFullE e)) ρM :=
    fun e ρM he => exprFitsW_bucketParPaperInjectFullE_local hw64 par htLFit4 e ρM he
  have hSsTag : ∀ {Γ'} (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mbHsTyAt ℓ Pt)) ctxX pX tX γX σX cX,
      compQTagsB csCrHdrTagB ((hooksFSMultiDFBucketPaperModeC (q + 1) B0 1 4 (qep_c + 1) gMain tL par la).startSend hX ctxX pX tX γX σX cX) = true :=
    fun hX ctxX pX tX γX σX cX => csCrHdrTagB_startSend_bucket tL par hX ctxX pX tX γX σX cX
  have hSrTag : ∀ {Γ'} (hX : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (mbHsTyAt ℓ Pt)) ctxX pX tX γX σX pkX,
      compQTagsB csCrHdrTagB ((hooksFSMultiDFBucketPaperModeC (q + 1) B0 1 4 (qep_c + 1) gMain tL par la).startRecv hX ctxX pX tX γX σX pkX) = true :=
    fun hX ctxX pX tX γX σX pkX => csCrHdrTagB_startRecv_bucket gMain tL par hX ctxX pX tX γX σX pkX
  let q0Val : (mapTy (fSortCKA ℓ Pt) (ckaQTyAt ℓ Pt)).denote := adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq)
  dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen, bucketModeHandleDFPaperC]
  refine SubstGsuppQDom.bind
    (Qa := fun ρ tup => tup.1 = ((envHd (evalEnvMap env0 ρ)).1, (envHd (evalEnvMap env0 ρ)).2, q0Val) ∧
      tup.2 = rExpr.eval ρ ∧ ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (mbStepTupTyAt ℓ Pt)) (routerStTy ℓ Pt)) tup)
    (SubstGsuppQDom.ret_noOp hw0Env hrWire _ rfl (fun ρ hp => by
      obtain ⟨hStFit, hRFit, _, _⟩ := hReachPre ρ hp
      dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.eval]; rw [hQEq ρ hp]
      simp only [env_get_zero]; exact ⟨rfl, trivial, ⟨hStFit.1, hStFit.2, hQ0Fits ρ hp⟩, hRFit⟩)) ?_
  have hw1 := isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (mbStepTupTyAt ℓ Pt)) (rStTy := routerStTy ℓ Pt) hw0Env
  refine caseSum6_envFits_val hw1 (.snd (.snd .v0)) rfl (by rintro (_ | ⟨_, _⟩) hp1; exact ⟨hp1.2.2.2, hEnv _ hp1.1⟩) q0Val
    (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]; exact congrArg (fun x => x.2.2) hp1.2.1)
    (fun ρ1 hp1 => hQ0Fits _ hp1.1)
    (fun arg harg => ?_) (fun arg harg => ?_) (fun arg harg => ?_) (fun arg harg => ?_) (fun arg harg => ?_) (fun arg harg => ?_)
  · -- Arm 0 (`transmit`)
    dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at harg
    rcases tq with (((((⟨p, ⟨pub, msg⟩, rOpt⟩ | _) | _) | _) | _) | _) <;> cases harg
    exact SubstGsuppQDom.conseq
      (bucketModeTransmit_tight_gsuppQDom (L := q + 1) (Δ := 2 + 1) (qep := qep_c + 1) hOps hHk hSsTag
        (fsMultiDFBucketFsSendC_qDom (laAux := la) (Δcka := 1) hPt)
        hℓ hPt h2Fit hQepFit hEp1Fit hEpDelta hIdx1Fit hU2Fit (by omega) (by rw [h60]; omega) (by rw [h60]; omega)
        _ _ (fun _ h => h.2.1)
        (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw1))))) rfl
        (fun ρ6 hp6 => (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp6.1.1)))))))
        (fun ρ6 hp6 => by
          rcases ρ6 with _ | ⟨x, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩⟩⟩⟩⟩
          obtain ⟨_, _, hGs0, hStep0⟩ := hReachPre ρ0 hp6.1.1
          simp only [envHd_cons, envTl_cons] at hp6
          have hx : x = _ := hp6.2.2; subst hx
          simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
          exact ⟨by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v5, Expr.eval]; simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]; rw [congrArg Prod.fst hp6.1.2.1, hp6.1.2.2.1]; exact hStep0,
            by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v5, Expr.eval]; simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]; rw [congrArg Prod.fst hp6.1.2.1]; exact hGs0,
            sessFig8DFQPred_tr_msgOK htq⟩))
      (fun _ h => h) (fun _ _ _ ⟨hStep, hGs, hVf, hOut⟩ => ⟨⟨hVf.1.2, hVf.2, hGs, hStep⟩, hOut⟩)
  · -- Arm 1 (`chall`)
    dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at harg
    rcases tq with (((((_ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, rOpt⟩) | _) | _) | _) | _) <;> cases harg
    exact SubstGsuppQDom.ret_noOp
      (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw1))))) rfl _ rfl
      (fun ρ6 hp6 => by
        rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩⟩⟩⟩⟩
        obtain ⟨hStFit, hRFit, hGs0, hStep0⟩ := hReachPre ρ0 hp6.1.1
        simp only [envHd_cons, envTl_cons] at hp6
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        simp only [exprWk1_eval, compilePureAuxExpr, mapVarAux, Expr.v5, Expr.eval, env_get_zero, env_get_succ, envHd_cons, envTl_cons]
        rw [congrArg Prod.fst hp6.1.2.1, congrArg (fun x => x.2.1) hp6.1.2.1, hp6.1.2.2.1]
        exact ⟨⟨hStFit, hRFit, hGs0.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h.mono (Nat.le_succ _) (Nat.le_succ _) (by rw [hmf]; nlinarith)),
          hHk.hr12 _ _ (hHk.hr01 _ _ hStep0)⟩, ⟨none, rfl, fig8DFTightOut_arm0_none⟩⟩)
  · -- Arm 2 (`deliver`)
    dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at harg
    rcases tq with (((((_ | _) | ⟨p, c⟩) | _) | _) | _) <;> cases harg
    have hUnp := outerDFQin_dl_unpack hInFit hPt p c hQin
    have hWireC := sessFig8DFQPred_dl_ct htq
    refine SubstGsuppQDom.bind
      (a := mbInjOutTyAt ℓ Pt)
      (Qa := fun _ yr => (MbBucketStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * (m + 1) + 1) (m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m) (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps)) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (mbInjOutTyAt ℓ Pt)) (routerStTy ℓ Pt)) yr) ∧ Fig8DFTightOut w n q (.inr (.inl yr.1.1)))
      (deliverEC_tight_gsuppQDom hw64 hℓ hPt hOps cfg hHk hSrTag (fsMultiDFBucketPaperFsRecvC_qDom (laAux := la) (L := q + 1) (B0 := B0) (Δcka := 1))
        h2Fit hL1Fit hEpFit hSkipFit _ _ _ _ (fun _ h => h.2.1) (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw1)))) rfl rfl rfl
        (fun ρ5 hp5 => (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp5.1.1))))))
        (fun ρ5 hp5 => by
          rcases ρ5 with _ | ⟨x, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩⟩⟩⟩
          obtain ⟨_, _, hGs0, hStep0⟩ := hReachPre ρ0 hp5.1.1
          simp only [envHd_cons, envTl_cons] at hp5
          have hx : x = _ := hp5.2.2; subst hx
          simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
          exact ⟨trivial, trivial, by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval]; simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]; rw [congrArg Prod.fst hp5.1.2.1, hp5.1.2.2.1]; exact hStep0,
            by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v4, Expr.eval]; simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]; rw [congrArg Prod.fst hp5.1.2.1]; exact hGs0,
            hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2, by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, ReductionDsl.fig8CtV]; exact hWireC.2.2⟩))
      (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw1))))) rfl _ rfl (fun ρ6 hp6 => by
        rcases ρ6 with _ | ⟨⟨yr, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ0⟩⟩⟩⟩⟩⟩
        obtain ⟨⟨hStep, hGs, hVf⟩, hT⟩ := hp6.2; obtain ⟨hStFit0, _, _, _⟩ := hReachPre ρ0 hp6.1.1.1
        simp only [envHd_cons, envTl_cons] at hp6
        rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v5, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, envHd_cons, envTl_cons]
        rw [congrArg (fun x => x.2.1) hp6.1.1.2.1]
        exact ⟨⟨⟨hVf.1.2, hStFit0.2⟩, hVf.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h), hStep⟩, ⟨yr.1, rfl, hT⟩⟩))
  · -- Arm 3 (`inject`)
    dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at harg
    rcases tq with (((((_ | _) | _) | ⟨p, c⟩) | _) | _) <;> cases harg
    have hUnp := outerDFQin_ij_unpack hInFit hPt p c hQin
    have hWireC := sessFig8DFQPred_ij_ct htq
    refine SubstGsuppQDom.bind
      (a := mbInjOutTyAt ℓ Pt)
      (Qa := fun _ yr => (MbBucketStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * (m + 1) + 1) (m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m) (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps)) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (mbInjOutTyAt ℓ Pt)) (routerStTy ℓ Pt)) yr) ∧ Fig8DFTightOut w n q (.inr (.inl yr.1.1)))
      (injectEC_tight_gsuppQDom hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk hSrTag (fsMultiDFBucketPaperFsRecvC_qDom (laAux := la) (L := q + 1) (B0 := B0) (Δcka := 1))
        h2Fit hL1Fit hQep1Fit hEpDelta _ _ _ _ (fun _ h => h.2.1) (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw1))) rfl rfl rfl
        (fun ρ4 hp4 => (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp4.1.1)))))
        (fun ρ4 hp4 => by
          rcases ρ4 with _ | ⟨x, _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, r1⟩, ρ0⟩⟩⟩⟩
          obtain ⟨_, _, hGs0, hStep0⟩ := hReachPre ρ0 hp4.1.1
          simp only [envHd_cons, envTl_cons] at hp4
          have hx : x = _ := hp4.2.2; subst hx
          simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
          exact ⟨trivial, trivial, by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v3, Expr.eval]; simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]; rw [congrArg Prod.fst hp4.1.2.1, hp4.1.2.2.1]; exact hStep0,
            by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v3, Expr.eval]; simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]; rw [congrArg Prod.fst hp4.1.2.1]; exact hGs0,
            hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2, by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, ReductionDsl.fig8CtV]; exact hWireC.2.2⟩))
      (SubstGsuppQDom.conseq
        (bucketModeInjectRet_tight_gsuppQDom (gMain := gMain) (used := 2 * m) (scPre := m) (skPre := m * maxForwardJumps)
          (tcPost := m + 2) (scPost := m + 1) (skPost := (m + 1) * maxForwardJumps) hOps h1Fit hIdx1Fit _ _
          (by rintro (_ | ⟨_, _⟩) hp5; exact ⟨hp5.2.1.2.2, hp5.1.2.1⟩) (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw1)))) rfl
          (fun ρ5 hp5 => (auxVar_fsFst _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp5.1.1.1))))))
          (fun ρ5 hp5 => by
            rcases ρ5 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ0⟩⟩⟩⟩⟩
            obtain ⟨_, _, hGs0, _⟩ := hReachPre ρ0 hp5.1.1.1; obtain ⟨⟨hStep, hGs, _⟩, hT⟩ := hp5.2
            simp only [envHd_cons, envTl_cons] at hp5
            dsimp only; rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
            dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v4, Expr.eval]
            simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]; rw [congrArg Prod.fst hp5.1.1.2.1]
            exact ⟨hGs0, hStep, hGs, hT⟩))
        (fun _ h => h) (fun _ _ _ ⟨hStep, hGs, hVf, hOut⟩ => ⟨⟨hVf.1.2, hVf.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h), hStep⟩, hOut⟩))
  · -- Arm 4 (`corrupt`)
    dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at harg
    rcases tq with (((((_ | _) | _) | _) | p) | _) <;> cases harg
    exact SubstGsuppQDom.conseq
      (bucketModeCorrupt_tight_gsuppQDom (gMain := gMain) (tL := tL) (L := q + 1) (epCap := 2 * q + 8) (idxCap := m + 1) (maxAccCap := 2 ^ 60)
        (used := 2 * m) (tcPre := m + 1) (tcPost := m + 2) (scPre := m) (scPost := m + 1)
        (skPre := m * maxForwardJumps) (skPost := (m + 1) * maxForwardJumps) (cntPre := m) (cntPost := m + 1) (u0 := 2 * m)
        (HPrefix0 := MbBucketPrefix ℓ w Pt (2 * m + 1) (m + 1)) (HPrefix1 := MbBucketPrefix ℓ w Pt (2 * (m + 1) + 1) (m + 2))
        hc hAns hw192 hPt hLFit hsIdxFit htHFit hU1Fit htcBound hm60 (Nat.lt_of_succ_lt hm60) hskBound
        (Nat.le_succ _) (Nat.le_succ _) (by rw [hmf]; nlinarith) (fun _ hp => hp.mono (by omega) (Nat.le_succ _))
        (Nat.le_succ _) hu2 (fun _ _ _ hu huM hr => routerBoundedInv_mono hu huM hr)
        _ _ (fun _ h => h.2.1) (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hw1)) rfl
        (fun ρ3 hp3 => (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1))))
        (fun ρ3 hp3 => by
          rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ0⟩⟩⟩
          obtain ⟨_, _, hGs0, hStep0⟩ := hReachPre ρ0 hp3.1.1
          simp only [envHd_cons, envTl_cons] at hp3
          simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
          dsimp only [compilePureAuxExpr, mapVarAux, Expr.v2, Expr.eval]
          simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]
          rw [congrArg Prod.fst hp3.1.2.1, hp3.1.2.2.1]; exact ⟨hStep0, hGs0⟩))
      (fun _ h => h) (fun _ _ _ ⟨hStep, hGs, hVf, hOut⟩ => ⟨⟨hVf.1.2, hVf.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h), hStep⟩, hOut⟩)
  · -- Arm 5 (`deliverForge`)
    dsimp only [q0Val, adaptQDFVal, fig8SmCodecDF] at harg
    rcases tq with (((((_ | _) | _) | _) | _) | ⟨p, c0, c1⟩) <;> cases harg
    have hUnp := outerDFQin_df_unpack hInFit hPt p c0 c1 hQin
    have hWireDF := sessFig8DFQPred_df_cts htq
    refine SubstGsuppQDom.bind
      (a := mbInjOutTyAt ℓ Pt)
      (Qa := fun _ yr => (MbBucketStepInv ℓ w Pt (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)) (2 * (m + 1) + 1) (m + 2) (m + 1) (2 * m + 2) yr.1.2.2.1 yr.2 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m) (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps)) (FsRecOK ℓ q n Pt) yr.1.2.1 ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (fSortCKA ℓ Pt) (mbInjOutTyAt ℓ Pt)) (routerStTy ℓ Pt)) yr) ∧ Fig8DFTightOut w n q (.inr (.inl yr.1.1)))
      (deliverForgeEC_tight_gsuppQDom hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk hSrTag (fsMultiDFBucketPaperFsRecvC_qDom (laAux := la) (L := q + 1) (B0 := B0) (Δcka := 1))
        h2Fit hL1Fit hQep1Fit hEpDelta _ _ _ _ (fun _ h => h.2.1) (isWireOnly_liftEnv1 hw1) rfl rfl rfl
        (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)))
        (fun ρ2 hp2 => by
          rcases ρ2 with _ | ⟨x, _ | ⟨⟨_, _⟩, ρ0⟩⟩
          obtain ⟨_, _, hGs0, hStep0⟩ := hReachPre ρ0 hp2.1.1
          simp only [envHd_cons, envTl_cons] at hp2
          have hx : x = _ := hp2.2.2; subst hx
          simp only [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]
          exact ⟨trivial, trivial, by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval]; simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]; rw [congrArg Prod.fst hp2.1.2.1, hp2.1.2.2.1]; exact hStep0,
            by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v1, Expr.eval]; simp only [env_get_zero, env_get_succ, envHd_cons, envTl_cons]; rw [congrArg Prod.fst hp2.1.2.1]; exact hGs0,
            hUnp.1.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2.1, hUnp.2.2.2.2,
            by dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.eval, Env.get_cons_zero, ReductionDsl.fig8CtV]; exact hWireDF.2.2.2⟩))
      (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 hw1)) rfl _ (by simp [noOpExpr, cGsWin, esG, Expr.v0, Expr.v1, Expr.v2])
        (fun ρ3 hp3 => by
          rcases ρ3 with _ | ⟨⟨yr, _⟩, _ | ⟨arg', _ | ⟨⟨tup, _⟩, ρ0⟩⟩⟩
          obtain ⟨⟨hStep, hGs, hVf⟩, hT⟩ := hp3.2; obtain ⟨hStFit0, _, _, _⟩ := hReachPre ρ0 hp3.1.1.1
          simp only [envHd_cons, envTl_cons] at hp3
          have hargFit := hp3.1.2.1.1
          rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          dsimp only [compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
          refine ⟨⟨⟨hVf.1.2, ?_⟩, hVf.2, hGs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ h => h), hStep⟩, ⟨yr.1, rfl, hT⟩⟩
          dsimp only; suffices ∀ b : Bool, ValFitsW w (aEnc ℓ Pt) (.opt .nat) (if b = true then some arg'.2.2.1.1 else tup.2.1) from this _
          intro b; cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [congrArg (fun x => x.2.1) hp3.1.1.2.1]; exact hStFit0.2
          · simp only [↓reduceIte]; exact hargFit.2.2.1.1))

private theorem ckaCoinBranchDFRed_handle_tight_gsuppQDom {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} (Rtrue Rfalse : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q]) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) {P : Env Δ → Prop}
    {Qtrue : Env Δ → (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt Rtrue.σ)) (routerStTy ℓ Pt)).denote → Prop}
    {Qfalse : Env Δ → (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt Rfalse.σ)) (routerStTy ℓ Pt)).denote → Prop}
    {Q : Env Δ → (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (.sum (mapTyCKA ℓ Pt Rtrue.σ) (mapTyCKA ℓ Pt Rfalse.σ))) (routerStTy ℓ Pt)).denote → Prop}
    (hTrue : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 (Γ := [Rtrue.σ, (ckaCodecDF ℓ Pt).Q])
      (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) (renSkip1 (a := Rtrue.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := (ckaCodecDF ℓ Pt).Q)) v))
      (exprWk1 rExpr) (fun ρ' : Env (mapTyCKA ℓ Pt Rtrue.σ :: Δ) => P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inl (envHd ρ')) Rtrue.handle (fun ρ' v => Qtrue (envTl ρ') v))
    (hFalse : SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 (Γ := [Rfalse.σ, (ckaCodecDF ℓ Pt).Q])
      (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) (renSkip1 (a := Rfalse.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := (ckaCodecDF ℓ Pt).Q)) v))
      (exprWk1 rExpr) (fun ρ' : Env (mapTyCKA ℓ Pt Rfalse.σ :: Δ) => P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inr (envHd ρ')) Rfalse.handle (fun ρ' v => Qfalse (envTl ρ') v))
    (hQTrue : ∀ ρ v, P ρ → Qtrue ρ v → Q ρ ((v.1.1, Sum.inl v.1.2), v.2))
    (hQFalse : ∀ ρ v, P ρ → Qfalse ρ v → Q ρ ((v.1.1, Sum.inr v.1.2), v.2)) :
    SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0 (Γ := [.sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q])
      envMap rExpr P (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse).handle Q := by
  dsimp only [ckaCoinBranchDFRed, coinBranchRed]
  refine SubstGsuppQDom.caseSum_noOp hwEnv (.var .zero) rfl
    (SubstGsuppQDom.bind (substGsuppQDom_renameM _ hTrue) (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 hwEnv)) rfl _ rfl
      (fun ρ'' hp'' => by rcases ρ'' with _ | ⟨v, ρ'⟩; exact hQTrue (envTl ρ') v hp''.1.1 hp''.2)))
    (SubstGsuppQDom.bind (substGsuppQDom_renameM _ hFalse) (SubstGsuppQDom.ret_noOp (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 hwEnv)) rfl _ rfl
      (fun ρ'' hp'' => by rcases ρ'' with _ | ⟨v, ρ'⟩; exact hQFalse (envTl ρ') v hp''.1.1 hp''.2)))

private theorem paper_B_fs_u_idOuterDFTightExtra {ℓ w n qep q qep_c t j : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la par : Bool) (tL : Option ℕ) (hqep : qep_c ≤ q + 4)
    (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep_c + 1) + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) ((qep_c + 1) + 2)) (hj : j < q) :
    IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      ((v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_fs_u stage la j tL par t) := by
  rw [Finset.mem_Ico] at ht
  have htL_le : ∀ x, tL = some x → x ≤ qep_c + 2 := admissibleLastLeakGuesses_some_le_local htL
  have hMin : min (qep_c + 1) (q + 11) = qep_c + 1 := Nat.min_eq_left (by omega)
  have hCond : healEpoch tL ≤ t ∧ t ≤ min (qep_c + 1) (q + 11) + 3 ∧ j < q := ⟨ht.1, by rw [hMin]; omega, hj⟩
  dsimp only [v1SessionRedsPaper]; rw [ite_eq_left hCond]
  rw [redFSAuthDFPaperMultiBucketAtomicProg_eq_compile ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la
    (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep_c + 1) tL par
    (fun x hx => by rw [hMin]; exact (htL_le x hx).trans (by omega)) ((Nat.min_le_right _ _).trans (by omega)), hMin]
  let idOf := idsOf idA idB; let sIdx := q * (t - healEpoch tL) + j
  have hw0 := pos_of_ramWordWindow hWin; have hw64 := hWin.1; have hw192 := hWin.2
  have hmf : maxForwardJumps = 25000 := rfl
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  let B0 := (q + 1) * (maxForwardJumps + 1); let qR := min (2 * q) (q + 2)
  have hqR : qR ≤ 2 * q + 2 := (Nat.min_le_right _ _).trans (by omega)
  have hsIdxGuard : sIdx ≤ (qep_c + 1 + 2) * B0 := by
    have hmul : q * (t - healEpoch tL) ≤ q * (qep_c + 2) := Nat.mul_le_mul_left q (by omega)
    dsimp only [sIdx, B0]; rw [hmf]; nlinarith
  have hsIdxFit : Fits w sIdx := fits_bucketSIdx hw64 hq32 (by omega) hj
  have hGuard : sIdx ≤ (qep_c + 1 + 2) * B0 + B0 * B0 ∧ qR ≤ B0 :=
    ⟨hsIdxGuard.trans (Nat.le_add_right _ _), by dsimp only [qR, B0]; rw [hmf]; omega⟩
  let Ans := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
  have hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat) :=
    fun {_} => fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n) (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
  have hB0Fit : Fits w (B0 + maxForwardJumps) := fits_of_lt64 hw64 (by dsimp only [B0]; rw [hmf]; nlinarith)
  have hOps := fsMultiOpCerts_deliverEC (q := q) hw0 hw64 hw192 hPt hfin idOf B0 hB0Fit (deliverEC_headroom_of_slot hSlot)
  obtain ⟨hWs, hWqPt⟩ := fsSamplerBounds_opCap hw64 hw192 hPt hfin
  let Rtrue : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0 := redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps true la tL par
  let Rfalse : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0 := redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps false la tL par
  let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
  refine idOuterDFTightExtra_of_compileFsMultiDFAtomic hWin hℓ hW hLaw C K idOf Dh encPt encT decT
    lam stage la sIdx (qep_c + 1) qR B0 (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse)
    hGuard (csCrHdrTagB_init_coinBranch_bucket la par tL) (csCrHdrTagB_finish_coinBranch_bucket la par tL)
    (rSt := RInv 0) (routerBoundedInv_init (fsAuthCapK ℓ) (2 * q + 2))
    (MbCoinReachLocal ℓ w n q Pt idOf)
    (fun _ s _ ⟨hId, hMode⟩ => by cases hSum : s.1.1 with | inl st => rw [hSum] at hMode; exact ⟨hMode.1, hId, hMode.2.1⟩ | inr st => rw [hSum] at hMode; exact ⟨hMode.1, hId, hMode.2.1⟩)
    (bInit := 6 + ((q + 1) * 70000000 + 40000000)) ?_ ?_
  · have hEnvW := isWireOnly_envInitTop2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
    exact ckaCoinBranchDFRed_init_substSrcOK (hw0 := hw0) (hw64 := hw64) (hw192 := hw192) (Ans := Ans) (hfin := hfin)
      (qc := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      stage la sIdx (qep_c + 1) qR B0 Rtrue Rfalse hEnvW rfl
      (Qtrue := fun _ v => MbModeReachLocal ℓ w n q Pt 0 v.1.2 v.2) (Qfalse := fun _ v => MbModeReachLocal ℓ w n q Pt 0 v.1.2 v.2)
      (fun env' r' P' hw' hr' hEq => (bucketModeInit_substSrcOK_local (gMain := true) hw64 hq32 hqep htL_le hPt hOps hWs hWqPt env' r' hw' hr'
        (fun ρ' hp' => by obtain ⟨ρ, hp, hev, _⟩ := hEq ρ' hp'; rw [hev]; rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.1)
        (fun ρ' hp' => by obtain ⟨ρ, hp, _, hrv⟩ := hEq ρ' hp'; rw [hrv]; rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hp.2)).conseq (fun _ h => h) (fun _ _ _ hv _ _ _ _ => hv) le_rfl)
      (fun env' r' P' hw' hr' hEq => (bucketModeInit_substSrcOK_local (gMain := false) hw64 hq32 hqep htL_le hPt hOps hWs hWqPt env' r' hw' hr'
        (fun ρ' hp' => by obtain ⟨ρ, hp, hev, _⟩ := hEq ρ' hp'; rw [hev]; rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.1)
        (fun ρ' hp' => by obtain ⟨ρ, hp, _, hrv⟩ := hEq ρ' hp'; rw [hrv]; rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hp.2)).conseq (fun _ h => h) (fun _ _ _ hv _ _ _ _ => hv) le_rfl)
      (fun _ v _ hv => ⟨rfl, by dsimp only [MbCoinReachLocal]; rw [Nat.sub_self]; exact hv⟩)
      (fun _ v _ hv => ⟨rfl, by dsimp only [MbCoinReachLocal]; rw [Nat.sub_self]; exact hv⟩)
  · intro k hk tq htq
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (qep_c + 1) qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let R := ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse
    have hEnvW := isWireOnly_envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTyCKA ℓ Pt R.σ) (b := fig8SrcQDFT ℓ Pt)
      (d := .prod IdKey IdKey) (x := (compilePureAuxRed M Ad R).σ) (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)
    have hmLt : q - (k + 1) < q := by omega
    have hmStep : q - (k + 1) + 1 = q - k := by omega
    refine ⟨shiftedTightSrcOut ℓ w n q Pt tq, shiftedTightSrcOut_spec tq, ?_⟩
    exact ckaCoinBranchDFRed_handle_tight_gsuppQDom Rtrue Rfalse hEnvW
      (Qtrue := fun _ v => MbModeReachLocal ℓ w n q Pt (q - (k + 1) + 1) v.1.2 v.2 ∧ shiftedTightSrcOut ℓ w n q Pt tq v.1.1)
      (Qfalse := fun _ v => MbModeReachLocal ℓ w n q Pt (q - (k + 1) + 1) v.1.2 v.2 ∧ shiftedTightSrcOut ℓ w n q Pt tq v.1.1)
      (bucketModeStep_tight_gsuppQDom idOf stage la true par tL hw64 hw192 hℓ hq32 hqR hsIdxFit hmLt hqep htL_le hSlot hPt hfin _ _
        (fun ρ' hp' => by rcases ρ' with _ | ⟨st, _ | ⟨⟨s0, _⟩, _⟩⟩; have hC := hp'.1.2.1.2; rw [show s0 = .inl st from hp'.2] at hC; exact ⟨hC.1, hp'.1.1⟩)
        (fun ⦃_⦄ _ => isWireOnly_liftEnv1 hEnvW _) rfl tq htq
        (fun ρ' hp' => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp'.1.2.2.2)
        (fun ρ' hp' => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp'.1.2.2.1)
        (fun ρ' hp' => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨q0, _⟩, _⟩⟩⟩; have hqf := hp'.1.1.2.1.1; have hqE := hp'.1.2.2.1; simp only [envHd_cons, envTl_cons] at hqE; rw [hqE] at hqf; exact hqf)
        (fun ρ' hp' => by rcases ρ' with _ | ⟨st, _ | ⟨⟨s0, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; have hC := hp'.1.2.1.2; rw [show s0 = .inl st from hp'.2] at hC; exact hC))
      (bucketModeStep_tight_gsuppQDom idOf stage la false par tL hw64 hw192 hℓ hq32 hqR hsIdxFit hmLt hqep htL_le hSlot hPt hfin _ _
        (fun ρ' hp' => by rcases ρ' with _ | ⟨st, _ | ⟨⟨s0, _⟩, _⟩⟩; have hC := hp'.1.2.1.2; rw [show s0 = .inr st from hp'.2] at hC; exact ⟨hC.1, hp'.1.1⟩)
        (fun ⦃_⦄ _ => isWireOnly_liftEnv1 hEnvW _) rfl tq htq
        (fun ρ' hp' => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp'.1.2.2.2)
        (fun ρ' hp' => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp'.1.2.2.1)
        (fun ρ' hp' => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨q0, _⟩, _⟩⟩⟩; have hqf := hp'.1.1.2.1.1; have hqE := hp'.1.2.2.1; simp only [envHd_cons, envTl_cons] at hqE; rw [hqE] at hqf; exact hqf)
        (fun ρ' hp' => by rcases ρ' with _ | ⟨st, _ | ⟨⟨s0, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; have hC := hp'.1.2.1.2; rw [show s0 = .inr st from hp'.2] at hC; exact hC))
      (fun _ v _ ⟨hMode, hOut⟩ => ⟨⟨rfl, by dsimp only [MbCoinReachLocal]; rwa [← hmStep]⟩, hOut⟩)
      (fun _ v _ ⟨hMode, hOut⟩ => ⟨⟨rfl, by dsimp only [MbCoinReachLocal]; rwa [← hmStep]⟩, hOut⟩)

end TightMultiFsEngine

/-! ## §5. Exported `#56` & `#59` Closers -/

public section

/-- **Unified `#56` (`dynBFs`) tight `DynOuterDFTightExtra` closer** covering both shifted branches
`(2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))`. -/
public theorem dynBFs_tightExtra {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) (hj : j < q) (ht : t < qep + 3)
    (hshift : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) :
    DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt encT decT lam
      (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat)
      (sessQueryMaxFs ℓ n_red) (sessFsQPred ℓ n_red)
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := let ⟨_, hk, hp⟩ := hPtF; fun p => (hp p).le.trans hk
  refine IdOuterDFTightExtra.to_elimDynRed hWin C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt) _ (sessQueryMaxFs ℓ n_red) (sessFsQPred ℓ n_red) _ fun idA idB => ?_
  refine IdOuterDFTightExtra.of_eq (dynBFsExt_inst (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) K idA idB decT qep q stage la j tL t) ?_
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq, v1SessionRedsHaltedRaw_eq]
    exact paper_B_fs_idOuterDFTightExtra hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam stage la tL hq ht hj hshift
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions, clampDFFsRed]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_fs_idOuterDFTightExtra hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam stage la tL le_rfl hc hj hshift
    · exact IdOuterDFTightExtra.of_dummyFig8SmDFRed hWin C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt) _ (sessQueryMaxFs ℓ n_red) (sessFsQPred ℓ n_red)

/-- **`#59` (`dynBFsU`) tight `DynOuterDFTightExtra` closer.** -/
public theorem dynBFsU_tightExtra {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (hj : j < q) :
    DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt encT decT lam
      (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat)
      (sessQueryMaxFs ℓ n_red) (sessFsQPred ℓ n_red)
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := let ⟨_, hk, hp⟩ := hPtF; fun p => (hp p).le.trans hk
  refine IdOuterDFTightExtra.to_elimDynRed hWin C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt) _ (sessQueryMaxFs ℓ n_red) (sessFsQPred ℓ n_red) _ fun idA idB => ?_
  refine IdOuterDFTightExtra.of_eq (dynBFsUExt_inst (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) K idA idB decT qep q stage la j tL par t) ?_
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq, v1SessionRedsHaltedRaw_eq]
    exact paper_B_fs_u_idOuterDFTightExtra hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam stage la par tL hq htL ht hj
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_fs_u_idOuterDFTightExtra hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam stage la par tL le_rfl hc.1 hc.2 hj
    · exact IdOuterDFTightExtra.of_dummyFig8SmDFRed hWin C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt) _ (sessQueryMaxFs ℓ n_red) (sessFsQPred ℓ n_red)

end

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtraFs
