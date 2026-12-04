/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly, noOpExpr, RouterQueryCert, and wire helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap  -- proof-setup: allow-public-import primAnsOk_fs_opCap, primQueryBnd_fs_opCap, and shiftedBfs*OpCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters  -- proof-setup: allow-public-import fig8SrcRDFT, adaptQDFVal, adaptRDFVal, Fig8DFROutBound appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import DFPkgFs and outerDFQinOf appear in exported signatures
public import Computational.Proofs.WordRAM.Session.KitDFSimBridge  -- proof-setup: allow-public-import DFSimPkg.of_kitTriple appears in exported bridges
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs  -- proof-setup: allow-public-import ckaCoinBranchDFRed and multi-FS DF atomic programs appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits

/-!
# Multi-Session FS-AEAD `DeliverForge` Adapter & Operator Bridge (`OuterDFFsAdapters`, `#56` & `#59`)

**Not trusted.** Shared foundation for closing **`#56` (`SESS-ODF-6`, `B_fs2` & `B_fs3`)** and
**`#59` (`SESS-ODF-9`, `B_fs_u`)**:

* **§1. Wire-Substitution Invariance for `liftReE` (`SessOK.liftReE_substExpr_wire`) & `SubstSrcOK`
  Combinators:**
  Proves that `liftReE` commutes syntactically with `substCompExpr` along any `isWireOnly`
  environment map `envMap`, and that `compFitsW`, `wireEval`, and `dynX` are invariant along
  `substCompExpr`. Consequently, **every** `SessOK` expression certificate (`OuterDFPrngOps`,
  `OuterDFPrngOpsRecv`, `OuterDFPureAuxSOK`, `OuterDFEnginePureSOK`, `OuterDFEngineRecvSOK`,
  `OuterDFEngineSendSOK`) lifts directly under `substExpr envMap` with **zero** extra dynamic work.
  Also provides `SubstOK.renameM`, `SubstSrcOK.renameM`, `SubstSrcOK.sample_fsMulti`, and
  `SubstSrcOK.query_router_noOp`.
* **§2. Multi-Session FS-AEAD `CKAOp` Certificate Bundle (`FsMultiOpCerts`):**
  Instantiates all 16 `CKAOp` macros (`ckaInitA`, `ckaInitB`, `ckaSend`, `ckaReceive`, `prngInit`,
  `prngUp`, `fsInitSender`, `fsInitReceiver`, `fsSend`, `fsReceive B`, `eqT`, `eqI`, `eqM`, `eqE`,
  `lamI`, `defaultE`) over `fsaeadHeaderIface ℓ Pt` at `fsChalAnsA_opCap` & `fsSessQueryCode_opCap`.
* **§3. `compileFsMultiDFAtomic` Adapter Peeling (`init`, `handle`, `finish`), `ckaCoinBranchDFRed`
  `SubstSrcOK` Combinators, & Clamped `DFPkgFs` Constructors:**
  Peels `ckaDFToFig8Adapters` inside `substQueryRed` (`bSplit ≤ 2 ^ 20` on `init`, `0` overhead on
  `handle` and `finish`), peels `ckaCoinBranchDFRed` (`+6` on `init`, `+0` on `handle`/`finish`),
  and reduces `DFPkgFs` for `#56` (`B_fs2`, `B_fs3`) and `#59` (`B_fs_u`) directly to `SubstSrcOK`
  core obligations on `redFSAuthDFShiftedPaperMultiGenProg` and
  `redFSAuthDFPaperMultiBucketModeProg`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaSMCodecDF ckaSig)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag prngSMCodecDF prngSig)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface healEpoch)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (Fig8DFG FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase BV256 Comp CostedReduction Env Expr FSAEADTag
  IdKey Iface Ops PlainT PtT Sig Ty UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig
  ckaStT fig8SmCodecDF fsRecvStT fsSendStT fsaeadHeaderIface lctT liftRen lpubT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsAdapters

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr idKeyLitExpr_eval)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callAdaptR callAdaptR_eval
  callPureMacroAux compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters fSortCKA
  fig8AdaptQDF fig8AdaptRDF fig8SplitIn fig8SrcQDFT fig8SrcRDFT)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic envFst2
  envId1 evalEnvMap exprWk1 fsMultiPureAuxBundle fsaeadMultiAtomicIface initRouterStExpr liftEnv1
  liftEnv2 liftEnvFold liftEnvFst liftEnvMk3 liftEnvPred2 routerQueryMacro routerStTy
  substExpr substExpr_eval substNoQueryComp substQueryComp substQueryRed toFsTag)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed coinBranchRed
  redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiBucketAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg_eq_compile redFSAuthDFShiftedDir2PaperMultiAtomicProg
  redFSAuthDFShiftedPaperMultiAtomicProg renSkip1 renWk1)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtSamp inlOpsC
  inlOpsE isSamplePt noSamp ptStbl sessBaseIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LExprOK SessOK.liftRe_ret
  SessOK.liftRe_sample_bool)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsChalQC_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.KitDFSimBridge (DFSimPkg.of_kitTriple)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_sample_bv256
  SessOK.liftRe_sample_pt)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal
  adaptRDFVal fig8AdaptQDF_eval_eq fig8AdaptRDF_eval_eq fig8AdaptRDF_match_and_outBound sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound
  valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimAnsOk PrimQueryBnd
  ckaInitAExpr_ok ckaInitBExpr_ok ckaRecvExpr_ok ckaSendExpr_ok defaultEExpr_ok eqEExpr_ok
  eqMExpr_ok eqPtExpr_ok fits_mono fsInitRecvExpr_ok fsInitSendExpr_ok fsSendExpr_ok lamIExpr_ok
  optBytesLen prngInitExpr_ok prngUpExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (fitsBytesHead_of_ramWidthOK
  primAnsOk_fs_opCap primQueryBnd_fs_opCap primQueryBnd_opCap_eqs sessOpByteCap sessOpByteCap_eq
  shiftedBfsRecvOpCap shiftedBfsSendOpCap shiftedFsRecvPost shiftedFsRecvPre shiftedFsSendPost
  shiftedFsSendPre shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv (ckaOpMacro_fsReceive_ok)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (redOps_compileFsMultiDFAtomic)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgFs outerDFQinOf
  outerDFQinOf_hQin outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerPrimCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (exprFitsW_of_isWireOnly
  exprFitsW_substExpr exprWork_fig8SplitIn_le exprWork_of_noOpExpr isWireOnly isWireOnly_envFst2
  isWireOnly_liftEnv1 isWireOnly_liftEnvFst isWireOnly_renameM isWireOnly_substExpr
  lExprOK_pair_noOp lExprOK_substPair_wire liftQFree_of_noOpExpr noOpExpr noOpExpr_compilePureAuxExpr
  noOpExpr_of_isWireOnly)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert exprFitsW_idKeyLitExpr
  exprFitsW_initRouterStExpr initRouterSt_valFitsW)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK kitSessTriple_substQueryRed)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK fsMultiSampMacro_subst_sessOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

/-! ## §1. Wire-Substitution Invariance (`SessOK.liftReE_substExpr_wire`) & `SubstSrcOK` Helpers -/

section WireSubst

/-- Conjoins `ValFitsW w enc t y` to any `SessOK` postcondition at **zero** cost via `SessOK.valFitsW`. -/
theorem SessOK.withValFitsW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W P cm Q B) : SessOK w enc A W P cm (fun ρ y => Q ρ y ∧ ValFitsW w enc t y) B where
  fits := h.fits
  post ρ hp hρ y hy := ⟨h.post ρ hp hρ y hy, h.valFitsW hp hρ hy⟩
  dyn := h.dyn

/-- Conjoins `ValFitsW` on `(v.1, v.2)` to any `SubstSrcOK` postcondition at **zero** cost. -/
theorem SubstSrcOK.withValFitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy} {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (h : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q B) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c
      (fun ρ v => Q ρ v ∧ ValFitsW w enc (.prod (mapTy M.fSort t) rStTy) v) B :=
  .direct (.direct (SessOK.withValFitsW h.sessOK))

/-- Map `substExpr envMap` across every embedded `Expr` leaf of a `Comp`. -/
@[expose] def substCompExpr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ Δ : List (Ty S)} → {t : Ty S} → (∀ ⦃u⦄, Var Γ u → Expr O Δ u) → Comp O I Γ t → Comp O I Δ t
  | _, _, _, envMap, .ret e => .ret (substExpr envMap e)
  | _, _, _, envMap, .bind c k =>
      .bind (substCompExpr envMap c) (substCompExpr (liftEnv1 envMap) k)
  | _, _, _, envMap, .ite b c d =>
      .ite (substExpr envMap b) (substCompExpr envMap c) (substCompExpr envMap d)
  | _, _, _, envMap, .caseOpt e n s =>
      .caseOpt (substExpr envMap e) (substCompExpr envMap n) (substCompExpr (liftEnv1 envMap) s)
  | _, _, _, envMap, .caseSum e l r =>
      .caseSum (substExpr envMap e) (substCompExpr (liftEnv1 envMap) l) (substCompExpr (liftEnv1 envMap) r)
  | _, _, _, envMap, .sample s e => .sample s (substExpr envMap e)
  | _, _, _, envMap, .query g e => .query g (substExpr envMap e)
  | _, _, _, envMap, .iter n e body =>
      .iter n (substExpr envMap e) (substCompExpr (liftEnv1 envMap) body)
  | _, _, _, envMap, .findM K l p =>
      .findM K (substExpr envMap l) (substCompExpr (liftEnv1 envMap) p)
  | _, _, _, envMap, .anyM K l p =>
      .anyM K (substExpr envMap l) (substCompExpr (liftEnv1 envMap) p)
  | _, _, _, envMap, .mapM K l f =>
      .mapM K (substExpr envMap l) (substCompExpr (liftEnv1 envMap) f)
  | _, _, _, envMap, .consumeFirstM K l p mk =>
      .consumeFirstM K (substExpr envMap l) (substCompExpr (liftEnv1 envMap) p) (substExpr (liftEnv1 envMap) mk)
  | _, _, _, envMap, .foldM K l z f =>
      .foldM K (substExpr envMap l) (substExpr envMap z) (substCompExpr (liftEnv2 envMap) f)

private theorem evalEnvMap_exprWk1 {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {a : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (x : a.denote) (ρ : Env Δ),
      evalEnvMap (fun ⦃_⦄ v => exprWk1 (envMap v)) (.cons x ρ) = evalEnvMap envMap ρ
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, _, envMap, x, ρ => by
    dsimp only [evalEnvMap, exprWk1]
    congr 1
    · exact Expr.renameM_eval (envMap .zero) fun _ _ => rfl
    · exact evalEnvMap_exprWk1 (fun ⦃_⦄ v => envMap (.succ v)) x ρ

private theorem evalEnvMap_liftEnv1 {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {a : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (x : a.denote) (ρ : Env Δ) :
    evalEnvMap (liftEnv1 envMap) (.cons x ρ) = .cons x (evalEnvMap envMap ρ) :=
  congrArg (Env.cons x) (evalEnvMap_exprWk1 envMap x ρ)

private theorem evalEnvMap_liftEnv2 {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {a b : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (x : a.denote) (y : b.denote) (ρ : Env Δ) :
    evalEnvMap (liftEnv2 envMap) (.cons x (.cons y ρ)) =
      .cons x (.cons y (evalEnvMap envMap ρ)) := by
  have h2 : liftEnv2 (a := a) (b := b) envMap = liftEnv1 (liftEnv1 envMap) := by
    funext u v
    rcases v with _ | _ | v <;> rfl
  rw [h2, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1]

theorem isWireOnly_liftEnv2 {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {a b : Ty S}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (h : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), isWireOnly (liftEnv2 envMap v) = true
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ v) =>
      (isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans (h v))

theorem noOpExpr_liftEnv2 {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {a b : Ty S}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (h : ∀ ⦃u⦄ (v : Var Γ u), noOpExpr (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), noOpExpr (liftEnv2 envMap v) = true
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ v) =>
      (RedFSAuthBody.noOpExpr_renameM _ _).trans ((RedFSAuthBody.noOpExpr_renameM _ _).trans (h v))

/-- `exprWork` is invariant under `substExpr` whenever every substituted expression is op-free. -/
theorem exprWork_substExpr_noOp {S : Sig} {O : Ops S} (wf : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), noOpExpr (envMap v) = true) →
      (e : Expr O Γ t) → (ρ : Env Δ) →
      exprWork wf (substExpr envMap e) ρ = exprWork wf e (evalEnvMap envMap ρ)
  | _, _, _, envMap, hNo, .var v, ρ => exprWork_of_noOpExpr wf (envMap v) (hNo v) ρ
  | _, _, _, _, _, .unit, _ | _, _, _, _, _, .bool _, _ | _, _, _, _, _, .nat _, _
  | _, _, _, _, _, .none, _ | _, _, _, _, _, .nil, _ => rfl
  | _, _, _, envMap, hNo, .add a b, ρ | _, _, _, envMap, hNo, .sub a b, ρ
  | _, _, _, envMap, hNo, .lt a b, ρ | _, _, _, envMap, hNo, .eqN a b, ρ
  | _, _, _, envMap, hNo, .and a b, ρ | _, _, _, envMap, hNo, .pair a b, ρ
  | _, _, _, envMap, hNo, .cons a b, ρ | _, _, _, envMap, hNo, .take a b, ρ
  | _, _, _, envMap, hNo, .appendL _ a b, ρ | _, _, _, envMap, hNo, .tget a b, ρ => by
    simp only [substExpr, exprWork, exprWork_substExpr_noOp wf envMap hNo a ρ,
      exprWork_substExpr_noOp wf envMap hNo b ρ]
  | _, _, _, envMap, hNo, .mulK _ a, ρ | _, _, _, envMap, hNo, .divK _ a, ρ
  | _, _, _, envMap, hNo, .modK _ a, ρ | _, _, _, envMap, hNo, .not a, ρ
  | _, _, _, envMap, hNo, .fst a, ρ | _, _, _, envMap, hNo, .snd a, ρ
  | _, _, _, envMap, hNo, .inl a, ρ | _, _, _, envMap, hNo, .inr a, ρ
  | _, _, _, envMap, hNo, .some a, ρ | _, _, _, envMap, hNo, .len a, ρ
  | _, _, _, envMap, hNo, .tconst a, ρ => by
    simp only [substExpr, exprWork, exprWork_substExpr_noOp wf envMap hNo a ρ]
  | _, _, _, envMap, hNo, .op _ a, ρ => by
    simp only [substExpr, exprWork, substExpr_eval, exprWork_substExpr_noOp wf envMap hNo a ρ]
  | _, _, _, envMap, hNo, .ite c a b, ρ | _, _, _, envMap, hNo, .tset c a b, ρ => by
    simp only [substExpr, exprWork, exprWork_substExpr_noOp wf envMap hNo c ρ,
      exprWork_substExpr_noOp wf envMap hNo a ρ,
      exprWork_substExpr_noOp wf envMap hNo b ρ]
  | _, _, _, envMap, hNo, .caseOpt e n s, ρ => by
    simp only [substExpr, exprWork, substExpr_eval, exprWork_substExpr_noOp wf envMap hNo e ρ]
    cases e.eval (evalEnvMap envMap ρ) with
    | none => simp [exprWork_substExpr_noOp wf envMap hNo n ρ]
    | some x =>
      dsimp only [Option.elim]
      rw [exprWork_substExpr_noOp wf (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo) s
        (.cons x ρ), evalEnvMap_liftEnv1]
  | _, _, _, envMap, hNo, .caseSum e l r, ρ => by
    simp only [substExpr, exprWork, substExpr_eval, exprWork_substExpr_noOp wf envMap hNo e ρ]
    cases e.eval (evalEnvMap envMap ρ) with
    | inl x =>
      dsimp only [Sum.elim]
      rw [exprWork_substExpr_noOp wf (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo) l
        (.cons x ρ), evalEnvMap_liftEnv1]
    | inr y =>
      dsimp only [Sum.elim]
      rw [exprWork_substExpr_noOp wf (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo) r
        (.cons y ρ), evalEnvMap_liftEnv1]
  | _, _, _, envMap, hNo, .letE e b, ρ => by
    simp only [substExpr, exprWork, substExpr_eval, exprWork_substExpr_noOp wf envMap hNo e ρ]
    rw [exprWork_substExpr_noOp wf (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo) b
      (.cons (e.eval (evalEnvMap envMap ρ)) ρ), evalEnvMap_liftEnv1]
  | _, _, _, envMap, hNo, .findB K l p, ρ
  | _, _, _, envMap, hNo, .anyB K l p, ρ
  | _, _, _, envMap, hNo, .mapB K l p, ρ => by
    have hp : (fun x => exprWork wf (substExpr (liftEnv1 envMap) p) (.cons x ρ)) =
        (fun x => exprWork wf p (.cons x (evalEnvMap envMap ρ))) :=
      funext fun x => by
        rw [exprWork_substExpr_noOp wf (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo) p
          (.cons x ρ), evalEnvMap_liftEnv1]
    simp only [substExpr, exprWork, substExpr_eval, exprWork_substExpr_noOp wf envMap hNo l ρ, hp]
  | _, _, _, envMap, hNo, .foldrB K l z f, ρ => by
    have hfEval : (fun y acc => (substExpr (liftEnv2 envMap) f).eval (.cons y (.cons acc ρ))) =
        (fun y acc => f.eval (.cons y (.cons acc (evalEnvMap envMap ρ)))) :=
      funext fun y => funext fun acc => by rw [substExpr_eval, evalEnvMap_liftEnv2]
    have hfWork : (fun y acc => exprWork wf (substExpr (liftEnv2 envMap) f) (.cons y (.cons acc ρ))) =
        (fun y acc => exprWork wf f (.cons y (.cons acc (evalEnvMap envMap ρ)))) :=
      funext fun y => funext fun acc => by
        rw [exprWork_substExpr_noOp wf (liftEnv2 envMap) (noOpExpr_liftEnv2 hNo) f
          (.cons y (.cons acc ρ)), evalEnvMap_liftEnv2]
    dsimp only [substExpr, exprWork]
    rw [substExpr_eval envMap l ρ, substExpr_eval envMap z ρ, exprWork_substExpr_noOp wf envMap hNo l ρ,
      exprWork_substExpr_noOp wf envMap hNo z ρ, hfEval, hfWork]

theorem wireEval_substCompExpr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O I Γ t) (ρ : Env Δ),
      wireEval (substCompExpr envMap c) ρ = wireEval c (evalEnvMap envMap ρ)
  | _, _, _, envMap, .ret e, ρ => by simp only [substCompExpr, wireEval, substExpr_eval]
  | _, _, _, envMap, .sample s e, ρ => by simp only [substCompExpr, wireEval, substExpr_eval]
  | _, _, _, envMap, .query g e, ρ => by dsimp only [substCompExpr, wireEval]; rw [substExpr_eval]
  | _, _, _, envMap, .bind c k, ρ => by
    simp only [substCompExpr, wireEval, wireEval_substCompExpr envMap c ρ]
    exact bind_congr fun x => by rw [wireEval_substCompExpr (liftEnv1 envMap) k (.cons x ρ), evalEnvMap_liftEnv1]
  | _, _, _, envMap, .ite b c d, ρ => by
    simp only [substCompExpr, wireEval, substExpr_eval,
      wireEval_substCompExpr envMap c ρ, wireEval_substCompExpr envMap d ρ]
  | _, _, _, envMap, .caseOpt e n s, ρ => by
    simp only [substCompExpr, wireEval, substExpr_eval]
    cases e.eval (evalEnvMap envMap ρ) with
    | none => exact wireEval_substCompExpr envMap n ρ
    | some x =>
      dsimp only
      rw [wireEval_substCompExpr (liftEnv1 envMap) s (.cons x ρ), evalEnvMap_liftEnv1]
  | _, _, _, envMap, .caseSum e l r, ρ => by
    simp only [substCompExpr, wireEval, substExpr_eval]
    cases e.eval (evalEnvMap envMap ρ) with
    | inl x =>
      dsimp only
      rw [wireEval_substCompExpr (liftEnv1 envMap) l (.cons x ρ), evalEnvMap_liftEnv1]
    | inr y =>
      dsimp only
      rw [wireEval_substCompExpr (liftEnv1 envMap) r (.cons y ρ), evalEnvMap_liftEnv1]
  | _, _, _, envMap, .iter n e body, ρ => by
    have hb : (fun a => wireEval (substCompExpr (liftEnv1 envMap) body) (.cons a ρ)) =
        (fun a => wireEval body (.cons a (evalEnvMap envMap ρ))) :=
      funext fun a => by rw [wireEval_substCompExpr (liftEnv1 envMap) body (.cons a ρ), evalEnvMap_liftEnv1]
    simp only [substCompExpr, wireEval, substExpr_eval, hb]
  | _, _, _, envMap, .findM K l p, ρ => by
    have hp : (fun x => wireEval (substCompExpr (liftEnv1 envMap) p) (.cons x ρ)) =
        (fun x => wireEval p (.cons x (evalEnvMap envMap ρ))) :=
      funext fun x => by rw [wireEval_substCompExpr (liftEnv1 envMap) p (.cons x ρ), evalEnvMap_liftEnv1]
    simp only [substCompExpr, wireEval, substExpr_eval, hp]
  | _, _, _, envMap, .anyM K l p, ρ => by
    have hp : (fun x => wireEval (substCompExpr (liftEnv1 envMap) p) (.cons x ρ)) =
        (fun x => wireEval p (.cons x (evalEnvMap envMap ρ))) :=
      funext fun x => by rw [wireEval_substCompExpr (liftEnv1 envMap) p (.cons x ρ), evalEnvMap_liftEnv1]
    simp only [substCompExpr, wireEval, substExpr_eval, hp]
  | _, _, _, envMap, .mapM K l f, ρ => by
    have hf : (fun x => wireEval (substCompExpr (liftEnv1 envMap) f) (.cons x ρ)) =
        (fun x => wireEval f (.cons x (evalEnvMap envMap ρ))) :=
      funext fun x => by rw [wireEval_substCompExpr (liftEnv1 envMap) f (.cons x ρ), evalEnvMap_liftEnv1]
    simp only [substCompExpr, wireEval, substExpr_eval, hf]
  | _, _, _, envMap, .consumeFirstM K l p mk, ρ => by
    have hp : (fun x => wireEval (substCompExpr (liftEnv1 envMap) p) (.cons x ρ)) =
        (fun x => wireEval p (.cons x (evalEnvMap envMap ρ))) :=
      funext fun x => by rw [wireEval_substCompExpr (liftEnv1 envMap) p (.cons x ρ), evalEnvMap_liftEnv1]
    have hmk : (fun x => (substExpr (liftEnv1 envMap) mk).eval (.cons x ρ)) =
        (fun x => mk.eval (.cons x (evalEnvMap envMap ρ))) :=
      funext fun x => by rw [substExpr_eval, evalEnvMap_liftEnv1]
    dsimp only [substCompExpr, wireEval]
    rw [substExpr_eval envMap l ρ, hp, hmk]
  | _, _, _, envMap, .foldM K l z f, ρ => by
    have hf : (fun x acc => wireEval (substCompExpr (liftEnv2 envMap) f) (.cons x (.cons acc ρ))) =
        (fun x acc => wireEval f (.cons x (.cons acc (evalEnvMap envMap ρ)))) :=
      funext fun x => funext fun acc => by
        rw [wireEval_substCompExpr (liftEnv2 envMap) f (.cons x (.cons acc ρ)), evalEnvMap_liftEnv2]
    simp only [substCompExpr, wireEval, substExpr_eval, hf]

theorem envFitsW_evalEnvMap_wire {S : Sig} {O : Ops S} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) →
      ∀ {ρ : Env Δ}, EnvFitsW w enc ρ → EnvFitsW w enc (evalEnvMap envMap ρ)
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, envMap, hw, _, hρ =>
      ⟨exprFitsW_val w enc (envMap .zero) _ hρ (exprFitsW_of_isWireOnly w enc (envMap .zero) (hw .zero) _),
       envFitsW_evalEnvMap_wire w enc (fun _ v => envMap (.succ v))
        (fun _ v => hw (.succ v)) hρ⟩

theorem compFitsW_substCompExpr_wire {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) →
      (c : Comp O I Γ t) → (ρ : Env Δ) →
      compFitsW w enc A c (evalEnvMap envMap ρ) →
      compFitsW w enc A (substCompExpr envMap c) ρ
  | _, _, _, envMap, hw, .ret e, ρ, hc =>
      exprFitsW_substExpr w enc envMap e ρ (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hw v) ρ) hc
  | _, _, _, envMap, hw, .sample s e, ρ, hc => by
      dsimp only [substCompExpr, compFitsW] at hc ⊢
      rw [substExpr_eval]
      exact ⟨exprFitsW_substExpr w enc envMap e ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hw v) ρ) hc.1, hc.2⟩
  | _, _, _, envMap, hw, .query g e, ρ, hc => by
      dsimp only [substCompExpr, compFitsW] at hc ⊢
      rw [substExpr_eval]
      exact ⟨exprFitsW_substExpr w enc envMap e ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hw v) ρ) hc.1, hc.2⟩
  | _, _, _, envMap, hw, .bind c k, ρ, hc => by
      dsimp only [substCompExpr, compFitsW] at hc ⊢
      rw [wireEval_substCompExpr envMap c ρ]
      refine ⟨compFitsW_substCompExpr_wire w enc A envMap hw c ρ hc.1, fun x hx => ?_⟩
      have hxk := hc.2 x hx
      refine ⟨hxk.1, ?_⟩
      have h1 := hxk.2
      rw [← evalEnvMap_liftEnv1 envMap x ρ] at h1
      exact compFitsW_substCompExpr_wire w enc A (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) k (.cons x ρ) h1
  | _, _, _, envMap, hw, .ite b c d, ρ, hc => by
      dsimp only [substCompExpr, compFitsW] at hc ⊢
      rw [substExpr_eval]
      refine ⟨exprFitsW_substExpr w enc envMap b ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hw v) ρ) hc.1, ?_⟩
      cases hb : b.eval (evalEnvMap envMap ρ)
      · rw [hb] at hc
        exact compFitsW_substCompExpr_wire w enc A envMap hw d ρ hc.2
      · rw [hb] at hc
        exact compFitsW_substCompExpr_wire w enc A envMap hw c ρ hc.2
  | _, _, _, envMap, hw, .caseOpt e n s, ρ, hc => by
      dsimp only [substCompExpr, compFitsW] at hc ⊢
      rw [substExpr_eval]
      refine ⟨exprFitsW_substExpr w enc envMap e ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hw v) ρ) hc.1, ?_⟩
      cases he : e.eval (evalEnvMap envMap ρ) with
      | none =>
        rw [he] at hc
        exact compFitsW_substCompExpr_wire w enc A envMap hw n ρ hc.2
      | some x =>
        rw [he] at hc
        dsimp only at hc ⊢
        have h1 := hc.2
        rw [← evalEnvMap_liftEnv1 envMap x ρ] at h1
        exact compFitsW_substCompExpr_wire w enc A (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) s (.cons x ρ) h1
  | _, _, _, envMap, hw, .caseSum e l r, ρ, hc => by
      dsimp only [substCompExpr, compFitsW] at hc ⊢
      rw [substExpr_eval]
      refine ⟨exprFitsW_substExpr w enc envMap e ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hw v) ρ) hc.1, ?_⟩
      cases he : e.eval (evalEnvMap envMap ρ) with
      | inl x =>
        rw [he] at hc
        dsimp only at hc ⊢
        have h1 := hc.2
        rw [← evalEnvMap_liftEnv1 envMap x ρ] at h1
        exact compFitsW_substCompExpr_wire w enc A (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) l (.cons x ρ) h1
      | inr y =>
        rw [he] at hc
        dsimp only at hc ⊢
        have h1 := hc.2
        rw [← evalEnvMap_liftEnv1 envMap y ρ] at h1
        exact compFitsW_substCompExpr_wire w enc A (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) r (.cons y ρ) h1
  | _, _, _, envMap, hw, .iter n e body, ρ, hc => by
      have hb : (fun a => wireEval (substCompExpr (liftEnv1 envMap) body) (.cons a ρ)) =
          (fun a => wireEval body (.cons a (evalEnvMap envMap ρ))) :=
        funext fun a => by rw [wireEval_substCompExpr (liftEnv1 envMap) body (.cons a ρ), evalEnvMap_liftEnv1]
      dsimp only [substCompExpr, compFitsW] at hc ⊢
      rw [substExpr_eval, hb]
      refine ⟨hc.1, exprFitsW_substExpr w enc envMap e ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hw v) ρ) hc.2.1,
        fun j hj a ha => ?_⟩
      have hja := hc.2.2 j hj a ha
      refine ⟨hja.1, ?_⟩
      have h1 := hja.2
      rw [← evalEnvMap_liftEnv1 envMap a ρ] at h1
      exact compFitsW_substCompExpr_wire w enc A (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) body (.cons a ρ) h1
  | _, _, _, envMap, hw, .findM K l p, ρ, hc
  | _, _, _, envMap, hw, .anyM K l p, ρ, hc
  | _, _, _, envMap, hw, .mapM K l p, ρ, hc => by
      dsimp only [substCompExpr, compFitsW] at hc ⊢
      rw [substExpr_eval]
      refine ⟨hc.1, exprFitsW_substExpr w enc envMap l ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hw v) ρ) hc.2.1, fun x hx => ?_⟩
      have h1 := hc.2.2 x hx
      rw [← evalEnvMap_liftEnv1 envMap x ρ] at h1
      exact compFitsW_substCompExpr_wire w enc A (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) p (.cons x ρ) h1
  | _, _, _, envMap, hw, .consumeFirstM K l p mk, ρ, hc => by
      dsimp only [substCompExpr, compFitsW] at hc ⊢
      rw [substExpr_eval]
      refine ⟨hc.1, exprFitsW_substExpr w enc envMap l ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hw v) ρ) hc.2.1, fun x hx => ?_⟩
      have h1 := hc.2.2 x hx
      rw [← evalEnvMap_liftEnv1 envMap x ρ] at h1
      exact ⟨compFitsW_substCompExpr_wire w enc A (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) p (.cons x ρ) h1.1,
        exprFitsW_substExpr w enc (liftEnv1 envMap) mk (.cons x ρ)
          (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (isWireOnly_liftEnv1 hw v) _) h1.2⟩
  | _, _, _, envMap, hw, .foldM K l z f, ρ, hc => by
      have hf : (fun x acc => wireEval (substCompExpr (liftEnv2 envMap) f) (.cons x (.cons acc ρ))) =
          (fun x acc => wireEval f (.cons x (.cons acc (evalEnvMap envMap ρ)))) :=
        funext fun x => funext fun acc => by
          rw [wireEval_substCompExpr (liftEnv2 envMap) f (.cons x (.cons acc ρ)), evalEnvMap_liftEnv2]
      dsimp only [substCompExpr, compFitsW] at hc ⊢
      rw [substExpr_eval, substExpr_eval, hf]
      refine ⟨hc.1, exprFitsW_substExpr w enc envMap l ρ
        (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hw v) ρ) hc.2.1,
        exprFitsW_substExpr w enc envMap z ρ (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hw v) ρ) hc.2.2.1,
        fun j hj x hx acc hacc => ?_⟩
      have hja := hc.2.2.2 j hj x hx acc hacc
      refine ⟨hja.1, ?_⟩
      have h1 := hja.2
      rw [← evalEnvMap_liftEnv2 envMap x acc ρ] at h1
      exact compFitsW_substCompExpr_wire w enc A (liftEnv2 envMap) (isWireOnly_liftEnv2 hw) f
        (.cons x (.cons acc ρ)) h1

theorem dynX_substCompExpr_noOp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (W : SiteD O I) : ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), noOpExpr (envMap v) = true) →
      (c : Comp O I Γ t) → (ρ : Env Δ) →
      dynX A W (substCompExpr envMap c) ρ = dynX A W c (evalEnvMap envMap ρ)
  | _, _, _, envMap, hNo, .ret e, ρ => exprWork_substExpr_noOp W.f envMap hNo e ρ
  | _, _, _, envMap, hNo, .sample s e, ρ => by
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo e ρ]
  | _, _, _, envMap, hNo, .query g e, ρ => by
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo e ρ]
  | _, _, _, envMap, hNo, .bind c k, ρ => by
      have hk : (fun x => dynX A W (substCompExpr (liftEnv1 envMap) k) (.cons x ρ)) =
          (fun x => dynX A W k (.cons x (evalEnvMap envMap ρ))) :=
        funext fun x => by
          rw [dynX_substCompExpr_noOp A W (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo)
            k (.cons x ρ), evalEnvMap_liftEnv1]
      simp only [substCompExpr, dynX, wireEval_substCompExpr envMap c ρ,
        dynX_substCompExpr_noOp A W envMap hNo c ρ, hk]
  | _, _, _, envMap, hNo, .ite b c d, ρ => by
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo b ρ,
        dynX_substCompExpr_noOp A W envMap hNo c ρ, dynX_substCompExpr_noOp A W envMap hNo d ρ]
  | _, _, _, envMap, hNo, .caseOpt e n s, ρ => by
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo e ρ]
      cases e.eval (evalEnvMap envMap ρ) with
      | none => simp [dynX_substCompExpr_noOp A W envMap hNo n ρ]
      | some x =>
        dsimp only [Option.elim]
        rw [dynX_substCompExpr_noOp A W (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo)
          s (.cons x ρ), evalEnvMap_liftEnv1]
  | _, _, _, envMap, hNo, .caseSum e l r, ρ => by
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo e ρ]
      cases e.eval (evalEnvMap envMap ρ) with
      | inl x =>
        dsimp only [Sum.elim]
        rw [dynX_substCompExpr_noOp A W (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo)
          l (.cons x ρ), evalEnvMap_liftEnv1]
      | inr y =>
        dsimp only [Sum.elim]
        rw [dynX_substCompExpr_noOp A W (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo)
          r (.cons y ρ), evalEnvMap_liftEnv1]
  | _, _, _, envMap, hNo, .iter n e body, ρ => by
      have hbW : (fun a => wireEval (substCompExpr (liftEnv1 envMap) body) (.cons a ρ)) =
          (fun a => wireEval body (.cons a (evalEnvMap envMap ρ))) :=
        funext fun a => by rw [wireEval_substCompExpr (liftEnv1 envMap) body (.cons a ρ), evalEnvMap_liftEnv1]
      dsimp only [substCompExpr, dynX]
      rw [exprWork_substExpr_noOp W.f envMap hNo e ρ, substExpr_eval]
      refine congrArg (_ + ·) (congrArg (n * ·) (congrArg sSup (Set.ext fun v => ?_)))
      exact exists_congr fun _ => and_congr_right fun _ => by
        rw [hbW]
        exact exists_congr fun a => and_congr_right fun _ => by
          rw [dynX_substCompExpr_noOp A W (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo)
            body (.cons a ρ), evalEnvMap_liftEnv1]
  | _, _, _, envMap, hNo, .findM K l p, ρ
  | _, _, _, envMap, hNo, .anyM K l p, ρ
  | _, _, _, envMap, hNo, .mapM K l p, ρ => by
      have hp : (fun x => dynX A W (substCompExpr (liftEnv1 envMap) p) (.cons x ρ)) =
          (fun x => dynX A W p (.cons x (evalEnvMap envMap ρ))) :=
        funext fun x => by
          rw [dynX_substCompExpr_noOp A W (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo)
            p (.cons x ρ), evalEnvMap_liftEnv1]
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo l ρ, hp]
  | _, _, _, envMap, hNo, .consumeFirstM K l p mk, ρ => by
      have hp : (fun x => dynX A W (substCompExpr (liftEnv1 envMap) p) (.cons x ρ) +
            exprWork W.f (substExpr (liftEnv1 envMap) mk) (.cons x ρ)) =
          (fun x => dynX A W p (.cons x (evalEnvMap envMap ρ)) +
            exprWork W.f mk (.cons x (evalEnvMap envMap ρ))) :=
        funext fun x => by
          rw [dynX_substCompExpr_noOp A W (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo) p (.cons x ρ),
            exprWork_substExpr_noOp W.f (liftEnv1 envMap) (RedFSAuthBody.noOpExpr_liftEnv1 hNo) mk (.cons x ρ),
            evalEnvMap_liftEnv1]
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo l ρ, hp]
  | _, _, _, envMap, hNo, .foldM K l z f, ρ => by
      have hfW : (fun x acc => wireEval (substCompExpr (liftEnv2 envMap) f) (.cons x (.cons acc ρ))) =
          (fun x acc => wireEval f (.cons x (.cons acc (evalEnvMap envMap ρ)))) :=
        funext fun x => funext fun acc => by
          rw [wireEval_substCompExpr (liftEnv2 envMap) f (.cons x (.cons acc ρ)), evalEnvMap_liftEnv2]
      dsimp only [substCompExpr, dynX]
      rw [exprWork_substExpr_noOp W.f envMap hNo l ρ, exprWork_substExpr_noOp W.f envMap hNo z ρ,
        substExpr_eval, substExpr_eval]
      refine congrArg ((exprWork W.f l (evalEnvMap envMap ρ) + exprWork W.f z (evalEnvMap envMap ρ)) + ·)
        (congrArg (K * ·) (congrArg sSup (Set.ext fun v => ?_)))
      exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun x =>
        and_congr_right fun _ => by
          rw [hfW]
          exact exists_congr fun acc => and_congr_right fun _ => by
            rw [dynX_substCompExpr_noOp A W (liftEnv2 envMap) (noOpExpr_liftEnv2 hNo) f
              (.cons x (.cons acc ρ)), evalEnvMap_liftEnv2]

/-- `SessOK` transfers along `substCompExpr envMap` for any `isWireOnly` environment map. -/
theorem SessOK.substCompExpr_wire {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Wd : SiteD O J}
    {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (hw : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    {P : Env Γ → Prop} {c : Comp O J Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd (fun ρ => P (evalEnvMap envMap ρ)) (substCompExpr envMap c)
      (fun ρ y => Q (evalEnvMap envMap ρ) y) B where
  fits ρ hp hρ :=
    compFitsW_substCompExpr_wire w enc A envMap hw c ρ
      (h.fits (evalEnvMap envMap ρ) hp (envFitsW_evalEnvMap_wire w enc envMap hw hρ))
  post ρ hp hρ y hy := by
    rw [wireEval_substCompExpr] at hy
    exact h.post (evalEnvMap envMap ρ) hp (envFitsW_evalEnvMap_wire w enc envMap hw hρ) y hy
  dyn ρ hp hρ := by
    rw [dynX_substCompExpr_noOp A Wd envMap (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (hw v)) c ρ]
    exact h.dyn (evalEnvMap envMap ρ) hp (envFitsW_evalEnvMap_wire w enc envMap hw hρ)

/-! ### Syntactic commutation of `liftReE` with `substCompExpr` on `isWireOnly` maps -/

private theorem isWireOnly_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) (h : isWireOnly e = true) : isWireOnly (inlOpsE (O₂ := O₂) e) = true := by
  induction e with
  | var _ | unit | none | bool _ => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih => exact ih h
  | pair _ _ iha ihb | and _ _ iha ihb | letE _ _ iha ihb =>
      simp only [isWireOnly, inlOpsE, Bool.and_eq_true] at h ⊢
      exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc =>
      simp only [isWireOnly, inlOpsE, Bool.and_eq_true] at h ⊢
      exact ⟨⟨iha h.1.1, ihb h.1.2⟩, ihc h.2⟩
  | _ => nomatch h

private theorem inlOpsE_renameM {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O₁ Γ t),
      inlOpsE (O₂ := O₂) (e.renameM ξ) = (inlOpsE (O₂ := O₂) e).renameM ξ
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .fst a | _, _, _, ξ, .snd a | _, _, _, ξ, .inl a | _, _, _, ξ, .inr a
  | _, _, _, ξ, .some a | _, _, _, ξ, .not a | _, _, _, ξ, .len a
  | _, _, _, ξ, .mulK _ a | _, _, _, ξ, .divK _ a | _, _, _, ξ, .modK _ a
  | _, _, _, ξ, .tconst a => by
      simp [Expr.renameM, inlOpsE, inlOpsE_renameM (O₂ := O₂) ξ a]
  | _, _, _, ξ, .op o a =>
      congrArg (Expr.op (O := Ops.sum O₁ O₂) (.inl o)) (inlOpsE_renameM (O₂ := O₂) ξ a)
  | _, _, _, ξ, .pair a b | _, _, _, ξ, .add a b | _, _, _, ξ, .sub a b
  | _, _, _, ξ, .lt a b | _, _, _, ξ, .eqN a b | _, _, _, ξ, .and a b
  | _, _, _, ξ, .cons a b | _, _, _, ξ, .take a b | _, _, _, ξ, .appendL _ a b
  | _, _, _, ξ, .tget a b => by
      simp [Expr.renameM, inlOpsE, inlOpsE_renameM (O₂ := O₂) ξ a, inlOpsE_renameM (O₂ := O₂) ξ b]
  | _, _, _, ξ, .ite a b c | _, _, _, ξ, .tset a b c => by
      simp [Expr.renameM, inlOpsE, inlOpsE_renameM (O₂ := O₂) ξ a,
        inlOpsE_renameM (O₂ := O₂) ξ b, inlOpsE_renameM (O₂ := O₂) ξ c]
  | _, _, _, ξ, .letE a b | _, _, _, ξ, .findB _ a b | _, _, _, ξ, .anyB _ a b
  | _, _, _, ξ, .mapB _ a b => by
      simp [Expr.renameM, inlOpsE, inlOpsE_renameM (O₂ := O₂) ξ a, inlOpsE_renameM (O₂ := O₂) (liftRen ξ) b]
  | _, _, _, ξ, .caseOpt a b c => by
      simp [Expr.renameM, inlOpsE, inlOpsE_renameM (O₂ := O₂) ξ a,
        inlOpsE_renameM (O₂ := O₂) ξ b, inlOpsE_renameM (O₂ := O₂) (liftRen ξ) c]
  | _, _, _, ξ, .caseSum a b c => by
      simp [Expr.renameM, inlOpsE, inlOpsE_renameM (O₂ := O₂) ξ a,
        inlOpsE_renameM (O₂ := O₂) (liftRen ξ) b, inlOpsE_renameM (O₂ := O₂) (liftRen ξ) c]
  | _, _, _, ξ, .foldrB _ a b c => by
      simp [Expr.renameM, inlOpsE, inlOpsE_renameM (O₂ := O₂) ξ a, inlOpsE_renameM (O₂ := O₂) ξ b,
        inlOpsE_renameM (O₂ := O₂) (liftRen (liftRen ξ)) c]

private theorem liftEnv1_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {Γ Δ : List (Ty S)} {a : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) : (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (liftEnv1 (a := a) envMap v)) =
      liftEnv1 (a := a) (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (envMap v)) := by
  funext u v
  cases v with
  | zero => rfl
  | succ v => exact inlOpsE_renameM (O₂ := O₂) _ (envMap v)

private theorem liftEnv2_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {Γ Δ : List (Ty S)} {a b : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) :
    (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (liftEnv2 (a := a) (b := b) envMap v)) =
      liftEnv2 (a := a) (b := b) (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (envMap v)) := by
  have h1 : liftEnv2 (a := a) (b := b) envMap = liftEnv1 (liftEnv1 envMap) := by
    funext u v; rcases v with _ | _ | v <;> rfl
  have h2 : liftEnv2 (a := a) (b := b) (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (envMap v)) =
      liftEnv1 (liftEnv1 (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (envMap v))) := by
    funext u v; rcases v with _ | _ | v <;> rfl
  rw [h1, h2, liftEnv1_inlOpsE, liftEnv1_inlOpsE]

private theorem inlOpsE_substExpr {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) (e : Expr O₁ Γ t),
      inlOpsE (O₂ := O₂) (substExpr envMap e) =
        substExpr (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (envMap v)) (inlOpsE (O₂ := O₂) e)
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, envMap, .fst a | _, _, _, envMap, .snd a | _, _, _, envMap, .inl a
  | _, _, _, envMap, .inr a | _, _, _, envMap, .some a | _, _, _, envMap, .not a
  | _, _, _, envMap, .len a | _, _, _, envMap, .mulK _ a
  | _, _, _, envMap, .divK _ a | _, _, _, envMap, .modK _ a | _, _, _, envMap, .tconst a => by
      simp [substExpr, inlOpsE, inlOpsE_substExpr (O₂ := O₂) envMap a]
  | _, _, _, envMap, .op o a =>
      congrArg (Expr.op (O := Ops.sum O₁ O₂) (.inl o)) (inlOpsE_substExpr (O₂ := O₂) envMap a)
  | _, _, _, envMap, .pair a b | _, _, _, envMap, .add a b | _, _, _, envMap, .sub a b
  | _, _, _, envMap, .lt a b | _, _, _, envMap, .eqN a b | _, _, _, envMap, .and a b
  | _, _, _, envMap, .cons a b | _, _, _, envMap, .take a b | _, _, _, envMap, .appendL _ a b
  | _, _, _, envMap, .tget a b => by
      simp [substExpr, inlOpsE, inlOpsE_substExpr (O₂ := O₂) envMap a, inlOpsE_substExpr (O₂ := O₂) envMap b]
  | _, _, _, envMap, .ite a b c | _, _, _, envMap, .tset a b c => by
      simp [substExpr, inlOpsE, inlOpsE_substExpr (O₂ := O₂) envMap a,
        inlOpsE_substExpr (O₂ := O₂) envMap b, inlOpsE_substExpr (O₂ := O₂) envMap c]
  | _, _, _, envMap, .letE a b | _, _, _, envMap, .findB _ a b | _, _, _, envMap, .anyB _ a b
  | _, _, _, envMap, .mapB _ a b => by
      simp only [substExpr, inlOpsE, inlOpsE_substExpr (O₂ := O₂) envMap a,
        inlOpsE_substExpr (O₂ := O₂) (liftEnv1 envMap) b, liftEnv1_inlOpsE]
  | _, _, _, envMap, .caseOpt a b c => by
      simp only [substExpr, inlOpsE, inlOpsE_substExpr (O₂ := O₂) envMap a, inlOpsE_substExpr (O₂ := O₂) envMap b,
        inlOpsE_substExpr (O₂ := O₂) (liftEnv1 envMap) c, liftEnv1_inlOpsE]
  | _, _, _, envMap, .caseSum a b c => by
      simp only [substExpr, inlOpsE, inlOpsE_substExpr (O₂ := O₂) envMap a,
        inlOpsE_substExpr (O₂ := O₂) (liftEnv1 envMap) b,
        inlOpsE_substExpr (O₂ := O₂) (liftEnv1 envMap) c,
        liftEnv1_inlOpsE]
  | _, _, _, envMap, .foldrB _ a b c => by
      simp only [substExpr, inlOpsE, inlOpsE_substExpr (O₂ := O₂) envMap a, inlOpsE_substExpr (O₂ := O₂) envMap b,
        inlOpsE_substExpr (O₂ := O₂) (liftEnv2 envMap) c, liftEnv2_inlOpsE]

private theorem qFree_of_noOpExpr {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (h : noOpExpr e = true) : qFree tbl e = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih | len _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | tconst _ ih => exact ih h
  | pair _ _ iha ihb | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb
  | mapB _ _ _ iha ihb =>
      simp only [noOpExpr, qFree, Bool.and_eq_true] at h ⊢
      exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc
  | caseSum _ _ _ iha ihb ihc | foldrB _ _ _ _ iha ihb ihc =>
      simp only [noOpExpr, qFree, Bool.and_eq_true] at h ⊢
      exact ⟨⟨iha h.1.1, ihb h.1.2⟩, ihc h.2⟩
  | op _ _ => nomatch h

private theorem qFree_of_isWireOnly {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (h : isWireOnly e = true) : qFree tbl e = true :=
  qFree_of_noOpExpr tbl e (noOpExpr_of_isWireOnly e h)

private theorem qFree_substExpr_wire {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) →
      (e : Expr O Γ t) → qFree tbl (substExpr envMap e) = qFree tbl e
  | _, _, _, envMap, hw, .var v => qFree_of_isWireOnly tbl (envMap v) (hw v)
  | _, _, _, _, _, .unit | _, _, _, _, _, .bool _ | _, _, _, _, _, .nat _
  | _, _, _, _, _, .none | _, _, _, _, _, .nil => rfl
  | _, _, _, envMap, hw, .fst a | _, _, _, envMap, hw, .snd a | _, _, _, envMap, hw, .inl a
  | _, _, _, envMap, hw, .inr a | _, _, _, envMap, hw, .some a | _, _, _, envMap, hw, .not a
  | _, _, _, envMap, hw, .len a | _, _, _, envMap, hw, .mulK _ a | _, _, _, envMap, hw, .divK _ a
  | _, _, _, envMap, hw, .modK _ a | _, _, _, envMap, hw, .tconst a =>
      qFree_substExpr_wire tbl envMap hw a
  | _, _, _, envMap, hw, .op o a => by
      simp only [substExpr, qFree, qFree_substExpr_wire tbl envMap hw a]
  | _, _, _, envMap, hw, .pair a b | _, _, _, envMap, hw, .add a b | _, _, _, envMap, hw, .sub a b
  | _, _, _, envMap, hw, .lt a b | _, _, _, envMap, hw, .eqN a b | _, _, _, envMap, hw, .and a b
  | _, _, _, envMap, hw, .cons a b | _, _, _, envMap, hw, .take a b
  | _, _, _, envMap, hw, .appendL _ a b | _, _, _, envMap, hw, .tget a b => by
      simp only [substExpr, qFree, qFree_substExpr_wire tbl envMap hw a, qFree_substExpr_wire tbl envMap hw b]
  | _, _, _, envMap, hw, .ite a b c | _, _, _, envMap, hw, .tset a b c => by
      simp only [substExpr, qFree, qFree_substExpr_wire tbl envMap hw a,
        qFree_substExpr_wire tbl envMap hw b, qFree_substExpr_wire tbl envMap hw c]
  | _, _, _, envMap, hw, .letE a b | _, _, _, envMap, hw, .findB _ a b
  | _, _, _, envMap, hw, .anyB _ a b | _, _, _, envMap, hw, .mapB _ a b => by
      simp only [substExpr, qFree, qFree_substExpr_wire tbl envMap hw a,
        qFree_substExpr_wire tbl (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) b]
  | _, _, _, envMap, hw, .caseOpt a b c => by
      simp only [substExpr, qFree, qFree_substExpr_wire tbl envMap hw a, qFree_substExpr_wire tbl envMap hw b,
        qFree_substExpr_wire tbl (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) c]
  | _, _, _, envMap, hw, .caseSum a b c => by
      simp only [substExpr, qFree, qFree_substExpr_wire tbl envMap hw a,
        qFree_substExpr_wire tbl (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) b,
        qFree_substExpr_wire tbl (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) c]
  | _, _, _, envMap, hw, .foldrB _ a b c => by
      simp only [substExpr, qFree, qFree_substExpr_wire tbl envMap hw a, qFree_substExpr_wire tbl envMap hw b,
        qFree_substExpr_wire tbl (liftEnv2 envMap) (isWireOnly_liftEnv2 hw) c]

private theorem liftRen_comp_eq {S : Sig} {Γ₁ Γ₂ Γ₃ : List (Ty S)} {a : Ty S}
    {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u} {ξ₃ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u}
    (h : ∀ ⦃u⦄ (v : Var Γ₁ u), ξ₂ (ξ₁ v) = ξ₃ v) :
    ∀ ⦃u⦄ (v : Var (a :: Γ₁) u), liftRen ξ₂ (liftRen ξ₁ v) = liftRen ξ₃ v
  | _, .zero => rfl
  | _, .succ v => congrArg Var.succ (h v)

private theorem expr_renameM_comp_eq {S : Sig} {O : Ops S} : ∀ {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S}
      {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u}
      {ξ₃ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u},
      (∀ ⦃u⦄ (v : Var Γ₁ u), ξ₂ (ξ₁ v) = ξ₃ v) →
      (e : Expr O Γ₁ t) →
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
      simp [Expr.renameM, expr_renameM_comp_eq h a]
  | _, _, _, _, _, _, _, h, .pair a b | _, _, _, _, _, _, _, h, .add a b
  | _, _, _, _, _, _, _, h, .sub a b | _, _, _, _, _, _, _, h, .lt a b
  | _, _, _, _, _, _, _, h, .eqN a b | _, _, _, _, _, _, _, h, .and a b
  | _, _, _, _, _, _, _, h, .cons a b | _, _, _, _, _, _, _, h, .take a b
  | _, _, _, _, _, _, _, h, .appendL _ a b | _, _, _, _, _, _, _, h, .tget a b => by
      simp [Expr.renameM, expr_renameM_comp_eq h a, expr_renameM_comp_eq h b]
  | _, _, _, _, _, _, _, h, .ite a b c | _, _, _, _, _, _, _, h, .tset a b c => by
      simp [Expr.renameM, expr_renameM_comp_eq h a, expr_renameM_comp_eq h b, expr_renameM_comp_eq h c]
  | _, _, _, _, _, _, _, h, .letE a b | _, _, _, _, _, _, _, h, .findB _ a b
  | _, _, _, _, _, _, _, h, .anyB _ a b | _, _, _, _, _, _, _, h, .mapB _ a b => by
      simp [Expr.renameM, expr_renameM_comp_eq h a, expr_renameM_comp_eq (liftRen_comp_eq h) b]
  | _, _, _, _, _, _, _, h, .caseOpt a b c => by
      simp [Expr.renameM, expr_renameM_comp_eq h a, expr_renameM_comp_eq h b,
        expr_renameM_comp_eq (liftRen_comp_eq h) c]
  | _, _, _, _, _, _, _, h, .caseSum a b c => by
      simp [Expr.renameM, expr_renameM_comp_eq h a, expr_renameM_comp_eq (liftRen_comp_eq h) b,
        expr_renameM_comp_eq (liftRen_comp_eq h) c]
  | _, _, _, _, _, _, _, h, .foldrB _ a b c => by
      simp [Expr.renameM, expr_renameM_comp_eq h a, expr_renameM_comp_eq h b,
        expr_renameM_comp_eq (liftRen_comp_eq (liftRen_comp_eq h)) c]

private theorem comp_renameM_comp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S} {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u}
      {ξ₃ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u},
      (∀ ⦃u⦄ (v : Var Γ₁ u), ξ₂ (ξ₁ v) = ξ₃ v) →
      (c : Comp O I Γ₁ t) →
      (c.renameM ξ₁).renameM ξ₂ = c.renameM ξ₃
  | _, _, _, _, _, _, _, h, .ret e => congrArg Comp.ret (expr_renameM_comp_eq h e)
  | _, _, _, _, _, _, _, h, .sample s e => congrArg (Comp.sample s) (expr_renameM_comp_eq h e)
  | _, _, _, _, _, _, _, h, .query g e => congrArg (Comp.query g) (expr_renameM_comp_eq h e)
  | _, _, _, _, _, _, _, h, .bind c k =>
      congrArg₂ Comp.bind (comp_renameM_comp_eq h c) (comp_renameM_comp_eq (liftRen_comp_eq h) k)
  | _, _, _, _, _, _, _, h, .ite b c d => by
      simp [Comp.renameM, expr_renameM_comp_eq h b, comp_renameM_comp_eq h c, comp_renameM_comp_eq h d]
  | _, _, _, _, _, _, _, h, .caseOpt e n s => by
      simp [Comp.renameM, expr_renameM_comp_eq h e, comp_renameM_comp_eq h n,
        comp_renameM_comp_eq (liftRen_comp_eq h) s]
  | _, _, _, _, _, _, _, h, .caseSum e l r => by
      simp [Comp.renameM, expr_renameM_comp_eq h e, comp_renameM_comp_eq (liftRen_comp_eq h) l,
        comp_renameM_comp_eq (liftRen_comp_eq h) r]
  | _, _, _, _, _, _, _, h, .iter n e body =>
      congrArg₂ (Comp.iter n) (expr_renameM_comp_eq h e) (comp_renameM_comp_eq (liftRen_comp_eq h) body)
  | _, _, _, _, _, _, _, h, .findM K l p =>
      congrArg₂ (Comp.findM K) (expr_renameM_comp_eq h l) (comp_renameM_comp_eq (liftRen_comp_eq h) p)
  | _, _, _, _, _, _, _, h, .anyM K l p =>
      congrArg₂ (Comp.anyM K) (expr_renameM_comp_eq h l) (comp_renameM_comp_eq (liftRen_comp_eq h) p)
  | _, _, _, _, _, _, _, h, .mapM K l f =>
      congrArg₂ (Comp.mapM K) (expr_renameM_comp_eq h l) (comp_renameM_comp_eq (liftRen_comp_eq h) f)
  | _, _, _, _, _, _, _, h, .consumeFirstM K l p mk => by
      simp [Comp.renameM, expr_renameM_comp_eq h l, comp_renameM_comp_eq (liftRen_comp_eq h) p,
        expr_renameM_comp_eq (liftRen_comp_eq h) mk]
  | _, _, _, _, _, _, _, h, .foldM K l z f => by
      simp [Comp.renameM, expr_renameM_comp_eq h l, expr_renameM_comp_eq h z,
        comp_renameM_comp_eq (liftRen_comp_eq (liftRen_comp_eq h)) f]

private theorem expr_renameM_eq_of_comp {S : Sig} {O : Ops S} {Γ₁ Γ₂ Γ₂' Γ₃ : List (Ty S)}
    {t : Ty S} {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u}
    {ζ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂' u} {ζ₂ : ∀ ⦃u⦄, Var Γ₂' u → Var Γ₃ u}
    (e : Expr O Γ₁ t) (h : ∀ ⦃u⦄ (v : Var Γ₁ u), ξ₂ (ξ₁ v) = ζ₂ (ζ₁ v)) :
    (e.renameM ξ₁).renameM ξ₂ = (e.renameM ζ₁).renameM ζ₂ :=
  (expr_renameM_comp_eq (ξ₃ := fun ⦃_⦄ v => ζ₂ (ζ₁ v)) h e).trans
    (expr_renameM_comp_eq (fun _ _ => rfl) e).symm

private theorem expr_renameM3_eq {S : Sig} {O : Ops S} {Γ₁ Γ₂ Γ₃ Γ₄ : List (Ty S)} {t : Ty S}
    (ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u)
    (ξ₃ : ∀ ⦃u⦄, Var Γ₃ u → Var Γ₄ u) (ζ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₄ u)
    (h : ∀ ⦃u⦄ (v : Var Γ₁ u), ξ₃ (ξ₂ (ξ₁ v)) = ζ v) (e : Expr O Γ₁ t) :
    ((e.renameM ξ₁).renameM ξ₂).renameM ξ₃ = e.renameM ζ :=
  (congrArg (Expr.renameM ξ₃) (expr_renameM_comp_eq (ξ₃ := fun ⦃_⦄ v => ξ₂ (ξ₁ v))
    (fun _ _ => rfl) e)).trans (expr_renameM_comp_eq h e)

private theorem expr_renameM3_eq_of_comp {S : Sig} {O : Ops S} {Γ₁ Γ₂ Γ₃ Γ₂' Γ₃' Γ₄ : List (Ty S)} {t : Ty S}
    {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u} {ξ₃ : ∀ ⦃u⦄, Var Γ₃ u → Var Γ₄ u}
    {ζ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂' u} {ζ₂ : ∀ ⦃u⦄, Var Γ₂' u → Var Γ₃' u} {ζ₃ : ∀ ⦃u⦄, Var Γ₃' u → Var Γ₄ u}
    (e : Expr O Γ₁ t) (h : ∀ ⦃u⦄ (v : Var Γ₁ u), ξ₃ (ξ₂ (ξ₁ v)) = ζ₃ (ζ₂ (ζ₁ v))) :
    ((e.renameM ξ₁).renameM ξ₂).renameM ξ₃ = ((e.renameM ζ₁).renameM ζ₂).renameM ζ₃ :=
  (expr_renameM3_eq ξ₁ ξ₂ ξ₃ (fun ⦃_⦄ v => ζ₃ (ζ₂ (ζ₁ v))) h e).trans
    (expr_renameM3_eq ζ₁ ζ₂ ζ₃ _ (fun _ _ => rfl) e).symm

private theorem liftEnv1_renameM_comm {S : Sig} {O : Ops S} {Γ Γ' Δ Δ' : List (Ty S)} {a : Ty S}
    {env1 : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u} {ren1 : ∀ ⦃u⦄, Var Γ u → Var Γ' u} {ren2 : ∀ ⦃u⦄, Var Δ u → Var Δ' u}
    {env2 : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (hcomm : ∀ ⦃u⦄ (v : Var Γ u), env1 (ren1 v) = (env2 v).renameM ren2) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u),
      liftEnv1 env1 (liftRen ren1 v) = (liftEnv1 env2 v).renameM (liftRen ren2)
  | _, .zero => rfl
  | _, .succ v => by
      change exprWk1 (env1 (ren1 v)) = (exprWk1 (env2 v)).renameM (liftRen ren2)
      dsimp only [exprWk1]
      rw [hcomm v]
      exact expr_renameM_eq_of_comp (env2 v) (fun _ _ => rfl)

private theorem liftEnv2_renameM_comm {S : Sig} {O : Ops S} {Γ Γ' Δ Δ' : List (Ty S)} {a b : Ty S}
    {env1 : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u} {ren1 : ∀ ⦃u⦄, Var Γ u → Var Γ' u} {ren2 : ∀ ⦃u⦄, Var Δ u → Var Δ' u}
    {env2 : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (hcomm : ∀ ⦃u⦄ (v : Var Γ u), env1 (ren1 v) = (env2 v).renameM ren2) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u),
      liftEnv2 env1 (liftRen (liftRen ren1) v) = (liftEnv2 env2 v).renameM (liftRen (liftRen ren2))
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ v) => by
      change exprWk1 (exprWk1 (env1 (ren1 v))) = (exprWk1 (exprWk1 (env2 v))).renameM (liftRen (liftRen ren2))
      dsimp only [exprWk1]
      rw [hcomm v]
      exact expr_renameM3_eq_of_comp (env2 v) (fun _ _ => rfl)

private theorem substExpr_renameM_comm {S : Sig} {O : Ops S} : ∀ {Γ Γ' Δ Δ' : List (Ty S)} {t : Ty S}
      (env1 : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u)
      (ren1 : ∀ ⦃u⦄, Var Γ u → Var Γ' u)
      (ren2 : ∀ ⦃u⦄, Var Δ u → Var Δ' u)
      (env2 : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), env1 (ren1 v) = (env2 v).renameM ren2) →
      (e : Expr O Γ t) →
      substExpr env1 (e.renameM ren1) = (substExpr env2 e).renameM ren2
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .var v => hcomm v
  | _, _, _, _, _, _, _, _, _, _, .unit | _, _, _, _, _, _, _, _, _, _, .bool _
  | _, _, _, _, _, _, _, _, _, _, .nat _ | _, _, _, _, _, _, _, _, _, _, .none
  | _, _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .fst a
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .snd a
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .inl a
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .inr a
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .some a
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .not a
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .len a
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .op _ a
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .mulK _ a
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .divK _ a
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .modK _ a
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .tconst a => by
      simp [Expr.renameM, substExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm a]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .pair a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .add a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .sub a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .lt a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .eqN a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .and a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .cons a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .take a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .appendL _ a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .tget a b => by
      simp [Expr.renameM, substExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm a,
        substExpr_renameM_comm env1 ren1 ren2 env2 hcomm b]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .ite a b c
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .tset a b c => by
      simp [Expr.renameM, substExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm a,
        substExpr_renameM_comm env1 ren1 ren2 env2 hcomm b,
        substExpr_renameM_comm env1 ren1 ren2 env2 hcomm c]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .letE a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .findB _ a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .anyB _ a b
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .mapB _ a b => by
      simp [Expr.renameM, substExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm a,
        substExpr_renameM_comm (liftEnv1 env1) (liftRen ren1) (liftRen ren2) (liftEnv1 env2)
          (liftEnv1_renameM_comm hcomm) b]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .caseOpt a b c => by
      simp [Expr.renameM, substExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm a,
        substExpr_renameM_comm env1 ren1 ren2 env2 hcomm b,
        substExpr_renameM_comm (liftEnv1 env1) (liftRen ren1) (liftRen ren2) (liftEnv1 env2)
          (liftEnv1_renameM_comm hcomm) c]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .caseSum a b c => by
      simp [Expr.renameM, substExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm a,
        substExpr_renameM_comm (liftEnv1 env1) (liftRen ren1) (liftRen ren2) (liftEnv1 env2)
          (liftEnv1_renameM_comm hcomm) b,
        substExpr_renameM_comm (liftEnv1 env1) (liftRen ren1) (liftRen ren2) (liftEnv1 env2)
          (liftEnv1_renameM_comm hcomm) c]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .foldrB _ a b c => by
      simp [Expr.renameM, substExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm a,
        substExpr_renameM_comm env1 ren1 ren2 env2 hcomm b,
        substExpr_renameM_comm (liftEnv2 env1) (liftRen (liftRen ren1)) (liftRen (liftRen ren2))
          (liftEnv2 env2) (liftEnv2_renameM_comm hcomm) c]

private theorem substCompExpr_renameM_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Γ' Δ Δ' : List (Ty S)} {t : Ty S} (env1 : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u)
      (ren1 : ∀ ⦃u⦄, Var Γ u → Var Γ' u)
      (ren2 : ∀ ⦃u⦄, Var Δ u → Var Δ' u)
      (env2 : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), env1 (ren1 v) = (env2 v).renameM ren2) →
      (c : Comp O I Γ t) →
      substCompExpr env1 (c.renameM ren1) = (substCompExpr env2 c).renameM ren2
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .ret e => by
      simp [Comp.renameM, substCompExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm e]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .sample s e => by
      simp [Comp.renameM, substCompExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm e]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .query g e => by
      simp [Comp.renameM, substCompExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm e]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .bind c k => by
      simp [Comp.renameM, substCompExpr, substCompExpr_renameM_comm env1 ren1 ren2 env2 hcomm c,
        substCompExpr_renameM_comm (liftEnv1 env1) (liftRen ren1) (liftRen ren2)
          (liftEnv1 env2) (liftEnv1_renameM_comm hcomm) k]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .ite b c d => by
      simp [Comp.renameM, substCompExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm b,
        substCompExpr_renameM_comm env1 ren1 ren2 env2 hcomm c,
        substCompExpr_renameM_comm env1 ren1 ren2 env2 hcomm d]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .caseOpt e n s => by
      simp [Comp.renameM, substCompExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm e,
        substCompExpr_renameM_comm env1 ren1 ren2 env2 hcomm n,
        substCompExpr_renameM_comm (liftEnv1 env1) (liftRen ren1) (liftRen ren2)
          (liftEnv1 env2) (liftEnv1_renameM_comm hcomm) s]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .caseSum e l r => by
      simp [Comp.renameM, substCompExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm e,
        substCompExpr_renameM_comm (liftEnv1 env1) (liftRen ren1) (liftRen ren2)
          (liftEnv1 env2) (liftEnv1_renameM_comm hcomm) l,
        substCompExpr_renameM_comm (liftEnv1 env1) (liftRen ren1) (liftRen ren2)
          (liftEnv1 env2) (liftEnv1_renameM_comm hcomm) r]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .iter n e body
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .findM n e body
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .anyM n e body
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .mapM n e body => by
      simp [Comp.renameM, substCompExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm e,
        substCompExpr_renameM_comm (liftEnv1 env1) (liftRen ren1) (liftRen ren2)
          (liftEnv1 env2) (liftEnv1_renameM_comm hcomm) body]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .consumeFirstM n e body mk => by
      simp [Comp.renameM, substCompExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm e,
        substCompExpr_renameM_comm (liftEnv1 env1) (liftRen ren1) (liftRen ren2)
          (liftEnv1 env2) (liftEnv1_renameM_comm hcomm) body,
        substExpr_renameM_comm (liftEnv1 env1) (liftRen ren1) (liftRen ren2)
          (liftEnv1 env2) (liftEnv1_renameM_comm hcomm) mk]
  | _, _, _, _, _, env1, ren1, ren2, env2, hcomm, .foldM K l z f => by
      simp [Comp.renameM, substCompExpr, substExpr_renameM_comm env1 ren1 ren2 env2 hcomm l,
        substExpr_renameM_comm env1 ren1 ren2 env2 hcomm z,
        substCompExpr_renameM_comm (liftEnv2 env1) (liftRen (liftRen ren1))
          (liftRen (liftRen ren2)) (liftEnv2 env2) (liftEnv2_renameM_comm hcomm) f]

private theorem substCompExpr_wk1_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (m : Comp O I Γ t) :
    substCompExpr (liftEnv1 (a := a) envMap) (m.renameM (fun ⦃_⦄ v => Var.succ (u := a) v)) =
      (substCompExpr envMap m).renameM (fun ⦃_⦄ v => Var.succ (u := a) v) :=
  substCompExpr_renameM_comm (liftEnv1 (a := a) envMap)
    (fun ⦃_⦄ v => Var.succ (u := a) v) (fun ⦃_⦄ v => Var.succ (u := a) v) envMap (fun _ _ => rfl) m

private theorem substCompExpr_wk2_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a b t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (m : Comp O I Γ t) :
    substCompExpr (liftEnv1 (a := a) (liftEnv1 (a := b) envMap))
        (m.renameM (fun ⦃_⦄ v => Var.succ (u := a) (Var.succ (u := b) v))) =
      (substCompExpr envMap m).renameM (fun ⦃_⦄ v => Var.succ (u := a) (Var.succ (u := b) v)) :=
  substCompExpr_renameM_comm (liftEnv1 (a := a) (liftEnv1 (a := b) envMap))
    (fun ⦃_⦄ v => Var.succ (u := a) (Var.succ (u := b) v))
    (fun ⦃_⦄ v => Var.succ (u := a) (Var.succ (u := b) v)) envMap
    (fun _ v => by
      change exprWk1 (exprWk1 (envMap v)) = _
      dsimp only [exprWk1]
      exact expr_renameM_comp_eq (fun _ _ => rfl) (envMap v)) m

private theorem substCompExpr_liftRen_wk1_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a b t : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (m : Comp O I (a :: Γ) t) :
    substCompExpr (liftEnv1 (a := a) (liftEnv1 (a := b) envMap))
        (m.renameM (liftRen (a := a) (fun ⦃_⦄ v => Var.succ (u := b) v))) =
      (substCompExpr (liftEnv1 (a := a) envMap) m).renameM (liftRen (a := a) (fun ⦃_⦄ v => Var.succ (u := b) v)) :=
  substCompExpr_renameM_comm (liftEnv1 (a := a) (liftEnv1 (a := b) envMap))
    (liftRen (a := a) (fun ⦃_⦄ v => Var.succ (u := b) v))
    (liftRen (a := a) (fun ⦃_⦄ v => Var.succ (u := b) v))
    (liftEnv1 (a := a) envMap)
    (fun _ v => by
      cases v with
      | zero => rfl
      | succ v =>
        change exprWk1 (exprWk1 (envMap v)) =
          (exprWk1 (envMap v)).renameM (liftRen (a := a) (fun ⦃_⦄ w => Var.succ (u := b) w))
        dsimp only [exprWk1]
        exact expr_renameM_eq_of_comp (envMap v) (fun _ _ => rfl)) m

private theorem substCompExpr_liftRen2_wk3_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a b c₁ c₂ c₃ t : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (m : Comp O I (a :: b :: Γ) t) : substCompExpr
        (liftEnv2 (a := a) (b := b) (liftEnv1 (a := c₁) (liftEnv1 (a := c₂) (liftEnv1 (a := c₃) envMap))))
        (m.renameM (liftRen (a := a) (liftRen (a := b)
          (fun ⦃_⦄ v => Var.succ (u := c₁) (Var.succ (u := c₂) (Var.succ (u := c₃) v)))))) =
      (substCompExpr (liftEnv2 (a := a) (b := b) envMap) m).renameM
        (liftRen (a := a) (liftRen (a := b)
          (fun ⦃_⦄ v => Var.succ (u := c₁) (Var.succ (u := c₂) (Var.succ (u := c₃) v))))) :=
  substCompExpr_renameM_comm _ _ _ (liftEnv2 (a := a) (b := b) envMap)
    (fun _ v => by
      rcases v with _ | _ | v
      · rfl
      · rfl
      · change exprWk1 (exprWk1 (exprWk1 (exprWk1 (exprWk1 (envMap v))))) =
          (exprWk1 (exprWk1 (envMap v))).renameM _
        dsimp only [exprWk1]
        have h3 := expr_renameM3_eq (fun ⦃_⦄ w => Var.succ (u := c₃) w) (fun ⦃_⦄ w => Var.succ (u := c₂) w)
          (fun ⦃_⦄ w => Var.succ (u := c₁) w)
          (fun ⦃_⦄ w => Var.succ (u := c₁) (Var.succ (u := c₂) (Var.succ (u := c₃) w)))
          (fun _ _ => rfl) (envMap v)
        rw [h3]
        exact expr_renameM3_eq_of_comp (envMap v) (fun _ _ => rfl)) m

private theorem congrArg₃ {α β γ δ : Type} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  subst ha; subst hb; subst hc; rfl

private theorem substExpr_renameM_id {S : Sig} {O : Ops S} : ∀ {Γ₀ Γ Δ : List (Ty S)} {t : Ty S}
      (ξ₁ : ∀ ⦃u⦄, Var Γ₀ u → Var Γ u) (ξ₂ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u)
      (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (e : Expr O Γ₀ t),
      (∀ ⦃u⦄ (v : Var Γ₀ u), σ (ξ₁ v) = .var (ξ₂ v)) →
      substExpr σ (e.renameM ξ₁) = e.renameM ξ₂
  | _, _, _, _, ξ₁, ξ₂, σ, .var v, h => h v
  | _, _, _, _, _, _, _, .unit, _ | _, _, _, _, _, _, _, .bool _, _
  | _, _, _, _, _, _, _, .nat _, _ | _, _, _, _, _, _, _, .none, _
  | _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, ξ₁, ξ₂, σ, .op o a, h =>
    congrArg (Expr.op o) (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .mulK k a, h => congrArg (Expr.mulK k) (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .divK k a, h => congrArg (Expr.divK k) (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .modK k a, h => congrArg (Expr.modK k) (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .not a, h => congrArg Expr.not (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .fst a, h => congrArg Expr.fst (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .snd a, h => congrArg Expr.snd (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .inl a, h => congrArg Expr.inl (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .inr a, h => congrArg Expr.inr (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .some a, h => congrArg Expr.some (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .len a, h => congrArg Expr.len (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .tconst a, h => congrArg Expr.tconst (substExpr_renameM_id ξ₁ ξ₂ σ a h)
  | _, _, _, _, ξ₁, ξ₂, σ, .add a b, h =>
    congrArg₂ Expr.add (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
  | _, _, _, _, ξ₁, ξ₂, σ, .sub a b, h =>
    congrArg₂ Expr.sub (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
  | _, _, _, _, ξ₁, ξ₂, σ, .lt a b, h =>
    congrArg₂ Expr.lt (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
  | _, _, _, _, ξ₁, ξ₂, σ, .eqN a b, h =>
    congrArg₂ Expr.eqN (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
  | _, _, _, _, ξ₁, ξ₂, σ, .and a b, h =>
    congrArg₂ Expr.and (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
  | _, _, _, _, ξ₁, ξ₂, σ, .pair a b, h =>
    congrArg₂ Expr.pair (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
  | _, _, _, _, ξ₁, ξ₂, σ, .cons a b, h =>
    congrArg₂ Expr.cons (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
  | _, _, _, _, ξ₁, ξ₂, σ, .take a b, h =>
    congrArg₂ Expr.take (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
  | _, _, _, _, ξ₁, ξ₂, σ, .appendL K a b, h =>
    congrArg₂ (Expr.appendL K) (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
  | _, _, _, _, ξ₁, ξ₂, σ, .tget a b, h =>
    congrArg₂ Expr.tget (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
  | _, _, _, _, ξ₁, ξ₂, σ, .ite a b c, h =>
    congrArg₃ Expr.ite (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
      (substExpr_renameM_id ξ₁ ξ₂ σ c h)
  | _, _, _, _, ξ₁, ξ₂, σ, .tset a b c, h =>
    congrArg₃ Expr.tset (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
      (substExpr_renameM_id ξ₁ ξ₂ σ c h)
  | _, _, _, _, ξ₁, ξ₂, σ, .letE a b, h =>
    congrArg₂ Expr.letE (substExpr_renameM_id ξ₁ ξ₂ σ a h)
      (substExpr_renameM_id (liftRen ξ₁) (liftRen ξ₂) (liftEnv1 σ) b fun _ v => by
        cases v with | zero => rfl | succ v => simp [liftEnv1, liftRen, exprWk1, h v]; rfl)
  | _, _, _, _, ξ₁, ξ₂, σ, .findB K a b, h =>
    congrArg₂ (Expr.findB K) (substExpr_renameM_id ξ₁ ξ₂ σ a h)
      (substExpr_renameM_id (liftRen ξ₁) (liftRen ξ₂) (liftEnv1 σ) b fun _ v => by
        cases v with | zero => rfl | succ v => simp [liftEnv1, liftRen, exprWk1, h v]; rfl)
  | _, _, _, _, ξ₁, ξ₂, σ, .anyB K a b, h =>
    congrArg₂ (Expr.anyB K) (substExpr_renameM_id ξ₁ ξ₂ σ a h)
      (substExpr_renameM_id (liftRen ξ₁) (liftRen ξ₂) (liftEnv1 σ) b fun _ v => by
        cases v with | zero => rfl | succ v => simp [liftEnv1, liftRen, exprWk1, h v]; rfl)
  | _, _, _, _, ξ₁, ξ₂, σ, .mapB K a b, h =>
    congrArg₂ (Expr.mapB K) (substExpr_renameM_id ξ₁ ξ₂ σ a h)
      (substExpr_renameM_id (liftRen ξ₁) (liftRen ξ₂) (liftEnv1 σ) b fun _ v => by
        cases v with | zero => rfl | succ v => simp [liftEnv1, liftRen, exprWk1, h v]; rfl)
  | _, _, _, _, ξ₁, ξ₂, σ, .caseOpt a b c, h =>
    congrArg₃ Expr.caseOpt (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
      (substExpr_renameM_id (liftRen ξ₁) (liftRen ξ₂) (liftEnv1 σ) c fun _ v => by
        cases v with | zero => rfl | succ v => simp [liftEnv1, liftRen, exprWk1, h v]; rfl)
  | _, _, _, _, ξ₁, ξ₂, σ, .caseSum a b c, h =>
    congrArg₃ Expr.caseSum (substExpr_renameM_id ξ₁ ξ₂ σ a h)
      (substExpr_renameM_id (liftRen ξ₁) (liftRen ξ₂) (liftEnv1 σ) b fun _ v => by
        cases v with | zero => rfl | succ v => simp [liftEnv1, liftRen, exprWk1, h v]; rfl)
      (substExpr_renameM_id (liftRen ξ₁) (liftRen ξ₂) (liftEnv1 σ) c fun _ v => by
        cases v with | zero => rfl | succ v => simp [liftEnv1, liftRen, exprWk1, h v]; rfl)
  | _, _, _, _, ξ₁, ξ₂, σ, .foldrB K a b c, h =>
    congrArg₃ (Expr.foldrB K) (substExpr_renameM_id ξ₁ ξ₂ σ a h) (substExpr_renameM_id ξ₁ ξ₂ σ b h)
      (substExpr_renameM_id (liftRen (liftRen ξ₁)) (liftRen (liftRen ξ₂)) (liftEnv2 σ) c fun _ v => by
        rcases v with _ | (_ | v)
        · rfl
        · rfl
        · simp [liftEnv2, liftRen, exprWk1, h v]; rfl)

private theorem liftE_of_isWireOnly {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : isWireOnly e = true) : liftE I E tbl stbl e = .ret e := by
  have hqf : qFree tbl e = true := qFree_of_isWireOnly tbl e he
  cases e <;> try (cases he)
  all_goals simp [liftE, guardQ, hqf]

private theorem guardQ_substExpr_wire {S : Sig} {O : Ops S} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'} {I' : Iface S T₀} (tbl : OpQTbl O T') {Γ Δ : List (Ty S)} {t : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (hw : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    {e' : Expr O Δ t} (e : Expr O Γ t) {c₁ : Comp O I' Δ t} {c₂ : Comp O I' Γ t} (he : e' = substExpr envMap e)
    (hc : c₁ = substCompExpr envMap c₂) : guardQ tbl e' c₁ = substCompExpr envMap (guardQ tbl e c₂) := by
  subst he
  dsimp only [guardQ]
  rw [qFree_substExpr_wire tbl envMap hw e, hc]
  cases qFree tbl e <;> rfl

private theorem liftE_substExpr_wire {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T') : ∀ {Γ Δ : List (Ty S)} {t : Ty S}
      (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) →
      (e : Expr O Γ t) →
      liftE I E tbl stbl (substExpr envMap e) = substCompExpr envMap (liftE I E tbl stbl e)
  | _, _, _, envMap, hw, .var v => liftE_of_isWireOnly I E tbl stbl (envMap v) (hw v)
  | _, _, _, _, _, .unit | _, _, _, _, _, .bool _
  | _, _, _, _, _, .nat _ | _, _, _, _, _, .none | _, _, _, _, _, .nil => rfl
  | _, _, _, envMap, hw, .mulK k a | _, _, _, envMap, hw, .divK k a
  | _, _, _, envMap, hw, .modK k a => by
      dsimp only [substExpr, liftE]
      refine guardQ_substExpr_wire _ envMap hw _ rfl ?_
      simp [substCompExpr, substExpr, liftEnv1, liftE_substExpr_wire I E tbl stbl envMap hw a]
  | _, _, _, envMap, hw, .not a | _, _, _, envMap, hw, .fst a
  | _, _, _, envMap, hw, .snd a | _, _, _, envMap, hw, .inl a
  | _, _, _, envMap, hw, .inr a | _, _, _, envMap, hw, .some a
  | _, _, _, envMap, hw, .len a | _, _, _, envMap, hw, .tconst a => by
      dsimp only [substExpr, liftE]
      refine guardQ_substExpr_wire _ envMap hw _ rfl ?_
      simp [substCompExpr, substExpr, liftEnv1, liftE_substExpr_wire I E tbl stbl envMap hw a]
  | _, _, _, envMap, hw, .add a b | _, _, _, envMap, hw, .sub a b
  | _, _, _, envMap, hw, .lt a b | _, _, _, envMap, hw, .eqN a b
  | _, _, _, envMap, hw, .and a b | _, _, _, envMap, hw, .pair a b
  | _, _, _, envMap, hw, .cons a b | _, _, _, envMap, hw, .take a b
  | _, _, _, envMap, hw, .appendL _ a b | _, _, _, envMap, hw, .tget a b => by
      dsimp only [substExpr, liftE]
      refine guardQ_substExpr_wire _ envMap hw _ rfl ?_
      simp [Comp.wk1, Expr.renameM, substCompExpr, substExpr, liftEnv1, exprWk1,
        liftE_substExpr_wire I E tbl stbl envMap hw a,
        liftE_substExpr_wire I E tbl stbl envMap hw b, substCompExpr_wk1_comm]
  | _, _, _, envMap, hw, .ite c a b => by
      dsimp only [substExpr, liftE]
      refine guardQ_substExpr_wire _ envMap hw _ rfl ?_
      simp [Comp.wk1, substCompExpr, substExpr, liftEnv1, liftE_substExpr_wire I E tbl stbl envMap hw c,
        liftE_substExpr_wire I E tbl stbl envMap hw a,
        liftE_substExpr_wire I E tbl stbl envMap hw b, substCompExpr_wk1_comm]
  | _, _, _, envMap, hw, .tset m i a => by
      dsimp only [substExpr, liftE]
      refine guardQ_substExpr_wire _ envMap hw _ rfl ?_
      simp [Comp.wk1, Comp.wk2, Expr.renameM, substCompExpr, substExpr, liftEnv1, exprWk1,
        liftE_substExpr_wire I E tbl stbl envMap hw m,
        liftE_substExpr_wire I E tbl stbl envMap hw i,
        liftE_substExpr_wire I E tbl stbl envMap hw a,
        substCompExpr_wk1_comm, substCompExpr_wk2_comm]
  | _, _, _, envMap, hw, .letE a b => by
      dsimp only [substExpr, liftE]
      refine guardQ_substExpr_wire _ envMap hw _ rfl ?_
      simp [substCompExpr, liftE_substExpr_wire I E tbl stbl envMap hw a,
        liftE_substExpr_wire I E tbl stbl (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) b]
  | _, _, _, envMap, hw, .caseOpt e n s => by
      dsimp only [substExpr, liftE]
      refine guardQ_substExpr_wire _ envMap hw _ rfl ?_
      simp [Comp.wk1, substCompExpr, substExpr, liftEnv1, liftE_substExpr_wire I E tbl stbl envMap hw e,
        liftE_substExpr_wire I E tbl stbl envMap hw n,
        liftE_substExpr_wire I E tbl stbl (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) s,
        substCompExpr_wk1_comm, substCompExpr_liftRen_wk1_comm]
  | _, _, _, envMap, hw, .caseSum e l r => by
      dsimp only [substExpr, liftE]
      refine guardQ_substExpr_wire _ envMap hw _ rfl ?_
      simp [substCompExpr, substExpr, liftEnv1, liftE_substExpr_wire I E tbl stbl envMap hw e,
        liftE_substExpr_wire I E tbl stbl (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) l,
        liftE_substExpr_wire I E tbl stbl (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) r,
        substCompExpr_liftRen_wk1_comm]
  | _, _, _, envMap, hw, .findB K l p | _, _, _, envMap, hw, .anyB K l p
  | _, _, _, envMap, hw, .mapB K l p => by
      dsimp only [substExpr, liftE]
      refine guardQ_substExpr_wire _ envMap hw _ rfl ?_
      simp [substCompExpr, substExpr, liftEnv1, liftE_substExpr_wire I E tbl stbl envMap hw l,
        liftE_substExpr_wire I E tbl stbl (liftEnv1 envMap) (isWireOnly_liftEnv1 hw) p,
        substCompExpr_liftRen_wk1_comm]
  | _, _, _, envMap, hw, .foldrB K l z f => by
      dsimp only [substExpr, liftE]
      refine guardQ_substExpr_wire _ envMap hw _ rfl ?_
      simp [Comp.wk2, Expr.renameM, substCompExpr, substExpr, liftEnv1, liftEnv2, exprWk1,
        liftE_substExpr_wire I E tbl stbl envMap hw l,
        liftE_substExpr_wire I E tbl stbl envMap hw z,
        liftE_substExpr_wire I E tbl stbl (liftEnv2 envMap) (isWireOnly_liftEnv2 hw) f,
        substCompExpr_wk2_comm, substCompExpr_liftRen2_wk3_comm]
  | _, _, _, envMap, hw, .op o a => by
      have ha := liftE_substExpr_wire I E tbl stbl envMap hw a
      dsimp only [substExpr, liftE]
      split_ifs with h
      · dsimp only [substCompExpr, withOpQ]
        rw [ha]
        refine congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg Comp.ret ?_))
        dsimp only [Computational.Proofs.ReductionDsl.OpQuery.OpQ.postE]
        exact (substExpr_renameM_id ReductionDsl.top2Ren ReductionDsl.top2Ren
          (liftEnv1 (liftEnv1 envMap)) ((tbl o).get h).post fun _ v => by
            rcases v with _ | (_ | v)
            · rfl
            · simp [ReductionDsl.top2Ren, liftEnv1, exprWk1, Expr.renameM]
            · exact nomatch v).symm
      · refine guardQ_substExpr_wire _ envMap hw _ rfl ?_
        simp [substCompExpr, substExpr, liftEnv1, ha]

private theorem dropSamplePtC_substCompExpr {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (c : Comp O (withAtomicSmp J) Γ t)
      (h1 : noSamp isSamplePt (substCompExpr envMap c) = true)
      (h2 : noSamp isSamplePt c = true),
      dropSamplePtC (substCompExpr envMap c) h1 = substCompExpr envMap (dropSamplePtC c h2)
  | _, _, _, _, .ret _, _, _ => rfl
  | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, _, .sample s e, h1, h2 => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · nomatch h2
  | _, _, _, envMap, .bind c k, _, _ =>
      congrArg₂ Comp.bind (dropSamplePtC_substCompExpr envMap c _ _)
        (dropSamplePtC_substCompExpr (liftEnv1 envMap) k _ _)
  | _, _, _, envMap, .ite b c d, _, _ =>
      congrArg₂ (Comp.ite (substExpr envMap b)) (dropSamplePtC_substCompExpr envMap c _ _)
        (dropSamplePtC_substCompExpr envMap d _ _)
  | _, _, _, envMap, .caseOpt e n s, _, _ =>
      congrArg₂ (Comp.caseOpt (substExpr envMap e)) (dropSamplePtC_substCompExpr envMap n _ _)
        (dropSamplePtC_substCompExpr (liftEnv1 envMap) s _ _)
  | _, _, _, envMap, .caseSum e l r, _, _ =>
      congrArg₂ (Comp.caseSum (substExpr envMap e)) (dropSamplePtC_substCompExpr (liftEnv1 envMap) l _ _)
        (dropSamplePtC_substCompExpr (liftEnv1 envMap) r _ _)
  | _, _, _, envMap, .iter n e body, _, _ =>
      congrArg (Comp.iter n (substExpr envMap e)) (dropSamplePtC_substCompExpr (liftEnv1 envMap) body _ _)
  | _, _, _, envMap, .findM K l body, _, _ =>
      congrArg (Comp.findM K (substExpr envMap l)) (dropSamplePtC_substCompExpr (liftEnv1 envMap) body _ _)
  | _, _, _, envMap, .anyM K l body, _, _ =>
      congrArg (Comp.anyM K (substExpr envMap l)) (dropSamplePtC_substCompExpr (liftEnv1 envMap) body _ _)
  | _, _, _, envMap, .mapM K l body, _, _ =>
      congrArg (Comp.mapM K (substExpr envMap l)) (dropSamplePtC_substCompExpr (liftEnv1 envMap) body _ _)
  | _, _, _, envMap, .consumeFirstM K l body mk, _, _ =>
      congrArg (fun b => Comp.consumeFirstM K (substExpr envMap l) b (substExpr (liftEnv1 envMap) mk))
        (dropSamplePtC_substCompExpr (liftEnv1 envMap) body _ _)
  | _, _, _, envMap, .foldM K l z f, _, _ =>
      congrArg (Comp.foldM K (substExpr envMap l) (substExpr envMap z))
        (dropSamplePtC_substCompExpr (liftEnv2 envMap) f _ _)

private theorem reSampC_substCompExpr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O I Γ t),
      reSampC f (substCompExpr envMap c) = substCompExpr envMap (reSampC f c)
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, envMap, .bind c k => by
      simp [substCompExpr, reSampC, reSampC_substCompExpr f envMap c, reSampC_substCompExpr f (liftEnv1 envMap) k]
  | _, _, _, envMap, .ite _ c d => by
      simp [substCompExpr, reSampC, reSampC_substCompExpr f envMap c, reSampC_substCompExpr f envMap d]
  | _, _, _, envMap, .caseOpt _ n s => by
      simp [substCompExpr, reSampC, reSampC_substCompExpr f envMap n, reSampC_substCompExpr f (liftEnv1 envMap) s]
  | _, _, _, envMap, .caseSum _ l r => by
      simp [substCompExpr, reSampC, reSampC_substCompExpr f (liftEnv1 envMap) l,
        reSampC_substCompExpr f (liftEnv1 envMap) r]
  | _, _, _, envMap, .iter _ _ body | _, _, _, envMap, .findM _ _ body
  | _, _, _, envMap, .anyM _ _ body | _, _, _, envMap, .mapM _ _ body
  | _, _, _, envMap, .consumeFirstM _ _ body _ => by
      simp [substCompExpr, reSampC, reSampC_substCompExpr f (liftEnv1 envMap) body]
  | _, _, _, envMap, .foldM _ _ _ body => by
      simp [substCompExpr, reSampC, reSampC_substCompExpr f (liftEnv2 envMap) body]

private theorem evalEnvMap_inlOpsE {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) (ρ : Env Δ),
      evalEnvMap (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (envMap v)) ρ = evalEnvMap envMap ρ
  | [], _, _, _ => rfl
  | _ :: _, _, envMap, ρ => by
      dsimp only [evalEnvMap]
      rw [Fig8Compile.inlOpsE_eval, evalEnvMap_inlOpsE (fun _ v => envMap (.succ v)) ρ]

/-- **Master `liftReE` wire-substitution transfer theorem:** any `SessOK` certificate on
`liftReE … e` (whether `LiftQFree` or containing arbitrary tabled ops / loops!) transfers with
**zero** overhead to `liftReE … (substExpr envMap e)` along any `isWireOnly` `envMap`. -/
theorem SessOK.liftReE_substExpr_wire {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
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
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (hw : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    {P : Env Γ → Prop} {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q B) : SessOK w enc A Wd
      (fun ρ => P (evalEnvMap envMap ρ))
      (liftReE C K Dh encPt encT decT lam I hw0 (substExpr envMap e))
      (fun ρ y => Q (evalEnvMap envMap ρ) y) B := by
  let envS : ∀ ⦃u⦄, Var Γ u → Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ u :=
    fun _ v => inlOpsE (inlOpsE (envMap v))
  have hwS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envS v) = true :=
    fun ⦃_⦄ v => isWireOnly_inlOpsE _ (isWireOnly_inlOpsE _ (hw v))
  have hEq : liftReE C K Dh encPt encT decT lam I hw0 (substExpr envMap e) =
      substCompExpr envS (liftReE C K Dh encPt encT decT lam I hw0 e) := by
    unfold liftReE liftReC
    dsimp only [inlOpsC, liftC]
    have hinl : inlOpsE (O₂ := _) (inlOpsE (O₂ := _) (substExpr envMap e)) =
        substExpr envS (inlOpsE (inlOpsE e)) := by
      rw [inlOpsE_substExpr, inlOpsE_substExpr]
    have hL : liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (inlOpsE (inlOpsE (substExpr envMap e))) =
        substCompExpr envS (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (inlOpsE (inlOpsE e))) := by
      rw [hinl]
      exact liftE_substExpr_wire _ _ _ _ envS hwS _
    have hD : ∀ (c1 : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (withAtomicSmp (Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Δ t)
        (c2 : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (withAtomicSmp (Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t)
        (heq : c1 = substCompExpr envS c2)
        (h1 : noSamp isSamplePt c1 = true) (h2 : noSamp isSamplePt c2 = true),
        dropSamplePtC c1 h1 = substCompExpr envS (dropSamplePtC c2 h2) := by
      intro c1 c2 heq h1 h2; subst heq; exact dropSamplePtC_substCompExpr envS c2 h1 h2
    exact (congrArg (reSampC _) (hD _ _ hL _ _)).trans (reSampC_substCompExpr _ _ _)
  rw [hEq]
  have hev : ∀ ρ, evalEnvMap envS ρ = evalEnvMap envMap ρ := fun ρ => by
    dsimp only [envS]
    rw [evalEnvMap_inlOpsE, evalEnvMap_inlOpsE]
  exact (SessOK.substCompExpr_wire envS hwS h).conseq
    (fun ρ hp => by rw [hev]; exact hp) (fun ρ y _ hq => by rw [hev] at hq; exact hq) le_rfl

private theorem sessOK_conseqF {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P P' : Env Γ → Prop} {cm : Comp O I Γ t} {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SessOK w enc A W P cm Q B) (hP : ∀ ρ, P' ρ → EnvFitsW w enc ρ → P ρ)
    (hQ : ∀ ρ y, P' ρ → EnvFitsW w enc ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') : SessOK w enc A W P' cm Q' B' where
  fits ρ hp hρ := h.fits ρ (hP ρ hp hρ) hρ
  post ρ hp hρ y hy := hQ ρ y hp hρ (h.post ρ (hP ρ hp hρ) hρ y hy)
  dyn ρ hp hρ := (h.dyn ρ (hP ρ hp hρ) hρ).trans hB

/-- Direct `SubstSrcOK.ret` constructor from a `SessOK` proof on `liftReE (compilePureAuxExpr M e)`
under any `isWireOnly` `envMap` and `rExpr` (**zero** overhead beyond `B`). -/
theorem SubstSrcOK.ret_pureAux {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {auxT rStTy : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P₀ : Env (mapCtx M.fSort auxT Γ) → Prop} {e : Expr O₁ Γ t}
    {Q₀ : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (he : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Q₀ B)
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P₀ (evalEnvMap envMap ρ))
    (hPost : ∀ ρ y, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q₀ (evalEnvMap envMap ρ) y → Q ρ (y, rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl envMap rExpr P (.ret e) Q B := by
  have heSub := sessOK_conseqF (SessOK.liftReE_substExpr_wire envMap hwEnv he) hPre (fun _ y _ _ hq => hq) le_rfl
  have hrSub : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 rExpr) (fun ρ r => r = rExpr.eval ρ) 0 :=
    SessOK.liftRe_ret rExpr (liftQFree_of_noOpExpr rExpr (noOpExpr_of_isWireOnly rExpr hwR))
      (fun ρ _ _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) rExpr hwR ρ)
      (fun _ _ _ => rfl)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ rExpr (noOpExpr_of_isWireOnly rExpr hwR) ρ))
  exact .ret (sessOK_conseqF (RouterSubstExt.SessOK.liftReE_pair _ _ heSub hrSub) (fun _ hp _ => hp)
    (fun ρ p hp hρ hpq => by
      rcases p with ⟨y, r⟩
      have hr : r = rExpr.eval ρ := hpq.2
      subst hr
      exact hPost ρ y hp hρ hpq.1)
    (Nat.add_zero B).le)

/-- Direct `0`-work `SubstSrcOK.ret` constructor for any op-free source expression (`noOpExpr e`). -/
theorem SubstSrcOK.ret_noOp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {auxT rStTy : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P : Env Δ → Prop} (e : Expr O₁ Γ t)
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} (hNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) (evalEnvMap envMap ρ))
    (hPost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q ρ ((compilePureAuxExpr M e).eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl envMap rExpr P (.ret e) Q 0 := by
  have heNo := noOpExpr_compilePureAuxExpr M e hNo
  have hPairNo : noOpExpr (.pair (substExpr envMap (compilePureAuxExpr M e)) rExpr) = true := by
    simp only [noOpExpr, Bool.and_eq_true]
    exact ⟨RedFSAuthBody.noOpExpr_substExpr envMap (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (hwEnv v)) _ heNo,
      noOpExpr_of_isWireOnly _ hwR⟩
  refine .ret (SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hPairNo)
    (fun ρ hp hρ => ⟨exprFitsW_substExpr w (aEnc ℓ Pt) envMap _ ρ
      (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (hwEnv v) ρ) (hFit ρ hp hρ),
      exprFitsW_of_isWireOnly w (aEnc ℓ Pt) rExpr hwR ρ⟩)
    (fun ρ hp hρ => by
      dsimp only [Expr.eval]
      rw [substExpr_eval]
      exact hPost ρ hp hρ)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hPairNo ρ)))

/-! ### `SubstOK.renameM` & `SubstSrcOK.renameM` (`0`-overhead renaming strippers) -/

private theorem liftEnv1_comp_liftRen {S : Sig} {O : Ops S} {a : Ty S} {Γ Γ' Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftEnv1 envMap (liftRen ren v)) =
      liftEnv1 (fun ⦃_⦄ v => envMap (ren v)) := by
  funext u v; cases v <;> rfl

private theorem liftEnv2_comp_liftRen {S : Sig} {O : Ops S} {a b : Ty S} {Γ Γ' Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: b :: Γ) _) => liftEnv2 envMap (liftRen (liftRen ren) v)) =
      liftEnv2 (fun ⦃_⦄ v => envMap (ren v)) := by
  funext u v
  cases v with
  | zero => rfl
  | succ v' => cases v' <;> rfl

private theorem liftEnvFst_comp_liftRen {S : Sig} {O : Ops S} {a rStTy : Ty S}
    {Γ Γ' Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftEnvFst (rStTy := rStTy) envMap (liftRen ren v)) =
      liftEnvFst (rStTy := rStTy) (fun ⦃_⦄ v => envMap (ren v)) := by
  funext u v; cases v <;> rfl

private theorem liftEnvFold_comp_liftRen {S : Sig} {O : Ops S} {a b rStTy : Ty S}
    {Γ Γ' Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: b :: Γ) _) =>
      liftEnvFold (rStTy := rStTy) envMap (liftRen (liftRen ren) v)) =
      liftEnvFold (rStTy := rStTy) (fun ⦃_⦄ v => envMap (ren v)) := by
  funext u v
  cases v with
  | zero => rfl
  | succ v' => cases v' <;> rfl

private theorem liftEnvPred2_comp_liftRen {S : Sig} {O : Ops S} {a x : Ty S}
    {Γ Γ' Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) =>
      liftEnvPred2 (x := x) envMap (liftRen ren v)) =
      liftEnvPred2 (x := x) (fun ⦃_⦄ v => envMap (ren v)) := by
  funext u v; cases v <;> rfl

private theorem liftEnvMk3_comp_liftRen {S : Sig} {O : Ops S} {a y x : Ty S}
    {Γ Γ' Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) =>
      liftEnvMk3 (y := y) (x := x) envMap (liftRen ren v)) =
      liftEnvMk3 (y := y) (x := x) (fun ⦃_⦄ v => envMap (ren v)) := by
  funext u v; cases v <;> rfl

/-- Syntactic commutation of `substExpr` with `Expr.renameM`. -/
theorem substExpr_renameM {S : Sig} {O : Ops S} {Γ Γ' Δ : List (Ty S)} {t : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (e : Expr O Γ t) :
    substExpr envMap (e.renameM ren) = substExpr (fun ⦃_⦄ v => envMap (ren v)) e := by
  induction e generalizing Γ' Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih | len _ ih | op _ _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | tconst _ ih =>
    simp [Expr.renameM, substExpr, ih]
  | pair _ _ iha ihb | add _ _ iha ihb | sub _ _ iha ihb
  | eqN _ _ iha ihb | lt _ _ iha ihb | and _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp [Expr.renameM, substExpr, iha, ihb]
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    simp [Expr.renameM, substExpr, ih1, ih2, ih3]
  | letE _ _ iha ihb =>
    simp only [Expr.renameM, substExpr, iha, ihb, liftEnv1_comp_liftRen]
  | caseOpt _ _ _ ihe ihn ihs =>
    simp only [Expr.renameM, substExpr, ihe, ihn, ihs, liftEnv1_comp_liftRen]
  | caseSum _ _ _ ihe ihl ihr =>
    simp only [Expr.renameM, substExpr, ihe, ihl, ihr, liftEnv1_comp_liftRen]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    simp only [Expr.renameM, substExpr, ihl, ihp, liftEnv1_comp_liftRen]
  | foldrB _ _ _ _ ihl ihz ihf =>
    simp only [Expr.renameM, substExpr, ihl, ihz, ihf, liftEnv2_comp_liftRen]

private theorem comp_queries_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Γ' : List (Ty S)} {t : Ty S} (qc : I.Tag → ℕ) (sc : I.smp.Samp → ℕ)
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (c : Comp O I Γ t) : (c.renameM ren).queries qc sc = c.queries qc sc := by
  induction c generalizing Γ' with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
    simp [Comp.renameM, Comp.queries, ihc, ihk]
  | iter _ _ _ ih | foldM _ _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih =>
    simp [Comp.renameM, Comp.queries, ih]

private theorem substNoQueryComp_renameM {S : Sig} {O : Ops S} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    {Γ Γ' Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u)
    (c : Comp O I₁ Γ t) (h : (c.renameM ren).queries (fun _ => 1) (fun _ => 0) = 0) :
    substNoQueryComp mapSamp envMap (c.renameM ren) h =
      substNoQueryComp mapSamp (fun ⦃_⦄ v => envMap (ren v)) c
        (by rwa [comp_queries_renameM] at h) := by
  induction c generalizing Γ' Δ with
  | ret e => simp [Comp.renameM, substNoQueryComp, substExpr_renameM]
  | bind c k ihc ihk =>
    simp only [Comp.renameM, substNoQueryComp, ihc, ihk, liftEnv1_comp_liftRen]
  | ite b c d ihc ihd =>
    simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ihc, ihd]
  | caseOpt e n s ihn ihs =>
    simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ihn, ihs, liftEnv1_comp_liftRen]
  | caseSum e l r ihl ihr =>
    simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ihl, ihr, liftEnv1_comp_liftRen]
  | sample s e =>
    simp only [Comp.renameM, substNoQueryComp, substExpr_renameM]
  | query _ _ =>
    exfalso; simp [Comp.renameM, Comp.queries] at h
  | iter n e body ih =>
    cases n with
    | zero => simp [Comp.renameM, substNoQueryComp, substExpr_renameM]
    | succ n =>
      simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ih, liftEnv1_comp_liftRen]
  | foldM K l z f ih =>
    cases K with
    | zero => simp [Comp.renameM, substNoQueryComp, substExpr_renameM]
    | succ K =>
      simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ih, liftEnv2_comp_liftRen]
  | findM K l p ih =>
    cases K with
    | zero => simp [Comp.renameM, substNoQueryComp, substExpr_renameM]
    | succ K =>
      simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ih, liftEnv1_comp_liftRen]
  | anyM K l p ih =>
    cases K with
    | zero => simp [Comp.renameM, substNoQueryComp, substExpr_renameM]
    | succ K =>
      simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ih, liftEnv1_comp_liftRen]
  | mapM K l f ih =>
    cases K with
    | zero => rfl
    | succ K =>
      simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ih, liftEnv1_comp_liftRen]
  | consumeFirstM K l p mk ih =>
    cases K with
    | zero => rfl
    | succ K =>
      simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ih, liftEnv1_comp_liftRen]

/-- Syntactic commutation of `substQueryComp` with `Comp.renameM`. -/
theorem substQueryComp_renameM {S : Sig} {O : Ops S} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)) {Γ Γ' Δ : List (Ty S)} {t : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (rExpr : Expr O Δ rStTy)
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (c : Comp O I₁ Γ t) :
    substQueryComp mapSamp qImpl envMap rExpr (c.renameM ren) =
      substQueryComp mapSamp qImpl (fun ⦃_⦄ v => envMap (ren v)) rExpr c := by
  induction c generalizing Γ' Δ with
  | ret e => simp [Comp.renameM, substQueryComp, substExpr_renameM]
  | bind c k ihc ihk =>
    simp only [Comp.renameM, substQueryComp, ihc, ihk, liftEnvFst_comp_liftRen]
  | ite b c d ihc ihd =>
    simp only [Comp.renameM, substQueryComp, substExpr_renameM, ihc, ihd]
  | caseOpt e n s ihn ihs =>
    simp only [Comp.renameM, substQueryComp, substExpr_renameM, ihn, ihs, liftEnv1_comp_liftRen]
  | caseSum e l r ihl ihr =>
    simp only [Comp.renameM, substQueryComp, substExpr_renameM, ihl, ihr, liftEnv1_comp_liftRen]
  | sample s e =>
    simp only [Comp.renameM, substQueryComp, substExpr_renameM]
  | query g e =>
    simp only [Comp.renameM, substQueryComp, substExpr_renameM]
  | iter n e body ih =>
    simp only [Comp.renameM, substQueryComp, substExpr_renameM, ih, liftEnvFst_comp_liftRen]
  | foldM K l z f ih =>
    simp only [Comp.renameM, substQueryComp, substExpr_renameM, ih, liftEnvFold_comp_liftRen]
  | findM K l p ih =>
    cases K with
    | zero => rfl
    | succ K =>
      have hq : ((Comp.findM (K + 1) l p).renameM ren).queries (fun _ => 1) (fun _ => 0) =
          (Comp.findM (K + 1) l p).queries (fun _ => 1) (fun _ => 0) :=
        comp_queries_renameM _ _ ren (Comp.findM (K + 1) l p)
      by_cases hc0 : (Comp.findM (K + 1) l p).queries (fun _ => 1) (fun _ => 0) = 0
      · have hc0r : ((Comp.findM (K + 1) l p).renameM ren).queries (fun _ => 1) (fun _ => 0) = 0 :=
          hq.trans hc0
        have hc0' : (Comp.findM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := hc0r
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte]
        congr 1
        exact substNoQueryComp_renameM mapSamp envMap ren (Comp.findM (K + 1) l p) hc0r
      · have hc0' : ¬ (Comp.findM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := fun h => hc0 (hq.symm.trans h)
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte,
          substExpr_renameM, ih, liftEnvPred2_comp_liftRen]
  | anyM K l p ih =>
    cases K with
    | zero => rfl
    | succ K =>
      have hq : ((Comp.anyM (K + 1) l p).renameM ren).queries (fun _ => 1) (fun _ => 0) =
          (Comp.anyM (K + 1) l p).queries (fun _ => 1) (fun _ => 0) :=
        comp_queries_renameM _ _ ren (Comp.anyM (K + 1) l p)
      by_cases hc0 : (Comp.anyM (K + 1) l p).queries (fun _ => 1) (fun _ => 0) = 0
      · have hc0r : ((Comp.anyM (K + 1) l p).renameM ren).queries (fun _ => 1) (fun _ => 0) = 0 :=
          hq.trans hc0
        have hc0' : (Comp.anyM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := hc0r
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte]
        congr 1
        exact substNoQueryComp_renameM mapSamp envMap ren (Comp.anyM (K + 1) l p) hc0r
      · have hc0' : ¬ (Comp.anyM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := fun h => hc0 (hq.symm.trans h)
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte,
          substExpr_renameM, ih, liftEnvPred2_comp_liftRen]
  | mapM K l f ih =>
    cases K with
    | zero => rfl
    | succ K =>
      have hq : ((Comp.mapM (K + 1) l f).renameM ren).queries (fun _ => 1) (fun _ => 0) =
          (Comp.mapM (K + 1) l f).queries (fun _ => 1) (fun _ => 0) :=
        comp_queries_renameM _ _ ren (Comp.mapM (K + 1) l f)
      by_cases hc0 : (Comp.mapM (K + 1) l f).queries (fun _ => 1) (fun _ => 0) = 0
      · have hc0r : ((Comp.mapM (K + 1) l f).renameM ren).queries (fun _ => 1) (fun _ => 0) = 0 :=
          hq.trans hc0
        have hc0' : (Comp.mapM (K + 1) (l.renameM ren) (f.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := hc0r
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte]
        congr 1
        exact substNoQueryComp_renameM mapSamp envMap ren (Comp.mapM (K + 1) l f) hc0r
      · have hc0' : ¬ (Comp.mapM (K + 1) (l.renameM ren) (f.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := fun h => hc0 (hq.symm.trans h)
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte,
          substExpr_renameM, ih, liftEnvPred2_comp_liftRen]
  | consumeFirstM K l p mk ih =>
    cases K with
    | zero => rfl
    | succ K =>
      have hq : ((Comp.consumeFirstM (K + 1) l p mk).renameM ren).queries (fun _ => 1)
          (fun _ => 0) = (Comp.consumeFirstM (K + 1) l p mk).queries (fun _ => 1) (fun _ => 0) :=
        comp_queries_renameM _ _ ren (Comp.consumeFirstM (K + 1) l p mk)
      by_cases hc0 : (Comp.consumeFirstM (K + 1) l p mk).queries (fun _ => 1) (fun _ => 0) = 0
      · have hc0r : ((Comp.consumeFirstM (K + 1) l p mk).renameM ren).queries (fun _ => 1)
            (fun _ => 0) = 0 := hq.trans hc0
        have hc0' : (Comp.consumeFirstM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))
            (mk.renameM (liftRen ren))).queries (fun _ => 1) (fun _ => 0) = 0 := hc0r
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte]
        congr 1
        exact substNoQueryComp_renameM mapSamp envMap ren (Comp.consumeFirstM (K + 1) l p mk) hc0r
      · have hc0' : ¬ (Comp.consumeFirstM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))
            (mk.renameM (liftRen ren))).queries (fun _ => 1) (fun _ => 0) = 0 :=
          fun h => hc0 (hq.symm.trans h)
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte,
          substExpr_renameM, ih, liftEnvPred2_comp_liftRen, liftEnvMk3_comp_liftRen]

/-- Universal `SubstOK.renameM` rule (`0` overhead). -/
theorem SubstOK.renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁} {rStTy : Ty (atomicSig ℓ Pt)}
    {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₁.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₁.smp.sTy s)}
    {qImpl : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)}
    {Γ Γ' Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ' u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {B : ℕ} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u)
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ Γ t}
    (h : SubstOK K decT hw0 enc Ans Wd mapSamp qImpl (fun ⦃_⦄ v => envMap (ren v)) rExpr P c Q B) :
    SubstOK K decT hw0 enc Ans Wd mapSamp qImpl envMap rExpr P (c.renameM ren) Q B :=
  .direct (by rw [substQueryComp_renameM]; exact h.sessOK)

/-- Lifts a source context renaming `ren : Var Γ u → Var Γ' u` to `mapCtx f auxT`, preserving
`auxVar` at the base of the context. -/
@[expose] def mapRenAux {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) :
    ∀ {Γ Γ' : List (Ty S₁)} (_ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) ⦃u : Ty S₂⦄,
      Var (mapCtx f auxT Γ) u → Var (mapCtx f auxT Γ') u
  | [], Γ', _, _, .zero => auxVar f auxT Γ'
  | _ :: _, _, ren, _, .zero => mapVarAux f auxT (ren .zero)
  | _ :: _, _, ren, _, .succ v => mapRenAux f auxT (fun ⦃_⦄ w => ren (.succ w)) v

private theorem mapRenAux_mapVarAux {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) :
    ∀ {Γ Γ' : List (Ty S₁)} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) {u : Ty S₁} (v : Var Γ u),
      mapRenAux f auxT ren (mapVarAux f auxT v) = mapVarAux f auxT (ren v)
  | _ :: _, _, _, _, .zero => rfl
  | _ :: _, _, ren, _, .succ v => mapRenAux_mapVarAux f auxT (fun ⦃_⦄ w => ren (.succ w)) v

private theorem mapRenAux_auxVar {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) :
    ∀ {Γ Γ' : List (Ty S₁)} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u),
      mapRenAux f auxT ren (auxVar f auxT Γ) = auxVar f auxT Γ'
  | [], _, _ => rfl
  | _ :: _, _, ren => mapRenAux_auxVar f auxT (fun ⦃_⦄ w => ren (.succ w))

private theorem mapRenAux_succ_right {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) (a : Ty S₁) :
    ∀ {Γ Γ' : List (Ty S₁)} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) {u : Ty S₂} (v : Var (mapCtx f auxT Γ) u),
      mapRenAux f auxT (fun ⦃_⦄ w => Var.succ (u := a) (ren w)) v =
        Var.succ (u := mapTy f a) (mapRenAux f auxT ren v)
  | [], _, _, _, .zero => rfl
  | _ :: _, _, _, _, .zero => rfl
  | _ :: _, _, ren, _, .succ v =>
      mapRenAux_succ_right f auxT a (fun ⦃_⦄ w => ren (.succ w)) v

private theorem mapRenAux_liftRen {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {Γ Γ' : List (Ty S₁)} {a : Ty S₁} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    mapRenAux f auxT (liftRen (a := a) ren) = liftRen (mapRenAux f auxT ren) := by
  funext u v
  cases v with
  | zero => rfl
  | succ v => exact mapRenAux_succ_right f auxT a ren v

private theorem compilePureAuxExpr_rename {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ Γ' : List (Ty S₁)} {t : Ty S₁} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (e : Expr O₁ Γ t),
      compilePureAuxExpr M (e.renameM ren) = (compilePureAuxExpr M e).renameM (mapRenAux M.fSort auxT ren)
  | _, _, _, ren, .var v => by
      dsimp only [Expr.renameM, compilePureAuxExpr]
      exact (congrArg Expr.var (mapRenAux_mapVarAux M.fSort auxT ren v)).symm
  | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ren, .fst a | _, _, _, ren, .snd a | _, _, _, ren, .inl a | _, _, _, ren, .inr a
  | _, _, _, ren, .some a | _, _, _, ren, .not a | _, _, _, ren, .len a
  | _, _, _, ren, .mulK _ a | _, _, _, ren, .divK _ a | _, _, _, ren, .modK _ a
  | _, _, _, ren, .tconst a => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename M ren a]
  | Γ, Γ', _, ren, .op o a => by
      dsimp only [Expr.renameM, compilePureAuxExpr, callPureMacroAux]
      congr 1
      · exact compilePureAuxExpr_rename M ren a
      · refine (expr_renameM_comp_eq ?_ (M.opMacro o)).symm
        intro u v
        rcases v with _ | _ | ⟨⟨⟩⟩
        · rfl
        · exact congrArg Var.succ (mapRenAux_auxVar M.fSort auxT ren)
  | _, _, _, ren, .pair a b | _, _, _, ren, .add a b | _, _, _, ren, .sub a b
  | _, _, _, ren, .lt a b | _, _, _, ren, .eqN a b | _, _, _, ren, .and a b
  | _, _, _, ren, .cons a b | _, _, _, ren, .take a b | _, _, _, ren, .appendL _ a b
  | _, _, _, ren, .tget a b => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename M ren a, compilePureAuxExpr_rename M ren b]
  | _, _, _, ren, .ite a b c | _, _, _, ren, .tset a b c => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename M ren a,
        compilePureAuxExpr_rename M ren b, compilePureAuxExpr_rename M ren c]
  | _, _, _, ren, .letE a b | _, _, _, ren, .findB _ a b | _, _, _, ren, .anyB _ a b
  | _, _, _, ren, .mapB _ a b => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename M ren a,
        compilePureAuxExpr_rename M (liftRen ren) b, mapRenAux_liftRen]
  | _, _, _, ren, .caseOpt a b c => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename M ren a,
        compilePureAuxExpr_rename M ren b, compilePureAuxExpr_rename M (liftRen ren) c,
        mapRenAux_liftRen]
  | _, _, _, ren, .caseSum a b c => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename M ren a,
        compilePureAuxExpr_rename M (liftRen ren) b, compilePureAuxExpr_rename M (liftRen ren) c,
        mapRenAux_liftRen]
  | _, _, _, ren, .foldrB _ a b c => by
      simp [Expr.renameM, compilePureAuxExpr, compilePureAuxExpr_rename M ren a, compilePureAuxExpr_rename M ren b,
        compilePureAuxExpr_rename M (liftRen (liftRen ren)) c, mapRenAux_liftRen]

private theorem compilePureAuxComp_rename {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ Γ' : List (Ty S₁)} {t : Ty S₁} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (c : Comp O₁ I₁ Γ t),
      compilePureAuxComp M (c.renameM ren) = (compilePureAuxComp M c).renameM (mapRenAux M.fSort auxT ren)
  | _, _, _, ren, .ret e => congrArg Comp.ret (compilePureAuxExpr_rename M ren e)
  | Γ, Γ', _, ren, .sample s e => by
      dsimp only [Comp.renameM, compilePureAuxComp, callMacroAux]
      congr 1
      · exact congrArg Comp.ret (compilePureAuxExpr_rename M ren e)
      · refine (comp_renameM_comp_eq ?_ (M.sampMacro s)).symm
        intro u v
        rcases v with _ | _ | ⟨⟨⟩⟩
        · rfl
        · exact congrArg Var.succ (mapRenAux_auxVar M.fSort auxT ren)
  | Γ, Γ', _, ren, .query g e => by
      dsimp only [Comp.renameM, compilePureAuxComp, callMacroAux]
      congr 1
      · exact congrArg Comp.ret (compilePureAuxExpr_rename M ren e)
      · refine (comp_renameM_comp_eq ?_ (M.queryMacro g)).symm
        intro u v
        rcases v with _ | _ | ⟨⟨⟩⟩
        · rfl
        · exact congrArg Var.succ (mapRenAux_auxVar M.fSort auxT ren)
  | _, _, _, ren, .bind c k => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxComp_rename M ren c,
        compilePureAuxComp_rename M (liftRen ren) k, mapRenAux_liftRen]
  | _, _, _, ren, .ite b c d => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename M ren b,
        compilePureAuxComp_rename M ren c, compilePureAuxComp_rename M ren d]
  | _, _, _, ren, .caseOpt e n s => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename M ren e,
        compilePureAuxComp_rename M ren n, compilePureAuxComp_rename M (liftRen ren) s,
        mapRenAux_liftRen]
  | _, _, _, ren, .caseSum e l r => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename M ren e,
        compilePureAuxComp_rename M (liftRen ren) l, compilePureAuxComp_rename M (liftRen ren) r,
        mapRenAux_liftRen]
  | _, _, _, ren, .iter n e body | _, _, _, ren, .findM n e body
  | _, _, _, ren, .anyM n e body | _, _, _, ren, .mapM n e body => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename M ren e,
        compilePureAuxComp_rename M (liftRen ren) body, mapRenAux_liftRen]
  | _, _, _, ren, .consumeFirstM K l p mk => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename M ren l,
        compilePureAuxComp_rename M (liftRen ren) p,
        compilePureAuxExpr_rename M (liftRen ren) mk, mapRenAux_liftRen]
  | _, _, _, ren, .foldM K l z f => by
      simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename M ren l, compilePureAuxExpr_rename M ren z,
        compilePureAuxComp_rename M (liftRen (liftRen ren)) f, mapRenAux_liftRen]

/-- Universal `SubstSrcOK.renameM` rule (`0` overhead). -/
theorem SubstSrcOK.renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {auxT rStTy : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ Γ' : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ') u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) {c : Comp O₁ I₁ Γ t} (h : SubstSrcOK K decT hw0 enc Ans Wd M mapSamp qImpl
      (fun ⦃_⦄ v => envMap (mapRenAux M.fSort auxT ren v)) rExpr P c Q B) :
    SubstSrcOK K decT hw0 enc Ans Wd M mapSamp qImpl envMap rExpr P (c.renameM ren) Q B := by
  refine .direct ?_
  rw [compilePureAuxComp_rename]
  exact SubstOK.renameM (mapRenAux M.fSort auxT ren) h.substOK

/-- Per-sampler `Ans` guard for `CKASamp` (nontrivial only on `.i`, which resamples `Pt`). -/
@[expose] def ckaSampAns {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))) :
    (s : CKASamp) → (mapTy (fSortCKA ℓ Pt)
        ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
          ($ᵗ (BitVec 256))).smp.sTy s)).denote → Prop
  | .i, y => Ans (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y
  | .bit, _ => True
  | .kr, _ => True
  | .kc, _ => True
  | .ccoins, _ => True
  | .k, _ => True

/-- Direct `SubstSrcOK` rule for `.sample s .unit` on `fsMultiPureAuxBundle` (`0` extra work). -/
theorem SubstSrcOK.sample_fsMulti {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    (stage la : Bool) (sIdx qep' qR B0 : ℕ) {Γ : List _} {Δ : List (Ty (atomicSig ℓ Pt))} (envMap : ∀ ⦃u⦄,
      Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    (hrWire : isWireOnly rExpr = true) (s : CKASamp) {Bs : ℕ} (hS : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      match s with
      | .bit => Wd.s UniformSamplerTag.bool () ≤ Bs
      | .kr | .kc | .ccoins | .k =>
          Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs ∧
          (∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
              (fsaeadHeaderIface ℓ Pt))
            (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
              hw0)).smp.samp (UniformSamplerTag.base AtomicBaseUnif.bv256) ()),
            ValFitsW w (aEnc ℓ Pt) (.base .bv256) y)
      | .i =>
          Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ Bs ∧
          (∀ y, Ans (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y →
            ValFitsW w (aEnc ℓ Pt) (.base .pt) y))
    (Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt)
        ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
          ($ᵗ (BitVec 256))).smp.sTy s)) (routerStTy ℓ Pt)).denote → Prop)
    (hQ : ∀ ρ y, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → ckaSampAns Ans s y → Q ρ (y, rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := Γ) envMap rExpr P (.sample s .unit) Q Bs := by
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  let mapSamp : ∀ (s' : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s') →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s') :=
    fun s' {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e
  let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
  have hrNo := noOpExpr_of_isWireOnly rExpr hrWire
  have hPairNo : noOpExpr (.pair (substExpr envMap (compilePureAuxExpr M .unit)) rExpr) = true := by
    simp [compilePureAuxExpr, substExpr, noOpExpr, hrNo]
  have he : SessOK w (aEnc ℓ Pt) Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.pair (substExpr envMap (compilePureAuxExpr M .unit)) rExpr))
      (fun ρ v => v = ((), rExpr.eval ρ)) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hPairNo)
      (fun ρ _ _ => ⟨trivial, exprFitsW_of_isWireOnly w (aEnc ℓ Pt) rExpr hrWire ρ⟩)
      (fun _ _ _ => rfl)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hPairNo ρ))
  let P1 : Env (.prod .unit (routerStTy ℓ Pt) :: Δ) → Prop :=
    fun ρ' => P (envTl ρ') ∧ envHd ρ' = ((), rExpr.eval (envTl ρ'))
  have hTlFits : ∀ {a : Ty (atomicSig ℓ Pt)} {ρ' : Env (a :: Δ)},
      EnvFitsW w (aEnc ℓ Pt) ρ' → EnvFitsW w (aEnc ℓ Pt) (envTl ρ') := by
    intro a ρ' hρ'; cases ρ'; exact hρ'.2
  cases s with
  | bit =>
    refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le
    refine SubstSrcOK.sample (M := M) (mapSamp := mapSamp) (qImpl := qImpl) (e := .unit)
      .bit (fun ρ v => v = ((), rExpr.eval ρ)) he ?_
    have hSamp : SessOK w (aEnc ℓ Pt) Ans Wd P1 (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (.sample (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) UniformSamplerTag.bool .unit))
        (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ'))) Bs :=
      (Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.SessOK.liftRe_sample_bool (Be := 0) .unit rfl
        (fun ρ' hp hρ' => ⟨by simp [exprFitsW], Nat.zero_le _, hS (envTl ρ') hp.1 (hTlFits hρ')⟩)
        (fun ρ' hp hρ' y _ => ⟨trivial, hQ (envTl ρ') y hp.1 (hTlFits hρ') trivial⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le
    refine SubstOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bs).le
    exact SubstOK.sample _ (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ'))) hSamp
      ⟨rfl, fun ρ'' hp'' _ => ⟨And.intro trivial trivial, le_rfl, by
        rcases ρ'' with _ | ⟨y, _ | ⟨⟨_, rVal⟩, ρ⟩⟩
        have hrEq : rVal = rExpr.eval ρ := congrArg Prod.snd hp''.1.2
        subst hrEq; exact hp''.2⟩⟩
  | kr | kc | ccoins | k =>
    refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le
    refine SubstSrcOK.sample (M := M) (mapSamp := mapSamp) (qImpl := qImpl) (e := .unit)
      _ (fun ρ v => v = ((), rExpr.eval ρ)) he ?_
    have hSamp : SessOK w (aEnc ℓ Pt) Ans Wd P1 (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (.sample (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (UniformSamplerTag.base AtomicUnifBase.bv256) .unit))
        (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ'))) Bs :=
      (SessOK.liftRe_sample_bv256 (Be := 0) .unit rfl
        (fun ρ' hp hρ' =>
          ⟨by simp [exprFitsW], Nat.zero_le _, (hS (envTl ρ') hp.1 (hTlFits hρ')).1⟩)
        (fun ρ' hp hρ' y hy => ⟨(hS (envTl ρ') hp.1 (hTlFits hρ')).2 y hy,
          hQ (envTl ρ') y hp.1 (hTlFits hρ') trivial⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le
    refine SubstOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bs).le
    exact SubstOK.sample _ (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ'))) hSamp
      ⟨rfl, fun ρ'' hp'' _ => ⟨And.intro trivial trivial, le_rfl, by
        rcases ρ'' with _ | ⟨y, _ | ⟨⟨_, rVal⟩, ρ⟩⟩
        have hrEq : rVal = rExpr.eval ρ := congrArg Prod.snd hp''.1.2
        subst hrEq; exact hp''.2⟩⟩
  | i =>
    refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le
    refine SubstSrcOK.sample (M := M) (mapSamp := mapSamp) (qImpl := qImpl) (e := .unit)
      .i (fun ρ v => v = ((), rExpr.eval ρ)) he ?_
    have hSamp : SessOK w (aEnc ℓ Pt) Ans Wd P1 (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (.sample (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (UniformSamplerTag.base AtomicUnifBase.pt) .unit))
        (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ'))) Bs :=
      (SessOK.liftRe_sample_pt (Be := 0) .unit rfl
        (fun ρ' hp hρ' =>
          ⟨by simp [exprFitsW], Nat.zero_le _, (hS (envTl ρ') hp.1 (hTlFits hρ')).1⟩)
        (fun ρ' hp hρ' y hy => ⟨(hS (envTl ρ') hp.1 (hTlFits hρ')).2 y hy,
          hQ (envTl ρ') y hp.1 (hTlFits hρ') hy⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le
    refine SubstOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bs).le
    exact SubstOK.sample _ (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ'))) hSamp
      ⟨rfl, fun ρ'' hp'' _ => ⟨And.intro trivial trivial, le_rfl, by
        rcases ρ'' with _ | ⟨y, _ | ⟨⟨_, rVal⟩, ρ⟩⟩
        have hrEq : rVal = rExpr.eval ρ := congrArg Prod.snd hp''.1.2
        subst hrEq; exact hp''.2⟩⟩

/-- Definitional per-tag domain identity for `fsaeadMultiHeaderAdIface` → `fsaeadHeaderIface`. -/
@[expose] def toFsMultiDom {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :
    (g : FSHdrTag) → (mapTy (fSortCKA ℓ Pt)
        ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
          ($ᵗ (BitVec 256))).dom g)).denote →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote
  | .tr, x => x
  | .ch, x => x
  | .cs, x => x
  | .cr, x => x
  | .dl, x => x
  | .ij, x => x

/-- Definitional per-tag codomain identity for `fsaeadMultiHeaderAdIface` → `fsaeadHeaderIface`. -/
@[expose] def toFsMultiCod {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :
    (g : FSHdrTag) → (mapTy (fSortCKA ℓ Pt)
        ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
          ($ᵗ (BitVec 256))).cod g)).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote
  | .tr, y => y
  | .ch, y => y
  | .cs, y => y
  | .cr, y => y
  | .dl, y => y
  | .ij, y => y

/-- Direct `SubstSrcOK` rule for `.query g e` via `RouterQueryCert` when `e` is op-free. -/
theorem SubstSrcOK.query_router_noOp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ} (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv QPre QPost qB)
    (g : FSHdrTag) (u : ℕ) {Γ : List _} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃v⦄, Var _ v → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ v)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)) (e : _)
    {P : Env Δ → Prop} {Q : Env Δ → _ → Prop} (hwEnv : ∀ ⦃v⦄ (x : Var _ v), isWireOnly (envMap x) = true)
    (heNo : noOpExpr e = true) (hrWire : isWireOnly rExpr = true) (hFit : ∀ ρ, P ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e)
        (evalEnvMap envMap ρ))
    (hPre : ∀ ρ, P ρ → QPre g u (toFsMultiDom g ((compilePureAuxExpr
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e).eval
        (evalEnvMap envMap ρ))) ∧
      RInv u (rExpr.eval ρ))
    (hPost : ∀ ρ y, P ρ → QPost g u (toFsMultiDom g ((compilePureAuxExpr
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e).eval
        (evalEnvMap envMap ρ))) (toFsMultiCod g y.1) →
      RInv (u + 1) y.2 → Q ρ y) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e'
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := Γ) envMap rExpr P
      (.query g e) Q (qB g) := by
  intro M mapSamp qImpl
  have hePair := lExprOK_pair_noOp (K := K) (decT := decT) (hw0 := hw0) (Wd := Wd)
    (envMap := envMap) (e := compilePureAuxExpr M e) (rExpr := rExpr)
    (P := P)
    (Q := fun ρ v =>
      v.1 = (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) ∧
      (QPre g u (toFsMultiDom g v.1) ∧ RInv u v.2))
    (fun ⦃_⦄ x => noOpExpr_of_isWireOnly _ (hwEnv x)) (noOpExpr_compilePureAuxExpr M e heNo)
    (noOpExpr_of_isWireOnly _ hrWire)
    (fun ρ hp => ⟨fun ⦃_⦄ x => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (hwEnv x) ρ,
      hFit ρ hp, exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ hrWire ρ⟩)
    (fun ρ hp => And.intro rfl (hPre ρ hp))
  have heSess : SessOK w (aEnc ℓ Pt) Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.pair (substExpr envMap (compilePureAuxExpr M e)) rExpr))
      (fun ρ v =>
        v.1 = (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) ∧
        (QPre g u (toFsMultiDom g v.1) ∧ RInv u v.2)) 0 :=
    SessOK.liftRe_ret _ hePair.1 (fun ρ hp hρ => (hePair.2 ρ hp hρ).1) (fun ρ hp hρ => (hePair.2 ρ hp hρ).2.2)
      (fun ρ hp hρ => (hePair.2 ρ hp hρ).2.1)
  refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add (qB g)).le
  refine SubstSrcOK.query (M := M) (mapSamp := mapSamp) (qImpl := qImpl) (e := e) g _ heSess ?_
  cases g
  all_goals
    refine SubstOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    exact hc.substQuery _ u (qep := qep') (B0 := B0)
      (And.intro rfl (fun ρ' hp' _ =>
        And.intro (And.intro trivial trivial)
          (And.intro le_rfl (by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hp'.2.2))))
      (fun ρ' y hp' hqp hri => by
        rcases ρ' with _ | ⟨⟨qv, rv⟩, ρ⟩
        have hqvEq : qv = (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) := hp'.2.1
        subst hqvEq
        exact hPost ρ y hp'.1 hqp hri)

end WireSubst

/-! ## §2. Multi-Session FS-AEAD `CKAOp` Certificate Bundle (`FsMultiOpCerts`) -/

section FsMultiOps

/-- Complete `SessOK` operator certificate bundle for all 16 `CKAOp`s on `fsaeadHeaderIface ℓ Pt`
(matching `OuterDFPrngOpsOpCap.shiftedCkaOpCerts_opCap` on `FsG Pt ℓ`). -/
structure FsMultiOpCerts {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (hw0 : 0 < w)
    (Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0))
    (idOf : Party → IdentityKey) (B0 B pqB addrB serB mEqE hEqE mEqM hEqM : ℕ) : Prop where
  ckaInitA : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaInitA))
    (fun _ _ => True) 6300000
  ckaInitB : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaInitB))
    (fun _ _ => True) 0
  ckaSend : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [.prod ckaStT BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaSend))
    (fun _ _ => True) 9500000
  ckaReceive : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [.prod ckaStT PtT, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaReceive))
    (fun _ _ => True) 3200000
  prngInit : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .prngInit))
    (fun _ _ => True) 0
  prngUp : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .prngUp))
    (fun _ _ => True) 6350000
  fsInitSender : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsInitSender))
    (fun _ ss => shiftedSsInitPost ss) 0
  fsInitReceiver : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsInitReceiver))
    (fun _ rs => shiftedRsInitPost rs) 0
  fsSend : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [_, .prod IdKey IdKey] =>
      shiftedFsSendPre pqB addrB (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsSend))
    (fun ρ res => shiftedFsSendPost (sessOpByteCap ℓ) (envHd ρ) res) (shiftedBfsSendOpCap ℓ pqB addrB)
  fsReceive : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [_, .prod IdKey IdKey] =>
      shiftedFsRecvPre serB (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive B)))
    (fun ρ res => shiftedFsRecvPost B0 B serB (envHd ρ) res) (shiftedBfsRecvOpCap ℓ w serB)
  eqT : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [.prod PtT PtT, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .eqT))
    (fun _ _ => True) 3250000
  eqI : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [.prod PtT PtT, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .eqI))
    (fun _ _ => True) 3250000
  eqE : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [.prod lctT lctT, .prod IdKey IdKey] =>
      min (envHd ρ).1.2.1.1.length (envHd ρ).2.2.1.1.length ≤ mEqE ∧
      (envHd ρ).1.2.1.1.length ≤ hEqE ∧ (envHd ρ).2.2.1.1.length ≤ hEqE)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .eqE))
    (fun _ _ => True) (1377 * (mEqE / w) + 120000)
  eqM : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [.prod (.prod lpubT PlainT) (.prod lpubT PlainT), .prod IdKey IdKey] =>
      min (envHd ρ).1.1.2.1.length (envHd ρ).2.1.2.1.length +
        min (optBytesLen (envHd ρ).1.1.2.2.2) (optBytesLen (envHd ρ).2.1.2.2.2) ≤ mEqM ∧
      (envHd ρ).1.1.2.1.length ≤ hEqM ∧ (envHd ρ).2.1.2.1.length ≤ hEqM ∧
      optBytesLen (envHd ρ).1.1.2.2.2 ≤ hEqM ∧ optBytesLen (envHd ρ).2.1.2.2.2 ≤ hEqM)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .eqM))
    (fun _ _ => True) (1377 * (3 * (ℓ / 32)) + 1377 * (mEqM / w) + 230000)
  lamI : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [.unit, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .lamI))
    (fun _ _ => True) 3100000
  defaultE : SessOK w (aEnc ℓ Pt) Ans Wd
    (fun ρ : Env [.unit, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .defaultE))
    (fun _ e => e.1 = 0 ∧ e.2.1.1 = []) 65000

/-- Zero-residual instantiation of `FsMultiOpCerts` on `fsChalAnsA_opCap` & `fsSessQueryCode_opCap`. -/
theorem fsMultiOpCerts_opCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (capTag : FSAEADTag → ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag capNat))
    (idOf : Party → IdentityKey) (B0 B pqB addrB serB mEqE hEqE mEqM hEqM : ℕ)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeadSend : FitsBytesHead w ℓ (max (sessOpByteCap ℓ + pqB + addrB) (sessOpByteCap ℓ)))
    (hHeadRecv : FitsBytesHead w ℓ (2 * serB + 80)) (hHeadEqE : FitsBytesHead w ℓ (2 * hEqE))
    (hHeadEqM : FitsBytesHead w ℓ (2 * hEqM)) :
    FsMultiOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag capNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag capNat)).W
      idOf B0 B pqB addrB serB mEqE hEqE mEqM hEqM := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let pa := primAnsOk_fs_opCap (ℓ := ℓ) (capNat := capNat) C K Dh encPt encT decT lam hw0 capTag
  let qb := primQueryBnd_fs_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capNat := capNat) hw0 hw64 hw192 capTag hfin hPt768
  have hbc := sessOpByteCap_eq ℓ
  refine
    { ckaInitA := (ckaInitAExpr_ok hw64 hPt768 qb _).conseq (fun _ h => h)
        (fun _ _ _ _ => trivial) (by
          change qb.qPtBase + qb.qPtDh ≤ _
          dsimp only [qb, primQueryBnd_fs_opCap,
            OuterDFPrngOpsOpCap.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
          omega)
      ckaInitB := ckaInitBExpr_ok _
      ckaSend := (ckaSendExpr_ok hw64 hPt768 qb _).conseq (fun _ h => h)
        (fun _ _ _ _ => trivial) (by
          change max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh) ≤ _
          dsimp only [qb, primQueryBnd_fs_opCap,
            OuterDFPrngOpsOpCap.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
          omega)
      ckaReceive := (ckaRecvExpr_ok hw64 hPt768 qb _).conseq (fun _ h => h)
        (fun _ _ _ _ => trivial) (by
          change max qb.qPtBase qb.qPtDh ≤ _
          dsimp only [qb, primQueryBnd_fs_opCap,
            OuterDFPrngOpsOpCap.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
          omega)
      prngInit := prngInitExpr_ok _
      prngUp := (prngUpExpr_ok hw64 qb _).conseq (fun _ h => h)
        (fun _ _ _ _ => trivial) (by
          change qb.qExtractPrf + qb.qRootExpand ≤ _
          dsimp only [qb, primQueryBnd_fs_opCap,
            OuterDFPrngOpsOpCap.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
          omega)
      fsInitSender := fsInitSendExpr_ok hw64 _
      fsInitReceiver := fsInitRecvExpr_ok hw64 _
      fsSend := (fsSendExpr_ok hw64 qb pa (fun _ h => h.1.1) (fun _ h => h.1.2)
        hHeadSend).conseq (fun _ h => h) (fun _ _ _ hy => hy) (by
          change _ ≤ shiftedBfsSendOpCap ℓ pqB addrB
          dsimp only [shiftedBfsSendOpCap, qb, primQueryBnd_fs_opCap,
            OuterDFPrngOpsOpCap.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
          rw [hbc]; omega)
      fsReceive := ckaOpMacro_fsReceive_ok hw64 idOf qb B0 B serB
        (shiftedBfsRecvOpCap ℓ w serB) hB0 hB hHeadRecv (fun _ h => h)
        (fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => ⟨h1, h2, h3, h4, h5, h6⟩)
        (fun _ _ => trivial) (by
          dsimp only [shiftedBfsRecvOpCap, qb, primQueryBnd_fs_opCap,
            OuterDFPrngOpsOpCap.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
          omega)
      eqT := (eqPtExpr_ok qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
        (by
          change qb.qPtEq ≤ _
          dsimp only [qb, primQueryBnd_fs_opCap,
            OuterDFPrngOpsOpCap.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
          omega)
      eqI := (eqPtExpr_ok qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
        (by
          change qb.qPtEq ≤ _
          dsimp only [qb, primQueryBnd_fs_opCap,
            OuterDFPrngOpsOpCap.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
          omega)
      eqE := eqEExpr_ok hw64 qb (fun _ h => h) hHeadEqE
      eqM := eqMExpr_ok hw64 qb (fun _ h => h) hHeadEqM
      lamI := (lamIExpr_ok hw64 hPt768 qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
        (by
          change qb.qPtLam ≤ _
          dsimp only [qb, primQueryBnd_fs_opCap,
            OuterDFPrngOpsOpCap.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
          omega)
      defaultE := defaultEExpr_ok hw64 qb _ }

end FsMultiOps

/-! ## §3. `compileFsMultiDFAtomic` Adapter Peeling & `ckaCoinBranchDFRed` Combinators -/

section DFAdapterPeeling

/-- Source signature of `FsMultiCkaDFRed` (`prngSig` at Libsignal message/ciphertext types). -/
abbrev prngSigAt (ℓ : ℕ) (Pt : Type) : Sig :=
  prngSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Sort mapping `fSortCKA` specialized to `prngSigAt ℓ Pt`. -/
abbrev mapTyCKA (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] :
    Ty (prngSigAt ℓ Pt) → Ty (atomicSig ℓ Pt) :=
  mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt)

/-- Source game codec abbreviation for multi-session `SM.specDF` reductions. -/
abbrev ckaCodecDF (ℓ : ℕ) (Pt : Type) :=
  prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Source type of any multi-session `fsaeadMultiHeaderAdIface` 6-oracle `SM.specDF` reduction
passed into `compileFsMultiDFAtomic`. -/
abbrev FsMultiCkaDFRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
    (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (ckaCodecDF ℓ Pt) .unit .unit .bool .bool

theorem outerDFQinOf_valFitsW {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (Fig8DFG Pt ℓ).Domain) (ht : outerDFQinOf Pt ℓ w n t) :
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) := by
  have hQ := outerDFQinOf_hQin t ht
  have hfit : Fits w (BitCodec.encode t).length := lt_of_le_of_lt hQ.2 (outerDF_qMaxFit hWin hℓ hW)
  exact valFitsW_qenc_of_natFieldsFit_and_fits t hQ.1 hfit

private theorem isWireOnly_fig8AdaptQDF {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    isWireOnly (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) = true := rfl

private theorem isWireOnly_fig8AdaptRDF {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    isWireOnly (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) = true := rfl

private theorem lExprOK_substPair_wire_eval {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t rStTy : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    (he : isWireOnly e = true) (hr : isWireOnly rExpr = true)
    (hQ : ∀ ρ, P ρ → Q ρ (e.eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    LExprOK K decT hw0 (aEnc ℓ Pt) Wd P (.pair (substExpr envMap e) rExpr) Q 0 :=
  lExprOK_substPair_wire henv he hr fun ρ hP => by
    rw [substExpr_eval]
    exact hQ ρ hP

/-- Concrete `envMap` for `R.init` after stripping `Comp.wkTop2`. -/
@[expose] def envInitTop2 {S : Sig} {O : Ops S} {auxT rStTy : Ty S} :
    ∀ ⦃u⦄, Var [.unit, auxT] u →
      Expr O [.prod .unit rStTy, .prod auxT rStTy, .prod (.prod .unit auxT) rStTy, .unit] u
  | _, .zero => .fst (.var .zero)
  | _, .succ .zero => .fst (.var (.succ .zero))

theorem isWireOnly_envInitTop2 {S : Sig} {O : Ops S} {auxT rStTy : Ty S} : ∀ ⦃u⦄ (v : Var [.unit, auxT] u),
      isWireOnly (envInitTop2 (O := O) (auxT := auxT) (rStTy := rStTy) v) = true
  | _, .zero => rfl
  | _, .succ .zero => rfl

/-- Concrete `envMap` for `R.handle` / `R.finish` after stripping `Comp.wkTop3`. -/
@[expose] def envTop3 {S : Sig} {O : Ops S} {a b d x y rStTy : Ty S} :
    ∀ ⦃u⦄, Var [a, b, d] u → Expr O [.prod a rStTy, .prod b rStTy, .prod d rStTy, .prod x rStTy, y] u
  | _, .zero => .fst (.var .zero)
  | _, .succ .zero => .fst (.var (.succ .zero))
  | _, .succ (.succ .zero) => .fst (.var (.succ (.succ .zero)))

theorem isWireOnly_envTop3 {S : Sig} {O : Ops S} {a b d x y rStTy : Ty S} : ∀ ⦃u⦄ (v : Var [a, b, d] u),
      isWireOnly (envTop3 (O := O) (a := a) (b := b) (d := d) (x := x) (y := y) (rStTy := rStTy) v) = true
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl

/-- Strips `Comp.wkTop2` inside `SubstOK`, replacing the 3-layer `liftEnvFst` stack by `envInitTop2`. -/
private theorem substOK_wkTop2_of_src {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₀ : Sig} {O₀ : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀} {I₀ : Iface S₀ T₀} {I₁ : Iface (atomicSig ℓ Pt) T₀}
    {auxT rStTy : Ty (atomicSig ℓ Pt)} {outT : Ty S₀}
    (M : PureAuxBundle S₀ (atomicSig ℓ Pt) O₀ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₀ I₁ auxT)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₁.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (cInit : Comp O₀ I₀ [.unit] outT)
    {P : Env [.prod .unit rStTy, .prod auxT rStTy, .prod (.prod .unit auxT) rStTy, .unit] → Prop}
    {Q : Env [.prod .unit rStTy, .prod auxT rStTy, .prod (.prod .unit auxT) rStTy, .unit] →
      (Ty.prod (mapTy M.fSort outT) rStTy).denote → Prop} {B : ℕ}
    (hSrc : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [.unit])
      (envInitTop2 (auxT := auxT) (rStTy := rStTy)) (.snd (.var .zero)) P cInit Q B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
      (liftEnvFst (a := .unit) (rStTy := rStTy) (liftEnvFst (a := auxT) (rStTy := rStTy)
          (liftEnvFst (a := .prod .unit auxT) (rStTy := rStTy)
            (envId1 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := .unit)))))
      (.snd (.var .zero)) P (Comp.wkTop2 (compilePureAuxComp M cInit)) Q B := by
  dsimp only [Comp.wkTop2]
  refine SubstOK.renameM _ ?_
  exact Eq.ndrec
    (motive := fun em => SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl em (.snd (.var .zero))
      P (compilePureAuxComp M cInit) Q B)
    hSrc.substOK
    (by funext u v; rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl)

/-- Strips `Comp.wkTop3` inside `SubstOK`, replacing the 3-layer `liftEnvFst` stack by `envTop3`. -/
private theorem substOK_wkTop3_of_src {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₀ : Sig} {O₀ : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀} {I₀ : Iface S₀ T₀} {I₁ : Iface (atomicSig ℓ Pt) T₀}
    {sT bT outT : Ty S₀} {auxT x y rStTy : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₀ (atomicSig ℓ Pt) O₀ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₀ I₁ auxT)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₁.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (c : Comp O₀ I₀ [sT, bT] outT) {P : Env [.prod (mapTy M.fSort sT) rStTy, .prod (mapTy M.fSort bT) rStTy,
      .prod auxT rStTy, .prod x rStTy, y] → Prop}
    {Q : Env [.prod (mapTy M.fSort sT) rStTy, .prod (mapTy M.fSort bT) rStTy, .prod auxT rStTy, .prod x rStTy, y] →
      (Ty.prod (mapTy M.fSort outT) rStTy).denote → Prop} {B : ℕ}
    (hSrc : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [sT, bT])
      (envTop3 (a := mapTy M.fSort sT) (b := mapTy M.fSort bT) (d := auxT) (x := x) (y := y) (rStTy := rStTy))
      (.snd (.var .zero)) P c Q B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
      (liftEnvFst (a := mapTy M.fSort sT) (rStTy := rStTy) (liftEnvFst (a := mapTy M.fSort bT) (rStTy := rStTy)
          (liftEnvFst (a := auxT) (rStTy := rStTy) (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (a := x) (b := y) (r := rStTy)))))
      (.snd (.var .zero)) P (Comp.wkTop3 (compilePureAuxComp M c)) Q B := by
  dsimp only [Comp.wkTop3]
  refine SubstOK.renameM _ ?_
  exact Eq.ndrec
    (motive := fun em => SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl em (.snd (.var .zero))
      P (compilePureAuxComp M c) Q B)
    hSrc.substOK
    (by funext u v; rcases v with _ | _ | _ | ⟨⟨⟩⟩ <;> rfl)

private theorem substOK_compilePureAuxDFRed_init_aux {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w} {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {qep qR B0 : ℕ} (opMacro : _) (sampMacro : _) (queryMacro : _)
    (mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s))
    (qImpl : (g : FSHdrTag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      [(fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g, routerStTy ℓ Pt]
      (.prod ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).cod g) (routerStTy ℓ Pt)))
    (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0) {rSt : (routerStTy ℓ Pt).denote → Prop}
    {Reach : ((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop}
    {bSplit bCore : ℕ} (hbSplit : ∀ ρ : Env [.unit], exprWork (fun o x => Wd.f (.inl (.inl o)) x)
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ ≤ bSplit)
    (hInitR : rSt (fun _ => (false, none), fun _ => (false, none))) (hCore :
      let M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) (.prod IdKey IdKey) :=
        { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro,
          queryMacro := queryMacro }
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [.unit])
        (envInitTop2 (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt))
        (.snd (.var .zero))
        (fun ρ : Env [.prod .unit (routerStTy ℓ Pt), .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
            .prod (.prod .unit (.prod IdKey IdKey)) (routerStTy ℓ Pt), .unit] =>
          (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ rSt (envHd ρ).2)
        R.init
        (fun _ (v : (Ty.prod (.prod .unit (mapTyCKA ℓ Pt R.σ))
            (routerStTy ℓ Pt)).denote) =>
          Reach ((v.1.2, (idOf .A, idOf .B)), v.2)) bCore) :
    let M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) (.prod IdKey IdKey) :=
      { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro,
        queryMacro := queryMacro }
    let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    SessOK w (aEnc ℓ Pt) Ans Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp mapSamp qImpl envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (compilePureAuxRed M Ad R).init))
      (fun _ v => Reach (v.1.2, v.2)) (bSplit + bCore) := by
  intro M Ad
  have hE0 : ∀ ⦃u⦄ (v : Var [.unit] u),
      isWireOnly (envId1 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := .unit) v) = true :=
    fun | _, .zero => rfl
  have hE1 := isWireOnly_liftEnvFst (a := .prod .unit (.prod IdKey IdKey)) (rStTy := routerStTy ℓ Pt) hE0
  have hE2 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt) hE1
  have hE3 := isWireOnly_liftEnvFst (a := .unit) (rStTy := routerStTy ℓ Pt) hE2
  have hE4 := isWireOnly_liftEnvFst (a := .prod .unit (mapTyCKA ℓ Pt R.σ)) (rStTy := routerStTy ℓ Pt) hE3
  have hCoreWk := substOK_wkTop2_of_src M mapSamp qImpl R.init hCore
  have hS : SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam)
      (fun _ => True) (compilePureAuxRed M Ad R).init
      (fun _ v => Reach (v.1.2, v.2)) (bSplit + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun _ v => v.1 = ((), (idOf .A, idOf .B)) ∧ rSt v.2) (.ret ⟨rfl, fun ρ _ _ => ?_⟩) ?_
    · refine ⟨⟨⟨trivial, exprFitsW_idKeyLitExpr hw64 hw192 (idOf .A) ρ,
            exprFitsW_idKeyLitExpr hw64 hw192 (idOf .B) ρ⟩,
          exprFitsW_initRouterStExpr (aEnc ℓ Pt) ρ⟩,
        by change exprWork _ (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ + 0 ≤ bSplit
           have := hbSplit ρ; omega,
        ⟨by
          dsimp only [Expr.eval]
          rw [substExpr_eval]
          rcases ρ with _ | ⟨⟨⟩, ρ⟩
          change ((), (idKeyLitExpr ℓ Pt C Dh encPt encT lam (idOf .A) |>.eval _,
            idKeyLitExpr ℓ Pt C Dh encPt encT lam (idOf .B) |>.eval _)) = _
          rw [idKeyLitExpr_eval, idKeyLitExpr_eval],
          hInitR⟩⟩
    · refine .bind (fun _ v => v.1 = (idOf .A, idOf .B) ∧ rSt v.2)
        (.ret (lExprOK_substPair_wire hE1 rfl rfl fun ρ₁ hp => by
          obtain ⟨-, h1, h2⟩ := hp
          rcases ρ₁ with _ | ⟨⟨p1, r1⟩, ρ₁⟩
          exact ⟨congrArg Prod.snd h1, h2⟩)) ?_
      refine .bind (fun ρ₂ v => (envHd ρ₂).1 = (idOf .A, idOf .B) ∧ rSt v.2)
        (.ret (lExprOK_substPair_wire hE2 rfl rfl fun ρ₂ hp => by
          obtain ⟨_, h1, h2⟩ := hp
          rcases ρ₂ with _ | ⟨⟨_, _⟩, ρ₂⟩
          exact ⟨h1, h2⟩)) ?_
      refine .bind (fun _ v => Reach ((v.1.2, (idOf .A, idOf .B)), v.2))
        (hCoreWk.conseq (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl) ?_
      refine .ret (lExprOK_substPair_wire hE4 rfl rfl fun ρ₄ hp => by
        obtain ⟨⟨⟨⟨_, _⟩, h1, _⟩, _⟩, hR⟩ := hp
        rcases ρ₄ with _ | ⟨⟨u4, r4⟩, _ | ⟨⟨u3, r3⟩, _ | ⟨⟨u2, r2⟩, _ | ⟨⟨u1, r1⟩, ρ₄⟩⟩⟩⟩
        change Reach ((u4.2, u2), r4)
        rw [show u2 = (idOf .A, idOf .B) from h1]
        exact hR)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Peels `ckaDFToFig8Adapters` off **`init`** inside `substQueryComp`, reducing directly to a
`SubstSrcOK` goal on `R.init` (`bSplit + bCore` dynamic work). -/
theorem substOK_compilePureAuxDFRed_init {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w} {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    (stage la : Bool) (j qep qR B0 : ℕ) (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    {rSt : (routerStTy ℓ Pt).denote → Prop} {Reach : ((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) ×
      (routerStTy ℓ Pt).denote → Prop}
    {bSplit bCore : ℕ} (hbSplit : ∀ ρ : Env [.unit], exprWork (fun o x => Wd.f (.inl (.inl o)) x)
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ ≤ bSplit)
    (hInitR : rSt (fun _ => (false, none), fun _ => (false, none))) (hCore :
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        (Γ := [.unit])
        (envInitTop2 (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt))
        (.snd (.var .zero))
        (fun ρ : Env [.prod .unit (routerStTy ℓ Pt), .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
            .prod (.prod .unit (.prod IdKey IdKey)) (routerStTy ℓ Pt), .unit] =>
          (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ rSt (envHd ρ).2)
        R.init
        (fun _ (v : (Ty.prod (.prod .unit (mapTyCKA ℓ Pt R.σ))
            (routerStTy ℓ Pt)).denote) =>
          Reach ((v.1.2, (idOf .A, idOf .B)), v.2)) bCore) :
    SessOK w (aEnc ℓ Pt) Ans Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (I₂ := fsaeadHeaderIface ℓ Pt)
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
          envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
            (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).init))
      (fun _ v => Reach (v.1.2, v.2)) (bSplit + bCore) :=
  substOK_compilePureAuxDFRed_init_aux (hw64 := hw64) (hw192 := hw192) _ _ _ _ _ R hbSplit hInitR
    hCore

private theorem substOK_compilePureAuxDFRed_handle_aux {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {qep qR B0 : ℕ} (opMacro : _) (sampMacro : _) (queryMacro : _)
    (mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s))
    (qImpl : (g : FSHdrTag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      [(fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g, routerStTy ℓ Pt]
      (.prod ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).cod g) (routerStTy ℓ Pt)))
    (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre Post : ((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop)
    (SrcOut : (fig8SrcRDFT ℓ Pt).denote → Prop) (WireOut : (fig8SmCodecDF ℓ Pt).R.denote → Prop)
    (tq : (Fig8DFG Pt ℓ).Domain) {bCore : ℕ} (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B))
    (hOut : ∀ r₂, SrcOut r₂ → WireOut (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq))) (hCore :
      let M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) (.prod IdKey IdKey) :=
        { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro,
          queryMacro := queryMacro }
      let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [R.σ, (ckaCodecDF ℓ Pt).Q])
        (envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTyCKA ℓ Pt R.σ) (b := fig8SrcQDFT ℓ Pt)
          (d := .prod IdKey IdKey) (x := (compilePureAuxRed M Ad R).σ)
          (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))
        (.snd (.var .zero))
        (fun ρ =>
          Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl ρ)).1 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        R.handle
        (fun _ (v : (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt R.σ))
            (routerStTy ℓ Pt)).denote) =>
          Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1) bCore) :
    let M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) (.prod IdKey IdKey) :=
      { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro,
        queryMacro := queryMacro }
    let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    SessOK w (aEnc ℓ Pt) Ans Wd (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc tq)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp mapSamp qImpl envFst2 (.snd (.var .zero)) (compilePureAuxRed M Ad R).handle))
      (fun _ v => Post (v.1.2, v.2) ∧ WireOut v.1.1) bCore := by
  intro M Ad
  have hE0 := isWireOnly_envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := (compilePureAuxRed M Ad R).σ)
    (b := (fig8SmCodecDF ℓ Pt).Q) (r := routerStTy ℓ Pt)
  have hE1 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt) hE0
  have hE2 := isWireOnly_liftEnvFst (a := fig8SrcQDFT ℓ Pt) (rStTy := routerStTy ℓ Pt) hE1
  have hE3 := isWireOnly_liftEnvFst (a := mapTy M.fSort R.σ) (rStTy := routerStTy ℓ Pt) hE2
  have hE4 := isWireOnly_liftEnvFst (a := mapTy M.fSort (.prod (ckaCodecDF ℓ Pt).R R.σ))
    (rStTy := routerStTy ℓ Pt) hE3
  have hCoreWk := substOK_wkTop3_of_src M mapSamp qImpl R.handle hCore
  have hS : SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
      (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := (compilePureAuxRed M Ad R).σ)
        (b := (fig8SmCodecDF ℓ Pt).Q) (r := routerStTy ℓ Pt))
      (.snd (.var .zero))
      (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc tq)
      (compilePureAuxRed M Ad R).handle
      (fun _ v => Post (v.1.2, v.2) ∧ WireOut v.1.1) (0 + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun ρ v => v.1 = (envHd ρ).1.2 ∧ v.2 = (envHd ρ).2)
      (.ret (lExprOK_substPair_wire_eval hE0 rfl rfl fun ρ _ => by
        rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun ρ₁ v =>
        v.1 = adaptQDFVal (envHd (envTl (envTl ρ₁))) ∧ v.2 = (envHd ρ₁).2)
      (.ret (lExprOK_substPair_wire_eval hE1
        (show (true && isWireOnly (Expr.wkTop1 (fig8AdaptQDF ℓ Pt C Dh encPt encT lam))) = true from
          (isWireOnly_renameM _ (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)).trans
            isWireOnly_fig8AdaptQDF)
        rfl fun ρ₁ _ => by
          rcases ρ₁ with _ | ⟨⟨a₁, r₁⟩, _ | ⟨⟨s₀, r₀⟩, _ | ⟨q₂, ρ⟩⟩⟩
          refine ⟨?_, rfl⟩
          exact (Expr.renameM_eval (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) fun _ v => by
              cases v with | zero => rfl | succ w => nomatch w).trans
            (fig8AdaptQDF_eval_eq C Dh encPt encT lam q₂))) ?_
    refine .bind (fun ρ₂ v => v.1 = (envHd (envTl (envTl ρ₂))).1.1 ∧ v.2 = (envHd ρ₂).2)
      (.ret (lExprOK_substPair_wire_eval hE2 rfl rfl fun ρ₂ _ => by
        rcases ρ₂ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun _ (v : (Ty.prod (mapTy M.fSort (.prod (ckaCodecDF ℓ Pt).R R.σ))
        (routerStTy ℓ Pt)).denote) =>
      Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1)
      (hCoreWk.conseq (fun ρ₃ hp => ?_) (fun _ _ _ h => h) le_rfl) ?_
    · obtain ⟨⟨⟨⟨hPre, hQ⟩, hA1, hR1⟩, hAq, hR2⟩, hS1, hR3⟩ := hp
      rcases ρ₃ with _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨qa, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨q2, ρ⟩⟩⟩⟩⟩
      change Pre (s0, rs0) at hPre
      change q2 = (fig8SmCodecDF ℓ Pt).qenc tq at hQ
      change ax = s0.2 at hA1; change rs1 = rs0 at hR1
      change qa = adaptQDFVal q2 at hAq; change rs2 = rs1 at hR2
      change sr = s0.1 at hS1; change rs3 = rs2 at hR3
      refine ⟨by change Pre ((sr, ax), rs3); rw [hS1, hA1, hR3, hR2, hR1]; exact hPre,
        by change qa = _; rw [hAq, hQ],
        hA1.trans (hAuxEq s0 rs0 hPre)⟩
    · refine .ret (lExprOK_substPair_wire_eval hE4
        (by
          change (true && isWireOnly (callAdaptR (fig8AdaptRDF ℓ Pt C Dh encPt encT lam))) &&
            ((true : Bool) && (true : Bool)) = true
          exact (Bool.and_eq_true _ _).mpr
            ⟨(Bool.and_eq_true _ _).mpr ⟨rfl, (isWireOnly_renameM _ (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)).trans
                isWireOnly_fig8AdaptRDF⟩,
             rfl⟩)
        rfl fun ρ₄ hp => by
          obtain ⟨⟨⟨⟨⟨hPre, hQ⟩, hA1, _⟩, _, _⟩, _, _⟩, hPost, hSrc⟩ := hp
          rcases ρ₄ with _ | ⟨⟨out, rs4⟩, _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨qa, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨q2, ρ⟩⟩⟩⟩⟩⟩
          change Pre (s0, rs0) at hPre
          change q2 = (fig8SmCodecDF ℓ Pt).qenc tq at hQ
          change ax = s0.2 at hA1
          change Post ((out.2, (idOf .A, idOf .B)), rs4) at hPost
          change SrcOut out.1 at hSrc
          have hax : ax = (idOf .A, idOf .B) := hA1.trans (hAuxEq s0 rs0 hPre)
          refine ⟨by change Post ((out.2, ax), rs4); rw [hax]; exact hPost, ?_⟩
          cases ρ
          have hev := (callAdaptR_eval (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) out.1 out sr qa ax s0 q2).trans
            (fig8AdaptRDF_eval_eq C Dh encPt encT lam out.1 q2)
          change WireOut ((callAdaptR (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)).eval
            (.cons out.1 (.cons out (.cons sr (.cons qa (.cons ax (.cons s0 (.cons q2 .nil))))))))
          rw [hev, hQ]
          exact hOut out.1 hSrc)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Peels `ckaDFToFig8Adapters` off **`handle`** inside `substQueryComp` (**zero** extra dynamic
work: `bCore`), reducing directly to a `SubstSrcOK` goal on `R.handle`. -/
theorem substOK_compilePureAuxDFRed_handle {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    (stage la : Bool) (j qep qR B0 : ℕ) (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre Post : ((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop)
    (SrcOut : (fig8SrcRDFT ℓ Pt).denote → Prop) (WireOut : (fig8SmCodecDF ℓ Pt).R.denote → Prop)
    (tq : (Fig8DFG Pt ℓ).Domain) {bCore : ℕ} (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B))
    (hOut : ∀ r₂, SrcOut r₂ → WireOut (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq))) (hCore :
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
      let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        (Γ := [R.σ, (ckaCodecDF ℓ Pt).Q])
        (envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTyCKA ℓ Pt R.σ) (b := fig8SrcQDFT ℓ Pt)
          (d := .prod IdKey IdKey)
          (x := (compilePureAuxRed M Ad R).σ)
          (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))
        (.snd (.var .zero))
        (fun ρ =>
          Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl ρ)).1 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        R.handle
        (fun _ (v : (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt R.σ))
            (routerStTy ℓ Pt)).denote) =>
          Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1) bCore) :
    SessOK w (aEnc ℓ Pt) Ans Wd (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc tq)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (I₂ := fsaeadHeaderIface ℓ Pt)
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
          envFst2 (.snd (.var .zero))
          (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
            (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).handle))
      (fun _ v => Post (v.1.2, v.2) ∧ WireOut v.1.1) bCore :=
  substOK_compilePureAuxDFRed_handle_aux (qep := qep) (qR := qR) (B0 := B0) _ _ _ _ _ R Pre Post
    SrcOut WireOut tq hAuxEq hOut hCore

private theorem substOK_compilePureAuxDFRed_finish_aux {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {qep qR B0 : ℕ} (opMacro : _) (sampMacro : _) (queryMacro : _)
    (mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s))
    (qImpl : (g : FSHdrTag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      [(fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g, routerStTy ℓ Pt]
      (.prod ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).cod g) (routerStTy ℓ Pt)))
    (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre : ((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop)
    {bCore : ℕ} (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B)) (hCore :
      let M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) (.prod IdKey IdKey) :=
        { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro,
          queryMacro := queryMacro }
      let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [R.σ, .bool])
        (envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (a := mapTyCKA ℓ Pt R.σ) (b := .bool) (d := .prod IdKey IdKey)
          (x := (compilePureAuxRed M Ad R).σ) (y := .bool) (rStTy := routerStTy ℓ Pt))
        (.snd (.var .zero))
        (fun ρ =>
          Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        R.finish
        (fun _ _ => True) bCore) :
    let M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) (.prod IdKey IdKey) :=
      { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro,
        queryMacro := queryMacro }
    let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    SessOK w (aEnc ℓ Pt) Ans Wd (fun ρ => Pre (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp mapSamp qImpl envFst2 (.snd (.var .zero)) (compilePureAuxRed M Ad R).finish))
      (fun _ _ => True) bCore := by
  intro M Ad
  have hE0 := isWireOnly_envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    (a := (compilePureAuxRed M Ad R).σ) (b := .bool) (r := routerStTy ℓ Pt)
  have hE1 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt) hE0
  have hE2 := isWireOnly_liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt) hE1
  have hE3 := isWireOnly_liftEnvFst (a := mapTyCKA ℓ Pt R.σ) (rStTy := routerStTy ℓ Pt) hE2
  have hE4 := isWireOnly_liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt) hE3
  have hCoreWk := substOK_wkTop3_of_src M mapSamp qImpl R.finish hCore
  have hS : SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
      (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := (compilePureAuxRed M Ad R).σ) (b := .bool)
        (r := routerStTy ℓ Pt))
      (.snd (.var .zero))
      (fun ρ => Pre (envHd ρ)) (compilePureAuxRed M Ad R).finish
      (fun _ _ => True) (0 + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun ρ v => v.1 = (envHd ρ).1.2 ∧ v.2 = (envHd ρ).2)
      (.ret (lExprOK_substPair_wire hE0 rfl rfl fun ρ _ => by
        rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun ρ₁ v => v.2 = (envHd ρ₁).2)
      (.ret (lExprOK_substPair_wire hE1 rfl rfl fun ρ₁ _ => by
        rcases ρ₁ with _ | ⟨⟨_, _⟩, _⟩; rfl)) ?_
    refine .bind (fun ρ₂ v => v.1 = (envHd (envTl (envTl ρ₂))).1.1 ∧ v.2 = (envHd ρ₂).2)
      (.ret (lExprOK_substPair_wire hE2 rfl rfl fun ρ₂ _ => by
        rcases ρ₂ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun _ _ => True) (hCoreWk.conseq (fun ρ₃ hp => ?_) (fun _ _ _ _ => trivial) le_rfl) ?_
    · obtain ⟨⟨⟨hPre, hA1, hR1⟩, hR2⟩, hS1, hR3⟩ := hp
      rcases ρ₃ with _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨bo, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨b, ρ⟩⟩⟩⟩⟩
      change Pre (s0, rs0) at hPre
      change ax = s0.2 at hA1; change rs1 = rs0 at hR1
      change rs2 = rs1 at hR2; change sr = s0.1 at hS1; change rs3 = rs2 at hR3
      refine ⟨by change Pre ((sr, ax), rs3); rw [hS1, hA1, hR3, hR2, hR1]; exact hPre,
        hA1.trans (hAuxEq s0 rs0 hPre)⟩
    · refine .ret (lExprOK_substPair_wire hE4 rfl rfl fun _ _ => trivial)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- Peels `ckaDFToFig8Adapters` off **`finish`** inside `substQueryComp` (**zero** extra dynamic
work: `bCore`). -/
theorem substOK_compilePureAuxDFRed_finish {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    (stage la : Bool) (j qep qR B0 : ℕ) (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre : ((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop)
    {bCore : ℕ} (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B)) (hCore :
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
      let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        (Γ := [R.σ, .bool])
        (envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (a := mapTyCKA ℓ Pt R.σ) (b := .bool) (d := .prod IdKey IdKey)
          (x := (compilePureAuxRed M Ad R).σ)
          (y := .bool) (rStTy := routerStTy ℓ Pt))
        (.snd (.var .zero))
        (fun ρ =>
          Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        R.finish
        (fun _ _ => True) bCore) :
    SessOK w (aEnc ℓ Pt) Ans Wd (fun ρ => Pre (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (I₂ := fsaeadHeaderIface ℓ Pt)
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
          envFst2 (.snd (.var .zero))
          (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
            (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).finish))
      (fun _ _ => True) bCore :=
  substOK_compilePureAuxDFRed_finish_aux (qep := qep) (qR := qR) (B0 := B0) _ _ _ _ _ R Pre hAuxEq
    hCore

/-- One-shot `DFPkgFs` constructor for `compileFsMultiDFAtomic … R` when the `compileFsMultiDFAtomic`
guard (`ℓ < 10 ^ 6 ∧ sIdx ≤ (qep' + 2) * B0 + B0 * B0 ∧ qR ≤ B0`) holds. -/
noncomputable def dfPkgFs_of_compileFsMultiDFAtomic
    {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (sIdx qep' qR B0 : ℕ) (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    (hGuard : sIdx ≤ (qep' + 2) * B0 + B0 * B0 ∧ qR ≤ B0) {rSt : (routerStTy ℓ Pt).denote → Prop}
    (hInitR : rSt (fun _ => (false, none), fun _ => (false, none))) (Reach : ℕ →
      (((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote) → Prop)
    (hFits : ∀ k s, k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) (mapTyCKA ℓ Pt R.σ) s.1.1 ∧
      s.1.2 = (idOf .A, idOf .B) ∧
      ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) s.2)
    {bInit xDI xDS xDF : ℕ} (hxDI : 2 ^ 20 + bInit ≤ xDI) (hInit :
      let hw0 := pos_of_ramWordWindow hWin
      let Ans := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      let hfin : GsuppFiniteAll
          (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
            (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
          Ans :=
        fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat)
          (capMax := outerPrimCap ℓ) hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n)
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
      let qc := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        (Γ := [.unit])
        (envInitTop2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt))
        (.snd (.var .zero))
        (fun ρ : Env [.prod .unit (routerStTy ℓ Pt), .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
            .prod (.prod .unit (.prod IdKey IdKey)) (routerStTy ℓ Pt), .unit] =>
          (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ rSt (envHd ρ).2)
        R.init
        (fun _ (v : (Ty.prod (.prod .unit (mapTyCKA ℓ Pt R.σ))
            (routerStTy ℓ Pt)).denote) =>
          Reach q ((v.1.2, (idOf .A, idOf .B)), v.2)) bInit)
    (hStep : ∀ (k : ℕ), k < q → ∀ (tq : (Fig8DFG Pt ℓ).Domain), outerDFQinOf Pt ℓ w n tq →
      let hw0 := pos_of_ramWordWindow hWin
      let Ans := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      let hfin : GsuppFiniteAll
          (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
            (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
          Ans :=
        fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat)
          (capMax := outerPrimCap ℓ) hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n)
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
      let qc := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
      let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
      ∃ SrcOut : (fig8SrcRDFT ℓ Pt).denote → Prop,
        (∀ r₂, SrcOut r₂ → Fig8DFRMatch tq (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) ∧
          Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
            (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq))) ∧
        SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
          (Γ := [R.σ, (ckaCodecDF ℓ Pt).Q])
          (envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTyCKA ℓ Pt R.σ) (b := fig8SrcQDFT ℓ Pt)
            (d := .prod IdKey IdKey) (x := (compilePureAuxRed M Ad R).σ)
            (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))
          (.snd (.var .zero))
          (fun ρ =>
            Reach (k + 1) (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
            (envHd (envTl ρ)).1 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧
            (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
          R.handle
          (fun _ (v : (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt R.σ))
              (routerStTy ℓ Pt)).denote) =>
            Reach k ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1) xDS)
    (hFin : ∀ k ≤ q,
      let hw0 := pos_of_ramWordWindow hWin
      let Ans := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      let hfin : GsuppFiniteAll
          (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
            (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
          Ans :=
        fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat)
          (capMax := outerPrimCap ℓ) hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n)
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
      let qc := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
      let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        (Γ := [R.σ, .bool])
        (envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (a := mapTyCKA ℓ Pt R.σ) (b := .bool) (d := .prod IdKey IdKey)
          (x := (compilePureAuxRed M Ad R).σ) (y := .bool) (rStTy := routerStTy ℓ Pt))
        (.snd (.var .zero))
        (fun ρ =>
          Reach k (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        R.finish
        (fun _ _ => True) xDF) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la sIdx qep' qR B0 R) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hP : ℓ < 10 ^ 6 ∧ sIdx ≤ (qep' + 2) * B0 + B0 * B0 ∧ qR ≤ B0 := ⟨hℓ, hGuard.1, hGuard.2⟩
  have hOps₀ := redOps_compileFsMultiDFAtomic (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) stage la sIdx qep' qR B0 R
  unfold DFPkgFs
  dsimp only [compileFsMultiDFAtomic] at hOps₀ ⊢
  rw [ite_eq_left hP] at hOps₀ ⊢
  let Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)) :=
    fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
  let hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      Ans :=
    fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat)
      (capMax := outerPrimCap ℓ) hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n)
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
  let qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
    fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
  have hbSplit : ∀ ρ : Env [.unit],
      exprWork (fun o x => (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W.f (.inl (.inl o)) x)
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ ≤ 2 ^ 20 :=
    exprWork_fig8SplitIn_le hWin.1 hWin.2 hfin qc idOf
  have hAuxFits : ValFitsW w (aEnc ℓ Pt) (.prod IdKey IdKey) (idOf .A, idOf .B) :=
    ⟨OuterDFPrngOps.valFitsW_idKey hWin.1 (idOf .A), OuterDFPrngOps.valFitsW_idKey hWin.1 (idOf .B)⟩
  exact DFSimPkg.of_kitTriple hWin.1 hWin.2 hfin qc _ hOps₀ (outerDFQinOf_valFitsW hWin hℓ hW) Reach
    (kitSessTriple_substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I := fsaeadHeaderIface ℓ Pt)
      (hw64 := hWin.1) (hw192 := hWin.2) (Ans := Ans) (hfin := hfin)
      (qc := qc)
      (initRouterStExpr ℓ Pt C Dh encPt encT lam)
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
      Reach (outerDFQinOf Pt ℓ w n)
      (fun t r => Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      q xDI xDS xDF
      (fun k s hk hs => by
        obtain ⟨hs1, hEq, hs2⟩ := hFits k s hk hs
        exact ⟨⟨hs1, hEq.symm ▸ hAuxFits⟩, hs2⟩)
      ((substOK_compilePureAuxDFRed_init (hw0 := hw0) (hw64 := hWin.1) (hw192 := hWin.2)
        stage la sIdx qep' qR B0 R hbSplit hInitR hInit).conseq (fun _ h => h) (fun _ _ _ h => h)
        hxDI)
      (fun k hk tq htq => by
        obtain ⟨SrcOut, hOut, hCoreS⟩ := hStep k hk tq htq
        exact substOK_compilePureAuxDFRed_handle stage la sIdx qep' qR B0 R (Reach (k + 1)) (Reach k) SrcOut
          (fun r => Fig8DFRMatch tq r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r) tq
          (fun s r hs => (hFits (k + 1) (s, r) (by omega) hs).2.1) hOut hCoreS)
      (fun k hk =>
        substOK_compilePureAuxDFRed_finish stage la sIdx qep' qR B0 R (Reach k)
          (fun s r hs => (hFits k (s, r) hk hs).2.1) (hFin k hk)))

/-! ### `ckaCoinBranchDFRed` (`coinBranchRed`) `SubstSrcOK` Combinators (`#59` `B_fs_u`) -/

/-- `SubstSrcOK` combinator for `(ckaCoinBranchDFRed … Rtrue Rfalse).init`: samples `gMain ← .bit`
(`≤ 6` dynamic work under `sessDynKit`) and branches into `Rtrue.init` or `Rfalse.init`. -/
theorem ckaCoinBranchDFRed_init_substSrcOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w} {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      Ans}
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))}
    (stage la : Bool) (sIdx qep' qR B0 : ℕ) (Rtrue Rfalse : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    {Δ : List (Ty (atomicSig ℓ Pt))} {envMap : ∀ ⦃u⦄, Var [.unit, .prod IdKey IdKey] u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var [.unit, .prod IdKey IdKey] u), isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P : Env Δ → Prop} {Qtrue : Env Δ →
      (Ty.prod (.prod .unit (mapTyCKA ℓ Pt Rtrue.σ)) (routerStTy ℓ Pt)).denote → Prop}
    {Qfalse : Env Δ → (Ty.prod (.prod .unit (mapTyCKA ℓ Pt Rfalse.σ)) (routerStTy ℓ Pt)).denote → Prop}
    {Q : Env Δ → (Ty.prod (.prod .unit (.sum (mapTyCKA ℓ Pt Rtrue.σ) (mapTyCKA ℓ Pt Rfalse.σ)))
        (routerStTy ℓ Pt)).denote → Prop}
    {bInit : ℕ} (hTrue : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))} (env' : ∀ ⦃u⦄, Var [.unit, .prod IdKey IdKey] u →
          Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' u)
        (r' : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' (routerStTy ℓ Pt))
        (P' : Env Δ' → Prop),
        (∀ ⦃u⦄ (v : Var [.unit, .prod IdKey IdKey] u), isWireOnly (env' v) = true) →
        isWireOnly r' = true →
        (∀ ρ', P' ρ' → ∃ ρ, P ρ ∧ evalEnvMap env' ρ' = evalEnvMap envMap ρ ∧ r'.eval ρ' = rExpr.eval ρ) →
        SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none (A := Ans) hfin qc).W
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
          (Γ := [.unit])
          env' r' P' Rtrue.init
          (fun ρ' v => ∀ ρ, P ρ → evalEnvMap env' ρ' = evalEnvMap envMap ρ →
            r'.eval ρ' = rExpr.eval ρ → Qtrue ρ v) bInit)
    (hFalse : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))} (env' : ∀ ⦃u⦄, Var [.unit, .prod IdKey IdKey] u →
          Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' u)
        (r' : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' (routerStTy ℓ Pt))
        (P' : Env Δ' → Prop),
        (∀ ⦃u⦄ (v : Var [.unit, .prod IdKey IdKey] u), isWireOnly (env' v) = true) →
        isWireOnly r' = true →
        (∀ ρ', P' ρ' → ∃ ρ, P ρ ∧ evalEnvMap env' ρ' = evalEnvMap envMap ρ ∧ r'.eval ρ' = rExpr.eval ρ) →
        SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none (A := Ans) hfin qc).W
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
          (Γ := [.unit])
          env' r' P' Rfalse.init
          (fun ρ' v => ∀ ρ, P ρ → evalEnvMap env' ρ' = evalEnvMap envMap ρ →
            r'.eval ρ' = rExpr.eval ρ → Qfalse ρ v) bInit)
    (hQTrue : ∀ ρ v, P ρ → Qtrue ρ v → Q ρ ((v.1.1, Sum.inl v.1.2), v.2))
    (hQFalse : ∀ ρ v, P ρ → Qfalse ρ v → Q ρ ((v.1.1, Sum.inr v.1.2), v.2)) : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans
      (sessDynKit hw64 hw192 RAMMacros.none (A := Ans) hfin qc).W
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := [.unit])
      envMap rExpr P (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse).init
      (fun ρ (v : (Ty.prod (.prod .unit (.sum (mapTyCKA ℓ Pt Rtrue.σ) (mapTyCKA ℓ Pt Rfalse.σ)))
          (routerStTy ℓ Pt)).denote) => Q ρ v)
      (6 + bInit) := by
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  dsimp only [ckaCoinBranchDFRed, coinBranchRed]
  have hCoin := SubstSrcOK.sample_fsMulti (idOf := idOf) (K := K) (decT := decT) (hw0 := hw0)
    (Ans := Ans) (Wd := (sessDynKit hw64 hw192 RAMMacros.none (A := Ans) hfin qc).W)
    stage la sIdx qep' qR B0
    (Γ := [.unit]) envMap rExpr (P := P) hwR .bit (Bs := 6)
    (fun _ _ _ => le_rfl) (fun ρ yr => yr.2 = rExpr.eval ρ) (fun _ _ _ _ _ => rfl)
  refine SubstSrcOK.bind (Bk := bInit) (fun ρ yr => yr.2 = rExpr.eval ρ) hCoin ?_
  have hCond : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none (A := Ans) hfin qc).W
      (fun ρ' : Env (.prod .bool (routerStTy ℓ Pt) :: Δ) =>
        P (envTl ρ') ∧ (envHd ρ').2 = rExpr.eval (envTl ρ'))
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substExpr (liftEnvFst envMap) (compilePureAuxExpr M (Γ := [.bool, .unit]) (.var .zero))))
      (fun ρ' b => b = (envHd ρ').1) 0 :=
    SessOK.liftRe_ret _ rfl (fun _ _ _ => trivial)
      (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; rfl)
      (fun _ _ _ => le_rfl)
  refine (SubstSrcOK.ite (Bb := 0) (Bc := bInit) (Bd := bInit) hCond ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · let Q1t : Env (.prod .bool (routerStTy ℓ Pt) :: Δ) →
        (Ty.prod (mapTy M.fSort (.prod .unit Rtrue.σ)) (routerStTy ℓ Pt)).denote → Prop :=
      fun ρ' v => Qtrue (envTl ρ') v
    refine (SubstSrcOK.bind (M := M) (a := .prod .unit Rtrue.σ) (Bk := 0) Q1t
      (SubstSrcOK.renameM M (Q := Q1t) (renWk1 (a := .unit) (b := .bool)) ?_) ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero bInit).le
    · refine (hTrue _ (.snd (.var .zero)) _
        (fun ⦃_⦄ v => by
          rcases v with _ | _ | ⟨⟨⟩⟩
          · exact isWireOnly_liftEnvFst hwEnv (.succ .zero)
          · exact isWireOnly_liftEnvFst hwEnv (.succ (.succ .zero)))
        rfl
        (fun ρ' hp' => by
          rcases ρ' with _ | ⟨⟨_, rv⟩, ρ⟩
          refine ⟨ρ, hp'.1.1, ?_, hp'.1.2⟩
          exact congrArg₂ Env.cons (Expr.renameM_eval (envMap .zero) fun _ _ => rfl)
            (congrArg (fun x => Env.cons x .nil)
              (Expr.renameM_eval (envMap (.succ .zero)) fun _ _ => rfl)))).conseq
        (fun _ h => h)
        (fun ρ' v hp' hv => by
          rcases ρ' with _ | ⟨⟨_, rv⟩, ρ⟩
          refine hv ρ hp'.1.1 ?_ hp'.1.2
          exact congrArg₂ Env.cons (Expr.renameM_eval (envMap .zero) fun _ _ => rfl)
            (congrArg (fun x => Env.cons x .nil) (Expr.renameM_eval (envMap (.succ .zero)) fun _ _ => rfl)))
        le_rfl
    · refine SubstSrcOK.ret_noOp M (Γ := [.prod .unit Rtrue.σ, .bool, .unit])
        (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ'' hp'' _ => by
          rcases ρ'' with _ | ⟨v, ρ'⟩
          exact hQTrue (envTl ρ') v hp''.1.1.1 hp''.2)
  · let Q1f : Env (.prod .bool (routerStTy ℓ Pt) :: Δ) →
        (Ty.prod (mapTy M.fSort (.prod .unit Rfalse.σ)) (routerStTy ℓ Pt)).denote → Prop :=
      fun ρ' v => Qfalse (envTl ρ') v
    refine (SubstSrcOK.bind (M := M) (a := .prod .unit Rfalse.σ) (Bk := 0) Q1f
      (SubstSrcOK.renameM M (Q := Q1f) (renWk1 (a := .unit) (b := .bool)) ?_) ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero bInit).le
    · refine (hFalse _ (.snd (.var .zero)) _
        (fun ⦃_⦄ v => by
          rcases v with _ | _ | ⟨⟨⟩⟩
          · exact isWireOnly_liftEnvFst hwEnv (.succ .zero)
          · exact isWireOnly_liftEnvFst hwEnv (.succ (.succ .zero)))
        rfl
        (fun ρ' hp' => by
          rcases ρ' with _ | ⟨⟨_, rv⟩, ρ⟩
          refine ⟨ρ, hp'.1.1, ?_, hp'.1.2⟩
          exact congrArg₂ Env.cons (Expr.renameM_eval (envMap .zero) fun _ _ => rfl)
            (congrArg (fun x => Env.cons x .nil)
              (Expr.renameM_eval (envMap (.succ .zero)) fun _ _ => rfl)))).conseq
        (fun _ h => h)
        (fun ρ' v hp' hv => by
          rcases ρ' with _ | ⟨⟨_, rv⟩, ρ⟩
          refine hv ρ hp'.1.1 ?_ hp'.1.2
          exact congrArg₂ Env.cons (Expr.renameM_eval (envMap .zero) fun _ _ => rfl)
            (congrArg (fun x => Env.cons x .nil) (Expr.renameM_eval (envMap (.succ .zero)) fun _ _ => rfl)))
        le_rfl
    · refine SubstSrcOK.ret_noOp M (Γ := [.prod .unit Rfalse.σ, .bool, .unit])
        (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ'' hp'' _ => by
          rcases ρ'' with _ | ⟨v, ρ'⟩
          exact hQFalse (envTl ρ') v hp''.1.1.1 hp''.2)

private theorem ckaCoinBranchDFRed_handle_substSrcOK_aux {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {qep' qR B0 : ℕ} (opMacro : _) (sampMacro : _) (queryMacro : _)
    (mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s))
    (qImpl : (g : FSHdrTag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      [(fsaeadMultiAtomicIface ℓ Pt qep' qR B0).dom g, routerStTy ℓ Pt]
      (.prod ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).cod g) (routerStTy ℓ Pt)))
    (Rtrue Rfalse : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0) {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          [.sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q]) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    {P : Env Δ → Prop} {Qtrue : Env Δ → (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt Rtrue.σ))
        (routerStTy ℓ Pt)).denote → Prop}
    {Qfalse : Env Δ → (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt Rfalse.σ))
        (routerStTy ℓ Pt)).denote → Prop}
    {Q : Env Δ → (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (.sum (mapTyCKA ℓ Pt Rtrue.σ) (mapTyCKA ℓ Pt Rfalse.σ)))
        (routerStTy ℓ Pt)).denote → Prop}
    {bStep : ℕ} (hTrue :
      let M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          _ (fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (.prod IdKey IdKey) :=
        { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro,
          queryMacro := queryMacro }
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [Rtrue.σ, (ckaCodecDF ℓ Pt).Q])
        (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
            (renSkip1 (a := Rtrue.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := (ckaCodecDF ℓ Pt).Q)) v))
        (exprWk1 rExpr)
        (fun ρ' : Env (mapTyCKA ℓ Pt Rtrue.σ :: Δ) =>
          P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inl (envHd ρ'))
        Rtrue.handle
        (fun ρ' v => Qtrue (envTl ρ') v) bStep)
    (hFalse :
      let M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          _ (fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (.prod IdKey IdKey) :=
        { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro,
          queryMacro := queryMacro }
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [Rfalse.σ, (ckaCodecDF ℓ Pt).Q])
        (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
            (renSkip1 (a := Rfalse.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := (ckaCodecDF ℓ Pt).Q)) v))
        (exprWk1 rExpr)
        (fun ρ' : Env (mapTyCKA ℓ Pt Rfalse.σ :: Δ) =>
          P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inr (envHd ρ'))
        Rfalse.handle
        (fun ρ' v => Qfalse (envTl ρ') v) bStep)
    (hQTrue : ∀ ρ v, P ρ → Qtrue ρ v → Q ρ ((v.1.1, Sum.inl v.1.2), v.2))
    (hQFalse : ∀ ρ v, P ρ → Qfalse ρ v → Q ρ ((v.1.1, Sum.inr v.1.2), v.2)) :
    let M : PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        _ (fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (.prod IdKey IdKey) :=
      { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro,
        queryMacro := queryMacro }
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [.sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q])
      envMap rExpr P (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse).handle
      (fun ρ (v : (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (.sum (mapTyCKA ℓ Pt Rtrue.σ) (mapTyCKA ℓ Pt Rfalse.σ)))
          (routerStTy ℓ Pt)).denote) => Q ρ v)
      bStep := by
  intro M
  dsimp only [ckaCoinBranchDFRed, coinBranchRed]
  have hScrut : SessOK w (aEnc ℓ Pt) Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substExpr envMap (compilePureAuxExpr M (Γ := [.sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q]) (.var .zero))))
      (fun ρ v => (envMap .zero).eval ρ = v) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ (noOpExpr_of_isWireOnly _ (hwEnv .zero)))
      (fun ρ _ _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (hwEnv .zero) ρ)
      (fun _ _ _ => rfl)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ (noOpExpr_of_isWireOnly _ (hwEnv .zero)) ρ))
  refine (SubstSrcOK.caseSum (Be := 0) (Bl := bStep) (Br := bStep) hScrut ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · let Q1t : Env (mapTyCKA ℓ Pt Rtrue.σ :: Δ) →
        (Ty.prod (mapTy M.fSort (.prod (ckaCodecDF ℓ Pt).R Rtrue.σ)) (routerStTy ℓ Pt)).denote → Prop :=
      fun ρ' v => Qtrue (envTl ρ') v
    refine (SubstSrcOK.bind (M := M) (a := .prod (ckaCodecDF ℓ Pt).R Rtrue.σ) (Bk := 0) Q1t
      (SubstSrcOK.renameM M (Q := Q1t) (renSkip1 (a := Rtrue.σ) (mid := .sum Rtrue.σ Rfalse.σ)
        (b := (ckaCodecDF ℓ Pt).Q)) hTrue) ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero bStep).le
    exact SubstSrcOK.ret_noOp M
      (Γ := [.prod (ckaCodecDF ℓ Pt).R Rtrue.σ, Rtrue.σ, .sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q])
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 hwEnv)) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ'' hp'' _ => by
        rcases ρ'' with _ | ⟨v, ρ'⟩
        exact hQTrue (envTl ρ') v hp''.1.1 hp''.2)
  · let Q1f : Env (mapTyCKA ℓ Pt Rfalse.σ :: Δ) →
        (Ty.prod (mapTy M.fSort (.prod (ckaCodecDF ℓ Pt).R Rfalse.σ)) (routerStTy ℓ Pt)).denote → Prop :=
      fun ρ' v => Qfalse (envTl ρ') v
    refine (SubstSrcOK.bind (M := M) (a := .prod (ckaCodecDF ℓ Pt).R Rfalse.σ) (Bk := 0) Q1f
      (SubstSrcOK.renameM M (Q := Q1f) (renSkip1 (a := Rfalse.σ) (mid := .sum Rtrue.σ Rfalse.σ)
        (b := (ckaCodecDF ℓ Pt).Q)) hFalse) ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero bStep).le
    exact SubstSrcOK.ret_noOp M
      (Γ := [.prod (ckaCodecDF ℓ Pt).R Rfalse.σ, Rfalse.σ, .sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q])
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 hwEnv)) rfl _ rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ'' hp'' _ => by
        rcases ρ'' with _ | ⟨v, ρ'⟩
        exact hQFalse (envTl ρ') v hp''.1.1 hp''.2)


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {idOf : Party → IdentityKey}

local notation "rQMacro" => routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- `SubstSrcOK` combinator for `(ckaCoinBranchDFRed … Rtrue Rfalse).handle` (`0` extra work). -/
theorem ckaCoinBranchDFRed_handle_substSrcOK
 {hw0 : 0 < w}
 {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
 (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
 {Wd : SiteD (aSessOps)
 (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
 (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
 (stage la : Bool) (sIdx qep' qR B0 : ℕ)
 (Rtrue Rfalse : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
 {Δ : List (Ty (sSig))}
 {envMap : ∀ ⦃u⦄,
 Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
 [.sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q]) u →
 Expr (aFig8Ops) Δ u}
 {rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt)}
 (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
 (_hwR : isWireOnly rExpr = true)
 {P : Env Δ → Prop}
 {Qtrue : Env Δ →
 (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt Rtrue.σ)) (routerStTy ℓ Pt)).denote → Prop}
 {Qfalse : Env Δ →
 (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt Rfalse.σ)) (routerStTy ℓ Pt)).denote → Prop}
 {Q : Env Δ →
 (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (.sum (mapTyCKA ℓ Pt Rtrue.σ) (mapTyCKA ℓ Pt Rfalse.σ)))
 (routerStTy ℓ Pt)).denote → Prop}
 {bStep : ℕ}
 (hTrue : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
 (rQMacro stage la sIdx qR)
 (Γ := [Rtrue.σ, (ckaCodecDF ℓ Pt).Q])
 (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
 (renSkip1 (a := Rtrue.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := (ckaCodecDF ℓ Pt).Q)) v))
 (exprWk1 rExpr)
 (fun ρ' : Env (mapTyCKA ℓ Pt Rtrue.σ :: Δ) =>
 P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inl (envHd ρ'))
 Rtrue.handle
 (fun ρ' v => Qtrue (envTl ρ') v) bStep)
 (hFalse : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
 (rQMacro stage la sIdx qR)
 (Γ := [Rfalse.σ, (ckaCodecDF ℓ Pt).Q])
 (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
 (renSkip1 (a := Rfalse.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := (ckaCodecDF ℓ Pt).Q)) v))
 (exprWk1 rExpr)
 (fun ρ' : Env (mapTyCKA ℓ Pt Rfalse.σ :: Δ) =>
 P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inr (envHd ρ'))
 Rfalse.handle
 (fun ρ' v => Qfalse (envTl ρ') v) bStep)
 (hQTrue : ∀ ρ v, P ρ → Qtrue ρ v → Q ρ ((v.1.1, Sum.inl v.1.2), v.2))
 (hQFalse : ∀ ρ v, P ρ → Qfalse ρ v → Q ρ ((v.1.1, Sum.inr v.1.2), v.2)) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      (Γ := [.sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q])
      envMap rExpr P (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse).handle
      (fun ρ (v : (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (.sum (mapTyCKA ℓ Pt Rtrue.σ) (mapTyCKA ℓ Pt Rfalse.σ)))
          (routerStTy ℓ Pt)).denote) => Q ρ v)
      bStep :=
  ckaCoinBranchDFRed_handle_substSrcOK_aux (qep' := qep') (qR := qR) (B0 := B0) _ _ _ _ _
    Rtrue Rfalse hwEnv hTrue hFalse hQTrue hQFalse

private theorem ckaCoinBranchDFRed_finish_substSrcOK_aux
 {hw0 : 0 < w}
 {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
 (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
 {Wd : SiteD (aSessOps)
 (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
 (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
 {qep' qR B0 : ℕ}
 (opMacro : _) (sampMacro : _) (queryMacro : _)
 (mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (sSig))}, Expr (aFig8Ops) Δ
 ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
 Comp (aFig8Ops)
 (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
 ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s))
 (qImpl : (g : FSHdrTag) → Comp (aFig8Ops) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
 [(fsaeadMultiAtomicIface ℓ Pt qep' qR B0).dom g, routerStTy ℓ Pt]
 (.prod ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).cod g) (routerStTy ℓ Pt)))
 (Rtrue Rfalse : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
 {Δ : List (Ty (sSig))}
 {envMap : ∀ ⦃u⦄,
 Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.sum Rtrue.σ Rfalse.σ, .bool]) u →
 Expr (aFig8Ops) Δ u}
 {rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt)}
 (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
 {P : Env Δ → Prop} {bFin : ℕ}
 (hTrue :
    let M : PureAuxBundle (prngSigAt ℓ Pt) (sSig)
        (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (aFig8Ops)
        _ (fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (.prod IdKey IdKey) :=
      { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro, queryMacro := queryMacro }
    SubstSrcOK K decT hw0 (sEnc) Ans Wd M mapSamp qImpl (Γ := [Rtrue.σ, .bool])
      (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (renSkip1 (a := Rtrue.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := .bool)) v))
      (exprWk1 rExpr)
      (fun ρ' : Env (mapTyCKA ℓ Pt Rtrue.σ :: Δ) =>
        P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inl (envHd ρ'))
      Rtrue.finish (fun _ _ => True) bFin)
 (hFalse :
    let M : PureAuxBundle (prngSigAt ℓ Pt) (sSig)
        (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (aFig8Ops)
        _ (fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (.prod IdKey IdKey) :=
      { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro, queryMacro := queryMacro }
    SubstSrcOK K decT hw0 (sEnc) Ans Wd M mapSamp qImpl (Γ := [Rfalse.σ, .bool])
      (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (renSkip1 (a := Rfalse.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := .bool)) v))
      (exprWk1 rExpr)
      (fun ρ' : Env (mapTyCKA ℓ Pt Rfalse.σ :: Δ) =>
        P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inr (envHd ρ'))
      Rfalse.finish (fun _ _ => True) bFin) :
    let M : PureAuxBundle (prngSigAt ℓ Pt) (sSig) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (aFig8Ops)
        _ (fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (.prod IdKey IdKey) :=
      { fSort := fSortCKA ℓ Pt, opMacro := opMacro, sampMacro := sampMacro,
        queryMacro := queryMacro }
    SubstSrcOK K decT hw0 (sEnc) Ans Wd M mapSamp qImpl (Γ := [.sum Rtrue.σ Rfalse.σ, .bool])
      envMap rExpr P (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse).finish
      (fun _ _ => True) bFin := by
  intro M
  dsimp only [ckaCoinBranchDFRed, coinBranchRed]
  have hScrut : SessOK w (sEnc) Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substExpr envMap (compilePureAuxExpr M (Γ := [.sum Rtrue.σ Rfalse.σ, .bool]) (.var .zero))))
      (fun ρ v => (envMap .zero).eval ρ = v) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ (noOpExpr_of_isWireOnly _ (hwEnv .zero)))
      (fun ρ _ _ => exprFitsW_of_isWireOnly w (sEnc) _ (hwEnv .zero) ρ)
      (fun _ _ _ => rfl)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ (noOpExpr_of_isWireOnly _ (hwEnv .zero)) ρ))
  exact (SubstSrcOK.caseSum (Q := fun _ _ => True) (Be := 0) (Bl := bFin) (Br := bFin) hScrut
    (SubstSrcOK.renameM M (Q := fun _ _ => True)
      (renSkip1 (a := Rtrue.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := .bool)) hTrue)
    (SubstSrcOK.renameM M (Q := fun _ _ => True)
      (renSkip1 (a := Rfalse.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := .bool)) hFalse)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- `SubstSrcOK` combinator for `(ckaCoinBranchDFRed … Rtrue Rfalse).finish` (`0` extra work). -/
theorem ckaCoinBranchDFRed_finish_substSrcOK
 {hw0 : 0 < w}
 {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
 (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
 {Wd : SiteD (aSessOps)
 (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
 (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
 (stage la : Bool) (sIdx qep' qR B0 : ℕ)
 (Rtrue Rfalse : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
 {Δ : List (Ty (sSig))}
 {envMap : ∀ ⦃u⦄,
 Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.sum Rtrue.σ Rfalse.σ, .bool]) u →
 Expr (aFig8Ops) Δ u}
 {rExpr : Expr (aFig8Ops) Δ (routerStTy ℓ Pt)}
 (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
 {P : Env Δ → Prop} {bFin : ℕ}
 (hTrue : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
 (rQMacro stage la sIdx qR)
 (Γ := [Rtrue.σ, .bool])
 (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
 (renSkip1 (a := Rtrue.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := .bool)) v))
 (exprWk1 rExpr)
 (fun ρ' : Env (mapTyCKA ℓ Pt Rtrue.σ :: Δ) =>
 P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inl (envHd ρ'))
 Rtrue.finish
 (fun _ _ => True) bFin)
 (hFalse : SubstSrcOK K decT hw0 (sEnc) Ans Wd
 (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
 (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
 (rQMacro stage la sIdx qR)
 (Γ := [Rfalse.σ, .bool])
 (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
 (renSkip1 (a := Rfalse.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := .bool)) v))
 (exprWk1 rExpr)
 (fun ρ' : Env (mapTyCKA ℓ Pt Rfalse.σ :: Δ) =>
 P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inr (envHd ρ'))
 Rfalse.finish
 (fun _ _ => True) bFin) :
    SubstSrcOK K decT hw0 (sEnc) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      (Γ := [.sum Rtrue.σ Rfalse.σ, .bool])
      envMap rExpr P (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse).finish
      (fun _ _ => True) bFin :=
  ckaCoinBranchDFRed_finish_substSrcOK_aux (qep' := qep') (qR := qR) (B0 := B0) _ _ _ _ _
    Rtrue Rfalse hwEnv hTrue hFalse

end AutoVars

end DFAdapterPeeling

end Computational.Proofs.WordRAM.Session.OuterDFFsAdapters
