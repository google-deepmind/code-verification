/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK  -- proof-setup: allow-public-import FsMultiOpCerts, SubstSrcOK, and router invariants appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fsQC appears in exported RouterHooks.Sound witness signatures
public import Computational.Proofs.WordRAM.Session.RouterMacroCerts  -- proof-setup: allow-public-import RouterHooks and maxWNat appear in exported witness signatures
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOK  -- proof-setup: allow-public-import RouterBoundedInv and FsMultiRouterBudget appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSOKBase
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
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
# Multi-FS Router & Shared Hook/Init Subroutines (`OuterDFFsRouterSOK`)

**Not trusted.** Provides shared multi-FS hook/init/router `SubstSrcOK` combinators
(consumed by both `#56` `OuterDFFsPkg` and `#59` `OuterDFFsUBucketHooksSOK`), concrete
`RouterQueryCert` / `FsOuterRouterBudget` certificates (reusing `RedFSAuthPkgInst.fsRouterOpW`
and `routerHooks_fsAuth_sound`), and `#56` shifted multi-FS start/init/finish certificates.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (Mode finishFSMultiE fsMultiCacheEntryTy
  fsMultiEsTy fsMultiHsBook fsMultiHsCache fsMultiHsEmptyE fsMultiHsLfWin fsMultiHsMk
  fsMultiHsSessions fsMultiHsSetCache fsMultiHsSetSessions fsMultiHsSetTable fsMultiHsTable
  fsMultiHsTy fsMultiSessBookTy fsMultiStartRecvC fsMultiStartSendC fsMultiVpTy
  fsaeadMultiHeaderAdIface initFSMultiEStateC lookupMultiFC regSessMultiE regSessOptMultiE
  rootFSMultiC sessionsAppendOneE sessionsIdxOfE sessionsLenE sessionsMemE tableLookupE)
open CryptoGames.SM.Engine (Policy authOutE cGsInitE cGsMk cGsTy cRecTy esH esMk mkPartiesE vpMk)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase BV256 Comp Env Expr IdKey Iface Ops PlainT PtT
  Sig Ty UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig
  fsRecvStT fsSendStT fsaeadHeaderIface lctT lpubT)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst exprWk1 fsMultiPureAuxBundle liftEnv1 liftEnvFst routerQueryMacro
  routerStTy toFsTag)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxSlot)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK authOutE_sessOK gsOK_init)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiOpCerts SubstSrcOK.ret_noOp
  SubstSrcOK.withValFitsW fsMultiOpCerts_opCap prngSigAt)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsOuterQPost FsOuterQPre
  FsOuterRouterBudget FsRecOK FsVpInv SubstSrcOK.caseOpt_fsPure SubstSrcOK.caseOpt_noOp_fs
  SubstSrcOK.ite_noOp_fs SubstSrcOK.of_false SubstSrcOK.ret_fsPure
  compilePureAuxExpr_fsMulti_eq_fsPure env_eval_fs1 env_eval_fsFst exprFitsW_of_isAutoFitsZero
  exprOps_false_of_noOpExpr fsOuterStepOverhead fsRecvByteCap fsSendByteCap get_auxVar_cons
  hw_fsFst isAutoFitsZero isAutoFitsZero_compilePureAuxExpr noOpExpr_of_isAutoFitsZero
  sessionsAppendOneE_sessOK sessionsIdxOfE_sessOK sessionsLenE_sessOK sessionsMemE_sessOK
  tableLookupE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_caseOpt liftReE_fst
  liftReE_inl liftReE_inr liftReE_ite liftReE_letE liftReE_none liftReE_pair liftReE_snd
  liftReE_some liftReE_tset liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead valFitsW_pt)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primQueryBnd_fs_opCap
  primQueryBnd_of_sessDynKit_opCap sessOpByteCap_eq shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps pureAux_op)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXS outerPrimCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_zero exprFitsW_of_isWireOnly
  isWireOnly isWireOnly_liftEnv1 isWireOnly_liftEnvFst noOpExpr)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (SubstSrcOK.sample_bv256_fsMulti
  SubstSrcOK.sample_pt_fsMulti fsAuthCapIn fsAuthCapK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  mkSessQueryCodeOfChal_opCap_prim_XQ_le sessOpAnsCap sessOpAnsCap_le_primCap)

export OuterDFFsEngineSOK (auxVar_fs1 auxVar_fsFst)

/-! ## §1. Caps, Concrete `FsMultiOpCerts`, & `SubstSrcOK` Helpers -/

section CapsAndCerts

theorem pos_of_ge64 {w : ℕ} (hw64 : 64 ≤ w) : 0 < w := lt_of_lt_of_le (by decide) hw64

theorem fits_of_lt64 {w k : ℕ} (hw64 : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

private theorem fitsBytesHead_of_slotHeadroom {ℓ w n byteCap : ℕ}
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hb : byteCap ≤ 256 * n + 7600 * ℓ + 2 ^ 30) : FitsBytesHead w ℓ byteCap := by
  have hinner : byteCap + 2 * (ℓ / 32) + 256 ≤
      64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [sessQueryMaxSlot]; omega
  exact lt_of_le_of_lt ((Nat.mul_le_mul_left (16 * w) hinner).trans_eq (by ring)) hSlot

/-- Zero-residual `FsMultiOpCerts` at the exact caps consumed by `OuterDFFsEngineSOK` /
`OuterDFFsSubroutinesSOK`. -/
theorem fsMultiOpCerts_concrete
    {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
    (idOf : Party → IdentityKey) {B0 : ℕ} (hB0 : Fits w (B0 + maxForwardJumps)) :
    FsMultiOpCerts (pos_of_ge64 hw64)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64)
          (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)).W
      idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ) (fsRecvByteCap ℓ n) (2 ^ 24)
      (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23) := by
  have hbc := sessOpByteCap_eq ℓ
  have hc18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have hc24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
  have hc30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  exact fsMultiOpCerts_opCap (pos_of_ge64 hw64) hw64 hw192 (fsAnsCap ℓ q n) hPt hfin idOf
    B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ) (fsRecvByteCap ℓ n) (2 ^ 24)
    (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16)
    (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23) hB0 (fits_mono (Nat.le_add_right _ _) hB0)
    (fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [fsSendByteCap]; rw [hbc, hc18, hc30]; omega))
    (fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [fsRecvByteCap]; rw [hc22, hc30]; omega))
    (fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [fsRecvByteCap]; rw [hc22, hc24, hc30]; omega))
    (fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [fsRecvByteCap]; rw [hc22, hc23, hc30]; omega))

theorem substSrcOK_withValFitsW_conseq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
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
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy} {P : Env Δ → Prop}
    {c : Comp O₁ I₁ Γ t}
    (Q₁ : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop)
    {Q₂ : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B₁ B₂ : ℕ}
    (h : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q₁ B₁)
    (hq : ∀ ρ v, P ρ → (Q₁ ρ v ∧ ValFitsW w enc (.prod (mapTy M.fSort t) rStTy) v) → Q₂ ρ v)
    (hb : B₁ ≤ B₂) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q₂ B₂ :=
  (SubstSrcOK.withValFitsW h).conseq (fun _ hp => hp) hq hb

/-- `0`-work `SubstSrcOK.ret` on `fsMultiPureAuxBundle` from `exprFitsW`/`eval` on
`fsPureAuxBundle`. -/
theorem ret_noOp_fs {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P : Env Δ → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
    (hNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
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
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0
    ($ᵗ (BitVec 256)) e
  exact SubstSrcOK.ret_noOp _ hwEnv hwR e hNo
    (fun ρ hp hρ => by rw [hEq]; exact hFit ρ hp hρ)
    (fun ρ hp hρ => by rw [hEq]; exact hPost ρ hp hρ)

/-- Concrete `Wd.s`/`Wd.q` sampler bounds on `sessDynKit … fsSessQueryCode_opCap`. -/
theorem fsSamplerBounds_opCap
    {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    let Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
      (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ge64 hw64)
        (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)).W
    Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6 ∧
    Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000 := by
  intro Wd
  let qb := primQueryBnd_fs_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capNat := fsCapNat) (pos_of_ge64 hw64) hw64 hw192
    (fsAnsCap ℓ q n) hfin (fun p => (hPt p).trans (by decide))
  refine ⟨le_rfl, (qb.ok_samplePt ()).trans ?_⟩
  change qb.qSamplePt ≤ 3100000
  dsimp only [qb, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega

end CapsAndCerts

/-! ## §2. Shared Multi-FS State Invariants & Polymorphic Hook / Init Combinators -/

section ShiftedMultiHelpers

abbrev mHsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32)

abbrev mVpTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32)

abbrev mEsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32)

abbrev mBookTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiSessBookTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32)

abbrev cEntTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiCacheEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32)

abbrev cEntSubTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt .nat))

/-- Prefix `(cache, table, sessions)` invariant on `mHsTy`: bounds `table.length ≤ tblCap`. -/
@[expose] def FsShiftedPrefix {Pt : Type} (tblCap : ℕ)
    (p : (ℕ → Option (Pt × BitVec 256 × BitVec 256 × Option ℕ)) × List (Pt × BitVec 256) × List Pt) :
    Prop :=
  p.2.1.length ≤ tblCap

/-- Book table invariant matching `OuterDFFsHooksSOK.FsBookStrongTblOK` definitionally (`rfl`). -/
@[expose] def FsShiftedBookOK (ℓ cntCap : ℕ) (Pt : Type) [BitCodec Pt]
    (book : ℕ → Option ((mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)).denote)) : Prop :=
  ∀ s bk, book s = some bk →
    bk.2.1 ≤ cntCap ∧ bk.2.2.length ≤ cntCap ∧ ∀ e ∈ bk.2.2, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23

/-- Strengthened `mHsTy` + router step invariant matching `OuterDFFsHooksSOK.FsHookStepInv` (`rfl`). -/
@[expose] def FsShiftedStepInv (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (tblCap cntCap u : ℕ)
    (h : (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)).denote) (r : (routerStTy ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)) h ∧
  FsShiftedPrefix tblCap (h.1, h.2.1, h.2.2.1) ∧ FsShiftedBookOK ℓ cntCap Pt h.2.2.2.1 ∧ RInv u r

theorem fsShiftedStepInv_mono_tbl {ℓ w t1 t2 cntCap u : ℕ} {Pt : Type} [BitCodec Pt]
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} (ht : t1 ≤ t2) {h r}
    (H : FsShiftedStepInv ℓ w Pt RInv t1 cntCap u h r) :
    FsShiftedStepInv ℓ w Pt RInv t2 cntCap u h r :=
  ⟨H.1, H.2.1.trans ht, H.2.2.1, H.2.2.2⟩

abbrev fsPureBundleAt (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :
    PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
        (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
        (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
        ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (fsaeadHeaderIface ℓ Pt) (.prod IdKey IdKey) :=
  fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))

section CpaLemmas
variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
  {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
  (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty S₁)}

theorem cpa_pair {a b : Ty S₁} (x : Expr O₁ Γ a) (y : Expr O₁ Γ b) :
    compilePureAuxExpr M (.pair x y) = .pair (compilePureAuxExpr M x) (compilePureAuxExpr M y) := rfl
theorem cpa_fst {a b : Ty S₁} (x : Expr O₁ Γ (.prod a b)) :
    compilePureAuxExpr M (.fst x) = .fst (compilePureAuxExpr M x) := rfl
theorem cpa_snd {a b : Ty S₁} (x : Expr O₁ Γ (.prod a b)) :
    compilePureAuxExpr M (.snd x) = .snd (compilePureAuxExpr M x) := rfl
theorem cpa_inl {a b : Ty S₁} (x : Expr O₁ Γ a) :
    compilePureAuxExpr M (.inl (u := b) x) = .inl (u := mapTy M.fSort b) (compilePureAuxExpr M x) := rfl
theorem cpa_inr {a b : Ty S₁} (x : Expr O₁ Γ b) :
    compilePureAuxExpr M (.inr (t := a) x) = .inr (t := mapTy M.fSort a) (compilePureAuxExpr M x) := rfl
theorem cpa_some {a : Ty S₁} (x : Expr O₁ Γ a) :
    compilePureAuxExpr M (.some x) = .some (compilePureAuxExpr M x) := rfl
theorem cpa_none {a : Ty S₁} :
    compilePureAuxExpr M (.none (t := a) : Expr O₁ Γ (.opt a)) = .none := rfl
theorem cpa_caseOpt {a b : Ty S₁} (e : Expr O₁ Γ (.opt a)) (n : Expr O₁ Γ b) (s : Expr O₁ (a :: Γ) b) :
    compilePureAuxExpr M (.caseOpt e n s) =
      .caseOpt (compilePureAuxExpr M e) (compilePureAuxExpr M n) (compilePureAuxExpr M s) := rfl
theorem cpa_ite {a : Ty S₁} (c : Expr O₁ Γ .bool) (x y : Expr O₁ Γ a) :
    compilePureAuxExpr M (.ite c x y) =
      .ite (compilePureAuxExpr M c) (compilePureAuxExpr M x) (compilePureAuxExpr M y) := rfl
theorem cpa_letE {a b : Ty S₁} (x : Expr O₁ Γ a) (y : Expr O₁ (a :: Γ) b) :
    compilePureAuxExpr M (.letE x y) = .letE (compilePureAuxExpr M x) (compilePureAuxExpr M y) := rfl
theorem cpa_tset {a : Ty S₁} (c : Expr O₁ Γ (.tbl a)) (k : Expr O₁ Γ .nat) (v : Expr O₁ Γ a) :
    compilePureAuxExpr M (.tset c k v) =
      .tset (compilePureAuxExpr M c) (compilePureAuxExpr M k) (compilePureAuxExpr M v) := rfl
theorem cpa_add (x y : Expr O₁ Γ .nat) :
    compilePureAuxExpr M (.add x y) = .add (compilePureAuxExpr M x) (compilePureAuxExpr M y) := rfl
theorem cpa_sub (x y : Expr O₁ Γ .nat) :
    compilePureAuxExpr M (.sub x y) = .sub (compilePureAuxExpr M x) (compilePureAuxExpr M y) := rfl
theorem cpa_mulK (k : ℕ) (x : Expr O₁ Γ .nat) :
    compilePureAuxExpr M (.mulK k x) = .mulK k (compilePureAuxExpr M x) := rfl
end CpaLemmas

section HelpersBody

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "SOKans" => SessOK w (aEnc ℓ Pt) Ans Wd
local notation "sSig" => atomicSig ℓ Pt
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "rStT" => routerStTy ℓ Pt
local notation "rStD" => Ty.denote (routerStTy ℓ Pt)
local notation:max "fOps" B0:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "fsPB" B0:arg => fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "mCtx" Γ:arg => mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "mTy" t:arg => Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) t)
local notation:max "auxV" Γ:arg => auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation "lRE0" =>
  liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation:max "cPB" B0:arg e:arg =>
  compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) e
local notation "fsMultiIf" =>
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
    Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
    ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation:max "FSOK" stage:arg la:arg sIdx:arg qep':arg qR:arg B0:arg envMap:arg rExpr:arg P:arg c:arg Q:arg B:arg =>
  SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
    envMap rExpr P c Q B
local notation:max "FSOKg" stage:arg la:arg sIdx:arg qep':arg qR:arg B0:arg Γx:arg envMap:arg rExpr:arg P:arg c:arg Q:arg B:arg =>
  SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
    (Γ := Γx) envMap rExpr P c Q B

private abbrev FsHsOK (tblCap cntCap : ℕ) (h : mTy (mHsTyAt ℓ Pt)) : Prop :=
  FsShiftedPrefix tblCap (h.1, h.2.1, h.2.2.1) ∧ FsShiftedBookOK ℓ cntCap Pt h.2.2.2.1

abbrev RsvInlOK (rsv : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) : Prop :=
  ∀ x, rsv = .inl x → x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0

abbrev SsvInlOK (ssv : Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) : Prop :=
  ∀ x, ssv = .inl x → x.2 = 0

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem rsvInlOK_of_shifted {rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    (hrs : shiftedRsInitPost rs) : RsvInlOK (ℓ := ℓ) (Pt := Pt) (.inl rs) := fun _ hx => by
  cases Sum.inl.inj hx
  exact ⟨by rw [hrs.1]; norm_num, (fun _ hm => by rw [hrs.2] at hm; nomatch hm), by rw [hrs.2]; rfl⟩

abbrev ckaOpE {B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (o : CKAOp) (a : Expr (fOps B0) Γ' ((fOps B0).dom o)) : Expr (fOps B0) Γ' ((fOps B0).cod o) :=
  Expr.op (O := fOps B0) o a

/-- `0`-work `SessOK` for any `isAutoFitsZero`-certified expression (including `.nat 0`). -/
theorem pureAuto0 {B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {P' : Env (mCtx Γ') → Prop} {Q' : Env (mCtx Γ') → mTy t → Prop}
    (e : Expr (fOps B0) Γ' t) (hAuto : isAutoFitsZero e = true)
    (hPost : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q' ρ ((cPB B0 e).eval ρ)) :
    SOKans P' (lRE0 (cPB B0 e)) Q' 0 :=
  pureAux_of_noOps (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (W := FsG Pt ℓ)
    (I := fsaeadHeaderIface ℓ Pt) (P := P') (Q := Q') (fsPB B0) e
    (exprOps_false_of_noOpExpr e (noOpExpr_of_isAutoFitsZero e hAuto))
    (fun ρ _ _ => exprFitsW_of_isAutoFitsZero (Nat.two_pow_pos w) (aEnc ℓ Pt) _
      (isAutoFitsZero_compilePureAuxExpr _ e hAuto) ρ) hPost

theorem fsOp {B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))} (o : (fOps B0).Op)
    {a : Expr (fOps B0) Γ' ((fOps B0).dom o)} {P' : Env (mCtx Γ') → Prop}
    {Qa : Env (mCtx Γ') → mTy ((fOps B0).dom o) → Prop}
    {Pop : Env [mapTy (fSortCKA ℓ Pt) ((fOps B0).dom o), .prod IdKey IdKey] → Prop}
    {Qop : Env [mapTy (fSortCKA ℓ Pt) ((fOps B0).dom o), .prod IdKey IdKey] →
      mTy ((fOps B0).cod o) → Prop}
    {Ba Bop : ℕ} (ha : SOKans P' (lRE0 (cPB B0 a)) Qa Ba)
    (hpre : ∀ ρ x, P' ρ → Qa ρ x → Pop (.cons x (.cons (ρ.get (auxV Γ')) .nil)))
    (hop : SOKans Pop (lRE0 ((fsPB B0).opMacro o)) Qop Bop) :
    SOKans P' (lRE0 (cPB B0 (.op o a)))
      (fun ρ y => ∃ x, Qa ρ x ∧ Qop (.cons x (.cons (ρ.get (auxV Γ')) .nil)) y) (Ba + Bop) :=
  pureAux_op (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (W := FsG Pt ℓ)
    (I := fsaeadHeaderIface ℓ Pt) (fsPB B0) o ha hpre hop

theorem fsOpAuto0T {B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))} (o : CKAOp)
    {a : Expr (fOps B0) Γ' ((fOps B0).dom o)} {P' : Env (mCtx Γ') → Prop}
    {Qop : Env [mapTy (fSortCKA ℓ Pt) ((fOps B0).dom o), .prod IdKey IdKey] →
      mTy ((fOps B0).cod o) → Prop} {Bop : ℕ}
    (hAuto : isAutoFitsZero a = true)
    (hAux : ∀ ρM, P' ρM → ρM.get (auxV Γ') = (idOf .A, idOf .B))
    (hop : SOKans (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (lRE0 ((fsPB B0).opMacro o)) Qop Bop) :
    SOKans P' (lRE0 (cPB B0 (ckaOpE (idOf := idOf) (B0 := B0) o a))) (fun _ _ => True) Bop :=
  (fsOp o (P' := P') (Qa := fun _ _ => True)
    (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (Qop := Qop)
    (pureAuto0 (idOf := idOf) (B0 := B0) a hAuto (fun _ _ _ => trivial))
    (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hAux ρM hpM) hop).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le

abbrev fsLiftEnv (a : Ty (prngSigAt ℓ Pt)) {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty sSig)}
    (envMap' : ∀ ⦃u⦄, Var (mCtx Γ') u → Expr aFig8Ops Δ' u) :
    ∀ ⦃u⦄, Var (mCtx (a :: Γ')) u →
      Expr aFig8Ops (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a) rStT :: Δ') u :=
  liftEnvFst (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a) (rStTy := rStT) envMap'

theorem bind_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty sSig)}
    (envMap' : ∀ ⦃u⦄, Var (mCtx Γ') u → Expr aFig8Ops Δ' u) (a : Ty (prngSigAt ℓ Pt))
    {b : Ty (prngSigAt ℓ Pt)} {rExpr' : Expr aFig8Ops Δ' rStT} {P' : Env Δ' → Prop}
    (Qa : Env Δ' → (Ty.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a) rStT).denote → Prop)
    {Qb : Env Δ' → (Ty.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) b) rStT).denote → Prop}
    {Bc Bk : ℕ} {c : Comp (fOps B0) fsMultiIf Γ' a} {k : Comp (fOps B0) fsMultiIf (a :: Γ') b}
    (hc : FSOK stage la sIdx qep' qR B0 envMap' rExpr' P' c Qa Bc)
    (hk : FSOKg stage la sIdx qep' qR B0 (a :: Γ') (fsLiftEnv a envMap') (.snd (.var .zero))
      (fun ρ1 => P' (envTl ρ1) ∧ Qa (envTl ρ1) (envHd ρ1)) k (fun ρ1 y => Qb (envTl ρ1) y) Bk) :
    FSOK stage la sIdx qep' qR B0 envMap' rExpr' P' (.bind c k) Qb (Bc + Bk) :=
  SubstSrcOK.bind Qa hc hk

theorem sampleBv256_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ} (hw64 : 64 ≤ w)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6) (a0 : Ty (prngSigAt ℓ Pt))
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty sSig)}
    (envMap' : ∀ ⦃u⦄, Var (mCtx Γ') u → Expr aFig8Ops Δ' u)
    {P' : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a0) rStT :: Δ') → Prop}
    (s : CKASamp) (hs : s = .kr ∨ s = .kc ∨ s = .ccoins ∨ s = .k)
    (hTy : mapTy (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).fSort
      ((fsMultiIf).smp.sTy s) = BV256) :
    FSOKg stage la sIdx qep' qR B0 (a0 :: Γ') (fsLiftEnv a0 envMap') (.snd (.var .zero))
      P' (.sample s .unit) (fun ρ1 kv => kv.2 = (envHd ρ1).2) 6 :=
  (SubstSrcOK.sample_bv256_fsMulti (w := w) (idOf := idOf) (Ans := Ans) (Wd := Wd) stage la sIdx
    qep' qR B0 (Γ := a0 :: Γ') (fsLiftEnv a0 envMap') (.snd (.var .zero)) rfl
    (fun ρ1 _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ rfl ρ1) s hs
    (fun _ _ _ => ⟨hWs, fun y _ => valFitsW_bv256 hw64 y⟩) (fun ρ1 kv => kv.2 = (envHd ρ1).2)
    (fun ρ1 _ _ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rfl) hTy).conseq
    (fun _ h => h) (fun _ _ _ h => h) le_rfl

theorem samplePt_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ} (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (a0 : Ty (prngSigAt ℓ Pt)) {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty sSig)}
    (envMap' : ∀ ⦃u⦄, Var (mCtx Γ') u → Expr aFig8Ops Δ' u)
    {P' : Env (.prod (mapTy (fSortCKA ℓ Pt) a0) rStT :: Δ') → Prop} :
    FSOKg stage la sIdx qep' qR B0 (a0 :: Γ') (fsLiftEnv a0 envMap') (.snd (.var .zero))
      P' (.sample CKASamp.i .unit) (fun ρ1 iv => iv.2 = (envHd ρ1).2) 3100000 :=
  SubstSrcOK.sample_pt_fsMulti (idOf := idOf) stage la sIdx qep' qR B0 (Γ := a0 :: Γ')
    (fsLiftEnv a0 envMap') (.snd (.var .zero)) rfl
    (fun ρ1 _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ rfl ρ1)
    (fun _ _ _ => ⟨hWqPt, fun y _ => valFitsW_pt hw64 (fun p => (hPt p).trans (by decide)) y⟩)
    (fun ρ1 iv => iv.2 = (envHd ρ1).2) (fun ρ1 _ _ _ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rfl)

theorem fsCaseOptInitSender {B0 Ba : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mCtx Γ) → Prop}
    {optE : Expr (fOps B0) Γ (.opt .nat)} {kE : Expr (fOps B0) Γ (.base CKASort.k)}
    {Qopt : Env (mCtx Γ) → Option ℕ → Prop} {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hopt : SOKans P (lRE0 (cPB B0 optE)) Qopt Ba) (hkAuto : isAutoFitsZero kE = true)
    (hAux : ∀ ρM, P ρM → ρM.get (auxV Γ) = (idOf .A, idOf .B)) :
    SOKans P (lRE0 (cPB B0 (.caseOpt optE
      (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitSender kE)) (.inr .v0))))
      (fun _ ssv => SsvInlOK ssv) Ba := by
  let Ps : Env (mCtx (.nat :: Γ)) → Prop := fun ρM' => P (envTl ρM') ∧ True
  rw [cpa_caseOpt, cpa_inl]
  exact SessOK.conseq (liftReE_caseOpt (Bbody := 0) hopt (Qa := fun _ _ => True)
    (fun _ _ _ _ => trivial)
    (SessOK.conseq (liftReE_inl (b := .nat) (fsOp CKAOp.fsInitSender (P' := P)
      (Qa := fun _ _ => True) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (Qop := fun _ ss => shiftedSsInitPost ss)
      (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) kE hkAuto (fun _ _ _ => trivial))
      (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hAux ρM hpM)
      hOps.fsInitSender))
      (fun _ h => h.1)
      (fun _ _ _ ⟨_, ⟨_, _, hss⟩, hy⟩ x hx => by rw [hy] at hx; cases Sum.inl.inj hx; exact hss)
      (Nat.zero_add _).le)
    (SessOK.conseq (pureAuto0 (idOf := idOf) (B0 := B0) (P' := Ps) (Q' := fun _ ssv => SsvInlOK ssv)
      (.inr (t := .base CKASort.ss) .v0) rfl (fun ρM' _ _ _ hx => by rcases ρM' with _ | ⟨_, _⟩; cases hx))
      (fun _ h => h) (fun _ _ _ h => h) le_rfl))
    (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le

theorem fsCaseOptInitReceiver {B0 Ba : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mCtx Γ) → Prop}
    {optE : Expr (fOps B0) Γ (.opt .nat)} {kE : Expr (fOps B0) Γ (.base CKASort.k)}
    {Qopt : Env (mCtx Γ) → Option ℕ → Prop}
    {Qrs : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ → Prop}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hopt : SOKans P (lRE0 (cPB B0 optE)) Qopt Ba) (hkAuto : isAutoFitsZero kE = true)
    (hAux : ∀ ρM, P ρM → ρM.get (auxV Γ) = (idOf .A, idOf .B))
    (hInl : ∀ rs, shiftedRsInitPost rs → Qrs (.inl rs)) (hInr : ∀ n, Qrs (.inr n)) :
    SOKans P (lRE0 (cPB B0 (.caseOpt optE
      (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitReceiver kE)) (.inr .v0))))
      (fun _ rsv => Qrs rsv) Ba := by
  let Ps : Env (mCtx (.nat :: Γ)) → Prop := fun ρM' => P (envTl ρM') ∧ True
  rw [cpa_caseOpt, cpa_inl]
  exact SessOK.conseq (liftReE_caseOpt (Bbody := 0) hopt (Qa := fun _ _ => True)
    (fun _ _ _ _ => trivial)
    (SessOK.conseq (liftReE_inl (b := .nat) (fsOp CKAOp.fsInitReceiver (P' := P)
      (Qa := fun _ _ => True) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (Qop := fun _ rs => shiftedRsInitPost rs)
      (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) kE hkAuto (fun _ _ _ => trivial))
      (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hAux ρM hpM)
      hOps.fsInitReceiver))
      (fun _ h => h.1) (fun _ _ _ ⟨_, ⟨_, _, hrs⟩, hy⟩ => hy ▸ hInl _ hrs) (Nat.zero_add _).le)
    (SessOK.conseq (pureAuto0 (idOf := idOf) (B0 := B0) (P' := Ps) (Q' := fun _ rsv => Qrs rsv)
      (.inr (t := .base CKASort.rs) .v0) rfl (fun ρM' _ _ => by rcases ρM' with _ | ⟨n, _⟩; exact hInr n))
      (fun _ h => h) (fun _ _ _ h => h) le_rfl))
    (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le

/-- Shared `caseOpt (tableLookupE L tblE ikE) (bind (.sample .k) (ret (.pair .v0 setTblE))) (ret (.pair .v0 (.fst .v1)))`
tail across `#56` `lookupMultiFC` and `#59` `lookupMultiDFBucketFC`. -/
theorem fsLookupCase_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L : ℕ}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6) (hLFit : Fits w L)
    {hsT restT : Ty (prngSigAt ℓ Pt)} {HsInv0 HsInv1 : mTy hsT → Prop}
    (hMono : ∀ h, HsInv0 h → HsInv1 h) {RInv0 : rStD → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) {P : Env Δ → Prop}
    (henv1 : ∀ ⦃u⦄ (v : Var (mCtx (.prod hsT restT :: Γ)) u),
      isWireOnly (fsLiftEnv (.prod hsT restT) envMap v) = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    {tblE : Expr (fOps B0) (.prod hsT restT :: Γ) (.list (.prod (.base .i) (.base .k)))}
    {ikE : Expr (fOps B0) (.prod hsT restT :: Γ) (.base .i)}
    (htblA : isAutoFitsZero tblE = true) (hikA : isAutoFitsZero ikE = true)
    {setTblE : Expr (fOps B0) (.base .k :: .prod hsT restT :: Γ) hsT}
    (hSetNo : noOpExpr setTblE = true)
    (hSetFit : ∀ (ρ2 : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.base CKASort.k)) rStT ::
        .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod hsT restT)) rStT :: Δ)),
      ((P (envTl (envTl ρ2)) ∧ HsInv0 (envHd (envTl ρ2)).1.1 ∧ RInv0 (envHd (envTl ρ2)).2) ∧ True) ∧
      (envHd ρ2).2 = (envHd (envTl ρ2)).2 →
      EnvFitsW w (aEnc ℓ Pt) ρ2 →
      exprFitsW w (aEnc ℓ Pt) (cPB B0 (.pair .v0 setTblE))
        (evalEnvMap (fsLiftEnv (.base CKASort.k) (fsLiftEnv (.prod hsT restT) envMap)) ρ2))
    (hSetPost : ∀ (ρ2 : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.base CKASort.k)) rStT ::
        .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod hsT restT)) rStT :: Δ)),
      ((P (envTl (envTl ρ2)) ∧ HsInv0 (envHd (envTl ρ2)).1.1 ∧ RInv0 (envHd (envTl ρ2)).2) ∧ True) ∧
      (envHd ρ2).2 = (envHd (envTl ρ2)).2 →
      HsInv1 ((cPB B0 setTblE).eval
        (evalEnvMap (fsLiftEnv (.base CKASort.k) (fsLiftEnv (.prod hsT restT) envMap)) ρ2))) :
    FSOKg stage la sIdx qep' qR B0 (.prod hsT restT :: Γ) (fsLiftEnv (.prod hsT restT) envMap)
      (.snd (.var .zero)) (fun ρ1 => P (envTl ρ1) ∧ HsInv0 (envHd ρ1).1.1 ∧ RInv0 (envHd ρ1).2)
      (.caseOpt (tableLookupE L tblE ikE)
        (.bind (.sample (I := fsMultiIf) CKASamp.k .unit) (.ret (.pair .v0 setTblE)))
        (.ret (.pair .v0 (.fst .v1))))
      (fun _ yr => HsInv1 yr.1.2 ∧ RInv0 yr.2) ((0 + 0 + L * 3250000) + max (6 + 0) 0) := by
  let tupT : Ty (prngSigAt ℓ Pt) := .prod hsT restT
  refine SubstSrcOK.caseOpt_fsPure henv1 (P₀ := fun ρM => ρM.get (auxV (tupT :: Γ)) = (idOf .A, idOf .B))
    (Qe₀ := fun _ _ => True)
    (tableLookupE_sessOK hOps hLFit tblE ikE (fun _ h => h)
      (pureAuto0 tblE htblA (fun _ _ _ => trivial)) (pureAuto0 ikE hikA (fun _ _ _ => trivial)))
    (fun ρ1 hp1 _ => (auxVar_fsFst _ _).trans (hAux _ hp1.1)) ?_ ?_
  · refine bind_fs (fsLiftEnv tupT envMap) (.base CKASort.k) (fun ρ1 kv => kv.2 = (envHd ρ1).2)
      (sampleBv256_fs hw64 hWs tupT envMap .k (Or.inr (Or.inr (Or.inr rfl))) rfl)
      (ret_noOp_fs (isWireOnly_liftEnvFst henv1) rfl (.pair .v0 setTblE)
        (by simp only [noOpExpr, Expr.v0, hSetNo, Bool.and_self]) hSetFit (fun ρ2 hp2 _ => by
          have hHs1 := hSetPost ρ2 hp2
          rcases ρ2 with _ | ⟨⟨_, r1⟩, _ | ⟨⟨⟨_, _⟩, r0⟩, _⟩⟩
          have hrEq : r1 = r0 := hp2.2; exact ⟨hHs1, hrEq ▸ hp2.1.1.2.2⟩))
  · exact ret_noOp_fs (isWireOnly_liftEnv1 henv1) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩; erw [env_eval_fs1, env_eval_fsFst]
        exact ⟨hMono _ hp2.1.2.1, hp2.1.2.2⟩)

/-- Shared `caseOpt` core for `regSessOptMultiE` and `regSessOptMultiDFBucketE`. -/
theorem fsRegSessOptCore_sessOK {B0 L : ℕ} {hsT argT : Ty (prngSigAt ℓ Pt)}
    {HsInv1 : mTy hsT → Prop} {QIdx : ℕ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P₁ : Env (mCtx (.prod hsT argT :: Γ)) → Prop}
    (sidProj : Expr (fOps B0) (.prod hsT argT :: Γ) (.opt (.base CKASort.i)))
    (hSidAuto : isAutoFitsZero sidProj = true)
    (Qa : Env (mCtx (.prod hsT argT :: Γ)) → Pt → Prop)
    (hQa : ∀ ρ' s, P₁ ρ' → (cPB B0 sidProj).eval ρ' = some s → Qa ρ' s)
    (hHsNone : ∀ ρ', P₁ ρ' → HsInv1 (envHd ρ').1)
    (regSubE : Expr (fOps B0) (.base CKASort.i :: .prod hsT argT :: Γ) (.prod .nat hsT))
    (hReg : SOKans (fun ρ'' => P₁ (envTl ρ'') ∧ Qa (envTl ρ'') (envHd ρ''))
      (lRE0 (cPB B0 regSubE)) (fun _ res => QIdx res.1 ∧ HsInv1 res.2) (2 * L * 3250000)) :
    SOKans P₁ (lRE0 (cPB B0 (.caseOpt sidProj (.pair .none (.fst .v0))
        (.pair (.some (.fst regSubE)) (.snd regSubE)))))
      (fun _ res => (∀ sIdx, res.1 = some sIdx → QIdx sIdx) ∧ HsInv1 res.2) (4 * L * 3250000) := by
  rw [cpa_caseOpt, cpa_pair, cpa_pair, cpa_none, cpa_some, cpa_fst, cpa_snd]
  exact (liftReE_caseOpt (Bbody := 4 * L * 3250000)
    (pureAuto0 sidProj hSidAuto (fun _ _ _ => rfl)) (Qa := Qa)
    (fun ρ' s hp' hEq => hQa ρ' s hp' hEq)
    ((liftReE_pair (liftReE_none P₁) (pureAuto0 (idOf := idOf) (B0 := B0) (t := hsT) (P' := P₁)
        (Q' := fun _ h0 => HsInv1 h0) (.fst .v0) rfl
        (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hHsNone _ hp'))).conseq
      (fun _ h => h.1) (fun _ _ _ ⟨hn, hh0⟩ => ⟨fun _ hs => (by rw [hn] at hs; cases hs), hh0⟩)
      (Nat.zero_le _))
    ((liftReE_pair (liftReE_some (liftReE_fst hReg)) (liftReE_snd hReg)).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨_, ⟨_, ⟨h1, _⟩, rfl⟩, hEq1⟩, ⟨_, ⟨_, h2⟩, hEq2⟩⟩ =>
        ⟨fun _ hs => by rw [hEq1] at hs; exact Option.some.inj hs ▸ h1, hEq2 ▸ h2⟩) (by omega))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Shared honest-cache lookup across `#56` (`mHsTyAt`) and `#59` (`mbHsTyAt`). -/
theorem fsHonestCache_sessOK {B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {cacheE : Expr (fOps B0) Γ (.tbl (.opt (cEntTyAt ℓ Pt)))} {tE : Expr (fOps B0) Γ .nat}
    {tnE : Expr (fOps B0) (cEntTyAt ℓ Pt :: Γ) (.base CKASort.t)}
    (hcA : isAutoFitsZero cacheE = true) (htA : isAutoFitsZero tE = true) (htnA : isAutoFitsZero tnE = true) :
    SOKans (fun ρM => ρM.get (auxV Γ) = (idOf .A, idOf .B))
      (lRE0 (cPB B0 (.caseOpt (.tget cacheE tE) .none
        (.ite (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.eqT (.pair (.fst .v0) tnE))
          (.some (.snd .v0)) .none))))
      (fun _ _ => True) 3250000 := by
  have hTgetA : isAutoFitsZero (.tget cacheE tE) = true := by simp only [isAutoFitsZero, hcA, htA, Bool.and_self]
  have hPairA : isAutoFitsZero (.pair (.fst (Expr.v0 (t := cEntTyAt ℓ Pt) (Γ := Γ))) tnE) = true := by
    simp only [isAutoFitsZero, Expr.v0, htnA, Bool.and_self]
  rw [cpa_caseOpt, cpa_ite]
  exact (liftReE_caseOpt (Bbody := 3250000)
    (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) _ hTgetA (fun _ _ _ => trivial))
    (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
    ((pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) .none rfl
      (fun _ _ _ => trivial)).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) (Nat.zero_le _))
    ((liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (Bbody := 0)
      (fsOpAuto0T CKAOp.eqT (a := .pair (.fst .v0) tnE) hPairA
        (fun _ hp => by rw [get_auxVar_cons]; exact hp.1) hOps.eqT)
      (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.some (.snd .v0)) rfl
        (fun _ _ _ => trivial))
      (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) .none rfl
        (fun _ _ _ => trivial))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le

/-- Shared `honest = some (σc, kVal, optIdx)` return branch across `#56` and `#59`. -/
theorem fsHonestSome_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {hsT restT : Ty (prngSigAt ℓ Pt)} {HsInv0 HsInv1 : mTy hsT → Prop}
    (hMono : ∀ h, HsInv0 h → HsInv1 h) {RInv0 : rStD → Prop}
    {StepInv : mTy hsT → rStD → Prop} (hStep : ∀ h r, StepInv h r → HsInv0 h ∧ RInv0 r)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) {P : Env Δ → Prop}
    (henv1 : ∀ ⦃u⦄ (v : Var (mCtx (.prod hsT restT :: Γ)) u),
      isWireOnly (fsLiftEnv (.prod hsT restT) envMap v) = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    {γtPairE : Expr (fOps B0) (cEntSubTyAt ℓ Pt :: .prod hsT restT :: Γ)
      (.prod (.base CKASort.γ) (.base CKASort.t))} (hγtA : isAutoFitsZero γtPairE = true) :
    FSOKg stage la sIdx qep' qR B0 (cEntSubTyAt ℓ Pt :: .prod hsT restT :: Γ)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (cEntSubTyAt ℓ Pt))
        (fsLiftEnv (.prod hsT restT) envMap)) (exprWk1 (.snd (.var .zero)))
      (fun ρ2 => (P (envTl (envTl ρ2)) ∧ StepInv (envHd (envTl ρ2)).1.1 (envHd (envTl ρ2)).2) ∧ True)
      (.ret (.pair (.some (.some (.pair
          (.fst (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive γtPairE))
          (.pair (.fst .v0) (.caseOpt (.snd (.snd .v0))
            (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitReceiver (.fst (.snd .v0))))
            (.inr .v0)))))) (.fst .v1)))
      (fun _ yr => (HsInv1 yr.1.2 ∧ RInv0 yr.2) ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) → RsvInlOK rs) 3200000 := by
  let tup0T : Ty (prngSigAt ℓ Pt) := .prod hsT restT
  have henv2 := isWireOnly_liftEnv1
    (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (cEntSubTyAt ℓ Pt)) henv1
  let P2c : Env (mCtx (cEntSubTyAt ℓ Pt :: tup0T :: Γ)) → Prop := fun ρM =>
    ρM.get (auxV (cEntSubTyAt ℓ Pt :: tup0T :: Γ)) = (idOf .A, idOf .B) ∧
    HsInv0 (envHd (envTl ρM)).1
  have hCkaRecvC := fsOpAuto0T CKAOp.ckaReceive (P' := P2c) hγtA (fun _ h => h.1) hOps.ckaReceive
  have hRsvC := fsCaseOptInitReceiver hOps
    (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2c) (Q' := fun _ _ => True) (.snd (.snd .v0)) rfl
      (fun _ _ _ => trivial)) (kE := .fst (.snd .v0)) rfl (fun _ h => h.1)
    (fun _ => rsvInlOK_of_shifted) (fun _ _ hx => nomatch hx)
  exact SubstSrcOK.conseq (SubstSrcOK.ret_fsPure henv2 (rExpr := exprWk1 (.snd (.var .zero))) rfl
    (liftReE_pair (liftReE_some (liftReE_some (liftReE_pair (liftReE_fst hCkaRecvC)
      (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst .v0) rfl
        (fun _ _ _ => trivial)) hRsvC))))
      (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2c) (Q' := fun _ h0 => HsInv1 h0) (.fst .v1) rfl
        (fun ρM hpM _ => by rcases ρM with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hMono _ hpM.2)))
    (fun ρ2 hp2 _ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
      refine ⟨(auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)), ?_⟩
      erw [env_eval_fs1, env_eval_fsFst]; exact (hStep _ _ hp2.1.2).1)
    (fun ρ2 _ hp2 _ ⟨⟨_, ⟨_, ⟨_, _, hrsv⟩, rfl⟩, hy1⟩, hh0⟩ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
      exact ⟨⟨hh0, (hStep _ _ hp2.1.2).2⟩, fun _ _ _ hs => by
        rw [hy1] at hs; cases Option.some.inj (Option.some.inj hs); exact hrsv⟩))
    (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega)

/-- Shared early-exit `ret (none, .fst .v0)` or `ret (some none, .fst .v0)` branch for `startRecv`. -/
theorem fsStartRecvNone_substSrcOK {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {hsT restT : Ty (prngSigAt ℓ Pt)} {HsInv1 : mTy hsT → Prop} {RInv0 : rStD → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u)
    (henv1 : ∀ ⦃u⦄ (v : Var (mCtx (.prod hsT restT :: Γ)) u),
      isWireOnly (fsLiftEnv (.prod hsT restT) envMap v) = true)
    {P_br : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod hsT restT)) rStT :: Δ) → Prop}
    (hPbr : ∀ ρ1, P_br ρ1 → HsInv1 (envHd ρ1).1.1 ∧ RInv0 (envHd ρ1).2)
    (outE : Expr (fOps B0) (.prod hsT restT :: Γ)
      (.opt (.opt (.prod (.base CKASort.γ) (.prod (.base CKASort.sig) (.sum (.base CKASort.rs) .nat))))))
    (hOut : outE = .none ∨ outE = .some .none) :
    FSOKg stage la sIdx qep' qR B0 (.prod hsT restT :: Γ) (fsLiftEnv (.prod hsT restT) envMap)
      (.snd (.var .zero)) P_br (.ret (.pair outE (.fst .v0)))
      (fun _ yr => (HsInv1 yr.1.2 ∧ RInv0 yr.2) ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) → RsvInlOK rs) 0 := by
  rcases hOut with rfl | rfl <;>
    exact ret_noOp_fs henv1 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ1 hp1 _ => by
      obtain ⟨hHs1, hR0⟩ := hPbr ρ1 hp1
      rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; rw [env_eval_fsFst]
      exact ⟨⟨hHs1, hR0⟩, fun _ _ _ hs => nomatch hs⟩)

/-- Shared `ret ((prngUp(σE, ikE).1, (prngUp(σE, ikE).2, none)), .fst .v0)` default branch of
`rootFSMultiC` and `rootFSMultiDFBucketPaperC`. -/
theorem fsRootDefault_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {hsT restT : Ty (prngSigAt ℓ Pt)} {HsInv0 HsInv1 : mTy hsT → Prop}
    (hMono : ∀ h, HsInv0 h → HsInv1 h) {RInv0 : rStD → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) {P : Env Δ → Prop}
    (henv1 : ∀ ⦃u⦄ (v : Var (mCtx (.prod hsT restT :: Γ)) u),
      isWireOnly (fsLiftEnv (.prod hsT restT) envMap v) = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    {Qsid : Env Δ → Option Pt → Prop} (hNoneQ : ∀ ρ, Qsid ρ none)
    {P_br : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod hsT restT)) rStT :: Δ) → Prop}
    (hPbr : ∀ ρ1, P_br ρ1 → P (envTl ρ1) ∧ HsInv0 (envHd ρ1).1.1 ∧ RInv0 (envHd ρ1).2)
    {σikPairE : Expr (fOps B0) (.prod hsT restT :: Γ) (.prod (.base CKASort.sig) (.base CKASort.i))}
    (hσikA : isAutoFitsZero σikPairE = true) :
    FSOKg stage la sIdx qep' qR B0 (.prod hsT restT :: Γ) (fsLiftEnv (.prod hsT restT) envMap)
      (.snd (.var .zero)) P_br
      (.ret (.pair (.pair (.fst (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp σikPairE))
          (.pair (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp σikPairE))
            (.none : Expr (fOps B0) (.prod hsT restT :: Γ) (.opt (.base CKASort.i))))) (.fst .v0)))
      (fun ρ1 yr => (HsInv1 yr.1.2 ∧ RInv0 yr.2) ∧ Qsid (envTl ρ1) yr.1.1.2.2) (2 * 6350000) := by
  let tupT : Ty (prngSigAt ℓ Pt) := .prod hsT restT
  let P1 : Env (mCtx (tupT :: Γ)) → Prop := fun ρM =>
    ρM.get (auxV (tupT :: Γ)) = (idOf .A, idOf .B) ∧ HsInv0 (envHd ρM).1
  have hPrng := fsOpAuto0T CKAOp.prngUp (P' := P1) hσikA (fun _ h => h.1) hOps.prngUp
  let prngE : Expr (fOps B0) (tupT :: Γ) (.prod (.base CKASort.sig) (.base CKASort.k)) :=
    ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp σikPairE
  have heDef : SOKans P1 (lRE0 (cPB B0 (.pair (.pair (.fst prngE) (.pair (.snd prngE) .none)) (.fst .v0))))
      (fun _ (y : mTy (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT)) =>
        y.1.2.2 = none ∧ HsInv1 y.2) (2 * 6350000) := by
    nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]
    rw [cpa_fst _ prngE, cpa_snd _ prngE, cpa_none]
    exact (liftReE_pair (liftReE_pair (liftReE_fst hPrng) (liftReE_pair (liftReE_snd hPrng)
        (liftReE_none P1)))
      (pureAuto0 (idOf := idOf) (B0 := B0) (t := hsT) (P' := P1) (Q' := fun _ h0 => HsInv1 h0)
        (.fst .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hMono _ hpM.2))).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨_, _, hNone⟩, hh0⟩ => ⟨hNone, hh0⟩) (by omega)
  exact SubstSrcOK.ret_fsPure henv1 rfl heDef
    (fun ρ1 hp1 _ => by
      obtain ⟨hp0, hHs0, _⟩ := hPbr ρ1 hp1; rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩
      refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp0), ?_⟩; erw [env_eval_fsFst]; exact hHs0)
    (fun ρ1 _ hp1 _ ⟨hNone, hHs1⟩ => by
      obtain ⟨_, _, hR0⟩ := hPbr ρ1 hp1; rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩
      exact ⟨⟨hHs1, hR0⟩, hNone ▸ hNoneQ _⟩)

/-- Shared `sample ir ← $Pt; sample k ← $BV256; ret ((prngUp(σE, ir).1, k, sidE), h0)` arm for
both `rootFSMultiC` and `rootFSMultiDFBucketPaperC`. -/
theorem fsRootSampleIrK_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    {hsT restT : Ty (prngSigAt ℓ Pt)} {HsInv0 HsInv1 : mTy hsT → Prop}
    (hMono : ∀ h, HsInv0 h → HsInv1 h) {RInv0 : rStD → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) {P : Env Δ → Prop}
    {Qsid : Env Δ → Option Pt → Prop}
    (henv1 : ∀ ⦃u⦄ (v : Var (mCtx (.prod hsT restT :: Γ)) u),
      isWireOnly (fsLiftEnv (.prod hsT restT) envMap v) = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    {P_br : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod hsT restT)) rStT :: Δ) → Prop}
    (hPbr : ∀ ρ1, P_br ρ1 → P (envTl ρ1) ∧ HsInv0 (envHd ρ1).1.1 ∧ RInv0 (envHd ρ1).2)
    (σE : Expr (fOps B0) (.base CKASort.k :: .base CKASort.i :: .prod hsT restT :: Γ) (.base CKASort.sig))
    (hσA : isAutoFitsZero σE = true)
    (sidE : Expr (fOps B0) (.base CKASort.k :: .base CKASort.i :: .prod hsT restT :: Γ) (.opt (.base CKASort.i)))
    (hSidA : isAutoFitsZero sidE = true)
    (hSidQ : ∀ ρ3 y, P_br (envTl (envTl ρ3)) →
      y = (cPB B0 sidE).eval
        (evalEnvMap (fsLiftEnv (.base CKASort.k) (fsLiftEnv (.base CKASort.i) (fsLiftEnv (.prod hsT restT) envMap))) ρ3) →
      Qsid (envTl (envTl (envTl ρ3))) y) :
    FSOKg stage la sIdx qep' qR B0 (.prod hsT restT :: Γ) (fsLiftEnv (.prod hsT restT) envMap)
      (.snd (.var .zero)) P_br
      (.bind (.sample (I := fsMultiIf) CKASamp.i .unit)
        (.bind (.sample (I := fsMultiIf) CKASamp.k .unit)
          (.ret (.pair (.pair (.fst (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair σE .v1)))
            (.pair .v0 sidE)) (.fst .v2)))))
      (fun ρ1 yr => (HsInv1 yr.1.2 ∧ RInv0 yr.2) ∧ Qsid (envTl ρ1) yr.1.1.2.2)
      (3100000 + (6 + 6350000)) := by
  let tupT : Ty (prngSigAt ℓ Pt) := .prod hsT restT
  refine bind_fs (fsLiftEnv tupT envMap) (.base CKASort.i) (fun ρ1 iv => iv.2 = (envHd ρ1).2)
    (samplePt_fs hw64 hPt hWqPt tupT envMap) ?_
  have henv2 := hw_fsFst (.base CKASort.i) henv1
  refine bind_fs (fsLiftEnv (.base CKASort.i) (fsLiftEnv tupT envMap)) (.base CKASort.k)
    (fun ρ2 kv => kv.2 = (envHd ρ2).2)
    (sampleBv256_fs hw64 hWs (.base CKASort.i) (fsLiftEnv tupT envMap) .k
      (Or.inr (Or.inr (Or.inr rfl))) rfl) ?_
  have henv3 := hw_fsFst (.base CKASort.k) henv2
  let G3 := (.base CKASort.k : Ty (prngSigAt ℓ Pt)) :: .base CKASort.i :: tupT :: Γ
  let P3 : Env (mCtx G3) → Prop := fun ρM =>
    ρM.get (auxV G3) = (idOf .A, idOf .B) ∧ HsInv0 (envHd (envTl (envTl ρM))).1
  have hPairA : isAutoFitsZero (.pair σE (.v1 : Expr (fOps B0) G3 (.base CKASort.i))) = true := by
    simp only [isAutoFitsZero, Expr.v1, hσA, Bool.and_self]
  have hPrngIr3 := fsOpAuto0T CKAOp.prngUp (P' := P3) hPairA (fun _ h => h.1) hOps.prngUp
  let prngIr3E : Expr (fOps B0) G3 (.prod (.base CKASort.sig) (.base CKASort.k)) :=
    ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair σE .v1)
  have hPrngFst : SOKans P3 (lRE0 (cPB B0 (.fst prngIr3E))) (fun _ _ => True) 6350000 := by
    rw [cpa_fst]; exact (liftReE_fst hPrngIr3).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have heRet3 : SOKans P3 (lRE0 (cPB B0 (.pair (.pair (.fst prngIr3E) (.pair .v0 sidE)) (.fst .v2))))
      (fun ρM (y : mTy (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT)) =>
        y.1.2.2 = (cPB B0 sidE).eval ρM ∧ HsInv1 y.2) 6350000 :=
    (liftReE_pair (liftReE_pair hPrngFst (liftReE_pair
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P3) (Q' := fun _ _ => True) .v0 rfl (fun _ _ _ => trivial))
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P3) (Q' := fun ρM s => s = (cPB B0 sidE).eval ρM)
          sidE hSidA (fun _ _ _ => rfl))))
      (pureAuto0 (idOf := idOf) (B0 := B0) (t := hsT) (P' := P3) (Q' := fun _ h0 => HsInv1 h0)
        (.fst .v2) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hMono _ hpM.2))).conseq
      (fun _ h => h) (fun _ _ _ h => ⟨h.1.2.2, h.2⟩) (by omega)
  exact (SubstSrcOK.ret_fsPure henv3 rfl heRet3
    (fun ρ3 hp3 _ => by
      obtain ⟨hp0, hHs0, _⟩ := hPbr _ hp3.1.1
      rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩
      refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp0))), ?_⟩
      erw [env_eval_fsFst, env_eval_fsFst, env_eval_fsFst]; exact hHs0)
    (fun ρ3 _ hp3 _ ⟨hSidEq, hh0⟩ => by
      obtain ⟨_, _, hR0⟩ := hPbr _ hp3.1.1
      have hQ := hSidQ ρ3 _ hp3.1.1 hSidEq
      rcases ρ3 with _ | ⟨⟨_, r2⟩, _ | ⟨⟨_, r1⟩, _ | ⟨⟨⟨_, _⟩, r0⟩, _⟩⟩⟩
      have hrEq : r2 = r0 := hp3.2.trans hp3.1.2
      dsimp only [Expr.eval, env_get_zero] at *; rw [hrEq]; exact ⟨⟨hh0, hR0⟩, hQ⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Shared `bind lookupC (ret ((prngUp(σE, ikE).1, .fst .v0, .some ikE), .snd .v0))` arm of
`rootFSMultiC` and `rootFSMultiDFBucketPaperC`. -/
theorem fsRootLookupArm_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 Blk : ℕ} {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {hsT restT : Ty (prngSigAt ℓ Pt)} {HsInv1 : mTy hsT → Prop} {RInv0 : rStD → Prop}
    {StepInv1 : mTy hsT → rStD → Prop} (hStep1 : ∀ h r, StepInv1 h r → HsInv1 h ∧ RInv0 r)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) {P : Env Δ → Prop}
    {Qsid : Env Δ → Option Pt → Prop}
    (henv1 : ∀ ⦃u⦄ (v : Var (mCtx (.prod hsT restT :: Γ)) u),
      isWireOnly (fsLiftEnv (.prod hsT restT) envMap v) = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    {P_br : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod hsT restT)) rStT :: Δ) → Prop}
    (hPbr : ∀ ρ1, P_br ρ1 → P (envTl ρ1))
    (cLk : Comp (fOps B0) fsMultiIf (.prod hsT restT :: Γ) (.prod (.base CKASort.k) hsT))
    (hcLk : FSOKg stage la sIdx qep' qR B0 (.prod hsT restT :: Γ) (fsLiftEnv (.prod hsT restT) envMap)
      (.snd (.var .zero)) P_br cLk (fun _ kv => StepInv1 kv.1.2 kv.2) Blk)
    (σE : Expr (fOps B0) (.prod (.base CKASort.k) hsT :: .prod hsT restT :: Γ) (.base CKASort.sig))
    (ikE : Expr (fOps B0) (.prod (.base CKASort.k) hsT :: .prod hsT restT :: Γ) (.base CKASort.i))
    (hσA : isAutoFitsZero σE = true) (hikA : isAutoFitsZero ikE = true)
    (hSidQ : ∀ ρ1, P_br ρ1 → ∀ ik, Qsid (envTl ρ1) (some ik)) :
    FSOKg stage la sIdx qep' qR B0 (.prod hsT restT :: Γ) (fsLiftEnv (.prod hsT restT) envMap)
      (.snd (.var .zero)) P_br
      (.bind cLk (.ret (.pair (.pair (.fst (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair σE ikE)))
        (.pair (.fst .v0) (.some ikE))) (.snd .v0))))
      (fun ρ1 yr => (HsInv1 yr.1.2 ∧ RInv0 yr.2) ∧ Qsid (envTl ρ1) yr.1.1.2.2) (Blk + 6350000) := by
  let tupT : Ty (prngSigAt ℓ Pt) := .prod hsT restT
  refine bind_fs (fsLiftEnv tupT envMap) (.prod (.base CKASort.k) hsT)
    (fun _ kv => StepInv1 kv.1.2 kv.2) hcLk ?_
  have henv2 := hw_fsFst (.prod (.base CKASort.k) hsT) henv1
  let P2 : Env (mCtx (.prod (.base CKASort.k) hsT :: tupT :: Γ)) → Prop := fun ρM =>
    ρM.get (auxV _) = (idOf .A, idOf .B) ∧ HsInv1 (envHd ρM).2
  have hPairA : isAutoFitsZero (.pair σE ikE) = true := by simp only [isAutoFitsZero, hσA, hikA, Bool.and_self]
  have hPrngIk2 := fsOpAuto0T CKAOp.prngUp (P' := P2) hPairA (fun _ h => h.1) hOps.prngUp
  exact (SubstSrcOK.ret_fsPure henv2 rfl
    (liftReE_pair (liftReE_pair (liftReE_fst hPrngIk2) (liftReE_pair
        (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst .v0) rfl (fun _ _ _ => trivial))
        (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ (s : Option Pt) => ∃ ik, s = some ik)
          (.some ikE) (by simp only [isAutoFitsZero, hikA])
          (fun _ _ _ => ⟨_, rfl⟩))))
      (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2) (Q' := fun _ h1 => HsInv1 h1)
        (.snd .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hpM.2)))
    (fun ρ2 hp2 _ => by
      rcases ρ2 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
      refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ (hPbr _ hp2.1))), ?_⟩
      erw [env_eval_fsFst, env_eval_fsFst]; exact (hStep1 _ _ hp2.2).1)
    (fun ρ2 _ hp2 _ ⟨⟨_, _, ik, hSome⟩, hh1⟩ => by
      rcases ρ2 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
      exact ⟨⟨hh1, (hStep1 _ _ hp2.2).2⟩, hSome ▸ hSidQ _ hp2.1 ik⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Shared post-root return step of `fsMultiStartSendC` (`#56`) and `fsMultiDFBucketPaperStartSendC` (`#59`). -/
theorem fsStartSendPostRoot_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 L : ℕ} {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {hsT restT : Ty (prngSigAt ℓ Pt)} {HsInv2 : mTy hsT → Prop} {RInv0 : rStD → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u)
    (henv2 : ∀ ⦃u⦄ (v : Var (mCtx (.base CKASort.ccoins :: .prod hsT restT :: Γ)) u),
      isWireOnly (fsLiftEnv (.base CKASort.ccoins) (fsLiftEnv (.prod hsT restT) envMap) v) = true)
    (P3 : Env (mCtx (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT ::
      .base CKASort.ccoins :: .prod hsT restT :: Γ)) → Prop)
    {P3Δ : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt)
        (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT)) rStT ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.base CKASort.ccoins)) rStT ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod hsT restT)) rStT :: Δ) → Prop}
    (hAux3 : ∀ ρM, P3 ρM → ρM.get (auxV _) = (idOf .A, idOf .B))
    (hP3 : ∀ ρ3, P3Δ ρ3 → P3 (evalEnvMap (fsLiftEnv _ (fsLiftEnv (.base CKASort.ccoins) (fsLiftEnv (.prod hsT restT) envMap))) ρ3) ∧
      RInv0 (envHd ρ3).2)
    (γE : Expr (fOps B0) (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT ::
      .base CKASort.ccoins :: .prod hsT restT :: Γ) (.base CKASort.γ))
    (hγA : isAutoFitsZero γE = true)
    (regE : Expr (fOps B0) (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT ::
      .base CKASort.ccoins :: .prod hsT restT :: Γ) (.prod (.opt .nat) hsT))
    {Qreg : Option ℕ → Prop}
    (hReg : SOKans P3 (lRE0 (cPB B0 regE)) (fun _ res => Qreg res.1 ∧ HsInv2 res.2) (4 * L * 3250000))
    (h3E : Expr (fOps B0) (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT ::
      .base CKASort.ccoins :: .prod hsT restT :: Γ) hsT)
    (hH3 : SOKans P3 (lRE0 (cPB B0 h3E)) (fun _ h3 => HsInv2 h3) (9500000 + 6 * (4 * L * 3250000))) :
    FSOKg stage la sIdx qep' qR B0
      (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT ::
        .base CKASort.ccoins :: .prod hsT restT :: Γ)
      (fsLiftEnv _ (fsLiftEnv (.base CKASort.ccoins) (fsLiftEnv (.prod hsT restT) envMap)))
      (.snd (.var .zero)) P3Δ
      (.ret (.pair (.some (.pair (.fst (ckaOpE CKAOp.ckaSend (.pair γE .v1)))
        (.pair (.fst (.snd (ckaOpE CKAOp.ckaSend (.pair γE .v1))))
          (.pair (.fst (.fst .v0)) (.caseOpt (.fst regE)
            (.inl (ckaOpE CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0)))))) h3E))
      (fun _ yr => (HsInv2 yr.1.2 ∧ RInv0 yr.2) ∧
        ∀ γ' T' σ' ss, yr.1.1 = some (γ', T', σ', ss) → SsvInlOK ss)
      (3 * 9500000 + 7 * (4 * L * 3250000)) := by
  have henv3 := hw_fsFst
    (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT) henv2
  have hPairA : isAutoFitsZero (.pair γE (.v1 : Expr (fOps B0) _ (.base CKASort.ccoins))) = true := by
    simp only [isAutoFitsZero, Expr.v1, hγA, Bool.and_self]
  have hCkaSend3 := fsOpAuto0T CKAOp.ckaSend (P' := P3) hPairA hAux3 hOps.ckaSend
  have hSsv3 := fsCaseOptInitSender (P := P3) hOps (by rw [cpa_fst]; exact liftReE_fst hReg)
    (kE := .fst (.snd (.fst .v0))) rfl hAux3
  exact SubstSrcOK.conseq (SubstSrcOK.ret_fsPure henv3 rfl
    (liftReE_pair (liftReE_some (liftReE_pair (liftReE_fst hCkaSend3)
      (liftReE_pair (liftReE_fst (liftReE_snd hCkaSend3))
        (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst (.fst .v0))
          rfl (fun _ _ _ => trivial)) hSsv3)))) hH3)
    (fun ρ3 hp3 _ => (hP3 ρ3 hp3).1)
    (fun ρ3 _ hp3 _ ⟨⟨_, ⟨_, _, _, hssv⟩, hy1⟩, hh3⟩ => by
      have hR := (hP3 ρ3 hp3).2; rcases ρ3 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩
      exact ⟨⟨hh3, hR⟩, fun _ _ _ _ hs => by rw [hy1] at hs; cases Option.some.inj hs; exact hssv⟩))
    (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega)

/-- Shared post-lookup return tail of `fsMultiStartRecvC` (`#56`) and `fsMultiDFBucketPaperStartRecvC` (`#59`). -/
theorem fsStartRecvLookupTail_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 L : ℕ} {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {hsT restT : Ty (prngSigAt ℓ Pt)} {HsInv2 : mTy hsT → Prop} {RInv0 : rStD → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u)
    (henv1 : ∀ ⦃u⦄ (v : Var (mCtx (.prod hsT restT :: Γ)) u),
      isWireOnly (fsLiftEnv (.prod hsT restT) envMap v) = true)
    (P2k : Env (mCtx (.prod (.base CKASort.k) hsT :: .prod hsT restT :: Γ)) → Prop)
    {P2Δ : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod (.base CKASort.k) hsT)) rStT ::
      .prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod hsT restT)) rStT :: Δ) → Prop}
    (hAux2 : ∀ ρM, P2k ρM → ρM.get (auxV _) = (idOf .A, idOf .B))
    (hP2 : ∀ ρ2, P2Δ ρ2 →
      P2k (evalEnvMap (fsLiftEnv (.prod (.base CKASort.k) hsT) (fsLiftEnv (.prod hsT restT) envMap)) ρ2) ∧
      RInv0 (envHd ρ2).2)
    (γtPairE : Expr (fOps B0) (.prod (.base CKASort.k) hsT :: .prod hsT restT :: Γ)
      (.prod (.base CKASort.γ) (.base CKASort.t)))
    (σE : Expr (fOps B0) (.prod (.base CKASort.k) hsT :: .prod hsT restT :: Γ) (.base CKASort.sig))
    (hγtA : isAutoFitsZero γtPairE = true) (hσA : isAutoFitsZero σE = true)
    (regE : Expr (fOps B0) (.prod (.base CKASort.k) hsT :: .prod hsT restT :: Γ) (.prod .nat hsT))
    {QIdx : ℕ → Prop}
    (hReg : SOKans P2k (lRE0 (cPB B0 regE)) (fun _ res => QIdx res.1 ∧ HsInv2 res.2)
      (3200000 + 2 * L * 3250000)) :
    FSOKg stage la sIdx qep' qR B0 (.prod (.base CKASort.k) hsT :: .prod hsT restT :: Γ)
      (fsLiftEnv (.prod (.base CKASort.k) hsT) (fsLiftEnv (.prod hsT restT) envMap))
      (.snd (.var .zero)) P2Δ
      (.ret (.pair (.some (.some (.pair
          (.fst (ckaOpE CKAOp.ckaReceive γtPairE))
          (.pair (.fst (ckaOpE CKAOp.prngUp (.pair σE (.snd (ckaOpE CKAOp.ckaReceive γtPairE)))))
            (.inr (t := .base CKASort.rs) (u := .nat) (.fst regE)))))) (.snd regE)))
      (fun _ yr => (HsInv2 yr.1.2 ∧ RInv0 yr.2) ∧
        ∀ γ' σ' (rs : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ),
          yr.1.1 = some (some (γ', σ', rs)) → RsvInlOK rs)
      (3200000 + (3200000 + 6350000) + (3200000 + 2 * L * 3250000) + (3200000 + 2 * L * 3250000)) := by
  have henv2 := hw_fsFst (.prod (.base CKASort.k) hsT) henv1
  have hCkaRecv2 := fsOpAuto0T CKAOp.ckaReceive (P' := P2k) hγtA hAux2 hOps.ckaReceive
  have hPrngUp2 : SOKans P2k (lRE0 (cPB B0 (ckaOpE CKAOp.prngUp (.pair σE (.snd (ckaOpE CKAOp.ckaReceive γtPairE))))))
      (fun _ _ => True) (3200000 + 6350000) :=
    (fsOp CKAOp.prngUp (P' := P2k) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (Qop := fun _ _ => True)
      (by rw [cpa_pair, cpa_snd]
          exact (liftReE_pair (pureAuto0 (Q' := fun _ _ => True) σE hσA (fun _ _ _ => trivial))
            (liftReE_snd hCkaRecv2)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)
      (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hAux2 ρM hpM) hOps.prngUp).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  exact SubstSrcOK.conseq (SubstSrcOK.ret_fsPure henv2 rfl
    (liftReE_pair (liftReE_some (liftReE_some (liftReE_pair (liftReE_fst hCkaRecv2)
      (liftReE_pair (liftReE_fst hPrngUp2)
        (liftReE_inr (a := fsRecvStT (ℓ := ℓ) (Pt := Pt)) (liftReE_fst hReg)))))) (liftReE_snd hReg))
    (fun ρ2 hp2 _ => (hP2 ρ2 hp2).1)
    (fun ρ2 _ hp2 _ ⟨⟨_, ⟨_, ⟨_, _, ⟨_, _, hInr⟩⟩, rfl⟩, hy1⟩, ⟨_, ⟨_, hh2⟩, hy2⟩⟩ => by
      have hR := (hP2 ρ2 hp2).2; rcases ρ2 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; rw [hy2]
      refine ⟨⟨hh2, hR⟩, fun _ _ _ hs _ hx => ?_⟩
      rw [hy1] at hs; cases Option.some.inj (Option.some.inj hs)
      dsimp only at hInr; rw [hInr] at hx; cases hx))
    (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega)

theorem mkPartiesE_fs_sessOK {B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (mCtx Γ) → Prop} {γAE γBE : Expr (fOps B0) Γ (.base CKASort.γ)}
    {σE : Expr (fOps B0) Γ (.base CKASort.sig)}
    {ssBE : Expr (fOps B0) Γ (.sum (.base CKASort.ss) .nat)}
    {rsAE : Expr (fOps B0) Γ (.sum (.base CKASort.rs) .nat)} {BγA BγB Bσ Bss Brs : ℕ}
    (hγA : SOKans P (lRE0 (cPB B0 γAE)) (fun _ _ => True) BγA)
    (hγB : SOKans P (lRE0 (cPB B0 γBE)) (fun _ _ => True) BγB)
    (hσ : SOKans P (lRE0 (cPB B0 σE)) (fun _ _ => True) Bσ)
    (hssB : SOKans P (lRE0 (cPB B0 ssBE)) (fun _ ssv => SsvInlOK ssv) Bss)
    (hrsA : SOKans P (lRE0 (cPB B0 rsAE))
      (fun _ (rsv : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
        ∀ x, rsv = .inl x → x.2.1 = 0 ∧ x.2.2 = []) Brs) :
    SOKans P (lRE0 (cPB B0 (mkPartiesE γAE γBE σE ssBE rsAE)))
      (fun _ (pAB : mTy (mVpTyAt ℓ Pt) × mTy (mVpTyAt ℓ Pt)) =>
        FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.1 ∧ FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.2)
      (BγA + BγB + Bσ + Bss + Brs) := by
  let p5T : Ty (prngSigAt ℓ Pt) :=
    .prod (.base CKASort.γ) (.prod (.base CKASort.γ) (.prod (.base CKASort.sig)
      (.prod (.sum (.base CKASort.ss) .nat) (.sum (.base CKASort.rs) .nat))))
  dsimp only [mkPartiesE]
  nth_rw 1 [cpa_letE]; nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]
  refine (liftReE_letE (Bb := 0) (Qb := fun _ (pAB : mTy (mVpTyAt ℓ Pt) × mTy (mVpTyAt ℓ Pt)) =>
      FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.1 ∧ FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.2)
    (liftReE_pair hγA (liftReE_pair hγB (liftReE_pair hσ (liftReE_pair hssB hrsA)))) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact pureAuto0 (idOf := idOf) (B0 := B0) (Γ' := p5T :: Γ) _ rfl (fun ρ5 hp5 _ => by
    rcases ρ5 with _ | ⟨⟨_, _, _, _, rsA0⟩, _⟩; obtain ⟨_, _, _, hssB', hrsA'⟩ := hp5.2
    dsimp only [envHd_cons] at hssB' hrsA'
    dsimp only [fsPureBundleAt, fsPureAuxBundle, vpMk, compilePureAuxExpr, Expr.v0, mapVarAux,
      Expr.eval, Env.get]
    refine ⟨⟨le_rfl, (fun _ h => nomatch h), (fun e rs h => by
      dsimp only at h; by_cases he0 : e = 0 <;> simp only [he0, ↓reduceIte] at h
      · obtain ⟨hri, hsk⟩ := hrsA' rs (Option.some.inj h)
        exact ⟨by rw [hri]; norm_num, fun _ hm => by rw [hsk] at hm; nomatch hm⟩
      · cases h),
      (fun e he => by dsimp only at he ⊢; simp only [show e ≠ 0 by omega, ↓reduceIte]), ?_⟩,
      ⟨le_rfl, (fun x hx => (hssB' x (Option.some.inj hx)).le), (fun _ _ h => nomatch h),
        (fun _ _ => rfl), le_rfl⟩⟩
    dsimp only [List.range, List.range.loop, List.map, List.sum, List.foldr]; simp only [↓reduceIte]
    cases rsA0 with
    | inl r => change List.length r.2.2 + 0 ≤ 0; rw [(hrsA' r rfl).2]; exact le_rfl
    | inr _ => exact le_rfl)

theorem cGsInitE_fs_sessOK {n q B0 epCap idxCap maxAccCap : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (mCtx Γ) → Prop} {vAE vBE : Expr (fOps B0) Γ (mVpTyAt ℓ Pt)}
    {bE : Expr (fOps B0) Γ .bool} {BvA BvB Bb : ℕ}
    (hvA : SOKans P (lRE0 (cPB B0 vAE)) (fun _ vp => FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 vp) BvA)
    (hvB : SOKans P (lRE0 (cPB B0 vBE)) (fun _ vp => FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 vp) BvB)
    (hb : SOKans P (lRE0 (cPB B0 bE)) (fun _ _ => True) Bb) :
    SOKans P (lRE0 (cPB B0 (cGsInitE (vpT := mVpTyAt ℓ Pt) vAE vBE bE)))
      (fun _ g => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
        (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) g) (BvA + BvB + Bb) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  dsimp only [cGsInitE, cGsMk]
  exact (liftReE_pair (liftReE_pair hvA hvB) (liftReE_pair hb (pureAux_of_noOps (w := w)
      (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt)
      (P := P)
      (Q := fun _ t => t = ((false : Bool), ((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ)), (none : Option ℕ),
        ([] : List (mTy cRecTy)), ([] : List (Bool × ℕ × ℕ)),
        ((fun (_ : ℕ) (_ : ℕ) => false), (fun (_ : ℕ) (_ : ℕ) => false)),
        ((fun (_ : ℕ) => (0 : ℕ)), (fun (_ : ℕ) => (0 : ℕ))), ([] : List ℕ), ([] : List (Bool × ℕ))))
      (fsPB B0) _ (by simp [ExprOps]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, h0Fit])
      (fun _ _ _ => by simp [compilePureAuxExpr, Expr.eval])))).conseq
    (fun _ h => h) (fun _ g _ ⟨⟨hA, hB⟩, _, ht⟩ => by
      have hge : g = ((g.1.1, g.1.2), g.2.1, false, (0, 0), (0, 0), none, [], [],
          (fun _ _ => false, fun _ _ => false), (fun _ => 0, fun _ => 0), [], []) :=
        Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ht)
      rw [hge]; exact gsOK_init g.1.1 g.1.2 g.2.1 hA hB) (by omega)

/-- Unified `initFSMultiEStateC` / `initFSMultiDFBucketPaperEStateC` skeleton parameterized over
`hsT`, `HsInv0`, `HsInv1`, `rootC`, and `regE`. -/
theorem fsInitEStateCore_substSrcOK
    {n q : ℕ} {stage la : Bool} {sIdx qep' qR B0 L epCap idxCap maxAccCap : ℕ}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    {hsT : Ty (prngSigAt ℓ Pt)} {HsInv0 HsInv1 : mTy hsT → Prop} {RInv0 : rStD → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) (rExpr : Expr aFig8Ops Δ rStT)
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (_hR0 : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv0 (rExpr.eval ρ))
    (rootC : Comp (fOps B0) fsMultiIf (.base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)
      (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT))
    {Broot : ℕ}
    (hRoot : FSOKg stage la sIdx qep' qR B0 (.base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)
      (fsLiftEnv (.base CKASort.kc) (fsLiftEnv (.base CKASort.kr) (fsLiftEnv .bool envMap)))
      (.snd (.var .zero))
      (fun ρ3 => ((P (envTl (envTl (envTl ρ3))) ∧ (envHd (envTl (envTl ρ3))).2 = rExpr.eval (envTl (envTl (envTl ρ3)))) ∧
          (envHd (envTl ρ3)).2 = (envHd (envTl (envTl ρ3))).2) ∧ (envHd ρ3).2 = (envHd (envTl ρ3)).2)
      rootC (fun _ rv => HsInv0 rv.1.2 ∧ RInv0 rv.2) Broot)
    {Qreg : Option ℕ → Prop}
    (regE : Expr (fOps B0)
      (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT ::
        .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ) (.prod (.opt .nat) hsT))
    (hReg : SOKans (fun (ρM : Env (mCtx (.prod (.prod (.base CKASort.sig)
        (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT ::
        .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ))) =>
        ρM.get (auxV _) = (idOf .A, idOf .B) ∧ HsInv0 (envHd ρM).2)
      (lRE0 (cPB B0 regE)) (fun _ res => Qreg res.1 ∧ HsInv1 res.2) (4 * L * 3250000))
    (hBnd : 0 + (6 + (6 + (Broot + (2 * (6300000 + 2 * (4 * L * 3250000)) + 4 * L * 3250000)))) ≤
      L * 70000000 + 40000000) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.bind (.ret (.bool false)) (.bind (Comp.sample (I := fsMultiIf) CKASamp.kr .unit)
        (.bind (Comp.sample (I := fsMultiIf) CKASamp.kc .unit) (.bind rootC
        (.ret (esMk (vpT := mVpTyAt ℓ Pt) (hsT := hsT)
          (cGsInitE (vpT := mVpTyAt ℓ Pt)
            (.fst (mkPartiesE (ckaOpE CKAOp.ckaInitA .v1) (ckaOpE CKAOp.ckaInitB .v1) (.fst (.fst .v0))
              (.caseOpt (.fst regE) (.inl (ckaOpE CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0))
              (.caseOpt (.fst regE) (.inl (ckaOpE CKAOp.fsInitReceiver (.fst (.snd (.fst .v0))))) (.inr .v0))))
            (.snd (mkPartiesE (ckaOpE CKAOp.ckaInitA .v1) (ckaOpE CKAOp.ckaInitB .v1) (.fst (.fst .v0))
              (.caseOpt (.fst regE) (.inl (ckaOpE CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0))
              (.caseOpt (.fst regE) (.inl (ckaOpE CKAOp.fsInitReceiver (.fst (.snd (.fst .v0))))) (.inr .v0))))
            .v3) (.snd regE) (.bool false)))))))
      (fun _ yr => ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod hsT .bool))) yr.1 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0 (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) yr.1.1 ∧
        ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) hsT) yr.1.2.1 ∧ HsInv1 yr.1.2.1 ∧ RInv0 yr.2)
      (L * 70000000 + 40000000) := by
  let rtOutT : Ty (prngSigAt ℓ Pt) :=
    .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) hsT
  let G3 := (.base CKASort.kc : Ty (prngSigAt ℓ Pt)) :: .base CKASort.kr :: .bool :: Γ
  let G4 := rtOutT :: G3
  have hCore : FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.bind (.ret (.bool false)) (.bind (Comp.sample (I := fsMultiIf) CKASamp.kr .unit)
        (.bind (Comp.sample (I := fsMultiIf) CKASamp.kc .unit) (.bind rootC
        (.ret (esMk (vpT := mVpTyAt ℓ Pt) (hsT := hsT)
          (cGsInitE (vpT := mVpTyAt ℓ Pt)
            (.fst (mkPartiesE (ckaOpE CKAOp.ckaInitA .v1) (ckaOpE CKAOp.ckaInitB .v1) (.fst (.fst .v0))
              (.caseOpt (.fst regE) (.inl (ckaOpE CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0))
              (.caseOpt (.fst regE) (.inl (ckaOpE CKAOp.fsInitReceiver (.fst (.snd (.fst .v0))))) (.inr .v0))))
            (.snd (mkPartiesE (ckaOpE CKAOp.ckaInitA .v1) (ckaOpE CKAOp.ckaInitB .v1) (.fst (.fst .v0))
              (.caseOpt (.fst regE) (.inl (ckaOpE CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0))
              (.caseOpt (.fst regE) (.inl (ckaOpE CKAOp.fsInitReceiver (.fst (.snd (.fst .v0))))) (.inr .v0))))
            .v3) (.snd regE) (.bool false)))))))
      (fun _ yr => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
          (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) yr.1.1 ∧
        HsInv1 yr.1.2.1 ∧ RInv0 yr.2)
      (0 + (6 + (6 + (Broot + (2 * (6300000 + 2 * (4 * L * 3250000)) + 4 * L * 3250000))))) := by
    refine bind_fs envMap .bool (fun ρ b => b.2 = rExpr.eval ρ)
      (ret_noOp_fs hwEnv hrWire (.bool false) rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl)) ?_
    have henv1 := hw_fsFst .bool hwEnv
    refine bind_fs (fsLiftEnv .bool envMap) (.base CKASort.kr) (fun ρ1 kv => kv.2 = (envHd ρ1).2)
      (sampleBv256_fs hw64 hWs .bool envMap .kr (Or.inl rfl) rfl) ?_
    have henv2 := hw_fsFst (.base CKASort.kr) henv1
    refine bind_fs (fsLiftEnv (.base CKASort.kr) (fsLiftEnv .bool envMap)) (.base CKASort.kc)
      (fun ρ2 kv => kv.2 = (envHd ρ2).2)
      (sampleBv256_fs hw64 hWs (.base CKASort.kr) (fsLiftEnv .bool envMap) .kc (Or.inr (Or.inl rfl)) rfl) ?_
    have henv3 := hw_fsFst (.base CKASort.kc) henv2
    refine bind_fs (fsLiftEnv (.base CKASort.kc) (fsLiftEnv (.base CKASort.kr) (fsLiftEnv .bool envMap)))
      rtOutT (fun _ rv => HsInv0 rv.1.2 ∧ RInv0 rv.2) hRoot ?_
    have henv4 := hw_fsFst rtOutT henv3
    let P4 : Env (mCtx G4) → Prop := fun ρM => ρM.get (auxV G4) = (idOf .A, idOf .B) ∧ HsInv0 (envHd ρM).2
    have hSsv0 := fsCaseOptInitSender (P := P4) hOps (by rw [cpa_fst]; exact liftReE_fst hReg)
      (kE := .fst (.snd (.fst .v0))) rfl (fun _ h => h.1)
    have hRsv0 := fsCaseOptInitReceiver (P := P4) hOps (by rw [cpa_fst]; exact liftReE_fst hReg)
      (kE := .fst (.snd (.fst .v0))) rfl (fun _ h => h.1)
      (Qrs := fun rsv => ∀ x, rsv = .inl x → x.2.1 = 0 ∧ x.2.2 = [])
      (fun _ hrs _ hx => by cases Sum.inl.inj hx; exact hrs) (fun _ _ hx => nomatch hx)
    let mkPE : Expr (fOps B0) G4 (.prod (mVpTyAt ℓ Pt) (mVpTyAt ℓ Pt)) :=
      mkPartiesE (ckaOpE CKAOp.ckaInitA .v1) (ckaOpE CKAOp.ckaInitB .v1) (.fst (.fst .v0))
        (.caseOpt (.fst regE) (.inl (ckaOpE CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0))
        (.caseOpt (.fst regE) (.inl (ckaOpE CKAOp.fsInitReceiver (.fst (.snd (.fst .v0))))) (.inr .v0))
    have hPAB : SOKans P4 (lRE0 (cPB B0 mkPE))
        (fun _ (pAB : mTy (mVpTyAt ℓ Pt) × mTy (mVpTyAt ℓ Pt)) =>
          FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.1 ∧ FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.2)
        (6300000 + 2 * (4 * L * 3250000)) :=
      (mkPartiesE_fs_sessOK
        (fsOpAuto0T CKAOp.ckaInitA (P' := P4) (a := .v1) rfl (fun _ h => h.1) hOps.ckaInitA)
        (fsOpAuto0T CKAOp.ckaInitB (P' := P4) (a := .v1) rfl (fun _ h => h.1) hOps.ckaInitB)
        (pureAuto0 (.fst (.fst .v0)) rfl (fun _ _ _ => trivial)) hSsv0 hRsv0).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hGsInit : SOKans P4 (lRE0 (cPB B0 (cGsInitE (vpT := mVpTyAt ℓ Pt) (.fst mkPE) (.snd mkPE) .v3)))
        (fun _ g => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
          (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) g)
        (2 * (6300000 + 2 * (4 * L * 3250000))) :=
      (cGsInitE_fs_sessOK (n := n) (q := q) (epCap := epCap) (idxCap := idxCap) (maxAccCap := maxAccCap)
        (by rw [cpa_fst]; exact (liftReE_fst hPAB).conseq (fun _ h => h) (fun _ _ _ ⟨_, ⟨hvA, _⟩, hg⟩ => hg ▸ hvA) le_rfl)
        (by rw [cpa_snd]; exact (liftReE_snd hPAB).conseq (fun _ h => h) (fun _ _ _ ⟨_, ⟨_, hvB⟩, hg⟩ => hg ▸ hvB) le_rfl)
        (pureAuto0 .v3 rfl (fun _ _ _ => trivial))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hInitRet : SOKans P4
        (lRE0 (cPB B0 (esMk (vpT := mVpTyAt ℓ Pt) (hsT := hsT)
          (cGsInitE (vpT := mVpTyAt ℓ Pt) (.fst mkPE) (.snd mkPE) .v3) (.snd regE) (.bool false))))
        (fun _ (es : mTy (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod hsT .bool))) =>
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0 (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) es.1 ∧
          HsInv1 es.2.1)
        (2 * (6300000 + 2 * (4 * L * 3250000)) + 4 * L * 3250000) := by
      dsimp only [esMk]; nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]; rw [cpa_snd]
      exact (liftReE_pair hGsInit (liftReE_pair (liftReE_snd hReg)
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P4) (Q' := fun _ _ => True) (.bool false) rfl
          (fun _ _ _ => trivial)))).conseq
        (fun _ h => h) (fun _ _ _ ⟨hGs, ⟨_, ⟨_, hh2⟩, hy21⟩, _⟩ => by rw [hy21]; exact ⟨hGs, hh2⟩)
        (by omega)
    exact (SubstSrcOK.ret_fsPure henv4 rfl hInitRet
      (fun ρ4 hp4 _ => by
        rcases ρ4 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
        refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans
          ((auxVar_fsFst _ _).trans (hAux _ hp4.1.1.1.1)))), ?_⟩
        erw [env_eval_fsFst, env_eval_fsFst, env_eval_fsFst, env_eval_fsFst]; exact hp4.2.1)
      (fun ρ4 _ hp4 _ ⟨hGs, hH⟩ => by
        rcases ρ4 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact ⟨hGs, hH, hp4.2.2⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨hGs, hH, hR⟩, hv⟩ => ⟨hv.1, hGs, hv.1.2.1, hH, hR⟩) hBnd

/-! ### `#56` Shifted Multi-FS Subroutines (`lookup`, `regSess`, `root`, `startSend`, `startRecv`, `init`, `finish`) -/

private theorem lookupMultiFC_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L : ℕ}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6) (hLFit : Fits w L)
    {RInv : ℕ → rStD → Prop} {tblCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : Expr (fOps B0) Γ (mHsTyAt ℓ Pt)) (ikE : Expr (fOps B0) Γ (.base .i)) {P : Env Δ → Prop}
    {P₀ : Env (mCtx Γ) → Prop} {Bh Bi : ℕ}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hP₀ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P₀ (evalEnvMap envMap ρ))
    (hh : SOKans P₀ (lRE0 (cPB B0 hE)) (fun _ h0 => FsHsOK tblCap cntCap h0) Bh)
    (hik : SOKans P₀ (lRE0 (cPB B0 ikE)) (fun _ _ => True) Bi)
    (hRInv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv u (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (lookupMultiFC L hE ikE)
      (fun _ yr => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u yr.1.2 yr.2)
      ((Bh + Bi) + (L * 3250000 + 6)) := by
  have hCore : FSOK stage la sIdx qep' qR B0 envMap rExpr P (lookupMultiFC L hE ikE)
      (fun _ yr => FsHsOK (tblCap + 1) cntCap yr.1.2 ∧ RInv u yr.2)
      ((Bh + Bi) + ((0 + 0 + L * 3250000) + max (6 + 0) 0)) := by
    dsimp only [lookupMultiFC]
    refine bind_fs envMap (.prod (mHsTyAt ℓ Pt) (.base CKASort.i))
      (fun _ tup => FsHsOK tblCap cntCap tup.1.1 ∧ RInv u tup.2)
      (SubstSrcOK.ret_fsPure hwEnv hrWire (liftReE_pair hh hik) hP₀
        (fun ρ _ hp hρ ⟨hh0, _⟩ => ⟨hh0, hRInv ρ hp hρ⟩)) ?_
    exact fsLookupCase_substSrcOK hw64 hOps hWs hLFit (HsInv0 := FsHsOK tblCap cntCap)
      (HsInv1 := FsHsOK (tblCap + 1) cntCap) (fun _ h => ⟨h.1.trans (Nat.le_succ _), h.2⟩)
      (RInv0 := RInv u) envMap (hw_fsFst _ hwEnv) hAux (tblE := fsMultiHsTable (.fst .v0))
      (ikE := .snd .v0) rfl rfl (setTblE := fsMultiHsSetTable (.fst .v1) (.cons (.pair (.snd .v1) .v0) (fsMultiHsTable (.fst .v1))))
      rfl
      (fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
        dsimp only [fsMultiHsSetTable, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions,
          fsMultiHsBook, fsMultiHsLfWin, compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, exprFitsW, Expr.eval, Env.get]
        exact ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial⟩, trivial, by
          erw [env_eval_fsFst, env_eval_fsFst]; exact fits_mono (Nat.succ_le_succ hp2.1.1.2.1.1) hTbl1Fit⟩,
          trivial, trivial, trivial⟩⟩)
      (fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩; erw [env_eval_fsFst, env_eval_fsFst]
        dsimp only [fsMultiHsSetTable, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions,
          fsMultiHsBook, fsMultiHsLfWin, compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, Expr.eval,
          Env.get, FsHsOK, FsShiftedPrefix]
        rw [List.length_cons]; exact ⟨Nat.succ_le_succ hp2.1.1.2.1.1, hp2.1.1.2.1.2⟩)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨⟨hP, hB⟩, hR⟩, hv⟩ => ⟨hv.1.2, hP, hB, hR⟩) (by omega)

private theorem regSessMultiE_sessOK {B0 L pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hL1Fit : Fits w (L + 1)) {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mCtx Γ) → Prop}
    {tblCap cntCap : ℕ} (hE : Expr (fOps B0) Γ (mHsTyAt ℓ Pt))
    (ikE : Expr (fOps B0) Γ (.base CKASort.i)) {Bh Bi : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxV Γ) = (idOf .A, idOf .B))
    (hh : SOKans P (lRE0 (cPB B0 hE)) (fun _ h0 => FsHsOK tblCap cntCap h0) Bh)
    (hik : SOKans P (lRE0 (cPB B0 ikE)) (fun _ _ => True) Bi) :
    SOKans P (lRE0 (cPB B0 (regSessMultiE L hE ikE)))
      (fun _ (res : mTy (.prod .nat (mHsTyAt ℓ Pt))) => res.1 ≤ L ∧ FsHsOK tblCap cntCap res.2)
      ((Bh + Bi) + 2 * L * 3250000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  let P₁ : Env (mCtx (.prod (mHsTyAt ℓ Pt) (.base CKASort.i) :: Γ)) → Prop :=
    fun ρ' => P (envTl ρ') ∧ FsHsOK tblCap cntCap (envHd ρ').1 ∧ True
  have hAux1 : ∀ ρ', P₁ ρ' → ρ'.get (auxV (_ :: Γ)) = (idOf .A, idOf .B) := fun ρ' hp' => by
    rw [get_auxVar_cons]; exact hAux _ hp'.1
  have hSes0 : SOKans P₁ (lRE0 (cPB B0 (fsMultiHsSessions (.fst .v0)))) (fun _ _ => True) 0 :=
    pureAuto0 _ rfl (fun _ _ _ => trivial)
  have hIk0 : SOKans P₁ (lRE0 (cPB B0 (.snd .v0))) (fun _ _ => True) 0 :=
    pureAuto0 _ rfl (fun _ _ _ => trivial)
  have hH0 : SOKans P₁ (lRE0 (cPB B0 (.fst .v0))) (fun _ h0 => FsHsOK tblCap cntCap h0) 0 :=
    pureAuto0 (.fst .v0) rfl (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hp'.2.1)
  have hSetSes : SOKans P₁ (lRE0 (cPB B0 (fsMultiHsSetSessions (.fst .v0)
      (sessionsAppendOneE L (fsMultiHsSessions (.fst .v0)) (.snd .v0)))))
      (fun _ h' => FsHsOK tblCap cntCap h') 0 := by
    dsimp only [fsMultiHsSetSessions, fsMultiHsMk, compilePureAuxExpr]
    exact (liftReE_pair (pureAuto0 (Q' := fun _ _ => True) (fsMultiHsCache (.fst .v0)) rfl
        (fun _ _ _ => trivial))
      (liftReE_pair (pureAuto0 (Q' := fun _ (tb : List (Pt × BitVec 256)) => tb.length ≤ tblCap)
          (fsMultiHsTable (.fst .v0)) rfl (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hp'.2.1.1))
        (liftReE_pair (sessionsAppendOneE_sessOK hL1Fit _ _ hSes0 hIk0)
          (liftReE_pair (pureAuto0 (Q' := fun _ bk => FsShiftedBookOK ℓ cntCap Pt bk)
              (fsMultiHsBook (.fst .v0)) rfl (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hp'.2.1.2))
            (pureAuto0 (Q' := fun _ _ => True) (fsMultiHsLfWin (.fst .v0)) rfl
              (fun _ _ _ => trivial)))))).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, htb, _, hbk, _⟩ => ⟨htb, hbk⟩) (by omega)
  dsimp only [regSessMultiE, compilePureAuxExpr]
  exact (liftReE_letE (Qb := fun _ (res : mTy (.prod .nat (mHsTyAt ℓ Pt))) =>
      res.1 ≤ L ∧ FsHsOK tblCap cntCap res.2) (liftReE_pair hh hik)
    (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (Bbody := L * 3250000)
      (sessionsMemE_sessOK hOps hLFit _ _ hAux1 hSes0 hIk0)
      ((liftReE_pair (sessionsIdxOfE_sessOK hOps hLFit _ _ hAux1 hSes0 hIk0) hH0).conseq
        (fun _ h => h) (fun _ _ _ ⟨hi, hh0⟩ => ⟨hi, hh0⟩) (by omega))
      ((liftReE_pair (sessionsLenE_sessOK hLFit _ hSes0) hSetSes).conseq
        (fun _ h => h) (fun _ _ _ ⟨hl, hh1⟩ => ⟨hl, hh1⟩) (by omega)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem regSessOptMultiE_sessOK {B0 L pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hL1Fit : Fits w (L + 1)) {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mCtx Γ) → Prop}
    {tblCap cntCap : ℕ} (hE : Expr (fOps B0) Γ (mHsTyAt ℓ Pt))
    (sidE : Expr (fOps B0) Γ (.opt (.base CKASort.i))) {Bh Bs : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxV Γ) = (idOf .A, idOf .B))
    (hh : SOKans P (lRE0 (cPB B0 hE)) (fun _ h0 => FsHsOK tblCap cntCap h0) Bh)
    (hsid : SOKans P (lRE0 (cPB B0 sidE)) (fun _ _ => True) Bs) :
    SOKans P (lRE0 (cPB B0 (regSessOptMultiE L hE sidE)))
      (fun _ (res : mTy (.prod (.opt .nat) (mHsTyAt ℓ Pt))) =>
        (∀ sIdx, res.1 = some sIdx → sIdx ≤ L) ∧ FsHsOK tblCap cntCap res.2)
      ((Bh + Bs) + 4 * L * 3250000) := by
  let P₁ : Env (mCtx (.prod (mHsTyAt ℓ Pt) (.opt (.base CKASort.i)) :: Γ)) → Prop :=
    fun ρ' => P (envTl ρ') ∧ FsHsOK tblCap cntCap (envHd ρ').1 ∧ True
  dsimp only [regSessOptMultiE]; rw [cpa_letE, cpa_pair]
  exact (liftReE_letE (liftReE_pair hh hsid)
    (fsRegSessOptCore_sessOK (L := L) (P₁ := P₁) (HsInv1 := FsHsOK tblCap cntCap) (QIdx := fun x => x ≤ L)
      (.snd .v0) rfl (fun _ _ => True) (fun _ _ _ _ => trivial) (fun _ hp' => hp'.2.1)
      (regSessMultiE L (.fst .v1) .v0)
      ((regSessMultiE_sessOK hOps hL1Fit (.fst .v1) .v0
        (fun ρ'' hp'' => by rw [get_auxVar_cons, get_auxVar_cons]; exact hAux _ hp''.1.1)
        (pureAuto0 (.fst .v1) rfl (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp''.1.2.1))
        (pureAuto0 .v0 rfl (fun _ _ _ => trivial))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem rootFSMultiC_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L : ℕ} {mo : Mode}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (hLFit : Fits w L) (htStarFit : Fits w mo.tStar) (htHFit : Fits w mo.tH)
    {RInv : ℕ → rStD → Prop} {tblCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : Expr (fOps B0) Γ (mHsTyAt ℓ Pt)) (tE : Expr (fOps B0) Γ .nat)
    (ikE : Expr (fOps B0) Γ (.base .i)) (σE : Expr (fOps B0) Γ (.base .sig)) {P : Env Δ → Prop}
    {P₀ : Env (mCtx Γ) → Prop} {Bh Bt Bik Bσ : ℕ}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hP₀ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P₀ (evalEnvMap envMap ρ))
    (hh : SOKans P₀ (lRE0 (cPB B0 hE)) (fun _ h0 => FsHsOK tblCap cntCap h0) Bh)
    (ht : SOKans P₀ (lRE0 (cPB B0 tE)) (fun _ _ => True) Bt)
    (hik : SOKans P₀ (lRE0 (cPB B0 ikE)) (fun _ _ => True) Bik)
    (hσ : SOKans P₀ (lRE0 (cPB B0 σE)) (fun _ _ => True) Bσ)
    (hRInv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv u (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (rootFSMultiC L mo hE tE ikE σE)
      (fun _ yr => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u yr.1.2 yr.2)
      ((Bh + Bt + Bik + Bσ) + (L * 3250000 + 16000000)) := by
  let restT : Ty (prngSigAt ℓ Pt) := .prod .nat (.prod (.base CKASort.i) (.base CKASort.sig))
  let tupT : Ty (prngSigAt ℓ Pt) := .prod (mHsTyAt ℓ Pt) restT
  have hMono : ∀ (h : mTy (mHsTyAt ℓ Pt)), FsHsOK (ℓ := ℓ) (Pt := Pt) tblCap cntCap h →
      FsHsOK (ℓ := ℓ) (Pt := Pt) (tblCap + 1) cntCap h :=
    fun _ h => ⟨h.1.trans (Nat.le_succ _), h.2⟩
  have hCore : FSOK stage la sIdx qep' qR B0 envMap rExpr P (rootFSMultiC L mo hE tE ikE σE)
      (fun _ yr => (FsHsOK (tblCap + 1) cntCap yr.1.2 ∧ RInv u yr.2) ∧ True)
      ((Bh + (Bt + (Bik + Bσ))) + max (2 * 6350000) (max (max (3100000 + (6 + 6350000))
        (((0 + 0) + (L * 3250000 + 6)) + 6350000)) (max (3100000 + 2 * 6350000) (2 * 6350000)))) := by
    dsimp only [rootFSMultiC]
    refine bind_fs envMap tupT (fun _ tup => FsHsOK tblCap cntCap tup.1.1 ∧ RInv u tup.2)
      (SubstSrcOK.ret_fsPure hwEnv hrWire (liftReE_pair hh (liftReE_pair ht (liftReE_pair hik hσ)))
        hP₀ (fun ρ _ hp hρ ⟨hh0, _⟩ => ⟨hh0, hRInv ρ hp hρ⟩)) ?_
    have henv1 := hw_fsFst tupT hwEnv
    refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨htStarFit, trivial⟩)
      (fsRootDefault_substSrcOK hOps hMono envMap henv1 hAux (Qsid := fun _ _ => True)
        (fun _ => trivial) (fun _ hp1 => ⟨hp1.1.1, hp1.1.2.1, hp1.1.2.2⟩)
        (σikPairE := .pair (.snd (.snd (.snd .v0))) (.fst (.snd (.snd .v0)))) rfl) ?_
    refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, htStarFit⟩) ?_ ?_
    · refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, trivial, htHFit⟩) ?_ ?_
      · exact fsRootSampleIrK_substSrcOK hw64 hPt hOps hWs hWqPt hMono envMap henv1 hAux
          (Qsid := fun _ _ => True) (fun _ hp1 => ⟨hp1.1.1.1.1, hp1.1.1.1.2.1, hp1.1.1.1.2.2⟩)
          (.snd (.snd (.snd .v2))) rfl (.some .v1) rfl (fun _ _ _ _ => trivial)
      · let Plk : Env (mCtx (tupT :: Γ)) → Prop := fun ρM => FsHsOK tblCap cntCap (envHd ρM).1
        exact fsRootLookupArm_substSrcOK hOps (HsInv1 := FsHsOK (tblCap + 1) cntCap) (RInv0 := RInv u)
          (StepInv1 := FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u)
          (fun _ _ h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩) envMap (Qsid := fun _ _ => True) henv1 hAux
          (fun _ hp1 => hp1.1.1.1.1) _
          (lookupMultiFC_substSrcOK (P₀ := Plk) hw64 hOps hWs hLFit hTbl1Fit (fsLiftEnv tupT envMap)
            (.snd (.var .zero)) (.fst .v0) (.fst (.snd (.snd .v0))) henv1 rfl
            (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1))
            (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; erw [env_eval_fsFst]; exact hp1.1.1.1.2.1)
            (pureAuto0 (.fst .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hpM))
            (pureAuto0 (.fst (.snd (.snd .v0))) rfl (fun _ _ _ => trivial))
            (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1.1.1.2.2))
          (.snd (.snd (.snd .v1))) (.fst (.snd (.snd .v1))) rfl rfl (fun _ _ _ => trivial)
    · refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, trivial, htHFit⟩) ?_
        (fsRootDefault_substSrcOK hOps hMono envMap henv1 hAux (Qsid := fun _ _ => True)
          (fun _ => trivial) (fun _ hp1 => ⟨hp1.1.1.1.1, hp1.1.1.1.2.1, hp1.1.1.1.2.2⟩)
          (σikPairE := .pair (.snd (.snd (.snd .v0))) (.fst (.snd (.snd .v0)))) rfl)
      refine bind_fs (fsLiftEnv tupT envMap) (.base CKASort.i) (fun ρ1 iv => iv.2 = (envHd ρ1).2)
        (samplePt_fs hw64 hPt hWqPt tupT envMap) ?_
      have henv2 := hw_fsFst (.base CKASort.i) henv1
      let P2 : Env (mCtx (.base CKASort.i :: tupT :: Γ)) → Prop :=
        fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsHsOK tblCap cntCap (envHd (envTl ρM)).1
      have hPrngIr2 := fsOpAuto0T CKAOp.prngUp (P' := P2) (a := .pair (.snd (.snd (.snd .v1))) .v0)
        rfl (fun _ h => h.1) hOps.prngUp
      exact (SubstSrcOK.ret_fsPure henv2 rfl (liftReE_pair (liftReE_pair (liftReE_fst hPrngIr2)
          (liftReE_pair (liftReE_snd hPrngIr2) (pureAuto0 (Q' := fun _ _ => True)
            (.none (t := .base CKASort.i)) rfl (fun _ _ _ => trivial))))
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ h0 => FsHsOK (tblCap + 1) cntCap h0)
            (.fst .v1) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hMono _ hpM.2)))
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
          refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1.1.1)), ?_⟩
          erw [env_eval_fsFst, env_eval_fsFst]; exact hp2.1.1.1.1.2.1)
        (fun ρ2 _ hp2 _ ⟨_, hh0⟩ => by
          rcases ρ2 with _ | ⟨⟨_, r1⟩, _ | ⟨⟨⟨_, _⟩, r0⟩, _⟩⟩
          have hrEq : r1 = r0 := hp2.2; exact ⟨⟨hh0, hrEq ▸ hp2.1.1.1.1.2.2⟩, trivial⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨⟨⟨hP, hB⟩, hR⟩, _⟩, hv⟩ => ⟨hv.1.2, hP, hB, hR⟩) (by clear * -; omega)

/-- `SubstSrcOK` for `fsMultiStartSendC L mo`. -/
theorem fsMultiStartSendC_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L : ℕ} {mo : Mode}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (hL1Fit : Fits w (L + 1)) (htStarFit : Fits w mo.tStar) (htHFit : Fits w mo.tH)
    {RInv : ℕ → rStD → Prop} {tblCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : Expr (fOps B0) Γ (mHsTyAt ℓ Pt)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (tE : Expr (fOps B0) Γ .nat) (γE : Expr (fOps B0) Γ (.base .γ))
    (σE : Expr (fOps B0) Γ (.base .sig)) (ccoinsE : Expr (fOps B0) Γ (.opt (.base .ccoins)))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hhNo : noOpExpr hE = true) (_hctxNo : noOpExpr ctxE = true)
    (_hpNo : noOpExpr pE = true) (htNo : noOpExpr tE = true) (hγNo : noOpExpr γE = true)
    (hσNo : noOpExpr σE = true) (hcNo : noOpExpr ccoinsE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (cPB B0 hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cPB B0 ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cPB B0 pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cPB B0 tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cPB B0 γE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cPB B0 σE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cPB B0 ccoinsE) ρM ∧
      FsShiftedStepInv ℓ w Pt RInv tblCap cntCap u ((cPB B0 hE).eval ρM) (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (fsMultiStartSendC L mo hE ctxE pE tE γE σE ccoinsE)
      (fun _ yr => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u yr.1.2 yr.2 ∧
        ∀ γ' T' σ' ss, yr.1.1 = some (γ', T', σ', ss) → SsvInlOK ss)
      (L * 100000000 + 60000000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  let tup0T : Ty (prngSigAt ℓ Pt) :=
    .prod (mHsTyAt ℓ Pt) (.prod .nat (.prod (.base CKASort.γ)
      (.prod (.base CKASort.sig) (.opt (.base CKASort.ccoins)))))
  have hCore : FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiStartSendC L mo hE ctxE pE tE γE σE ccoinsE)
      (fun _ yr => (FsHsOK (tblCap + 1) cntCap yr.1.2 ∧ RInv u yr.2) ∧
        ∀ γ' T' σ' ss, yr.1.1 = some (γ', T', σ', ss) → SsvInlOK ss)
      (0 + (max 6 0 + (((0 + 0 + 9500000 + 0) + (L * 3250000 + 16000000)) +
        (3 * 9500000 + 7 * (4 * L * 3250000))))) := by
    dsimp only [fsMultiStartSendC]
    refine bind_fs envMap tup0T (fun _ tup => FsShiftedStepInv ℓ w Pt RInv tblCap cntCap u tup.1.1 tup.2)
      (ret_noOp_fs hwEnv hrWire (.pair hE (.pair tE (.pair γE (.pair σE ccoinsE))))
        (by simp [noOpExpr, hhNo, htNo, hγNo, hσNo, hcNo])
        (fun ρ hp hρ => let ⟨f1, _, _, f4, f5, f6, f7, _⟩ := hPre ρ hp hρ; ⟨f1, f4, f5, f6, f7⟩)
        (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2)) ?_
    have henv1 := hw_fsFst tup0T hwEnv
    refine bind_fs (fsLiftEnv tup0T envMap) (.base CKASort.ccoins) (fun ρ1 cv => cv.2 = (envHd ρ1).2)
      (SubstSrcOK.caseOpt_noOp_fs henv1 (.snd (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial)
        (sampleBv256_fs hw64 hWs tup0T envMap .ccoins (Or.inr (Or.inr (Or.inl rfl))) rfl)
        (ret_noOp_fs (isWireOnly_liftEnv1 henv1) rfl .v0 rfl (fun _ _ _ => trivial)
          (fun ρ2 _ _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl))) ?_
    have henv2 := hw_fsFst (.base CKASort.ccoins) henv1
    let P2 : Env (mCtx (.base CKASort.ccoins :: tup0T :: Γ)) → Prop :=
      fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsHsOK tblCap cntCap (envHd (envTl ρM)).1
    have hCkaSend2 := fsOpAuto0T CKAOp.ckaSend (P' := P2) (a := .pair (.fst (.snd (.snd .v1))) .v0)
      rfl (fun _ h => h.1) hOps.ckaSend
    let rtOutT : Ty (prngSigAt ℓ Pt) :=
      .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) (mHsTyAt ℓ Pt)
    refine bind_fs (fsLiftEnv (.base CKASort.ccoins) (fsLiftEnv tup0T envMap)) rtOutT
      (fun _ rv => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u rv.1.2 rv.2)
      (rootFSMultiC_substSrcOK (P₀ := P2) hw64 hPt hOps hWs hWqPt hLFit htStarFit htHFit hTbl1Fit
        (fsLiftEnv (.base CKASort.ccoins) (fsLiftEnv tup0T envMap)) (.snd (.var .zero))
        (.fst .v1) (.fst (.snd .v1))
        (.snd (.snd (ckaOpE CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0))))
        (.fst (.snd (.snd (.snd .v1)))) henv2 rfl
        (fun ρ2 hp2 => (auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)))
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
          refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)), ?_⟩
          erw [env_eval_fsFst, env_eval_fsFst]; exact ⟨hp2.1.2.2.1, hp2.1.2.2.2.1⟩)
        (pureAuto0 (.fst .v1) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hpM.2))
        (pureAuto0 (.fst (.snd .v1)) rfl (fun _ _ _ => trivial))
        ((liftReE_snd (liftReE_snd hCkaSend2)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        (pureAuto0 (.fst (.snd (.snd (.snd .v1)))) rfl (fun _ _ _ => trivial))
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨⟨_, r1⟩, _ | ⟨⟨⟨_, _⟩, r0⟩, _⟩⟩
          have hrEq : r1 = r0 := hp2.2; dsimp only [Expr.eval, Env.get]; rw [hrEq]; exact hp2.1.2.2.2.2)) ?_
    let P3 : Env (mCtx (rtOutT :: .base CKASort.ccoins :: tup0T :: Γ)) → Prop :=
      fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsHsOK (tblCap + 1) cntCap (envHd ρM).2
    have hCkaSend3 := fsOpAuto0T CKAOp.ckaSend (P' := P3) (a := .pair (.fst (.snd (.snd .v2))) .v1)
      rfl (fun _ h => h.1) hOps.ckaSend
    have hReg3 := (regSessOptMultiE_sessOK hOps hL1Fit (P := P3) (.snd .v0) (.snd (.snd (.fst .v0)))
      (fun _ hpM => hpM.1)
      (pureAuto0 (.snd .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hpM.2))
      (pureAuto0 (.snd (.snd (.fst .v0))) rfl (fun _ _ _ => trivial))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    have hH2 := liftReE_snd hReg3
    have hH3 : SOKans P3 (lRE0 (cPB B0 (fsMultiHsSetCache
        (.snd (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0)))))
        (.tset (fsMultiHsCache (.snd (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0))))))
          (.fst (.snd .v2))
          (.some (.pair (.fst (.snd (ckaOpE CKAOp.ckaSend (.pair (.fst (.snd (.snd .v2))) .v1))))
            (.pair (.fst (.fst .v0)) (.pair (.fst (.snd (.fst .v0)))
              (.fst (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0)))))))))))))
        (fun _ h3 => FsHsOK (tblCap + 1) cntCap h3) (9500000 + 6 * (4 * L * 3250000)) := by
      dsimp only [fsMultiHsSetCache, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
        fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin]
      simp only [cpa_pair, cpa_tset, cpa_some, cpa_fst, cpa_snd]
      exact SessOK.conseq
        (liftReE_pair (liftReE_tset (liftReE_fst hH2)
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst (.snd .v2)) rfl
            (fun _ _ _ => trivial))
          (liftReE_some (liftReE_pair (liftReE_fst (liftReE_snd hCkaSend3))
            (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst (.fst .v0))
              rfl (fun _ _ _ => trivial))
              (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                (.fst (.snd (.fst .v0))) rfl (fun _ _ _ => trivial)) (liftReE_fst hReg3))))))
        (liftReE_pair (liftReE_fst (liftReE_snd hH2)) (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd hH2)))
          (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd hH2))))
            (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd hH2))))))))
        (fun _ h => h) (fun _ _ _ ⟨_, hB1, _, hB221, _⟩ => by
          rcases hB1 with ⟨_, ⟨_, ⟨_, ⟨_, htb, _⟩, rfl⟩, rfl⟩, hEq1⟩
          rcases hB221 with ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, hbk⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq2⟩
          exact ⟨hEq1 ▸ htb, hEq2 ▸ hbk⟩) (by clear * -; omega)
    exact fsStartSendPostRoot_substSrcOK (L := L) (Qreg := fun x => ∀ sIdx, x = some sIdx → sIdx ≤ L)
      hOps envMap henv2 P3 (fun _ h => h.1)
      (fun ρ3 hp3 => by
        rcases ρ3 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩
        refine ⟨⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))),
          ?_⟩, hp3.2.2.2.2⟩
        erw [env_eval_fsFst, env_eval_fsFst, env_eval_fsFst]; exact ⟨hp3.2.2.1, hp3.2.2.2.1⟩)
      (.fst (.snd (.snd .v2))) rfl _ (hReg3.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)) _ hH3
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨⟨⟨hP, hB⟩, hR⟩, hss⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hss⟩) (by clear * -; omega)

/-- `SubstSrcOK` for `fsMultiStartRecvC L mo false`. -/
theorem fsMultiStartRecvC_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L : ℕ} {mo : Mode}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hL1Fit : Fits w (L + 1)) (htStarFit : Fits w mo.tStar) {RInv : ℕ → rStD → Prop}
    {tblCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : Expr (fOps B0) Γ (mHsTyAt ℓ Pt)) (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fOps B0) Γ .bool) (tE : Expr (fOps B0) Γ .nat) (γE : Expr (fOps B0) Γ (.base .γ))
    (σE : Expr (fOps B0) Γ (.base .sig)) (tnE : Expr (fOps B0) Γ (.base .t)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hhNo : noOpExpr hE = true) (_hctxNo : noOpExpr ctxE = true)
    (_hpNo : noOpExpr pE = true) (htNo : noOpExpr tE = true) (hγNo : noOpExpr γE = true)
    (hσNo : noOpExpr σE = true) (htnNo : noOpExpr tnE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (cPB B0 hE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cPB B0 ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cPB B0 pE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cPB B0 tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cPB B0 γE) ρM ∧ exprFitsW w (aEnc ℓ Pt) (cPB B0 σE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (cPB B0 tnE) ρM ∧
      FsShiftedStepInv ℓ w Pt RInv tblCap cntCap u ((cPB B0 hE).eval ρM) (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiStartRecvC L mo false hE ctxE pE tE γE σE tnE)
      (fun _ yr => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u yr.1.2 yr.2 ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) → RsvInlOK rs)
      (L * 20000000 + 30000000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  let restT : Ty (prngSigAt ℓ Pt) :=
    .prod .nat (.prod (.base CKASort.γ) (.prod (.base CKASort.sig) (.base CKASort.t)))
  let tup0T : Ty (prngSigAt ℓ Pt) := .prod (mHsTyAt ℓ Pt) restT
  have hCore : FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiStartRecvC L mo false hE ctxE pE tE γE σE tnE)
      (fun _ yr => (FsHsOK (tblCap + 1) cntCap yr.1.2 ∧ RInv u yr.2) ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) → RsvInlOK rs)
      (0 + (3250000 + max (max 0 (max (max 0 (((0 + 3200000) + (L * 3250000 + 6)) +
        (3200000 + (3200000 + 6350000) + (3200000 + 2 * L * 3250000) +
          (3200000 + 2 * L * 3250000)))) 0)) 3200000)) := by
    dsimp only [fsMultiStartRecvC]
    refine bind_fs envMap tup0T (fun _ tup => FsShiftedStepInv ℓ w Pt RInv tblCap cntCap u tup.1.1 tup.2)
      (ret_noOp_fs hwEnv hrWire (.pair hE (.pair tE (.pair γE (.pair σE tnE))))
        (by simp [noOpExpr, hhNo, htNo, hγNo, hσNo, htnNo])
        (fun ρ hp hρ => let ⟨f1, _, _, f4, f5, f6, f7, _⟩ := hPre ρ hp hρ; ⟨f1, f4, f5, f6, f7⟩)
        (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2)) ?_
    have henv1 := hw_fsFst tup0T hwEnv
    refine SubstSrcOK.caseOpt_fsPure henv1 (Qe₀ := fun _ _ => True)
      (fsHonestCache_sessOK hOps (cacheE := fsMultiHsCache (.fst .v0)) (tE := .fst (.snd .v0))
        (tnE := .snd (.snd (.snd (.snd .v1)))) rfl rfl rfl)
      (fun ρ1 hp1 _ => (auxVar_fsFst _ _).trans (hAux _ hp1.1)) ?_
      (fsHonestSome_substSrcOK hOps (HsInv0 := FsHsOK tblCap cntCap)
        (HsInv1 := FsHsOK (tblCap + 1) cntCap) (fun _ h => ⟨h.1.trans (Nat.le_succ _), h.2⟩)
        (RInv0 := RInv u) (fun _ _ h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩) envMap henv1 hAux
        (γtPairE := .pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1))))) rfl)
    · refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => trivial)
        (SubstSrcOK.of_false _ fun _ hp2 => Bool.noConfusion hp2.2) ?_
      refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, trivial, htStarFit⟩) ?_
        (fsStartRecvNone_substSrcOK envMap henv1
          (fun _ hp1 => ⟨⟨hp1.1.1.1.2.2.1.trans (Nat.le_succ _), hp1.1.1.1.2.2.2.1⟩, hp1.1.1.1.2.2.2.2⟩)
          (.some .none) (Or.inr rfl))
      refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => trivial)
        (fsStartRecvNone_substSrcOK envMap henv1
          (fun _ hp1 => ⟨⟨hp1.1.1.1.1.2.2.1.trans (Nat.le_succ _), hp1.1.1.1.1.2.2.2.1⟩, hp1.1.1.1.1.2.2.2.2⟩)
          .none (Or.inl rfl)) ?_
      let P1k : Env (mCtx (tup0T :: Γ)) → Prop :=
        fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsHsOK tblCap cntCap (envHd ρM).1
      have hCkaRecv1 := fsOpAuto0T CKAOp.ckaReceive (P' := P1k)
        (a := .pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0))))) rfl
        (fun _ h => h.1) hOps.ckaReceive
      refine bind_fs (fsLiftEnv tup0T envMap) (.prod (.base CKASort.k) (mHsTyAt ℓ Pt))
        (fun _ kv => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u kv.1.2 kv.2)
        (lookupMultiFC_substSrcOK (P₀ := P1k) hw64 hOps hWs hLFit hTbl1Fit (fsLiftEnv tup0T envMap)
          (.snd (.var .zero)) (.fst .v0)
          (.snd (ckaOpE CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0)))))))
          henv1 rfl (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1.1))
          (fun ρ1 hp1 _ => by
            rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩
            refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1.1), ?_⟩
            rw [env_eval_fsFst]; exact ⟨hp1.1.1.1.1.2.2.1, hp1.1.1.1.1.2.2.2.1⟩)
          (pureAuto0 (.fst .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hpM.2))
          (by rw [cpa_snd]; exact (liftReE_snd hCkaRecv1).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1.1.1.1.2.2.2.2)) ?_
      let P2k : Env (mCtx (.prod (.base CKASort.k) (mHsTyAt ℓ Pt) :: tup0T :: Γ)) → Prop :=
        fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧ FsHsOK (tblCap + 1) cntCap (envHd ρM).2
      have hCkaRecv2 := fsOpAuto0T CKAOp.ckaReceive (P' := P2k)
        (a := .pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1))))) rfl
        (fun _ h => h.1) hOps.ckaReceive
      have hReg2 := regSessMultiE_sessOK hOps hL1Fit (P := P2k) (.snd .v0)
        (.snd (ckaOpE CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1)))))))
        (fun _ hpM => hpM.1)
        (pureAuto0 (.snd .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hpM.2))
        (by rw [cpa_snd]; exact (liftReE_snd hCkaRecv2).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      exact fsStartRecvLookupTail_substSrcOK (L := L) (QIdx := fun x => x ≤ L) hOps envMap henv1 P2k (fun _ h => h.1)
        (fun ρ2 hp2 => by
          rcases ρ2 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
          refine ⟨⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1.1.1.1)), ?_⟩,
            hp2.2.2.2.2⟩
          erw [env_eval_fsFst, env_eval_fsFst]; exact ⟨hp2.2.2.1, hp2.2.2.2.1⟩)
        (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd .v1))))
        rfl rfl _ (hReg2.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨⟨⟨hP, hB⟩, hR⟩, hrs⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hrs⟩) (by clear * -; omega)

/-- `SubstSrcOK` for `initFSMultiEStateC L mo (.bool false)`. -/
theorem initFSMultiEStateC_substSrcOK
    {n q : ℕ} {stage la : Bool} {sIdx qep' qR B0 L epCap idxCap maxAccCap : ℕ} {mo : Mode}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (hL1Fit : Fits w (L + 1)) (htStarFit : Fits w mo.tStar) (htHFit : Fits w mo.tH)
    {RInv : ℕ → rStD → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) (rExpr : Expr aFig8Ops Δ rStT)
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hR0 : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv 0 (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (initFSMultiEStateC L mo (.bool false))
      (fun _ yr => ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)) yr.1 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0 (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0)
          (FsRecOK ℓ q n Pt) yr.1.1 ∧
        FsShiftedStepInv ℓ w Pt RInv 1 0 0 yr.1.2.1 yr.2) (L * 70000000 + 40000000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have h1Fit : Fits w 1 := fits_of_lt64 hw64 (by norm_num)
  have henv3 := hw_fsFst (.base CKASort.kc) (hw_fsFst (.base CKASort.kr) (hw_fsFst .bool hwEnv))
  let P3 : Env (mCtx (.base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)) → Prop :=
    fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B)
  dsimp only [initFSMultiEStateC]
  exact (fsInitEStateCore_substSrcOK (n := n) (q := q) (epCap := epCap) (idxCap := idxCap)
    (maxAccCap := maxAccCap) (L := L) hw64 hOps hWs (HsInv0 := FsHsOK 1 0) (HsInv1 := FsHsOK 1 0)
    (RInv0 := RInv 0) (Qreg := fun o => ∀ sIdx, o = some sIdx → sIdx ≤ L)
    envMap rExpr hwEnv hrWire hAux hR0 _
    ((rootFSMultiC_substSrcOK (P₀ := P3) hw64 hPt hOps hWs hWqPt hLFit htStarFit htHFit h1Fit
      (fsLiftEnv (.base CKASort.kc) (fsLiftEnv (.base CKASort.kr) (fsLiftEnv .bool envMap)))
      (.snd (.var .zero)) fsMultiHsEmptyE (.nat 0) (ckaOpE CKAOp.lamI .unit)
      (ckaOpE CKAOp.prngInit .v1) henv3 rfl
      (fun ρ3 hp3 => (auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))))
      (fun ρ3 hp3 _ => (auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))))
      (pureAuto0 fsMultiHsEmptyE rfl (fun _ _ _ => ⟨le_rfl, fun _ _ h => by
        dsimp only [fsMultiHsEmptyE, fsMultiHsMk, compilePureAuxExpr, Expr.eval] at h; cases h⟩))
      (pureAuto0 (.nat 0) rfl (fun _ _ _ => trivial))
      (fsOpAuto0T CKAOp.lamI (P' := P3) (a := .unit) rfl (fun _ h => h) hOps.lamI)
      (fsOpAuto0T CKAOp.prngInit (P' := P3) (a := .v1) rfl (fun _ h => h) hOps.prngInit)
      (fun ρ3 hp3 hρ3 => by
        rcases ρ3 with _ | ⟨⟨_, r2⟩, _ | ⟨⟨_, r1⟩, _ | ⟨⟨_, r0⟩, ρ⟩⟩⟩
        have hrEq : r2 = rExpr.eval ρ := hp3.2.trans (hp3.1.2.trans hp3.1.1.2)
        dsimp only [Expr.eval, env_get_zero]; rw [hrEq]; exact hR0 ρ hp3.1.1.1 hρ3.2.2.2)).conseq
      (fun _ h => h) (fun _ _ _ h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩) le_rfl)
    (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0))))
    ((regSessOptMultiE_sessOK hOps hL1Fit (.snd .v0) (.snd (.snd (.fst .v0))) (fun _ h => h.1)
      (pureAuto0 (.snd .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hpM.2))
      (pureAuto0 (.snd (.snd (.fst .v0))) rfl (fun _ _ _ => trivial))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le)
    (by omega)).conseq (fun _ h => h) (fun _ _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ⟨h3, h4.1, h4.2, h5⟩⟩) le_rfl

/-- `SubstSrcOK` for `.ret (finishFSMultiE L Δ pol la st)` (`0` dynamic work). -/
theorem finishFSMultiE_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L Δ : ℕ} {pol : Policy}
    (h2Fit : Fits w 2) (hLFit : Fits w L) (hPolStarFit : Fits w pol.tStar)
    (hPolTLFit : ∀ x, pol.tL = some x → Fits w x ∧ Fits w Δ ∧ Fits w (x + Δ))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δctx u) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (fOps B0) Γ (mEsTyAt ℓ Pt)) {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hesNo : noOpExpr esE = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (cPB B0 esE) (evalEnvMap envMap ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.ret (finishFSMultiE L Δ pol la esE))
      (fun _ _ => True) 0 := by
  cases la
  · exact SubstSrcOK.ret_fsPure hwEnv hrWire
      (authOutE_sessOK (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (fsPB B0)
        (vpT := mVpTyAt ℓ Pt) (hsT := mHsTyAt ℓ Pt) L Δ pol esE
        (fun ρM => exprFitsW w (aEnc ℓ Pt) (cPB B0 esE) ρM) h2Fit hLFit hPolStarFit hPolTLFit
        (exprOps_false_of_noOpExpr esE hesNo) (fun _ hpM _ => hpM))
      (fun ρ hp hρ => hFit ρ hp hρ) (fun _ _ _ _ _ => trivial)
  · exact ret_noOp_fs hwEnv hrWire _ (by simp [finishFSMultiE, fsMultiHsLfWin, esH, noOpExpr, hesNo])
      (fun ρ hp hρ => hFit ρ hp hρ) (fun _ _ _ => trivial)

end HelpersBody

end ShiftedMultiHelpers

/-! ## §3. Concrete `RouterQueryCert` & `FsOuterRouterBudget` -/

section ConcreteRouterCert

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length encode_sum_inl encode_sum_inr)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsQC_ch_XQ_le fsQC_cr_XQ_le
  fsQC_cs_XQ_le fsQC_dl_XQ_le fsQC_ij_XQ_le fsQC_tr_XQ_le)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (encode_bytes_length
  encode_nat_length_le_of_lt_pow encode_opt_lct_length_eq encode_option_length_le
  encode_option_some_length encode_salt32_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget RouterHooks
  lpubShp maxWNat ofCaps slotAdShp wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (RouterBoundedInv RouterIn RouterOut
  aeadKDecExpr_joint_sessOK aeadKDecParseBudget aeadRDecOfKdBudget aeadREncBudget
  baseSampBounds_sessDynKit chainFromBudget decIdxSlotOfKdBudget
  encIdxRealBudget encIdxSlotBudget genUpToBudget lPubZeroBudget prgGenOpBudget
  realDlStepOfKdBudget realIjStepOfKdBudget realTrStepBudget receiveRealOfKdBudget
  receiveSlotOfKdBudget routerQueryCert_conseq routerQueryCert_of_hooks_kd
  routerQueryLocalBudgetOfKd routerQueryMacroBudgetOfKd sampleIdealBudget senderKeyBudget
  slotDlStepOfKdBudget slotIjStepOfKdBudget slotKeyBudget slotOtccaOfKdBudget
  slotSaltDecOfKdBudget slotSaltEncBudget slotTrStepBudget)
open Computational.Proofs.WordRAM.Session.RouterSOKBase (aeadKDecParseBudget_fs_le
  aeadKDecSomeWork_fs_le aeadKEnc_fs_le aeadRDecOfKdBudget_fs_le aeadREncBudget_fs_le
  eqPlain_fs_le eqSalt_fs_le eqSlotAd_fs_le eqWireSaltCt_anyCtx_fs_le genUpToBudget_fs_le
  inTransit_fs_le lPubZeroBudget_fs_le prgGenOpBudget_fs_le routerHooks_fs_sound_core
  sampleIdealBudget_fs_le slotKeyBudget_fs_le)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open CryptoVerification.E2E.RAM (fsQ)
open SessionPrim (sessPrimSpec)

@[expose] def fsPureOpW (ℓ w : ℕ) (Pt : Type) :
    (p : ReductionDsl.AtomicPureOp) → Shp ((atomicPureOps ℓ Pt).dom p) → ℕ :=
  RouterSOKBase.fsPureOpW ℓ w Pt

@[expose] def fsRouterOpW (ℓ w : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ :=
  RouterSOKBase.fsRouterOpW ℓ w Pt

@[expose] def fsAuthBsome (ℓ n : ℕ) : ℕ :=
  RouterSOKBase.fsAuthBsome ℓ n

theorem fsMultiRouterBudget_of_slotHeadroom_fits {ℓ w n q qR j : ℕ}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2) (hj : Fits w j)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w) :
    FsMultiRouterBudget w (fsAuthCapK ℓ) (2 * q + 2) ℓ qR j ∧
      FsMultiRouterBudget w (fsAuthCapIn ℓ n + 72) (2 * q + 2) ℓ qR j := by
  have hBIn72 : FsMultiRouterBudget w (fsAuthCapIn ℓ n + 72) (2 * q + 2) ℓ qR j := by
    refine ⟨hw64, by dsimp only [fsAuthCapIn]; omega, ?_, ?_, hj⟩
    · exact lt_of_le_of_lt (by dsimp only [fsAuthCapIn, sessQueryMaxSlot]; nlinarith) hSlot
    · have hmf : maxForwardJumps = 25000 := rfl
      exact lt_of_lt_of_le
        (by rw [hmf]; omega : 4 * ((2 * q + 2 + 1) * (maxForwardJumps + 1) + 2 * qR + 8) < 2 ^ 64)
        (Nat.pow_le_pow_right (by decide) hw64)
  exact ⟨RouterQuerySessOK.FsMultiRouterBudget.mono_K
    (by dsimp only [fsAuthCapK]; norm_num; linarith)
    (by dsimp only [fsAuthCapK, fsAuthCapIn]; linarith) hBIn72, hBIn72⟩

theorem fsMultiRouterBudget_of_slotHeadroom {ℓ w n q qR j : ℕ}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2) (hj : j < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w) :
    FsMultiRouterBudget w (fsAuthCapK ℓ) (2 * q + 2) ℓ qR j ∧
      FsMultiRouterBudget w (fsAuthCapIn ℓ n + 72) (2 * q + 2) ℓ qR j :=
  fsMultiRouterBudget_of_slotHeadroom_fits hw64 hq32 hqR (fits_of_lt64 hw64 (by omega)) hSlot

private def fsFwdBudget (ℓ n q : ℕ) : FSHdrTag → ℕ
  | .cs => 300000
  | .cr => 684 * (2 ^ 25 * (fsQ q + 1)) + 2000
  | .tr => 97 * (2 * fsAuthCapK ℓ + 8 * ℓ + 2000) + 68 * (48 * ℓ + 2 ^ 25) + 7000
  | .ch => 97 * (4 * fsAuthCapK ℓ + 16 * ℓ + 3000) + 68 * (48 * ℓ + 2 ^ 25) + 7000
  | .dl | .ij => 97 * (fsAuthCapIn ℓ n + 2000) + 68 * (2 * n + 48 * ℓ + 2 ^ 25) + 7000

section EncodeBounds
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

private theorem encode_fig8Hdr_le {w K : ℕ} (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {hdr : ℕ × Option Pt}
    (hh : Sat (aEnc ℓ Pt) (Ty.prod .nat (.opt PtT)) (ofCaps K 0 (maxWNat w) (.prod .nat (.opt PtT))) hdr) :
    (BitCodec.encode hdr).length ≤ 920 := by
  have ht : hdr.1 < 2 ^ 192 := by
    have h1 : hdr.1 ≤ maxWNat w := hh.1; unfold maxWNat at h1
    have h2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    have : 1 ≤ 2 ^ w := Nat.one_le_two_pow; omega
  have hn := encode_nat_length_le_of_lt_pow ht
  have ho := encode_option_length_le hdr.2 (fun p _ => hPt p); rw [encode_prod_length]; omega

private theorem encode_lpub_le {K : ℕ} {pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote}
    (hpv : Sat (aEnc ℓ Pt) lpubT (lpubShp K) pv) :
    (BitCodec.encode (ReductionDsl.lpubOfV pv)).length ≤ 2 * K + 300 := by
  rcases pv with ⟨pn, pq, sv, addrs⟩
  have hpq : (BitCodec.encode pq).length ≤ K := by
    have hb : (aEnc ℓ Pt (.bytes 32) pq).length ≤ K := hpv.2.1.2
    rw [aEnc_bytes_length] at hb; rw [encode_bytes_length]; omega
  have had : (BitCodec.encode addrs).length ≤ K + 2 := by
    cases addrs with
    | none => exact le_trans (by decide : (BitCodec.encode (none : Option Bytes)).length ≤ 2) (by omega)
    | some bs =>
      have hb : (aEnc ℓ Pt (.bytes 32) bs).length ≤ K := hpv.2.2.2.2
      rw [aEnc_bytes_length] at hb; rw [encode_option_some_length, encode_bytes_length]; omega
  have hpn := encode_bitVec_length pn; have hsv := encode_salt32_length (ReductionDsl.salt32OfV sv)
  have heq : (BitCodec.encode (ReductionDsl.lpubOfV (pn, pq, sv, addrs))).length =
      (BitCodec.encode pn).length + ((BitCodec.encode pq).length +
        ((BitCodec.encode (ReductionDsl.salt32OfV sv)).length + (BitCodec.encode addrs).length)) := by
    change (BitCodec.encode pn ++ (BitCodec.encode pq ++
      (BitCodec.encode (ReductionDsl.salt32OfV sv) ++ BitCodec.encode addrs))).length = _
    simp only [List.length_append]
  omega

private theorem encode_lct_le {w n : ℕ} (hw192 : w ≤ 192) {lv : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hlv1 : lv.1 ≤ maxWNat w) (hser : (aEnc ℓ Pt (.bytes 32) lv.2.1.1).length ≤ fsAuthCapIn ℓ n) :
    (BitCodec.encode (ReductionDsl.lctOfV lv)).length ≤ fsAuthCapIn ℓ n + 800 := by
  have hlt : lv.1 < 2 ^ 192 :=
    lt_of_le_of_lt hlv1 (lt_of_lt_of_le (Nat.sub_lt Nat.one_le_two_pow Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) hw192))
  have hli := encode_nat_length_le_of_lt_pow hlt; rw [aEnc_bytes_length] at hser
  have hlct := encode_opt_lct_length_eq lv; rw [encode_option_some_length] at hlct
  change (BitCodec.encode (ReductionDsl.lctOfV lv)).length + 1 =
    1 + (BitCodec.encode lv.1).length + (1 + 9 * lv.2.1.1.length) + 64 + 256 at hlct; omega
end EncodeBounds

/-- Concrete per-tag router dynamic budget on `fsRouterOpW` (`uMax = 2 * q + 2`). -/
def fsRouterMacroQBudget (ℓ w n q qR : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} (idOf : Party → IdentityKey) : FSHdrTag → ℕ :=
  let capK := fsAuthCapK ℓ; let capIn := fsAuthCapIn ℓ n; let capQ := max capK (capIn + 72)
  let opW := fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
  let Bkd := aeadKDecParseBudget w capK capQ opW + fsAuthBsome ℓ n
  routerQueryMacroBudgetOfKd (idOf := idOf) (w := w) (fsFwdBudget ℓ n q)
    capK capIn (2 * q + 2) qR 6 6 6 Bkd opW

/-- Discharges KIT's `RouterHooks.Sound` for `fsRouterOpW` against `fsQC` (`sessOpAnsCap ℓ`). -/
theorem routerHooks_fs_sound {ℓ w n q capQ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPQ : outerPrimCap ℓ ≤ capQ) (hQfit : Fits w capQ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capQ (maxWNat w)
      (fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt)).Sound
      (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64) (aEnc ℓ Pt)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 hw64) n q)).W :=
  routerHooks_fs_sound_core hw64 hw192 hPQ hQfit hPt hfin

section RouterCerts
variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem fsFwdW_le (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Af : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))}
    (hfin : GsuppFiniteAll _ Af) (g : FSHdrTag) (_u : ℕ)
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote)
    (hpre : LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) g x2) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin
      (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 hw64) n q)).W.q
      (.inr (.inr (toFsTag g))) x2 ≤ fsFwdBudget ℓ n q g := by
  have hw0 := pos_of_ge64 hw64
  change (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (.inr (.inr (toFsTag g))) x2 + 6 ≤
    fsFwdBudget ℓ n q g
  cases g with
  | cs =>
    rcases x2 with ⟨⟩
    exact (fsQC_cs_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 n q).trans (by dsimp only [fsFwdBudget]; omega)
  | cr =>
    rcases x2 with ⟨⟩
    exact (fsQC_cr_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 n q).trans (by dsimp only [fsFwdBudget]; linarith)
  | tr =>
    rcases x2 with ⟨⟨ep, t?⟩, pv, m⟩
    have h := fsQC_tr_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 n q ((ep, t?), pv, m)
    have hh := encode_fig8Hdr_le hw192 hPt hpre.1; rw [encode_prod_length] at hh; dsimp only at hh
    have hp := encode_lpub_le hpre.2.1; dsimp only at hp; have hm := encode_plain_length ℓ m
    have hlen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .tr ((ep, t?), pv, m)) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 2 * fsAuthCapK ℓ + 8 * ℓ + 2000 := by
      dsimp only [fsHdrToQ]; simp only [encode_sum_inr, encode_sum_inl, List.length_cons,
        encode_prod_length]; linarith
    exact h.trans (by dsimp only [fsFwdBudget]; linarith)
  | ch =>
    rcases x2 with ⟨⟨ep, t?⟩, ⟨pv0, m0⟩, ⟨pv1, m1⟩⟩
    have h := fsQC_ch_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 n q ((ep, t?), (pv0, m0), (pv1, m1))
    have hh := encode_fig8Hdr_le hw192 hPt hpre.1; rw [encode_prod_length] at hh; dsimp only at hh
    have hp0 := encode_lpub_le hpre.2.1; have hp1 := encode_lpub_le hpre.2.2.2.1; dsimp only at hp0 hp1
    have hm0 := encode_plain_length ℓ m0; have hm1 := encode_plain_length ℓ m1
    have hlen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ch ((ep, t?), (pv0, m0), (pv1, m1))) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 4 * fsAuthCapK ℓ + 16 * ℓ + 3000 := by
      dsimp only [fsHdrToQ]; simp only [encode_sum_inr, encode_sum_inl, List.length_cons,
        encode_prod_length]; linarith
    exact h.trans (by dsimp only [fsFwdBudget]; linarith)
  | dl =>
    rcases x2 with ⟨⟨ep, t?⟩, lv⟩
    have h := fsQC_dl_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 n q ((ep, t?), lv)
    have hh := encode_fig8Hdr_le hw192 hPt hpre.1; rw [encode_prod_length] at hh; dsimp only at hh
    have hlct := encode_lct_le hw192 hpre.2.1 hpre.2.2.1.1.2
    have hlen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .dl ((ep, t?), lv)) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ fsAuthCapIn ℓ n + 2000 := by
      dsimp only [fsHdrToQ]; simp only [encode_sum_inr, encode_sum_inl, List.length_cons]
      nth_rw 1 [encode_prod_length]; nth_rw 1 [encode_prod_length]; dsimp only; linarith
    exact h.trans (by dsimp only [fsFwdBudget]; linarith)
  | ij =>
    rcases x2 with ⟨⟨ep, t?⟩, lv⟩
    have h := fsQC_ij_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 n q ((ep, t?), lv)
    have hh := encode_fig8Hdr_le hw192 hPt hpre.1; rw [encode_prod_length] at hh; dsimp only at hh
    have hlct := encode_lct_le hw192 hpre.2.1 hpre.2.2.1.1.2
    have hlen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ij ((ep, t?), lv)) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ fsAuthCapIn ℓ n + 2000 := by
      dsimp only [fsHdrToQ]; simp only [encode_sum_inr, List.length_cons]
      nth_rw 1 [encode_prod_length]; nth_rw 1 [encode_prod_length]; dsimp only; linarith
    exact h.trans (by dsimp only [fsFwdBudget]; linarith)

theorem routerQueryCert_concrete_u {qR sIdx : ℕ}
    (idOf : Party → IdentityKey) (stage la : Bool) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2) (hsIdx : Fits w sIdx)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    RouterQueryCert idOf (pos_of_ge64 hw64)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 hw64) n q)).W
      stage la sIdx qR (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
      (FsOuterQPre ℓ w n (2 * q + 2) sIdx Pt)
      (FsOuterQPost (hw0 := pos_of_ge64 hw64) ℓ w n sIdx Pt C encT
        (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
      (fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        ℓ w n q qR Pt idOf) := by
  have hw0 := pos_of_ge64 hw64
  obtain ⟨hBK, hBIn72⟩ := fsMultiRouterBudget_of_slotHeadroom_fits hw64 hq32 hqR hsIdx hSlot
  have hBIn : FsMultiRouterBudget w (fsAuthCapIn ℓ n) (2 * q + 2) ℓ qR sIdx :=
    RouterQuerySessOK.FsMultiRouterBudget.mono_K (by dsimp only [fsAuthCapIn]; norm_num; linarith)
      (Nat.le_add_right _ 72) hBIn72
  have hCapMax : max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) = fsAuthCapIn ℓ n + 72 :=
    Nat.max_eq_right (by dsimp only [fsAuthCapK, fsAuthCapIn]; linarith)
  have hSndIn72 := routerHooks_fs_sound (n := n) (q := q) hw64 hw192
    (by dsimp only [outerPrimCap, fsAuthCapIn]; linarith) hBIn72.fits_cap hPt hfin
  have hKd : RouterQuerySessOK.AeadKDecSessOK idOf (fsaeadHeaderIface ℓ Pt) hw0
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W
      (fsAuthCapK ℓ) (max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72))
      (aeadKDecParseBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        w (fsAuthCapK ℓ) (max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72))
        (fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt) +
        fsAuthBsome ℓ n) := by
    rw [hCapMax]
    exact aeadKDecExpr_joint_sessOK hBK hBIn72
      (fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt)
      hSndIn72 (aeadKDecSomeWork_fs_le idOf hw64)
  have hBase := routerQueryCert_of_hooks_kd
    (FwdPre := fun g _ x2 => LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) g x2)
    (FwdPost := fun g _ x2 y1 => fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      (.inr (.inr (toFsTag g))) x2 y1)
    stage la (by dsimp only [fsAuthCapIn]; omega) hBK hBIn72 (fsRouterOpW ℓ w Pt)
    (routerHooks_fs_sound (n := n) (q := q) hw64 hw192 (by dsimp only [outerPrimCap, fsAuthCapK]; linarith)
      hBK.fits_cap hPt hfin)
    (routerHooks_fs_sound (n := n) (q := q) hw64 hw192 (by dsimp only [outerPrimCap, fsAuthCapIn]; linarith)
      hBIn.fits_cap hPt hfin)
    hSndIn72 (baseSampBounds_sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q))
    hKd (fun g u x2 hp _ => fsFwdW_le hw64 hw192 hPt hfin g u x2 hp) (fun _ _ _ _ _ _ hy => ⟨hy.2.1, hy⟩)
  refine routerQueryCert_conseq hBase (fun g u x hp => ?_) (fun g u x y1 _ hq => ?_) (fun _ => le_rfl)
  · dsimp only [RouterIn, FsOuterQPre] at hp ⊢; refine ⟨by omega, ?_⟩
    by_cases hx : x.1 = sIdx <;> simp only [hx, ↓reduceIte]
    · exact hp.2.2.2
    · have hloc := hp.2.2.2
      cases g with
      | tr => exact ⟨⟨hloc.1, hloc.2.1⟩, hloc.2.2⟩
      | ch => exact ⟨⟨hloc.1, hloc.2.1⟩, hloc.2.2.1, hloc.2.2.2.2⟩
      | cs | cr => exact trivial
      | dl | ij =>
        dsimp only [RouterQuerySessOK.LocalRouterIn, LocalRouterIn] at hloc ⊢
        rw [hCapMax]; dsimp only [ofCaps, Sat] at hloc ⊢; refine ⟨⟨hloc.1.1, ?_⟩, hloc.2⟩
        rcases x with ⟨_, ⟨_, _ | _⟩, _⟩
        · exact trivial
        · exact ⟨Nat.le_trans hloc.1.2.1 (by dsimp only [fsAuthCapK, fsAuthCapIn]; linarith),
            Nat.le_trans hloc.1.2.2 (by dsimp only [fsAuthCapK, fsAuthCapIn]; linarith)⟩
  · dsimp only [RouterOut, FsOuterQPost] at hq ⊢
    by_cases hx : x.1 = sIdx <;> simp only [hx, ↓reduceIte] at hq ⊢
    · exact hq
    · cases g with | tr | ch | cs | cr => exact hq | dl | ij => exact ⟨hq.1, hq.2.2⟩

theorem routerQueryCert_concrete {qR sIdx : ℕ}
    (idOf : Party → IdentityKey) (stage la : Bool) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2) (hsIdx : sIdx < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    RouterQueryCert idOf (pos_of_ge64 hw64)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 hw64) n q)).W
      stage la sIdx qR (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
      (FsOuterQPre ℓ w n (2 * q + 2) sIdx Pt)
      (FsOuterQPost (hw0 := pos_of_ge64 hw64) ℓ w n sIdx Pt C encT
        (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
      (fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        ℓ w n q qR Pt idOf) :=
  routerQueryCert_concrete_u idOf stage la hw64 hw192 hq32 hqR
    (fits_of_lt64 hw64 (by omega)) hSlot hPt hfin

end RouterCerts

section RouterWorkBounds

variable {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "rOpW" => RouterSOKBase.fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt

private theorem div288_bound_step {n k x : ℕ} (hk : k ≤ 72)
    (hx : x ≤ 1377 * (6 * ((fsAuthCapIn ℓ n + k) / 288) + ℓ / 32 + 120)) :
    x ≤ 60 * n + 1100 * ℓ + 260000000 := by
  have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have hd1 := Nat.mul_div_le (2 * n + 36 * ℓ + 8388608 + k) 288
  have hd32 := Nat.mul_div_le ℓ 32
  dsimp only [fsAuthCapIn] at hx; rw [hc23] at hx; linarith

theorem fsOuterRouterBudget_holds [BitCodec Pt] [SampleableType Pt] {n q qR : ℕ}
    (idOf : Party → IdentityKey) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hqR : qR ≤ 2 * q + 2) :
    FsOuterRouterBudget ℓ n q (fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) ℓ w n q qR Pt idOf) := by
  let qB := fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
    ℓ w n q qR Pt idOf
  have hCapMax : max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) = fsAuthCapIn ℓ n + 72 :=
    Nat.max_eq_right (by dsimp only [fsAuthCapK, fsAuthCapIn]; omega)
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have hminK : min (fsAuthCapK ℓ / 9) ((fsAuthCapIn ℓ n + 72) / 9) / w ≤ 80000 :=
    (Nat.div_le_div_right (Nat.min_le_left _ _)).trans
      ((Nat.div_le_div_left hw64 (by decide)).trans (by dsimp only [fsAuthCapK]; omega))
  have hPrg := prgGenOpBudget_fs_le (ℓ := ℓ) (w := w) (capK := fsAuthCapK ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hGen := genUpToBudget_fs_le (ℓ := ℓ) (w := w) (capK := fsAuthCapK ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hKE := aeadKEnc_fs_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  have hRE := aeadREncBudget_fs_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  have hIdeal := sampleIdealBudget_fs_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hℓ
  have hKeyEnc := slotKeyBudget_fs_le (ℓ := ℓ) (w := w) (q := q) (uMax := 2 * q + 2) (qR := qR) (capK := fsAuthCapK ℓ)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf le_rfl
    (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain)])
    (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ)) .nil)
  have hKeyDec := slotKeyBudget_fs_le (ℓ := ℓ) (w := w) (q := q) (uMax := 2 * q + 2) (qR := qR) (capK := fsAuthCapK ℓ)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf le_rfl
    (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ)])
    (.cons (slotAdShp (fsAuthCapIn ℓ n + 72) (maxWNat w), wireSaltCtShp (fsAuthCapIn ℓ n + 72)) .nil)
  have hPub2 := div288_bound_step (ℓ := ℓ) (n := n) (k := 0) (by omega)
    (lPubZeroBudget_fs_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (fsAuthCapIn ℓ n))
  have hParse2 := div288_bound_step (ℓ := ℓ) (n := n) (k := 72) le_rfl
    (aeadKDecParseBudget_fs_le (ℓ := ℓ) (w := w) (capK := fsAuthCapK ℓ) (capQ := fsAuthCapIn ℓ n + 72)
      (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
  have hRDec := aeadRDecOfKdBudget_fs_le (ℓ := ℓ) (w := w) (capQ := fsAuthCapIn ℓ n + 72)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
    (Bkd := aeadKDecParseBudget w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) rOpW + RouterSOKBase.fsAuthBsome ℓ n)
  have hBeqA := eqSlotAd_fs_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hminK
  have hBeqC := (eqWireSaltCt_anyCtx_fs_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hminK .nil).trans (by omega : 140000000 ≤ 150000000)
  obtain ⟨hFind, hAny⟩ := inTransit_fs_le (ℓ := ℓ) (q := q) (uMax := 2 * q + 2) (qR := qR) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf le_rfl hminK
  have hEqPl := eqPlain_fs_le (ℓ := ℓ) (w := w) (cap := fsAuthCapK ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hBeqS := eqSalt_fs_le (ℓ := ℓ) (w := w) (cap := fsAuthCapK ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hBsome : RouterSOKBase.fsAuthBsome ℓ n ≤ 415 * n + 63000 * ℓ + 2000000000 := by
    have hd1 := Nat.mul_div_le (2 * n + 36 * ℓ + 8388608 + 72) 288
    have hd2 := Nat.mul_div_le (2 * n + 36 * ℓ + 8388608 + 72 + 74) 576
    dsimp only [RouterSOKBase.fsAuthBsome, fsAuthCapIn]; rw [h23]; linarith
  have hCs : qB .cs ≤ 60000000 * (q + 2) := by
    have hFwd : fsFwdBudget ℓ n q .cs ≤ 300000 := le_rfl
    have hmul : (2 * qR + 4) * prgGenOpBudget (w := w) (fsAuthCapK ℓ) rOpW ≤ (4 * (q + 2)) * 12000000 :=
      Nat.mul_le_mul (by omega) hPrg
    dsimp only [qB, fsRouterMacroQBudget, fsRouterOpW, fsAuthBsome, routerQueryMacroBudgetOfKd,
      routerQueryLocalBudgetOfKd, senderKeyBudget, chainFromBudget] at hmul ⊢
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hTr : qB .tr ≤ 550000 * ℓ + 4000000 * (q + 2) + 5800000000000 := by
    have hFwd : fsFwdBudget ℓ n q .tr ≤ 12000 * ℓ + 4000000000 := by
      dsimp only [fsFwdBudget, fsAuthCapK]; rw [h23, h25]; omega
    dsimp only [qB, fsRouterMacroQBudget, fsRouterOpW, fsAuthBsome, routerQueryMacroBudgetOfKd,
      routerQueryLocalBudgetOfKd, realTrStepBudget, slotTrStepBudget, encIdxRealBudget,
      encIdxSlotBudget, RouterQuerySessOK.slotOtccaAsymBudget, slotOtccaOfKdBudget,
      slotSaltEncBudget]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hCh : qB .ch ≤ 550000 * ℓ + 4000000 * (q + 2) + 5800000000000 := by
    have hFwd : fsFwdBudget ℓ n q .ch ≤ 20000 * ℓ + 6000000000 := by
      dsimp only [fsFwdBudget, fsAuthCapK]; rw [h23, h25]; omega
    dsimp only [qB, fsRouterMacroQBudget, fsRouterOpW, fsAuthBsome, routerQueryMacroBudgetOfKd,
      routerQueryLocalBudgetOfKd, realTrStepBudget, slotTrStepBudget, encIdxRealBudget,
      encIdxSlotBudget, RouterQuerySessOK.slotOtccaAsymBudget, slotOtccaOfKdBudget,
      slotSaltEncBudget]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hDecMax : max (slotOtccaOfKdBudget (idOf := idOf) (w := w) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72)
        (2 * q + 2) qR 6 6 (aeadKDecParseBudget w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) rOpW + RouterSOKBase.fsAuthBsome ℓ n)
        rOpW .dec)
      (aeadRDecOfKdBudget (w := w) (fsAuthCapIn ℓ n + 72)
        (aeadKDecParseBudget w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) rOpW + RouterSOKBase.fsAuthBsome ℓ n) rOpW) ≤
      475 * n + 65000 * ℓ + 2000000 * (q + 2) + 2700000000 :=
    max_le (by dsimp only [slotOtccaOfKdBudget, slotSaltDecOfKdBudget]; linarith) (by linarith)
  have hFwdDl : fsFwdBudget ℓ n q .dl ≤ 330 * n + 7000 * ℓ + 3200000000 := by
    dsimp only [fsFwdBudget, fsAuthCapIn]; rw [h23, h25]; omega
  have hDl : qB .dl ≤ 540 * n + 90000 * ℓ + 900000000 * (q + 2) + 410000000000 := by
    dsimp only [qB, fsRouterMacroQBudget, fsRouterOpW, fsAuthBsome, routerQueryMacroBudgetOfKd,
      routerQueryLocalBudgetOfKd]
    rw [hCapMax]
    dsimp only [realDlStepOfKdBudget, slotDlStepOfKdBudget, receiveRealOfKdBudget,
      receiveSlotOfKdBudget, decIdxSlotOfKdBudget]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hIj : qB .ij ≤ 540 * n + 90000 * ℓ + 900000000 * (q + 2) + 410000000000 := by
    have hFwd : fsFwdBudget ℓ n q .ij ≤ 330 * n + 7000 * ℓ + 3200000000 := hFwdDl
    dsimp only [qB, fsRouterMacroQBudget, fsRouterOpW, fsAuthBsome, routerQueryMacroBudgetOfKd,
      routerQueryLocalBudgetOfKd]
    rw [hCapMax]
    dsimp only [realIjStepOfKdBudget, slotIjStepOfKdBudget, receiveRealOfKdBudget,
      receiveSlotOfKdBudget, decIdxSlotOfKdBudget]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have h18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have h35 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  have h42 : (2 : ℕ) ^ 42 = 4398046511104 := by norm_num
  have hMaxAll : max (max (qB .tr) (qB .ch)) (max (qB .dl) (qB .ij)) ≤
      540 * n + 550000 * ℓ + 900000000 * (q + 2) + 5800000000000 :=
    max_le (max_le (hTr.trans (by linarith)) (hCh.trans (by linarith)))
      (max_le (hDl.trans (by linarith)) (hIj.trans (by linarith)))
  dsimp only [FsOuterRouterBudget, fsOuterStepOverhead, outerDFXS]; rw [h18, h20, h35, h42]; linarith

end RouterWorkBounds

end ConcreteRouterCert

end Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK
