/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK  -- proof-setup: allow-public-import FsMultiOpCerts, SubstSrcOK, and router invariants appear in exported signatures
import Computational.Proofs.WordRAM.Session.ChallSimDFInst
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
import Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.RedFSAuthPosts
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOK  -- proof-setup: allow-public-import RouterBoundedInv and FsMultiRouterBudget appear in exported signatures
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

namespace Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters
  fSortCKA fig8SrcQDFT fig8SrcRDFT)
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

section CapsAndCerts

theorem pos_of_ge64 {w : ℕ} (hw64 : 64 ≤ w) : 0 < w := lt_of_lt_of_le (by decide) hw64

theorem fits_of_lt64 {w k : ℕ} (hw64 : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

/-- Discharges `FitsBytesHead w ℓ byteCap` directly from the slot-headroom bound. -/
theorem fitsBytesHead_of_slotHeadroom {ℓ w n byteCap : ℕ}
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hb : byteCap ≤ 256 * n + 7600 * ℓ + 2 ^ 30) : FitsBytesHead w ℓ byteCap := by
  unfold FitsBytesHead
  show 16 * w * (byteCap + 2 * (ℓ / 32) + 256) < 2 ^ w
  have hinner : byteCap + 2 * (ℓ / 32) + 256 ≤ 64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [sessQueryMaxSlot]; omega
  have hle : 16 * w * (byteCap + 2 * (ℓ / 32) + 256) ≤
      1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    calc 16 * w * (byteCap + 2 * (ℓ / 32) + 256)
        ≤ 16 * w * (64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)) := Nat.mul_le_mul_left (16 * w) hinner
      _ = 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by ring
  exact lt_of_le_of_lt hle hSlot

/-- Zero-residual instantiation of `FsMultiOpCerts` at the exact `(pqB, addrB, serB, mEqE, hEqE,
mEqM, hEqM)` caps consumed by `OuterDFFsEngineSOK` and `OuterDFFsSubroutinesSOK`.
Note `B0 : ℕ` is kept abstract (`Fits w (B0 + maxForwardJumps)`) to avoid unfolding
`maxForwardJumps = 25000` inside downstream `omega` calls. -/
theorem fsMultiOpCerts_concrete
    {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
    (idOf : Party → IdentityKey) {B0 : ℕ} (hB0 : Fits w (B0 + maxForwardJumps)) : FsMultiOpCerts (pos_of_ge64 hw64)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ)
          (fsAnsCap ℓ q n) fsCapNat)).W
      idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ) (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23) := by
  have hbc := sessOpByteCap_eq ℓ
  have hc18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have hc24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
  have hc30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  exact fsMultiOpCerts_opCap (pos_of_ge64 hw64) hw64 hw192 (fsAnsCap ℓ q n) hPt hfin idOf
    B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ) (fsRecvByteCap ℓ n)
    (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23)
    hB0 (fits_mono (Nat.le_add_right _ _) hB0)
    (fitsBytesHead_of_slotHeadroom hSlot (by
      dsimp only [fsSendByteCap]; rw [hbc, hc18, hc30]; omega))
    (fitsBytesHead_of_slotHeadroom hSlot (by
      dsimp only [fsRecvByteCap]; rw [hc22, hc30]; omega))
    (fitsBytesHead_of_slotHeadroom hSlot (by
      dsimp only [fsRecvByteCap]; rw [hc22, hc24, hc30]; omega))
    (fitsBytesHead_of_slotHeadroom hSlot (by
      dsimp only [fsRecvByteCap]; rw [hc22, hc23, hc30]; omega))

/-- Conjoins `ValFitsW w enc t y` to any `SessOK` postcondition at **zero** cost via `SessOK.valFitsW`. -/
theorem sessOK_withValFitsW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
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
  .direct (.direct (sessOK_withValFitsW h.sessOK))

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
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₂.smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy} {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    (Q₁ : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop)
    {Q₂ : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B₁ B₂ : ℕ}
    (h : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q₁ B₁)
    (hq : ∀ ρ v, P ρ → (Q₁ ρ v ∧ ValFitsW w enc (.prod (mapTy M.fSort t) rStTy) v) → Q₂ ρ v) (hb : B₁ ≤ B₂) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q₂ B₂ :=
  (SubstSrcOK.withValFitsW h).conseq (fun _ hp => hp) hq hb

/-- `0`-work `SubstSrcOK.ret` on `fsMultiPureAuxBundle` from `exprFitsW` and `eval` on `fsPureAuxBundle`. -/
theorem ret_noOp_fs {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P : Env Δ → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} (hNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
        (evalEnvMap envMap ρ))
    (hPost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr
          (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e).eval
          (evalEnvMap envMap ρ),
        rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      envMap rExpr P (.ret e) Q 0 := by
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e
  exact SubstSrcOK.ret_noOp _ hwEnv hwR e hNo
    (fun ρ hp hρ => by rw [hEq]; exact hFit ρ hp hρ) (fun ρ hp hρ => by rw [hEq]; exact hPost ρ hp hρ)

/-- Concrete `Wd.s` and `Wd.q` sampler bounds on `sessDynKit … fsSessQueryCode_opCap`:
`BitVec 256` samplers cost `≤ 6` and `Pt` sampler costs `≤ 3100000`. -/
theorem fsSamplerBounds_opCap
    {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    let Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
      (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ)
        (fsAnsCap ℓ q n) fsCapNat)).W
    Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6 ∧
    Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000 := by
  intro Wd
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let qb := primQueryBnd_fs_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capNat := fsCapNat) (pos_of_ge64 hw64) hw64 hw192
    (fsAnsCap ℓ q n) hfin hPt768
  have hqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤
      qb.qSamplePt := qb.ok_samplePt ()
  refine ⟨le_rfl, hqPt.trans ?_⟩
  change qb.qSamplePt ≤ 3100000
  dsimp only [qb, primQueryBnd_fs_opCap,
    Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap.primQueryBnd_of_sessDynKit_opCap,
    sessOpAnsCap]
  omega

end CapsAndCerts

/-! ## §2. Multi-Session `mHsTy` State Invariant & Hook / Init / Finish Subroutines -/

section ShiftedMultiHelpers

abbrev mHsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev mVpTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev mEsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev mBookTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiSessBookTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Prefix `(cache, table, sessions)` invariant on `mHsTy`: bounds `table.length ≤ tblCap`. -/
@[expose] def FsShiftedPrefix {Pt : Type} (tblCap : ℕ)
    (p : (ℕ → Option (Pt × BitVec 256 × BitVec 256 × Option ℕ)) × List (Pt × BitVec 256) × List Pt) : Prop :=
  p.2.1.length ≤ tblCap

/-- Book table invariant matching `OuterDFFsHooksSOK.FsBookStrongTblOK` definitionally (`rfl`). -/
@[expose] def FsShiftedBookOK (ℓ cntCap : ℕ) (Pt : Type) [BitCodec Pt]
    (book : ℕ → Option ((mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)).denote)) : Prop :=
  ∀ s bk, book s = some bk →
    bk.2.1 ≤ cntCap ∧ bk.2.2.length ≤ cntCap ∧
    ∀ e ∈ bk.2.2, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23

/-- Strengthened `mHsTy` + router step invariant matching `OuterDFFsHooksSOK.FsHookStepInv`
definitionally (`rfl`). -/
@[expose] def FsShiftedStepInv (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (tblCap cntCap u : ℕ)
    (h : (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)).denote) (r : (routerStTy ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)) h ∧
  FsShiftedPrefix tblCap (h.1, h.2.1, h.2.2.1) ∧
  FsShiftedBookOK ℓ cntCap Pt h.2.2.2.1 ∧
  RInv u r

theorem fsShiftedStepInv_mono_tbl {ℓ w t1 t2 cntCap u : ℕ} {Pt : Type} [BitCodec Pt]
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} (ht : t1 ≤ t2)
    {h} {r} (H : FsShiftedStepInv ℓ w Pt RInv t1 cntCap u h r) : FsShiftedStepInv ℓ w Pt RInv t2 cntCap u h r :=
  ⟨H.1, H.2.1.trans ht, H.2.2.1, H.2.2.2⟩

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

private theorem lookupFS_work_le (Bh Bi L : ℕ) : ((Bh + Bi) + ((0 + 0 + L * 3250000) + max (6 + 0) 0)) ≤
      (Bh + Bi) + (L * 3250000 + 6) := by
  have h1 : max (6 + 0) 0 = 6 := rfl
  rw [h1]; omega

private theorem rootFS_work_le (Bh Bt Bik Bσ L : ℕ) : ((Bh + (Bt + (Bik + Bσ))) + max (2 * 6350000)
        (max (max (3100000 + (6 + 6350000)) (((0 + 0) + (L * 3250000 + 6)) + 6350000))
          (max (3100000 + 2 * 6350000) (2 * 6350000)))) ≤
      (Bh + Bt + Bik + Bσ) + (L * 3250000 + 16000000) := by
  have h1 : max (3100000 + 2 * 6350000) (2 * 6350000) = 15800000 := by decide
  rw [h1]; omega

private theorem startSend_work_le (L : ℕ) : (0 + (max 6 0 + (((0 + 0 + 9500000 + 0) + (L * 3250000 + 16000000)) +
      (3 * 9500000 + 7 * (4 * L * 3250000))))) ≤
      L * 100000000 + 60000000 := by
  have h1 : max 6 0 = 6 := rfl
  rw [h1]; omega

private theorem startRecv_work_le (L : ℕ) : (0 + (3250000 + max (max 0 (max
        (max 0 (((0 + 3200000) + (L * 3250000 + 6)) +
          (3200000 + (3200000 + 6350000) + (3200000 + 2 * L * 3250000) + (3200000 + 2 * L * 3250000))))
        0))
      3200000)) ≤ L * 20000000 + 30000000 := by
  omega

private theorem initFS_work_le (L : ℕ) : (0 + (6 + (6 + (((0 + 0 + 3100000 + 0) + (L * 3250000 + 16000000)) +
      (2 * (6300000 + 2 * (4 * L * 3250000)) + 4 * L * 3250000))))) ≤
      L * 70000000 + 40000000 := by
  omega

theorem env_eval_fs1 {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)}
    {a : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u)
    (ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ)) :
    evalEnvMap (Γ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) (liftEnv1 envMap) ρ' =
      .cons (envHd ρ') (evalEnvMap envMap (envTl ρ')) := by
  rcases ρ' with _ | ⟨x, ρ⟩
  exact evalEnvMap_liftEnv1 envMap x ρ

theorem env_eval_fsFst {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)} {rStTy : Ty (atomicSig ℓ Pt)}
    {a : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u)
    (ρ' : Env (.prod (mapTy (fSortCKA ℓ Pt) a) rStTy :: Δ)) :
    evalEnvMap (Γ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) (liftEnvFst envMap) ρ' =
      .cons (envHd ρ').1 (evalEnvMap envMap (envTl ρ')) := by
  rcases ρ' with _ | ⟨⟨x, r⟩, ρ⟩
  exact evalEnvMap_liftEnvFst envMap (x, r) ρ

theorem auxVar_fs1 {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)}
    {a : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u)
    (ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ)) :
    (evalEnvMap (liftEnv1 envMap) ρ').get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) =
      (evalEnvMap envMap (envTl ρ')).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) := by
  rcases ρ' with _ | ⟨x, ρ⟩
  rw [evalEnvMap_liftEnv1]; rfl

theorem auxVar_fsFst {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)} {rStTy : Ty (atomicSig ℓ Pt)}
    {a : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u)
    (ρ' : Env (.prod (mapTy (fSortCKA ℓ Pt) a) rStTy :: Δ)) :
    (evalEnvMap (liftEnvFst envMap) ρ').get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) =
      (evalEnvMap envMap (envTl ρ')).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) := by
  rcases ρ' with _ | ⟨⟨x, r⟩, ρ⟩
  rw [evalEnvMap_liftEnvFst]; rfl

theorem get_auxVar_cons {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (a : Ty S₁) (Γ : List (Ty S₁)) (ρ : Env (mapCtx f auxT (a :: Γ))) :
    ρ.get (auxVar f auxT (a :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by
  cases ρ; rfl

theorem hw_fsFst {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)}
    (a : Ty (prngSigAt ℓ Pt)) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u}
    (hw : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) u),
      isWireOnly (liftEnvFst (rStTy := routerStTy ℓ Pt) envMap v) = true :=
  isWireOnly_liftEnvFst hw

private theorem exprOps_false_of_noOpExpr {S : Sig} {O : Ops S} : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      noOpExpr e = true → ExprOps (fun _ => False) e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _
  | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ _, h => nomatch h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      exprOps_false_of_noOpExpr a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .letE a b, h | _, _, .cons a b, h
  | _, _, .take a b, h | _, _, .appendL _ a b, h | _, _, .findB _ a b, h
  | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h | _, _, .tget a b, h => by
      simp only [noOpExpr, Bool.and_eq_true] at h
      exact ⟨exprOps_false_of_noOpExpr a h.1, exprOps_false_of_noOpExpr b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [noOpExpr, Bool.and_eq_true] at h
      exact ⟨exprOps_false_of_noOpExpr a h.1.1, exprOps_false_of_noOpExpr b h.1.2, exprOps_false_of_noOpExpr c h.2⟩

@[expose] def isAutoFits0 {S : Sig} {O : Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => isAutoFits0 a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      isAutoFits0 a && isAutoFits0 b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      isAutoFits0 c && isAutoFits0 a && isAutoFits0 b
  | _, _, _ => false

theorem noOpExpr_of_isAutoFits0 {S : Sig} {O : Ops S} : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      isAutoFits0 e = true → noOpExpr e = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => noOpExpr_of_isAutoFits0 a h
  | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .take a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [isAutoFits0, noOpExpr, Bool.and_eq_true] at h ⊢
      exact ⟨noOpExpr_of_isAutoFits0 a h.1, noOpExpr_of_isAutoFits0 b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h => by
      simp only [isAutoFits0, noOpExpr, Bool.and_eq_true] at h ⊢
      exact ⟨⟨noOpExpr_of_isAutoFits0 c h.1.1, noOpExpr_of_isAutoFits0 a h.1.2⟩, noOpExpr_of_isAutoFits0 b h.2⟩
  | _, _, .nat _, h | _, _, .add _ _, h | _, _, .mulK _ _, h | _, _, .divK _ _, h
  | _, _, .modK _ _, h | _, _, .op _ _, h | _, _, .cons _ _, h | _, _, .appendL _ _ _, h
  | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h | _, _, .mapB _ _ _, h
  | _, _, .foldrB _ _ _ _, h => nomatch h

theorem isAutoFits0_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      isAutoFits0 e = true → isAutoFits0 (compilePureAuxExpr M e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      isAutoFits0_compilePureAuxExpr M a h
  | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .take a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [isAutoFits0, compilePureAuxExpr, Bool.and_eq_true] at h ⊢
      exact ⟨isAutoFits0_compilePureAuxExpr M a h.1, isAutoFits0_compilePureAuxExpr M b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h => by
      simp only [isAutoFits0, compilePureAuxExpr, Bool.and_eq_true] at h ⊢
      exact ⟨⟨isAutoFits0_compilePureAuxExpr M c h.1.1, isAutoFits0_compilePureAuxExpr M a h.1.2⟩,
        isAutoFits0_compilePureAuxExpr M b h.2⟩
  | _, _, .nat _, h | _, _, .add _ _, h | _, _, .mulK _ _, h | _, _, .divK _ _, h
  | _, _, .modK _ _, h | _, _, .op _ _, h | _, _, .cons _ _, h | _, _, .appendL _ _ _, h
  | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h | _, _, .mapB _ _ _, h
  | _, _, .foldrB _ _ _ _, h => nomatch h

theorem exprFitsW_of_isAutoFits0 {S : Sig} {O : Ops S} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      isAutoFits0 e = true → ∀ (ρ : Env Γ), exprFitsW w enc e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .not a, h, ρ | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ
  | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ | _, _, .some a, h, ρ
  | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      exprFitsW_of_isAutoFits0 w enc a h ρ
  | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .take a b, h, ρ
  | _, _, .tget a b, h, ρ => by
      simp only [isAutoFits0, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_isAutoFits0 w enc a h.1 ρ, exprFitsW_of_isAutoFits0 w enc b h.2 ρ⟩
  | _, _, .letE a b, h, ρ => by
      simp only [isAutoFits0, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_isAutoFits0 w enc a h.1 ρ, exprFitsW_of_isAutoFits0 w enc b h.2 (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, h, ρ => by
      simp only [isAutoFits0, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_isAutoFits0 w enc c h.1.1 ρ, ?_⟩
      cases c.eval ρ
      · exact exprFitsW_of_isAutoFits0 w enc b h.2 ρ
      · exact exprFitsW_of_isAutoFits0 w enc a h.1.2 ρ
  | _, _, .caseOpt c a b, h, ρ => by
      simp only [isAutoFits0, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_isAutoFits0 w enc c h.1.1 ρ, ?_⟩
      cases c.eval ρ with
      | none => exact exprFitsW_of_isAutoFits0 w enc a h.1.2 ρ
      | some x => exact exprFitsW_of_isAutoFits0 w enc b h.2 (.cons x ρ)
  | _, _, .caseSum c a b, h, ρ => by
      simp only [isAutoFits0, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_isAutoFits0 w enc c h.1.1 ρ, ?_⟩
      cases c.eval ρ with
      | inl x => exact exprFitsW_of_isAutoFits0 w enc a h.1.2 (.cons x ρ)
      | inr y => exact exprFitsW_of_isAutoFits0 w enc b h.2 (.cons y ρ)
  | _, _, .tset c a b, h, ρ => by
      simp only [isAutoFits0, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_isAutoFits0 w enc c h.1.1 ρ, exprFitsW_of_isAutoFits0 w enc a h.1.2 ρ,
        exprFitsW_of_isAutoFits0 w enc b h.2 ρ⟩
  | _, _, .nat _, h, _ | _, _, .add _ _, h, _ | _, _, .mulK _ _, h, _ | _, _, .divK _ _, h, _
  | _, _, .modK _ _, h, _ | _, _, .op _ _, h, _ | _, _, .cons _ _, h, _
  | _, _, .appendL _ _ _, h, _ | _, _, .findB _ _ _, h, _ | _, _, .anyB _ _ _, h, _
  | _, _, .mapB _ _ _, h, _ | _, _, .foldrB _ _ _ _, h, _ => nomatch h

@[expose] def isAutoFitsZero {S : Sig} {O : Ops S} :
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

theorem noOpExpr_of_isAutoFitsZero {S : Sig} {O : Ops S} : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      isAutoFitsZero e = true → noOpExpr e = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => noOpExpr_of_isAutoFitsZero a h
  | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .take a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [isAutoFitsZero, noOpExpr, Bool.and_eq_true] at h ⊢
      exact ⟨noOpExpr_of_isAutoFitsZero a h.1, noOpExpr_of_isAutoFitsZero b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h => by
      simp only [isAutoFitsZero, noOpExpr, Bool.and_eq_true] at h ⊢
      exact ⟨⟨noOpExpr_of_isAutoFitsZero c h.1.1, noOpExpr_of_isAutoFitsZero a h.1.2⟩,
        noOpExpr_of_isAutoFitsZero b h.2⟩
  | _, _, .add _ _, h | _, _, .mulK _ _, h | _, _, .divK _ _, h
  | _, _, .modK _ _, h | _, _, .op _ _, h | _, _, .cons _ _, h | _, _, .appendL _ _ _, h
  | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h | _, _, .mapB _ _ _, h
  | _, _, .foldrB _ _ _ _, h => nomatch h

theorem isAutoFitsZero_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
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

theorem exprFitsW_of_isAutoFitsZero {S : Sig} {O : Ops S}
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
    compilePureAuxExpr M (.inl (u := b) x) = .inl (u := mapTy M.fSort b) (compilePureAuxExpr M x) :=
  rfl

theorem cpa_inr {a b : Ty S₁} (x : Expr O₁ Γ b) :
    compilePureAuxExpr M (.inr (t := a) x) = .inr (t := mapTy M.fSort a) (compilePureAuxExpr M x) :=
  rfl

theorem cpa_some {a : Ty S₁} (x : Expr O₁ Γ a) :
    compilePureAuxExpr M (.some x) = .some (compilePureAuxExpr M x) := rfl

theorem cpa_caseOpt {a b : Ty S₁} (e : Expr O₁ Γ (.opt a)) (n : Expr O₁ Γ b) (s : Expr O₁ (a :: Γ) b) :
    compilePureAuxExpr M (.caseOpt e n s) =
      .caseOpt (compilePureAuxExpr M e) (compilePureAuxExpr M n) (compilePureAuxExpr M s) := rfl

theorem cpa_ite {a : Ty S₁} (c : Expr O₁ Γ .bool) (x y : Expr O₁ Γ a) : compilePureAuxExpr M (.ite c x y) =
      .ite (compilePureAuxExpr M c) (compilePureAuxExpr M x) (compilePureAuxExpr M y) := rfl

theorem cpa_letE {a b : Ty S₁} (x : Expr O₁ Γ a) (y : Expr O₁ (a :: Γ) b) : compilePureAuxExpr M (.letE x y) =
      .letE (compilePureAuxExpr M x) (compilePureAuxExpr M y) := rfl

theorem cpa_tset {a : Ty S₁} (c : Expr O₁ Γ (.tbl a)) (k : Expr O₁ Γ .nat) (v : Expr O₁ Γ a) :
    compilePureAuxExpr M (.tset c k v) =
      .tset (compilePureAuxExpr M c) (compilePureAuxExpr M k) (compilePureAuxExpr M v) := rfl

end CpaLemmas

section HelpersBody

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "SSOK" => SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
local notation "SOKans" => SessOK w (aEnc ℓ Pt) Ans Wd
local notation "SOKw" => SessOK w (aEnc ℓ Pt)

local notation "rQMacro" => routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
local notation "sSig" => atomicSig ℓ Pt

abbrev ckaOpE {B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (o : CKAOp) (a : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o)) :
    Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).cod o) :=
  Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) o a

theorem pureAuto0 {B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {P' : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    {Q' : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' t) (hAuto : isAutoFits0 e = true)
    (hPost : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q' ρ ((compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) e).eval ρ)) :
    SOKans P'
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) e))
      Q' 0 :=
  pureAux_of_noOps (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd)
    (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (P := P') (Q := Q')
    (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) e
    (exprOps_false_of_noOpExpr e (noOpExpr_of_isAutoFits0 e hAuto))
    (fun ρ _ _ => exprFitsW_of_isAutoFits0 w (aEnc ℓ Pt) _ (isAutoFits0_compilePureAuxExpr _ e hAuto) ρ) hPost

theorem pureAutoZero {B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {P' : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    {Q' : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    (h0Fit : Fits w 0) (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' t)
    (hAuto : isAutoFitsZero e = true) (hPost : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q' ρ ((compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) e).eval ρ)) :
    SOKans P'
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) e))
      Q' 0 :=
  pureAux_of_noOps (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd)
    (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (P := P') (Q := Q')
    (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) e
    (exprOps_false_of_noOpExpr e (noOpExpr_of_isAutoFitsZero e hAuto))
    (fun ρ _ _ => exprFitsW_of_isAutoFitsZero h0Fit (aEnc ℓ Pt) _ (isAutoFitsZero_compilePureAuxExpr _ e hAuto) ρ)
    hPost

theorem fsOp {B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (o : (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).Op)
    {a : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
      ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o)}
    {P' : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    {Qa : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') →
      (mapTy (fSortCKA ℓ Pt) ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o)).denote → Prop}
    {Pop : Env [mapTy (fSortCKA ℓ Pt) ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o),
      .prod IdKey IdKey] → Prop}
    {Qop : Env [mapTy (fSortCKA ℓ Pt) ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o),
      .prod IdKey IdKey] →
      (mapTy (fSortCKA ℓ Pt) ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).cod o)).denote → Prop}
    {Ba Bop : ℕ} (ha : SOKans P' (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) a)) Qa Ba)
    (hpre : ∀ ρ x, P' ρ → Qa ρ x →
      Pop (.cons x (.cons (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')) .nil)))
    (hop : SOKans Pop (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0).opMacro o)) Qop Bop) :
    SOKans P'
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) (.op o a)))
      (fun ρ y => ∃ x, Qa ρ x ∧
        Qop (.cons x (.cons (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')) .nil)) y)
      (Ba + Bop) :=
  pureAux_op (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd)
    (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt)
    (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) o ha hpre hop

abbrev fsLiftEnv (a : Ty (prngSigAt ℓ Pt))
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty (sSig))}
    (envMap' : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' u) :
    ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ')) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (.prod (mapTy (fSortCKA ℓ Pt) a) (routerStTy ℓ Pt) :: Δ') u :=
  liftEnvFst (a := mapTy (fSortCKA ℓ Pt) a) (rStTy := routerStTy ℓ Pt) envMap'

theorem bind_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty (sSig))}
    (envMap' : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' u)
    (a : Ty (prngSigAt ℓ Pt)) {b : Ty (prngSigAt ℓ Pt)}
    {rExpr' : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' (routerStTy ℓ Pt)} {P' : Env Δ' → Prop}
    (Qa : Env Δ' → (Ty.prod (mapTy (fSortCKA ℓ Pt) a) (routerStTy ℓ Pt)).denote → Prop)
    {Qb : Env Δ' → (Ty.prod (mapTy (fSortCKA ℓ Pt) b) (routerStTy ℓ Pt)).denote → Prop} {Bc Bk : ℕ}
    {c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))) Γ' a}
    {k : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))) (a :: Γ') b}
    (hc : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap' rExpr' P' c Qa Bc)
    (hk : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      (Γ := a :: Γ')
      (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) a) (rStTy := routerStTy ℓ Pt) envMap')
      (.snd (.var .zero))
      (fun ρ1 : Env (.prod (mapTy (fSortCKA ℓ Pt) a) (routerStTy ℓ Pt) :: Δ') =>
        P' (envTl ρ1) ∧ Qa (envTl ρ1) (envHd ρ1))
      k (fun ρ1 y => Qb (envTl ρ1) y) Bk) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap' rExpr' P' (.bind c k) Qb (Bc + Bk) :=
  SubstSrcOK.bind Qa hc hk

theorem sampleBv256_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ} (hw64 : 64 ≤ w)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6) (a0 : Ty (prngSigAt ℓ Pt))
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty (sSig))}
    (envMap' : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ' u)
    {P' : Env (.prod (mapTy (fSortCKA ℓ Pt) a0) (routerStTy ℓ Pt) :: Δ') → Prop}
    (s : CKASamp) (hs : s = .kr ∨ s = .kc ∨ s = .ccoins ∨ s = .k)
    (hTy : mapTy (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).fSort
      ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))).smp.sTy s) =
      BV256) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e)
      (rQMacro stage la sIdx qR)
      (Γ := a0 :: Γ')
      (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) a0) (rStTy := routerStTy ℓ Pt) envMap')
      (.snd (.var .zero)) P'
      (.sample s .unit)
      (fun ρ1 kv => kv.2 = (envHd ρ1).2) 6 := by
  exact (SubstSrcOK.sample_bv256_fsMulti (w := w) (idOf := idOf) (Ans := Ans) (Wd := Wd)
    stage la sIdx qep' qR B0 (Γ := a0 :: Γ')
    (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) a0) (rStTy := routerStTy ℓ Pt) envMap')
    (.snd (.var .zero)) rfl (fun ρ1 _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ rfl ρ1) s hs
    (fun _ _ _ => ⟨hWs, fun y _ => valFitsW_bv256 hw64 y⟩) (fun ρ1 kv => kv.2 = (envHd ρ1).2)
    (fun ρ1 _ _ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rfl) hTy).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl

/-- `SubstSrcOK` for `lookupMultiFC L hE ikE`: accepts any `SessOK` expressions `hE` (`Bh`) and
`ikE` (`Bi`), preserving `FsShiftedStepInv` with `tblCap → tblCap + 1` in
`(Bh + Bi) + (L * 3250000 + 6)` work. -/
theorem lookupMultiFC_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L : ℕ} {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hw64 : 64 ≤ w) (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6) (hLFit : Fits w L)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {tblCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i)) {P : Env Δ → Prop}
    {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop} {Bh Bi : ℕ}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hP₀ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P₀ (evalEnvMap envMap ρ)) (hh : SOKans P₀
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) hE))
      (fun _ (h0 : (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)).denote) =>
        FsShiftedPrefix tblCap (h0.1, h0.2.1, h0.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1) Bh)
    (hik : SOKans P₀ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) ikE))
      (fun _ _ => True) Bi)
    (hRInv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv u (rExpr.eval ρ)) : SSOK
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (lookupMultiFC L hE ikE)
      (fun _ yr => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u yr.1.2 yr.2)
      ((Bh + Bi) + (L * 3250000 + 6)) := by
  have hCore : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (lookupMultiFC L hE ikE)
      (fun _ yr =>
        FsShiftedPrefix (tblCap + 1) (yr.1.2.1, yr.1.2.2.1, yr.1.2.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt yr.1.2.2.2.2.1 ∧
        RInv u yr.2)
      ((Bh + Bi) + ((0 + 0 + L * 3250000) + max (6 + 0) 0)) := by
    dsimp only [lookupMultiFC]
    refine bind_fs envMap (.prod (mHsTyAt ℓ Pt) (.base CKASort.i))
      (fun _ tup =>
        FsShiftedPrefix tblCap (tup.1.1.1, tup.1.1.2.1, tup.1.1.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt tup.1.1.2.2.2.1 ∧
        RInv u tup.2)
      (SubstSrcOK.ret_fsPure hwEnv hrWire (liftReE_pair hh hik) hP₀
        (fun ρ _ hp hρ ⟨hh0, _⟩ => ⟨hh0.1, hh0.2, hRInv ρ hp hρ⟩))
      ?_
    have henv1 := hw_fsFst (.prod (mHsTyAt ℓ Pt) (.base CKASort.i)) hwEnv
    refine SubstSrcOK.caseOpt_fsPure henv1
      (P₀ := fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (.prod (mHsTyAt ℓ Pt) (.base CKASort.i) :: Γ)) = (idOf .A, idOf .B))
      (Qe₀ := fun _ _ => True)
      (tableLookupE_sessOK hOps hLFit (fsMultiHsTable (.fst .v0)) (.snd .v0) (fun _ h => h)
        (pureAuto0 (fsMultiHsTable (.fst .v0)) rfl (fun _ _ _ => trivial))
        (pureAuto0 (.snd .v0) rfl (fun _ _ _ => trivial)))
      (fun ρ1 hp1 _ => (auxVar_fsFst _ _).trans (hAux _ hp1.1))
      ?_ ?_
    · refine bind_fs (fsLiftEnv (.prod (mHsTyAt ℓ Pt) (.base CKASort.i)) envMap) (.base CKASort.k)
        (fun ρ1 kv => kv.2 = (envHd ρ1).2)
        (sampleBv256_fs hw64 hWs (.prod (mHsTyAt ℓ Pt) (.base CKASort.i)) envMap
          .k (Or.inr (Or.inr (Or.inr rfl))) rfl)
        (ret_noOp_fs (isWireOnly_liftEnvFst henv1) rfl _ rfl
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨⟨kNew, r1⟩, _ | ⟨⟨⟨h0, ik0⟩, r0⟩, ρ⟩⟩
            have hLen : h0.2.1.length + 1 ≤ tblCap + 1 := Nat.succ_le_succ hp2.1.1.2.1
            dsimp only [fsMultiHsSetTable, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
              fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin,
              compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, exprFitsW, Expr.eval, Env.get]
            exact ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial⟩, trivial,
                  by
                    erw [env_eval_fsFst, env_eval_fsFst]
                    dsimp only [envHd_cons, envTl_cons, Env.get]
                    exact fits_mono hLen hTbl1Fit⟩,
                trivial, trivial, trivial⟩⟩)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨⟨kNew, r1⟩, _ | ⟨⟨⟨h0, ik0⟩, r0⟩, ρ⟩⟩
            obtain ⟨⟨⟨_, hPre0, hBk0, hR0⟩, _⟩, hr1Eq⟩ := hp2
            change FsShiftedPrefix tblCap (h0.1, h0.2.1, h0.2.2.1) at hPre0
            change FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1 at hBk0
            change RInv u r0 at hR0
            change r1 = r0 at hr1Eq
            erw [env_eval_fsFst, env_eval_fsFst]
            dsimp only [fsMultiPureAuxBundle, envHd_cons, envTl_cons, fsMultiHsSetTable,
              fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions, fsMultiHsBook,
              fsMultiHsLfWin, compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, Expr.eval,
              Env.get, FsShiftedPrefix]
            rw [List.length_cons, hr1Eq]
            exact ⟨Nat.succ_le_succ hPre0, hBk0, hR0⟩))
    · exact ret_noOp_fs (isWireOnly_liftEnv1 henv1) rfl _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨kFound, _ | ⟨⟨⟨h0, ik0⟩, r0⟩, ρ⟩⟩
          obtain ⟨⟨_, hPre0, hBk0, hR0⟩, _⟩ := hp2
          change FsShiftedPrefix tblCap (h0.1, h0.2.1, h0.2.2.1) at hPre0
          change FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1 at hBk0
          change RInv u r0 at hR0
          erw [env_eval_fs1, env_eval_fsFst]
          dsimp only [fsMultiPureAuxBundle, envHd_cons, envTl_cons, compilePureAuxExpr,
            Expr.v0, Expr.v1, mapVarAux, Expr.eval, Env.get]
          exact ⟨hPre0.trans (Nat.le_succ _), hBk0, hR0⟩)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨hP, hB, hR⟩, hv⟩ => ⟨hv.1.2, hP, hB, hR⟩) (lookupFS_work_le Bh Bi L)

/-- `SessOK` for `regSessMultiE L hE ikE`: returns `idx ≤ L` while preserving `table` and `book`
(`(Bh + Bi) + 2 * L * 3250000` work). -/
theorem regSessMultiE_sessOK {B0 L pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM) (hL1Fit : Fits w (L + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {tblCap cntCap : ℕ} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base CKASort.i)) {Bh Bi : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) (hh : SOKans P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) hE))
      (fun _ (h0 : (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)).denote) =>
        FsShiftedPrefix tblCap (h0.1, h0.2.1, h0.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1) Bh)
    (hik : SOKans P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) ikE))
      (fun _ _ => True) Bi) :
    SOKans P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) (regSessMultiE L hE ikE)))
      (fun _ (res : (mapTy (fSortCKA ℓ Pt) (.prod .nat (mHsTyAt ℓ Pt))).denote) =>
        res.1 ≤ L ∧
        FsShiftedPrefix tblCap (res.2.1, res.2.2.1, res.2.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt res.2.2.2.2.1)
      ((Bh + Bi) + 2 * L * 3250000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  let Γ₁ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.prod (mHsTyAt ℓ Pt) (.base CKASort.i) :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧
    (FsShiftedPrefix tblCap ((envHd ρ').1.1, (envHd ρ').1.2.1, (envHd ρ').1.2.2.1) ∧
      FsShiftedBookOK ℓ cntCap Pt (envHd ρ').1.2.2.2.1) ∧ True
  have hAux1 : ∀ ρ', P₁ ρ' → ρ'.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (.prod (mHsTyAt ℓ Pt) (.base CKASort.i) :: Γ)) =
      (idOf .A, idOf .B) := fun ρ' hp' => by
    rw [get_auxVar_cons]; exact hAux _ hp'.1
  have hSes0 : SOKans P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (fsMultiHsSessions (.fst .v0))))
      (fun _ _ => True) 0 :=
    pureAuto0 (fsMultiHsSessions (.fst .v0)) rfl (fun _ _ _ => trivial)
  have hIk0 : SOKans P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.snd .v0)))
      (fun _ _ => True) 0 :=
    pureAuto0 (.snd .v0) rfl (fun _ _ _ => trivial)
  have hMem := sessionsMemE_sessOK hOps hLFit (fsMultiHsSessions (.fst .v0)) (.snd .v0) hAux1 hSes0 hIk0
  have hIdx := sessionsIdxOfE_sessOK hOps hLFit (fsMultiHsSessions (.fst .v0)) (.snd .v0) hAux1 hSes0 hIk0
  have hLen := sessionsLenE_sessOK hLFit (fsMultiHsSessions (.fst .v0)) hSes0
  have hApp := sessionsAppendOneE_sessOK hL1Fit (fsMultiHsSessions (.fst .v0)) (.snd .v0) hSes0 hIk0
  have hH0 : SOKans P₁ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr MP (.fst .v0)))
      (fun _ (h0 : (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)).denote) =>
        FsShiftedPrefix tblCap (h0.1, h0.2.1, h0.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1) 0 :=
    pureAuto0 (.fst .v0) rfl (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨h0, _⟩, _⟩; exact hp'.2.1)
  have hSetSes : SOKans P₁
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
          (fsMultiHsSetSessions (.fst .v0) (sessionsAppendOneE L (fsMultiHsSessions (.fst .v0)) (.snd .v0)))))
      (fun _ (h' : (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)).denote) =>
        FsShiftedPrefix tblCap (h'.1, h'.2.1, h'.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt h'.2.2.2.1) 0 := by
    dsimp only [fsMultiHsSetSessions, fsMultiHsMk, compilePureAuxExpr]
    exact (liftReE_pair (pureAuto0 (Q' := fun _ _ => True) (fsMultiHsCache (.fst .v0)) rfl (fun _ _ _ => trivial))
      (liftReE_pair (pureAuto0 (Q' := fun _ (tb : List (Pt × BitVec 256)) => tb.length ≤ tblCap)
          (fsMultiHsTable (.fst .v0)) rfl
          (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨h0, _⟩, _⟩; exact hp'.2.1.1))
        (liftReE_pair hApp (liftReE_pair (pureAuto0 (Q' := fun _ bk => FsShiftedBookOK ℓ cntCap Pt bk)
              (fsMultiHsBook (.fst .v0)) rfl
              (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨h0, _⟩, _⟩; exact hp'.2.1.2))
            (pureAuto0 (Q' := fun _ _ => True) (fsMultiHsLfWin (.fst .v0)) rfl (fun _ _ _ => trivial)))))).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨_, htb, _, hbk, _⟩ => ⟨htb, hbk⟩)
      (by omega)
  dsimp only [regSessMultiE, compilePureAuxExpr]
  refine (liftReE_letE
    (Qb := fun _ (res : (mapTy (fSortCKA ℓ Pt) (.prod .nat (mHsTyAt ℓ Pt))).denote) =>
      res.1 ≤ L ∧
      FsShiftedPrefix tblCap (res.2.1, res.2.2.1, res.2.2.2.1) ∧
      FsShiftedBookOK ℓ cntCap Pt res.2.2.2.2.1)
    (liftReE_pair hh hik) (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (Bbody := L * 3250000) hMem
      ((liftReE_pair hIdx hH0).conseq (fun _ h => h) (fun _ _ _ ⟨hi, hh0⟩ => ⟨hi, hh0⟩) (by omega))
      ((liftReE_pair hLen hSetSes).conseq (fun _ h => h) (fun _ _ _ ⟨hl, hh1⟩ => ⟨hl, hh1⟩) (by omega)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `SessOK` for `regSessOptMultiE L hE sidE` (`(Bh + Bs) + 4 * L * 3250000` work). -/
theorem regSessOptMultiE_sessOK {B0 L pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM) (hL1Fit : Fits w (L + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {tblCap cntCap : ℕ} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (sidE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base CKASort.i))) {Bh Bs : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) (hh : SOKans P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) hE))
      (fun _ (h0 : (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)).denote) =>
        FsShiftedPrefix tblCap (h0.1, h0.2.1, h0.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1) Bh)
    (hsid : SOKans P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) sidE))
      (fun _ _ => True) Bs) :
    SOKans P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) (regSessOptMultiE L hE sidE)))
      (fun _ (res : (mapTy (fSortCKA ℓ Pt) (.prod (.opt .nat) (mHsTyAt ℓ Pt))).denote) =>
        (∀ sIdx, res.1 = some sIdx → sIdx ≤ L) ∧
        FsShiftedPrefix tblCap (res.2.1, res.2.2.1, res.2.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt res.2.2.2.2.1)
      ((Bh + Bs) + 4 * L * 3250000) := by
  let Γ₁ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.prod (mHsTyAt ℓ Pt) (.opt (.base CKASort.i)) :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧
    (FsShiftedPrefix tblCap ((envHd ρ').1.1, (envHd ρ').1.2.1, (envHd ρ').1.2.2.1) ∧
      FsShiftedBookOK ℓ cntCap Pt (envHd ρ').1.2.2.2.1) ∧ True
  let Γ₂ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
    (.base CKASort.i :: .prod (mHsTyAt ℓ Pt) (.opt (.base CKASort.i)) :: Γ)
  let P₂ : Env Γ₂ → Prop := fun ρ'' => P₁ (envTl ρ'') ∧ True
  have hReg := regSessMultiE_sessOK hOps hL1Fit (P := P₂) (.fst .v1) .v0
    (fun ρ'' hp'' => by rw [get_auxVar_cons, get_auxVar_cons]; exact hAux _ hp''.1.1) (pureAuto0 (.fst .v1) rfl
      (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩; exact hp''.1.2.1))
    (pureAuto0 .v0 rfl (fun _ _ _ => trivial))
  dsimp only [regSessOptMultiE, compilePureAuxExpr]
  refine (liftReE_letE
    (Qb := fun _ (res : (mapTy (fSortCKA ℓ Pt) (.prod (.opt .nat) (mHsTyAt ℓ Pt))).denote) =>
      (∀ sIdx, res.1 = some sIdx → sIdx ≤ L) ∧
      FsShiftedPrefix tblCap (res.2.1, res.2.2.1, res.2.2.2.1) ∧
      FsShiftedBookOK ℓ cntCap Pt res.2.2.2.2.1)
    (liftReE_pair hh hsid) (liftReE_caseOpt (Bbody := 4 * L * 3250000)
      ((liftReE_snd (liftReE_var P₁ .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_pair (liftReE_none P₁) (pureAuto0 (idOf := idOf) (B0 := B0)
          (Q' := fun _ (h0 : (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)).denote) =>
            FsShiftedPrefix tblCap (h0.1, h0.2.1, h0.2.2.1) ∧
            FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1)
          (.fst .v0) rfl
          (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨h0, _⟩, _⟩; exact hp'.2.1))).conseq
        (fun _ h => h.1)
        (fun _ _ _ ⟨hn, hh0⟩ => ⟨(fun _ hs => by rw [hn] at hs; cases hs), hh0⟩)
        (Nat.zero_le (4 * L * 3250000)))
      ((liftReE_pair (liftReE_some (liftReE_fst hReg)) (liftReE_snd hReg)).conseq (fun _ h => h)
        (fun _ _ _ ⟨⟨_, ⟨_, ⟨h1, _⟩, rfl⟩, hEq1⟩, ⟨_, ⟨_, h2⟩, hEq2⟩⟩ =>
          ⟨(fun _ hs => by rw [hEq1] at hs; exact Option.some.inj hs ▸ h1), hEq2 ▸ h2⟩)
        (by omega)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `SubstSrcOK` for `rootFSMultiC L mo hE tE ikE σE`: accepts general `SessOK` expressions on all
four inputs (`(Bh + Bt + Bik + Bσ) + (L * 3250000 + 16000000)` work, `tblCap → tblCap + 1`). -/
theorem rootFSMultiC_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L : ℕ} {mo : Mode}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (hLFit : Fits w L) (htStarFit : Fits w mo.tStar) (htHFit : Fits w mo.tH)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {tblCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ikE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .i))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig)) {P : Env Δ → Prop}
    {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop} {Bh Bt Bik Bσ : ℕ}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hP₀ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P₀ (evalEnvMap envMap ρ)) (hh : SOKans P₀
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) hE))
      (fun _ (h0 : (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)).denote) =>
        FsShiftedPrefix tblCap (h0.1, h0.2.1, h0.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1) Bh)
    (ht : SOKans P₀ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) tE))
      (fun _ _ => True) Bt)
    (hik : SOKans P₀ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) ikE))
      (fun _ _ => True) Bik)
    (hσ : SOKans P₀ (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) σE))
      (fun _ _ => True) Bσ)
    (hRInv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv u (rExpr.eval ρ)) : SSOK
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (rootFSMultiC L mo hE tE ikE σE)
      (fun _ yr => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u yr.1.2 yr.2)
      ((Bh + Bt + Bik + Bσ) + (L * 3250000 + 16000000)) := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  have hArg4 := liftReE_pair hh (liftReE_pair ht (liftReE_pair hik hσ))
  let tupT : Ty (prngSigAt ℓ Pt) := .prod (mHsTyAt ℓ Pt) (.prod .nat (.prod (.base CKASort.i) (.base CKASort.sig)))
  have hCore : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (rootFSMultiC L mo hE tE ikE σE)
      (fun _ yr =>
        FsShiftedPrefix (tblCap + 1) (yr.1.2.1, yr.1.2.2.1, yr.1.2.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt yr.1.2.2.2.2.1 ∧
        RInv u yr.2)
      ((Bh + (Bt + (Bik + Bσ))) + max (2 * 6350000)
          (max (max (3100000 + (6 + 6350000)) (((0 + 0) + (L * 3250000 + 6)) + 6350000))
            (max (3100000 + 2 * 6350000) (2 * 6350000)))) := by
    dsimp only [rootFSMultiC]
    refine bind_fs envMap tupT
      (fun _ tup =>
        FsShiftedPrefix tblCap (tup.1.1.1, tup.1.1.2.1, tup.1.1.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt tup.1.1.2.2.2.1 ∧
        RInv u tup.2)
      (SubstSrcOK.ret_fsPure hwEnv hrWire hArg4 hP₀ (fun ρ _ hp hρ ⟨hh0, _⟩ => ⟨hh0.1, hh0.2, hRInv ρ hp hρ⟩))
      ?_
    have henv1 := hw_fsFst tupT hwEnv
    let Pbase : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupT :: Γ)) → Prop :=
      fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupT :: Γ)) = (idOf .A, idOf .B) ∧
        FsShiftedPrefix tblCap ((envHd ρM).1.1, (envHd ρM).1.2.1, (envHd ρM).1.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt (envHd ρM).1.2.2.2.1
    have hPrngIk : SOKans Pbase (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
            (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp
              (.pair (.snd (.snd (.snd .v0))) (.fst (.snd (.snd .v0)))))))
        (fun _ _ => True) 6350000 :=
      (fsOp CKAOp.prngUp (P' := Pbase) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
        (Qop := fun _ _ => True)
        (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
          (.pair (.snd (.snd (.snd .v0))) (.fst (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial))
        (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
        hOps.prngUp).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    let defRetE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (tupT :: Γ)
        (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) (mHsTyAt ℓ Pt)) :=
      .pair (.pair
          (.fst (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.snd (.snd (.snd .v0))) (.fst (.snd (.snd .v0))))))
          (.pair
            (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.snd (.snd (.snd .v0))) (.fst (.snd (.snd .v0))))))
            .none))
        (.fst .v0)
    have hRetDefault : ∀ {Qcond : Env (.prod (mapTy (fSortCKA ℓ Pt) tupT) (routerStTy ℓ Pt) :: Δ) → Prop},
        (∀ ρ1, Qcond ρ1 → P (envTl ρ1) ∧
          FsShiftedPrefix tblCap ((envHd ρ1).1.1.1, (envHd ρ1).1.1.2.1, (envHd ρ1).1.1.2.2.1) ∧
          FsShiftedBookOK ℓ cntCap Pt (envHd ρ1).1.1.2.2.2.1 ∧
          RInv u (envHd ρ1).2) →
        SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (rQMacro stage la sIdx qR)
          (fsLiftEnv tupT envMap) (.snd (.var .zero)) Qcond
          (.ret defRetE)
          (fun _ yr =>
            FsShiftedPrefix (tblCap + 1) (yr.1.2.1, yr.1.2.2.1, yr.1.2.2.2.1) ∧
            FsShiftedBookOK ℓ cntCap Pt yr.1.2.2.2.2.1 ∧
            RInv u yr.2)
          (2 * 6350000) := fun hQ => by
      have hDefBody : SOKans Pbase (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) defRetE))
          (fun _ (y : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt)
              (.prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i))))
                (mHsTyAt ℓ Pt)))) =>
            True ∧
            FsShiftedPrefix (tblCap + 1) (y.2.1, y.2.2.1, y.2.2.2.1) ∧
            FsShiftedBookOK ℓ cntCap Pt y.2.2.2.2.1)
          (2 * 6350000) := by
        dsimp only [defRetE]
        rw [cpa_pair, cpa_pair, cpa_fst, cpa_pair, cpa_snd]
        exact SessOK.conseq
          (liftReE_pair (liftReE_pair (liftReE_fst hPrngIk) (liftReE_pair (liftReE_snd hPrngIk)
                (pureAuto0 (idOf := idOf) (B0 := B0) (P' := Pbase) (Q' := fun _ _ => True)
                  (.none (t := .base CKASort.i)) rfl (fun _ _ _ => trivial))))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := Pbase)
              (Q' := fun _ (h0 : (mapTy (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt)).denote) =>
                FsShiftedPrefix (tblCap + 1) (h0.1, h0.2.1, h0.2.2.1) ∧
                FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1)
              (.fst .v0) rfl
              (fun ρM hpM _ => by
                rcases ρM with _ | ⟨⟨h0, _⟩, _⟩
                exact ⟨hpM.2.1.trans (Nat.le_succ _), hpM.2.2⟩)))
          (fun _ h => h) (fun _ _ _ ⟨_, hh0⟩ => ⟨trivial, hh0⟩) (by omega)
      exact SubstSrcOK.ret_fsPure henv1 rfl hDefBody
        (fun ρ1 hq1 _ => by
          obtain ⟨hp, hPre0, hBk0, _⟩ := hQ ρ1 hq1
          refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp), ?_⟩
          rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩
          rw [env_eval_fsFst]
          exact ⟨hPre0, hBk0⟩)
        (fun ρ1 _ hq1 _ ⟨_, hh0⟩ => by
          have hr := (hQ ρ1 hq1).2.2.2
          rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
          exact ⟨hh0.1, hh0.2, hr⟩)
    refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨htStarFit, trivial⟩)
      (hRetDefault fun _ hp1 => ⟨hp1.1.1, hp1.1.2.1, hp1.1.2.2.1, hp1.1.2.2.2⟩)
      ?_
    refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, htStarFit⟩) ?_ ?_
    · refine SubstSrcOK.ite_noOp_fs henv1 _ rfl
        (fun _ _ _ => ⟨trivial, trivial, htHFit⟩)
        ?_ ?_
      · refine bind_fs (fsLiftEnv tupT envMap) (.base CKASort.i)
          (fun ρ1 iv => iv.2 = (envHd ρ1).2)
          (SubstSrcOK.sample_pt_fsMulti (idOf := idOf) stage la sIdx qep' qR B0 (Γ := tupT :: Γ)
            (fsLiftEnv tupT envMap)
            (.snd (.var .zero)) rfl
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
            FsShiftedPrefix tblCap
              ((envHd (envTl (envTl ρM))).1.1, (envHd (envTl (envTl ρM))).1.2.1,
                (envHd (envTl (envTl ρM))).1.2.2.1) ∧
            FsShiftedBookOK ℓ cntCap Pt (envHd (envTl (envTl ρM))).1.2.2.2.1
        have hPrngIr3 : SOKans P3 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
              (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
                (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.snd (.snd (.snd .v2))) .v1))))
            (fun _ _ => True) 6350000 :=
          (fsOp CKAOp.prngUp (P' := P3) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
            (Qop := fun _ _ => True)
            (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
              (.pair (.snd (.snd (.snd .v2))) .v1) rfl (fun _ _ _ => trivial))
            (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
            hOps.prngUp).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        exact SubstSrcOK.conseq
          (SubstSrcOK.ret_fsPure henv3 rfl (liftReE_pair (liftReE_pair (liftReE_fst hPrngIr3) (liftReE_pair
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) .v0 rfl (fun _ _ _ => trivial))
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.some .v1) rfl
                    (fun _ _ _ => trivial))))
              (pureAuto0 (idOf := idOf) (B0 := B0)
                (Q' := fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt))) =>
                  FsShiftedPrefix (tblCap + 1) (h0.1, h0.2.1, h0.2.2.1) ∧
                  FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1)
                (.fst .v2) rfl
                (fun ρM hpM _ => by
                  rcases ρM with _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩⟩
                  exact ⟨hpM.2.1.trans (Nat.le_succ _), hpM.2.2⟩)))
            (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨⟨kS, r2⟩, _ | ⟨⟨ir, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩⟩
              have hAux0 := (auxVar_fsFst _ _).trans
                ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1.1.1.1)))
              refine ⟨hAux0, ?_⟩
              erw [env_eval_fsFst, env_eval_fsFst, env_eval_fsFst]
              exact ⟨hp3.1.1.1.1.1.2.1, hp3.1.1.1.1.1.2.2.1⟩)
            (fun ρ3 _ hp3 _ ⟨_, hh0⟩ => by
              rcases ρ3 with _ | ⟨⟨kS, r2⟩, _ | ⟨⟨ir, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩⟩
              have hrEq : r2 = r0 := hp3.2.trans hp3.1.2
              dsimp only [Expr.eval, env_get_zero]
              rw [hrEq]
              exact ⟨hh0.1, hh0.2, hp3.1.1.1.1.1.2.2.2⟩))
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      · let Plk : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tupT :: Γ)) → Prop :=
          fun ρM =>
            FsShiftedPrefix tblCap ((envHd ρM).1.1, (envHd ρM).1.2.1, (envHd ρM).1.2.2.1) ∧
            FsShiftedBookOK ℓ cntCap Pt (envHd ρM).1.2.2.2.1
        refine bind_fs (fsLiftEnv tupT envMap) (.prod (.base CKASort.k) (mHsTyAt ℓ Pt))
          (fun _ kv => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u kv.1.2 kv.2)
          (lookupMultiFC_substSrcOK (P₀ := Plk) hw64 hOps hWs hLFit hTbl1Fit
            (fsLiftEnv tupT envMap) (.snd (.var .zero))
            (.fst .v0) (.fst (.snd (.snd .v0)))
            henv1 rfl
            (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1))
            (fun ρ1 hp1 _ => by
              rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩
              erw [env_eval_fsFst]
              exact ⟨hp1.1.1.1.2.1, hp1.1.1.1.2.2.1⟩)
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := Plk) (.fst .v0) rfl
              (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨h0, _⟩, _⟩; exact hpM))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := Plk) (.fst (.snd (.snd .v0))) rfl (fun _ _ _ => trivial))
            (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, r0⟩, _⟩; exact hp1.1.1.1.2.2.2))
          ?_
        have henv2 := hw_fsFst (.prod (.base CKASort.k) (mHsTyAt ℓ Pt)) henv1
        let P2 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
            (.prod (.base CKASort.k) (mHsTyAt ℓ Pt) :: tupT :: Γ)) → Prop :=
          fun ρM =>
            ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
              (.prod (.base CKASort.k) (mHsTyAt ℓ Pt) :: tupT :: Γ)) = (idOf .A, idOf .B) ∧
            FsShiftedPrefix (tblCap + 1) ((envHd ρM).2.1, (envHd ρM).2.2.1, (envHd ρM).2.2.2.1) ∧
            FsShiftedBookOK ℓ cntCap Pt (envHd ρM).2.2.2.2.1
        have hPrngIk2 : SOKans P2 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
              (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
                (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.snd (.snd (.snd .v1))) (.fst (.snd (.snd .v1)))))))
            (fun _ _ => True) 6350000 :=
          (fsOp CKAOp.prngUp (P' := P2) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
            (Qop := fun _ _ => True)
            (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
              (.pair (.snd (.snd (.snd .v1))) (.fst (.snd (.snd .v1)))) rfl
              (fun _ _ _ => trivial))
            (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
            hOps.prngUp).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        exact SubstSrcOK.conseq
          (SubstSrcOK.ret_fsPure henv2 rfl (liftReE_pair (liftReE_pair (liftReE_fst hPrngIk2) (liftReE_pair
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst .v0) rfl
                    (fun _ _ _ => trivial))
                  (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.some (.fst (.snd (.snd .v1)))) rfl
                    (fun _ _ _ => trivial))))
              (pureAuto0 (idOf := idOf) (B0 := B0)
                (Q' := fun _ (h1 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt))) =>
                  FsShiftedPrefix (tblCap + 1) (h1.1, h1.2.1, h1.2.2.1) ∧
                  FsShiftedBookOK ℓ cntCap Pt h1.2.2.2.1)
                (.snd .v0) rfl
                (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, h1⟩, _⟩; exact hpM.2)))
            (fun ρ2 hp2 _ => by
              rcases ρ2 with _ | ⟨⟨⟨kL, h1⟩, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩
              refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1.1.1)), ?_⟩
              erw [env_eval_fsFst, env_eval_fsFst]
              exact ⟨hp2.2.2.1, hp2.2.2.2.1⟩)
            (fun ρ2 _ hp2 _ ⟨_, hh1⟩ => by
              rcases ρ2 with _ | ⟨⟨⟨kL, h1⟩, r1⟩, _⟩
              exact ⟨hh1.1, hh1.2, hp2.2.2.2.2⟩))
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
    · refine SubstSrcOK.ite_noOp_fs henv1 _ rfl
        (fun _ _ _ => ⟨trivial, trivial, htHFit⟩)
        ?_
        (hRetDefault fun _ hp1 => ⟨hp1.1.1.1.1, hp1.1.1.1.2.1, hp1.1.1.1.2.2.1, hp1.1.1.1.2.2.2⟩)
      refine bind_fs (fsLiftEnv tupT envMap) (.base CKASort.i) (fun ρ1 iv => iv.2 = (envHd ρ1).2)
        (SubstSrcOK.sample_pt_fsMulti (idOf := idOf) stage la sIdx qep' qR B0 (Γ := tupT :: Γ)
          (fsLiftEnv tupT envMap)
          (.snd (.var .zero)) rfl
          (fun ρ1 _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ rfl ρ1)
          (fun _ _ _ => ⟨hWqPt, fun y _ => valFitsW_pt hw64 hPt768 y⟩)
          (fun ρ1 iv => iv.2 = (envHd ρ1).2)
          (fun ρ1 _ _ _ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rfl))
        ?_
      have henv2 := hw_fsFst (.base CKASort.i) henv1
      let P2 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.base CKASort.i :: tupT :: Γ)) → Prop :=
        fun ρM =>
          ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.base CKASort.i :: tupT :: Γ)) = (idOf .A, idOf .B) ∧
          FsShiftedPrefix tblCap ((envHd (envTl ρM)).1.1, (envHd (envTl ρM)).1.2.1, (envHd (envTl ρM)).1.2.2.1) ∧
          FsShiftedBookOK ℓ cntCap Pt (envHd (envTl ρM)).1.2.2.2.1
      have hPrngIr2 : SOKans P2 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
              (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.snd (.snd (.snd .v1))) .v0))))
          (fun _ _ => True) 6350000 :=
        (fsOp CKAOp.prngUp (P' := P2) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (Qop := fun _ _ => True)
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
            (.pair (.snd (.snd (.snd .v1))) .v0) rfl (fun _ _ _ => trivial))
          (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
          hOps.prngUp).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
      exact SubstSrcOK.conseq
        (SubstSrcOK.ret_fsPure henv2 rfl (liftReE_pair (liftReE_pair (liftReE_fst hPrngIr2)
              (liftReE_pair (liftReE_snd hPrngIr2)
                (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2) (Q' := fun _ _ => True)
                  (.none (t := .base CKASort.i)) rfl (fun _ _ _ => trivial))))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2)
              (Q' := fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt))) =>
                FsShiftedPrefix (tblCap + 1) (h0.1, h0.2.1, h0.2.2.1) ∧
                FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1)
              (.fst .v1) rfl
              (fun ρM hpM _ => by
                rcases ρM with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩
                exact ⟨hpM.2.1.trans (Nat.le_succ _), hpM.2.2⟩)))
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨⟨ir, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩
            refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1.1.1)), ?_⟩
            erw [env_eval_fsFst, env_eval_fsFst]
            exact ⟨hp2.1.1.1.1.2.1, hp2.1.1.1.1.2.2.1⟩)
          (fun ρ2 _ hp2 _ ⟨_, hh0⟩ => by
            rcases ρ2 with _ | ⟨⟨ir, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩
            have hrEq : r1 = r0 := hp2.2
            exact ⟨hh0.1, hh0.2, hrEq ▸ hp2.1.1.1.1.2.2.2⟩))
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨hP, hB, hR⟩, hv⟩ => ⟨hv.1.2, hP, hB, hR⟩) (rootFS_work_le Bh Bt Bik Bσ L)

/-- `SubstSrcOK` for `fsMultiStartSendC L mo`: establishes the exact `FsHooksSubstSOK.startSend_ok`
contract (`tblCap → tblCap + 1`, `ss.2 = 0` on `.inl`, `L * 56000000 + 60000000` work). -/
theorem fsMultiStartSendC_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L : ℕ} {mo : Mode}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (hL1Fit : Fits w (L + 1)) (htStarFit : Fits w mo.tStar) (htHFit : Fits w mo.tH)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {tblCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (ccoinsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .ccoins)))
    {P : Env Δ → Prop} (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (_hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hγNo : noOpExpr γE = true) (hσNo : noOpExpr σE = true)
    (hcNo : noOpExpr ccoinsE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP γE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP σE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ccoinsE) ρM ∧
      FsShiftedStepInv ℓ w Pt RInv tblCap cntCap u
        ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ)) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (fsMultiStartSendC L mo hE ctxE pE tE γE σE ccoinsE)
      (fun _ yr => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u yr.1.2 yr.2 ∧
        ∀ γ' T' σ' ss, yr.1.1 = some (γ', T', σ', ss) →
          ∀ x, ss = .inl x → x.2 = 0)
      (L * 100000000 + 60000000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  let tup0T : Ty (prngSigAt ℓ Pt) :=
    .prod (mHsTyAt ℓ Pt)
      (.prod .nat (.prod (.base CKASort.γ) (.prod (.base CKASort.sig) (.opt (.base CKASort.ccoins)))))
  have hCore : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P
      (fsMultiStartSendC L mo hE ctxE pE tE γE σE ccoinsE)
      (fun _ yr =>
        (FsShiftedPrefix (tblCap + 1) (yr.1.2.1, yr.1.2.2.1, yr.1.2.2.2.1) ∧
          FsShiftedBookOK ℓ cntCap Pt yr.1.2.2.2.2.1 ∧
          RInv u yr.2) ∧
        ∀ γ' T' σ' ss, yr.1.1 = some (γ', T', σ', ss) →
          ∀ x, ss = .inl x → x.2 = 0)
      (0 + (max 6 0 + (((0 + 0 + 9500000 + 0) + (L * 3250000 + 16000000)) +
        (3 * 9500000 + 7 * (4 * L * 3250000))))) := by
    dsimp only [fsMultiStartSendC]
    refine bind_fs (idOf := idOf) (B0 := B0) envMap tup0T
      (fun _ tup =>
        FsShiftedStepInv ℓ w Pt RInv tblCap cntCap u tup.1.1 tup.2)
      (ret_noOp_fs hwEnv hrWire (.pair hE (.pair tE (.pair γE (.pair σE ccoinsE))))
        (by simp [noOpExpr, hhNo, htNo, hγNo, hσNo, hcNo])
        (fun ρ hp hρ => by
          obtain ⟨f1, _, _, f4, f5, f6, f7, _⟩ := hPre ρ hp hρ
          exact ⟨f1, f4, f5, f6, f7⟩)
        (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2))
      ?_
    have henv1 := hw_fsFst tup0T hwEnv
    refine bind_fs (idOf := idOf) (B0 := B0) (fsLiftEnv tup0T envMap) (.base CKASort.ccoins)
      (fun ρ1 cv => cv.2 = (envHd ρ1).2)
      (SubstSrcOK.caseOpt_noOp_fs henv1 (.snd (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial)
        (sampleBv256_fs hw64 hWs tup0T envMap .ccoins (Or.inr (Or.inr (Or.inl rfl))) rfl)
        (ret_noOp_fs (isWireOnly_liftEnv1 henv1) rfl .v0 rfl (fun _ _ _ => trivial)
          (fun ρ2 _ _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)))
      ?_
    have henv2 := hw_fsFst (.base CKASort.ccoins) henv1
    let P2 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.base CKASort.ccoins :: tup0T :: Γ)) → Prop :=
      fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (.base CKASort.ccoins :: tup0T :: Γ)) = (idOf .A, idOf .B) ∧
        FsShiftedPrefix tblCap ((envHd (envTl ρM)).1.1, (envHd (envTl ρM)).1.2.1, (envHd (envTl ρM)).1.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt (envHd (envTl ρM)).1.2.2.2.1
    have hCkaSend2 : SOKans P2 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
            (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0))))
        (fun _ _ => True) 9500000 :=
      (fsOp CKAOp.ckaSend (P' := P2) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
        (Qop := fun _ _ => True)
        (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
          (.pair (.fst (.snd (.snd .v1))) .v0) rfl (fun _ _ _ => trivial))
        (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
        hOps.ckaSend).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    let rtOutT : Ty (prngSigAt ℓ Pt) :=
      .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) (mHsTyAt ℓ Pt)
    refine bind_fs (idOf := idOf) (B0 := B0) (fsLiftEnv (.base CKASort.ccoins) (fsLiftEnv tup0T envMap)) rtOutT
      (fun _ rv => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u rv.1.2 rv.2)
      (rootFSMultiC_substSrcOK (P₀ := P2) hw64 hPt hOps hWs hWqPt hLFit htStarFit htHFit hTbl1Fit
        (fsLiftEnv (.base CKASort.ccoins) (fsLiftEnv tup0T envMap)) (.snd (.var .zero))
        (.fst .v1) (.fst (.snd .v1))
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
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2) (.fst (.snd .v1)) rfl (fun _ _ _ => trivial))
        ((liftReE_snd (liftReE_snd hCkaSend2)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P2) (.fst (.snd (.snd (.snd .v1)))) rfl (fun _ _ _ => trivial))
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨⟨coins, r1⟩, _ | ⟨⟨⟨h0, rest⟩, r0⟩, ρ⟩⟩
          have hrEq : r1 = r0 := hp2.2
          dsimp only [Expr.eval, Env.get]
          rw [hrEq]
          exact hp2.1.2.2.2.2))
      ?_
    have henv3 := hw_fsFst rtOutT henv2
    let P3 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (rtOutT :: .base CKASort.ccoins :: tup0T :: Γ)) → Prop :=
      fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (rtOutT :: .base CKASort.ccoins :: tup0T :: Γ)) = (idOf .A, idOf .B) ∧
        FsShiftedPrefix (tblCap + 1) ((envHd ρM).2.1, (envHd ρM).2.2.1, (envHd ρM).2.2.2.1) ∧
        FsShiftedBookOK ℓ cntCap Pt (envHd ρM).2.2.2.2.1
    have hCkaSend3 : SOKans P3 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
            (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v2))) .v1))))
        (fun _ _ => True) 9500000 :=
      (fsOp CKAOp.ckaSend (P' := P3) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
        (Qop := fun _ _ => True)
        (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
          (.pair (.fst (.snd (.snd .v2))) .v1) rfl (fun _ _ _ => trivial))
        (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
        hOps.ckaSend).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    have hReg3 := (regSessOptMultiE_sessOK hOps hL1Fit (P := P3) (.snd .v0) (.snd (.snd (.fst .v0)))
      (fun _ hpM => hpM.1)
      (pureAuto0 (.snd .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, h1⟩, _⟩; exact hpM.2))
      (pureAuto0 (.snd (.snd (.fst .v0))) rfl (fun _ _ _ => trivial))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    have hSsv3 : SOKans P3 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
            (.caseOpt (.fst (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0)))))
              (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitSender (.fst (.snd (.fst .v0)))))
              (.inr .v0))))
        (fun _ (ssv : Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
          ∀ x, ssv = .inl x → x.2 = 0)
        (4 * L * 3250000) := by
      let P3s : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (.nat :: rtOutT :: .base .ccoins :: tup0T :: Γ)) → Prop :=
        fun ρM' => P3 (envTl ρM') ∧ envHd ρM' ≤ L
      rw [cpa_caseOpt, cpa_fst, cpa_inl]
      exact SessOK.conseq
        (liftReE_caseOpt (Bbody := 0) (liftReE_fst hReg3) (Qa := fun _ sIdx => sIdx ≤ L)
          (fun _ sIdx _ ⟨_, ⟨h1, _⟩, hpEq⟩ => h1 sIdx hpEq.symm)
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
        (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
    have hH2 := liftReE_snd hReg3
    have hH3 : SOKans P3 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHsSetCache
              (.snd (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0)))))
              (.tset (fsMultiHsCache (.snd (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0))))))
                (.fst (.snd .v2))
                (.some (.pair
                  (.fst (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v2))) .v1))))
                  (.pair (.fst (.fst .v0)) (.pair (.fst (.snd (.fst .v0)))
                      (.fst (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0)))))))))))))
        (fun _ (h3 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt))) =>
          FsShiftedPrefix (tblCap + 1) (h3.1, h3.2.1, h3.2.2.1) ∧
          FsShiftedBookOK ℓ cntCap Pt h3.2.2.2.1)
        (9500000 + 6 * (4 * L * 3250000)) := by
      dsimp only [fsMultiHsSetCache, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
        fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin]
      simp only [cpa_pair, cpa_tset, cpa_some, cpa_fst, cpa_snd]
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
        (fun _ _ _ ⟨_, hB1, _, hB221, _⟩ => by
          rcases hB1 with ⟨_, ⟨_, ⟨_, ⟨_, htb, _⟩, rfl⟩, rfl⟩, hEq1⟩
          rcases hB221 with ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, hbk⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq2⟩
          exact ⟨hEq1 ▸ htb, hEq2 ▸ hbk⟩)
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
            ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))), ?_⟩
          erw [env_eval_fsFst, env_eval_fsFst, env_eval_fsFst]
          exact ⟨hp3.2.2.1, hp3.2.2.2.1⟩)
        (fun ρ3 _ hp3 _ ⟨⟨_, ⟨_, _, _, hssv⟩, hy1⟩, hh3⟩ => by
          rcases ρ3 with _ | ⟨⟨⟨_, h1⟩, r2⟩, _⟩
          refine ⟨⟨hh3.1, hh3.2, hp3.2.2.2.2⟩, fun γ' T' σ' ss hs => ?_⟩
          rw [hy1] at hs
          injection hs with hpEq
          subst hpEq
          exact hssv))
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨⟨hP, hB, hR⟩, hss⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hss⟩) (startSend_work_le L)

/-- `SubstSrcOK` for `fsMultiStartRecvC L mo false`: establishes the exact
`FsHooksSubstSOK.startRecv_ok` contract (`tblCap → tblCap + 1`, `shiftedRsInitPost` on `.inl`,
`L * 15000000 + 30000000` work). -/
theorem fsMultiStartRecvC_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L : ℕ} {mo : Mode}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hL1Fit : Fits w (L + 1)) (htStarFit : Fits w mo.tStar) {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {tblCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1)) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mHsTyAt ℓ Pt))
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (_hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hγNo : noOpExpr γE = true) (hσNo : noOpExpr σE = true)
    (htnNo : noOpExpr tnE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let MP := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let ρM := evalEnvMap envMap ρ
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP hE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP ctxE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP pE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP γE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP σE) ρM ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP tnE) ρM ∧
      FsShiftedStepInv ℓ w Pt RInv tblCap cntCap u
        ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ)) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (fsMultiStartRecvC L mo false hE ctxE pE tE γE σE tnE)
      (fun _ yr => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u yr.1.2 yr.2 ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) →
          ∀ x, rs = .inl x →
            x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
      (L * 20000000 + 30000000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  let tup0T : Ty (prngSigAt ℓ Pt) :=
    .prod (mHsTyAt ℓ Pt) (.prod .nat (.prod (.base CKASort.γ) (.prod (.base CKASort.sig) (.base CKASort.t))))
  let entT : Ty (prngSigAt ℓ Pt) :=
    fsMultiCacheEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  have hCore : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P
      (fsMultiStartRecvC L mo false hE ctxE pE tE γE σE tnE)
      (fun _ yr =>
        (FsShiftedPrefix (tblCap + 1) (yr.1.2.1, yr.1.2.2.1, yr.1.2.2.2.1) ∧
          FsShiftedBookOK ℓ cntCap Pt yr.1.2.2.2.2.1 ∧
          RInv u yr.2) ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) →
          ∀ x, rs = .inl x →
            x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0)
      (0 + (3250000 + max (max 0 (max (max 0 (((0 + 3200000) + (L * 3250000 + 6)) +
            (3200000 + (3200000 + 6350000) + (3200000 + 2 * L * 3250000) + (3200000 + 2 * L * 3250000))))
          0))
        3200000)) := by
    dsimp only [fsMultiStartRecvC]
    refine bind_fs (idOf := idOf) (B0 := B0) envMap tup0T
      (fun _ tup =>
        FsShiftedStepInv ℓ w Pt RInv tblCap cntCap u tup.1.1 tup.2)
      (ret_noOp_fs hwEnv hrWire (.pair hE (.pair tE (.pair γE (.pair σE tnE))))
        (by simp [noOpExpr, hhNo, htNo, hγNo, hσNo, htnNo])
        (fun ρ hp hρ => by
          obtain ⟨f1, _, _, f4, f5, f6, f7, _⟩ := hPre ρ hp hρ
          exact ⟨f1, f4, f5, f6, f7⟩)
        (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2))
      ?_
    have henv1 := hw_fsFst tup0T hwEnv
    let P1 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) → Prop :=
      fun ρM => ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) = (idOf .A, idOf .B)
    let P1s : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (entT :: tup0T :: Γ)) → Prop :=
      fun ρM' => P1 (envTl ρM') ∧ True
    have hHonest : SOKans P1 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
            (.caseOpt (.tget (fsMultiHsCache (.fst .v0)) (.fst (.snd .v0))) .none
              (.ite (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.eqT (.pair (.fst .v0) (.snd (.snd (.snd (.snd .v1))))))
                (.some (.snd .v0)) .none))))
        (fun _ _ => True) 3250000 := by
      rw [cpa_caseOpt, cpa_ite]
      exact SessOK.conseq
        (liftReE_caseOpt (Bbody := 3250000) (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1) (Q' := fun _ _ => True)
            (.tget (fsMultiHsCache (.fst .v0)) (.fst (.snd .v0))) rfl (fun _ _ _ => trivial))
          (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
          (SessOK.conseq (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1) (Q' := fun _ _ => True)
              .none rfl (fun _ _ _ => trivial))
            (fun _ h => h.1) (fun _ _ _ _ => trivial) (Nat.zero_le 3250000))
          (SessOK.conseq (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (Bbody := 0) (fsOp CKAOp.eqT
                (P' := P1s)
                (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
                (Qop := fun _ _ => True)
                (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
                  (.pair (.fst .v0) (.snd (.snd (.snd (.snd .v1))))) rfl
                  (fun _ _ _ => trivial))
                (fun ρM' _ hpM' _ => by
                  simp only [envHd_cons, envTl_cons]
                  rw [get_auxVar_cons]; exact hpM'.1)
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
    · refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => trivial)
        (SubstSrcOK.of_false _ fun _ hp2 => Bool.noConfusion hp2.2)
        ?_
      refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, trivial, htStarFit⟩) ?_
        (ret_noOp_fs henv1 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ1 hp1 _ => by
            rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, _⟩
            rw [env_eval_fsFst]
            exact ⟨⟨hp1.1.1.1.2.2.1.trans (Nat.le_succ _), hp1.1.1.1.2.2.2.1,
              hp1.1.1.1.2.2.2.2⟩, fun _ _ _ hs => by cases hs⟩))
      refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => trivial)
        (ret_noOp_fs henv1 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ1 hp1 _ => by
            rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, _⟩
            rw [env_eval_fsFst]
            exact ⟨⟨hp1.1.1.1.1.2.2.1.trans (Nat.le_succ _), hp1.1.1.1.1.2.2.2.1,
              hp1.1.1.1.1.2.2.2.2⟩, fun _ _ _ hs => by cases hs⟩))
        ?_
      let P1k : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) → Prop :=
        fun ρM =>
          ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (tup0T :: Γ)) = (idOf .A, idOf .B) ∧
          FsShiftedPrefix tblCap ((envHd ρM).1.1, (envHd ρM).1.2.1, (envHd ρM).1.2.2.1) ∧
          FsShiftedBookOK ℓ cntCap Pt (envHd ρM).1.2.2.2.1
      have hCkaRecv1 : SOKans P1k (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
              (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0))))))))
          (fun _ _ => True) 3200000 :=
        (fsOp CKAOp.ckaReceive (P' := P1k) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (Qop := fun _ _ => True)
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
            (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0))))) rfl
            (fun _ _ _ => trivial))
          (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
          hOps.ckaReceive).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
      refine bind_fs (idOf := idOf) (B0 := B0) (fsLiftEnv tup0T envMap) (.prod (.base CKASort.k) (mHsTyAt ℓ Pt))
        (fun _ kv => FsShiftedStepInv ℓ w Pt RInv (tblCap + 1) cntCap u kv.1.2 kv.2)
        (lookupMultiFC_substSrcOK (P₀ := P1k) hw64 hOps hWs hLFit hTbl1Fit
          (fsLiftEnv tup0T envMap) (.snd (.var .zero))
          (.fst .v0)
          (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
            (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0)))))))
          henv1 rfl
          (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1.1))
          (fun ρ1 hp1 _ => by
            rcases ρ1 with _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩
            refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1.1), ?_⟩
            rw [env_eval_fsFst]
            exact ⟨hp1.1.1.1.1.2.2.1, hp1.1.1.1.1.2.2.2.1⟩)
          (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1k) (.fst .v0) rfl
            (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨h0, _⟩, _⟩; exact hpM.2))
          (by
            rw [cpa_snd]
            exact SessOK.conseq (liftReE_snd hCkaRecv1) (fun _ h => h) (fun _ _ _ _ => trivial)
              le_rfl)
          (fun ρ1 hp1 _ => by
            rcases ρ1 with _ | ⟨⟨_, r0⟩, _⟩
            exact hp1.1.1.1.1.2.2.2.2))
        ?_
      have henv2 := hw_fsFst (.prod (.base CKASort.k) (mHsTyAt ℓ Pt)) henv1
      let P2k : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (.prod (.base CKASort.k) (mHsTyAt ℓ Pt) :: tup0T :: Γ)) → Prop :=
        fun ρM =>
          ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
            (.prod (.base CKASort.k) (mHsTyAt ℓ Pt) :: tup0T :: Γ)) = (idOf .A, idOf .B) ∧
          FsShiftedPrefix (tblCap + 1) ((envHd ρM).2.1, (envHd ρM).2.2.1, (envHd ρM).2.2.2.1) ∧
          FsShiftedBookOK ℓ cntCap Pt (envHd ρM).2.2.2.2.1
      have hCkaRecv2 : SOKans P2k (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
              (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1))))))))
          (fun _ _ => True) 3200000 :=
        (fsOp CKAOp.ckaReceive (P' := P2k) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (Qop := fun _ _ => True)
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
            (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1))))) rfl
            (fun _ _ _ => trivial))
          (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
          hOps.ckaReceive).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
      have hPrngArg2 : SOKans P2k (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
              (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                  (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1))))))))))
          (fun _ _ => True) 3200000 := by
        rw [cpa_pair, cpa_snd]
        exact SessOK.conseq
          (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
              (.fst (.snd (.snd (.snd .v1)))) rfl
              (fun _ _ _ => trivial))
            (liftReE_snd hCkaRecv2))
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
      have hPrngUp2 : SOKans P2k (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
              (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1))))
                  (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                    (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1)))))))))))
          (fun _ _ => True) (3200000 + 6350000) :=
        SessOK.conseq
          (fsOp CKAOp.prngUp (P' := P2k) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
            (Qop := fun _ _ => True)
            hPrngArg2
            (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
            hOps.prngUp)
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
      have hReg2 := regSessMultiE_sessOK hOps hL1Fit (P := P2k) (.snd .v0)
        (.snd (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
          (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1)))))))
        (fun _ hpM => hpM.1)
        (pureAuto0 (.snd .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, h1⟩, _⟩; exact hpM.2))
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
            rcases ρ2 with _ | ⟨⟨⟨_, h1⟩, r1⟩, _ | ⟨⟨⟨h0, _⟩, r0⟩, ρ⟩⟩
            refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1.1.1.1)), ?_⟩
            erw [env_eval_fsFst, env_eval_fsFst]
            exact ⟨hp2.2.2.1, hp2.2.2.2.1⟩)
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
    · let entSubT : Ty (prngSigAt ℓ Pt) :=
        .prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt .nat))
      have henv2 := isWireOnly_liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) entSubT) henv1
      let P2c : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (entSubT :: tup0T :: Γ)) → Prop :=
        fun ρM =>
          ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (entSubT :: tup0T :: Γ)) = (idOf .A, idOf .B) ∧
          FsShiftedPrefix tblCap ((envHd (envTl ρM)).1.1, (envHd (envTl ρM)).1.2.1, (envHd (envTl ρM)).1.2.2.1) ∧
          FsShiftedBookOK ℓ cntCap Pt (envHd (envTl ρM)).1.2.2.2.1
      have hCkaRecvC : SOKans P2c (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
              (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaReceive
                (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1))))))))
          (fun _ _ => True) 3200000 :=
        (fsOp CKAOp.ckaReceive (P' := P2c) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (Qop := fun _ _ => True)
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
            (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1))))) rfl
            (fun _ _ _ => trivial))
          (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
          hOps.ckaReceive).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
      have hRsvC : SOKans P2c (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) (.caseOpt (.snd (.snd .v0))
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
            (pureAuto0 (idOf := idOf) (B0 := B0)
              (Q' := fun _ (h0 : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mHsTyAt ℓ Pt))) =>
                FsShiftedPrefix (tblCap + 1) (h0.1, h0.2.1, h0.2.2.1) ∧
                FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1)
              (.fst .v1) rfl
              (fun ρM hpM _ => by
                rcases ρM with _ | ⟨_, _ | ⟨⟨h0, _⟩, _⟩⟩
                exact ⟨hpM.2.1.trans (Nat.le_succ _), hpM.2.2⟩)))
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
    (fun _ yr _ ⟨⟨⟨hP, hB, hR⟩, hrs⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hrs⟩) (startRecv_work_le L)

private theorem mkPartiesE_fs_sessOK {B0 : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {γAE γBE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base CKASort.γ)}
    {σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base CKASort.sig)}
    {ssBE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base CKASort.ss) .nat)}
    {rsAE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base CKASort.rs) .nat)}
    {BγA BγB Bσ Bss Brs : ℕ} (hγA : SOKans P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) γAE))
      (fun _ _ => True) BγA)
    (hγB : SOKans P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) γBE))
      (fun _ _ => True) BγB)
    (hσ : SOKans P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) σE))
      (fun _ _ => True) Bσ)
    (hssB : SOKans P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) ssBE))
      (fun _ (ssv : Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
        ∀ x, ssv = .inl x → x.2 = 0) Bss)
    (hrsA : SOKans P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) rsAE))
      (fun _ (rsv : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) =>
        ∀ x, rsv = .inl x → x.2.1 = 0 ∧ x.2.2 = []) Brs) :
    SOKans P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) (mkPartiesE γAE γBE σE ssBE rsAE)))
      (fun _ (pAB : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)) ×
          Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt))) =>
        FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.1 ∧
        FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.2)
      (BγA + BγB + Bσ + Bss + Brs) := by
  have h0Fit : Fits w 0 := fits_of_lt64 hw64 (by norm_num)
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  let p5T : Ty (prngSigAt ℓ Pt) :=
    .prod (.base CKASort.γ) (.prod (.base CKASort.γ)
      (.prod (.base CKASort.sig) (.prod (.sum (.base CKASort.ss) .nat) (.sum (.base CKASort.rs) .nat))))
  dsimp only [mkPartiesE]
  nth_rw 1 [cpa_letE]
  nth_rw 1 [cpa_pair]
  nth_rw 1 [cpa_pair]
  nth_rw 1 [cpa_pair]
  nth_rw 1 [cpa_pair]
  refine SessOK.conseq
    (liftReE_letE (Bb := 0)
      (Qb := fun _ (pAB : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)) ×
          Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt))) =>
        FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.1 ∧
        FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.2)
      (liftReE_pair hγA (liftReE_pair hγB (liftReE_pair hσ (liftReE_pair hssB hrsA))))
      ?_)
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact pureAutoZero (idOf := idOf) (B0 := B0) (Γ' := p5T :: Γ) h0Fit _ rfl
    (fun ρ5 hp5 _ => by
      rcases ρ5 with _ | ⟨⟨γA0, γB0, σ0, ssB0, rsA0⟩, _⟩
      obtain ⟨_, _, _, hssB', hrsA'⟩ := hp5.2
      dsimp only [envHd_cons] at hssB' hrsA'
      dsimp only [MP, fsPureBundleAt, fsPureAuxBundle, vpMk, compilePureAuxExpr, Expr.v0,
        mapVarAux, Expr.eval, Env.get]
      refine ⟨⟨le_rfl, (fun _ h => nomatch h), ?_, (fun e he => ?_), ?_⟩,
        ⟨le_rfl, (fun x hx => by injection hx with hEq; exact (hssB' x hEq).le),
          (fun _ _ h => nomatch h), (fun _ _ => rfl), le_rfl⟩⟩
      · intro e rs h
        dsimp only at h
        by_cases he0 : e = 0
        · simp only [he0, ↓reduceIte] at h
          injection h with hEq
          obtain ⟨hri, hsk⟩ := hrsA' rs hEq
          exact ⟨by rw [hri]; norm_num, fun _ hm => by rw [hsk] at hm; nomatch hm⟩
        · simp only [he0, ↓reduceIte] at h
          cases h
      · dsimp only at he ⊢
        simp only [show e ≠ 0 by omega, ↓reduceIte]
      · dsimp only [List.range, List.range.loop, List.map, List.sum, List.foldr]
        simp only [↓reduceIte]
        cases rsA0 with
        | inl r =>
          have hsk := (hrsA' r rfl).2
          change List.length r.2.2 + 0 ≤ 0
          rw [hsk]; exact le_rfl
        | inr _ => exact le_rfl)

private theorem fsPair {B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {t₁ t₂ : Ty (prngSigAt ℓ Pt)}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {a : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t₁}
    {b : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t₂}
    {Qa : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortCKA ℓ Pt) t₁).denote → Prop}
    {Qb : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortCKA ℓ Pt) t₂).denote → Prop}
    {Ba Bb : ℕ} (ha : SOKans P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) a)) Qa Ba)
    (hb : SOKans P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) b)) Qb Bb) :
    SOKans P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) (.pair a b)))
      (fun ρ (y : (mapTy (fSortCKA ℓ Pt) t₁).denote × (mapTy (fSortCKA ℓ Pt) t₂).denote) =>
        Qa ρ y.1 ∧ Qb ρ y.2) (Ba + Bb) :=
  liftReE_pair ha hb

private theorem cGsInitE_fs_sessOK {n q B0 epCap idxCap maxAccCap : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {vAE vBE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mVpTyAt ℓ Pt)}
    {bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool} {BvA BvB Bb : ℕ} (hvA : SOKans P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) vAE))
      (fun _ vp => FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 vp) BvA)
    (hvB : SOKans P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) vBE))
      (fun _ vp => FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 vp) BvB)
    (hb : SOKans P (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) bE))
      (fun _ _ => True) Bb) :
    SOKans P
      (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0)
          (cGsInitE (vpT := mVpTyAt ℓ Pt) vAE vBE bE)))
      (fun _ g => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
        (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) g)
      (BvA + BvB + Bb) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  dsimp only [cGsInitE, cGsMk]
  exact (fsPair (fsPair hvA hvB) (fsPair hb (pureAux_of_noOps (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd)
      (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (P := P)
      (Q := fun _ t =>
        t = (false, (0, 0), (0, 0), none, [], [],
          (fun _ _ => false, fun _ _ => false), (fun _ => 0, fun _ => 0), [], []))
      (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) _
      (by simp [ExprOps])
      (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, h0Fit])
      (fun _ _ _ => by simp [compilePureAuxExpr, Expr.eval])))).conseq
    (fun _ h => h) (fun _ g _ hg => by
      rcases hg with ⟨⟨hA, hB⟩, _, ht⟩
      have hge : g = ((g.1.1, g.1.2), g.2.1, false, (0, 0), (0, 0), none, [], [],
          (fun _ _ => false, fun _ _ => false), (fun _ => 0, fun _ => 0), [], []) :=
        Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ht)
      rw [hge]
      exact gsOK_init g.1.1 g.1.2 g.2.1 hA hB)
    (by omega)

/-- `SubstSrcOK` for `initFSMultiEStateC L mo (.bool false)`: establishes initial `GsOK` (`used = 0`,
`FsVpInv 0 0 0`) and `FsShiftedStepInv` (`tblCap = 1, cntCap = 0, u = 0`) in
`L * 70000000 + 40000000` work. -/
theorem initFSMultiEStateC_substSrcOK
    {n q : ℕ} {stage la : Bool} {sIdx qep' qR B0 L epCap idxCap maxAccCap : ℕ} {mo : Mode}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (hL1Fit : Fits w (L + 1)) (htStarFit : Fits w mo.tStar) (htHFit : Fits w mo.tH)
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =
      (idOf .A, idOf .B))
    (hR0 : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → RInv 0 (rExpr.eval ρ)) : SSOK
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (initFSMultiEStateC L mo (.bool false))
      (fun _ yr =>
        ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)) yr.1 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
          (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) yr.1.1 ∧
        FsShiftedStepInv ℓ w Pt RInv 1 0 0 yr.1.2.1 yr.2)
      (L * 70000000 + 40000000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have h0Fit : Fits w 0 := fits_of_lt64 hw64 (by norm_num)
  have h1Fit : Fits w 1 := fits_of_lt64 hw64 (by norm_num)
  let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
  have hCore : SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (initFSMultiEStateC L mo (.bool false))
      (fun _ yr =>
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
          (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) yr.1.1 ∧
        FsShiftedPrefix 1 (yr.1.2.1.1, yr.1.2.1.2.1, yr.1.2.1.2.2.1) ∧
        FsShiftedBookOK ℓ 0 Pt yr.1.2.1.2.2.2.1 ∧
        RInv 0 yr.2)
      (0 + (6 + (6 + (((0 + 0 + 3100000 + 0) + (L * 3250000 + 16000000)) +
        (2 * (6300000 + 2 * (4 * L * 3250000)) + 4 * L * 3250000))))) := by
    dsimp only [initFSMultiEStateC]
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
      .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i)))) (mHsTyAt ℓ Pt)
    refine bind_fs (idOf := idOf) (B0 := B0)
      (fsLiftEnv (.base CKASort.kc) (fsLiftEnv (.base CKASort.kr) (fsLiftEnv .bool envMap))) rtOutT
      (fun _ rv => FsShiftedStepInv ℓ w Pt RInv 1 0 0 rv.1.2 rv.2)
      (rootFSMultiC_substSrcOK (P₀ := P3) hw64 hPt hOps hWs hWqPt hLFit htStarFit htHFit h1Fit
        (fsLiftEnv (.base CKASort.kc) (fsLiftEnv (.base CKASort.kr) (fsLiftEnv .bool envMap)))
        (.snd (.var .zero))
        fsMultiHsEmptyE (.nat 0) (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.lamI .unit)
        (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.prngInit .v1)
        henv3 rfl
        (fun ρ3 hp3 => (auxVar_fsFst _ _).trans
          ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))))
        (fun ρ3 hp3 _ => (auxVar_fsFst _ _).trans
          ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))))
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P3) fsMultiHsEmptyE rfl
          (fun _ _ _ => ⟨le_rfl, fun _ _ h => by
            dsimp only [fsMultiHsEmptyE, fsMultiHsMk, compilePureAuxExpr, Expr.eval] at h
            cases h⟩))
        (pureAutoZero (idOf := idOf) (B0 := B0) (P' := P3) (Q' := fun _ _ => True)
          h0Fit (.nat 0) rfl (fun _ _ _ => trivial))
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
        (fun ρ3 hp3 hρ3 => by
          rcases ρ3 with _ | ⟨⟨kc, r2⟩, _ | ⟨⟨kr, r1⟩, _ | ⟨⟨b0, r0⟩, ρ⟩⟩⟩
          have hrEq : r2 = rExpr.eval ρ := hp3.2.trans (hp3.1.2.trans hp3.1.1.2)
          dsimp only [Expr.eval, env_get_zero]
          rw [hrEq]
          exact hR0 ρ hp3.1.1.1 hρ3.2.2.2))
      ?_
    have henv4 := hw_fsFst rtOutT henv3
    let P4 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)) → Prop :=
      fun ρM =>
        ρM.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          (rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)) = (idOf .A, idOf .B) ∧
        FsShiftedPrefix 1 ((envHd ρM).2.1, (envHd ρM).2.2.1, (envHd ρM).2.2.2.1) ∧
        FsShiftedBookOK ℓ 0 Pt (envHd ρM).2.2.2.2.1
    have hReg4 := (regSessOptMultiE_sessOK hOps hL1Fit (P := P4) (.snd .v0) (.snd (.snd (.fst .v0)))
      (fun _ hpM => hpM.1)
      (pureAuto0 (.snd .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, h1⟩, _⟩; exact hpM.2))
      (pureAuto0 (.snd (.snd (.fst .v0))) rfl (fun _ _ _ => trivial))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    have hSsv0 : SOKans P4
        (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
            (.caseOpt (.fst (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0)))))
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
    have hRsv0 : SOKans P4
        (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
            (.caseOpt (.fst (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0)))))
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
    let mkPE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)
        (.prod (mVpTyAt ℓ Pt) (mVpTyAt ℓ Pt)) :=
      mkPartiesE (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaInitA .v1)
        (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaInitB .v1)
        (.fst (.fst .v0))
        (.caseOpt (.fst (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0)))))
          (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitSender (.fst (.snd (.fst .v0)))))
          (.inr .v0))
        (.caseOpt (.fst (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0)))))
          (.inl (ckaOpE (idOf := idOf) (B0 := B0) CKAOp.fsInitReceiver (.fst (.snd (.fst .v0)))))
          (.inr .v0))
    have hPAB : SOKans P4 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP mkPE))
        (fun _ (pAB : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt)) ×
            Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mVpTyAt ℓ Pt))) =>
          FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.1 ∧
          FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 pAB.2)
        (6300000 + 2 * (4 * L * 3250000)) :=
      (mkPartiesE_fs_sessOK hw64 ((fsOp CKAOp.ckaInitA (P' := P4)
          (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (Qop := fun _ _ => True)
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) .v1 rfl (fun _ _ _ => trivial))
          (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
          hOps.ckaInitA).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)
        ((fsOp CKAOp.ckaInitB (P' := P4) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
          (Qop := fun _ _ => True)
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) .v1 rfl (fun _ _ _ => trivial))
          (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
          hOps.ckaInitB).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        (pureAuto0 (.fst (.fst .v0)) rfl (fun _ _ _ => trivial))
        hSsv0 hRsv0).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hvA4 : SOKans P4 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (.fst mkPE)))
        (fun _ vp => FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 vp)
        (6300000 + 2 * (4 * L * 3250000)) := by
      rw [cpa_fst]
      exact (liftReE_fst hPAB).conseq (fun _ h => h) (fun _ _ _ ⟨_, ⟨hvA, _⟩, hg⟩ => hg ▸ hvA) le_rfl
    have hvB4 : SOKans P4 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (.snd mkPE)))
        (fun _ vp => FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0 vp)
        (6300000 + 2 * (4 * L * 3250000)) := by
      rw [cpa_snd]
      exact (liftReE_snd hPAB).conseq (fun _ h => h) (fun _ _ _ ⟨_, ⟨_, hvB⟩, hg⟩ => hg ▸ hvB) le_rfl
    have hGsInit : SOKans P4 (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (compilePureAuxExpr MP (cGsInitE (vpT := mVpTyAt ℓ Pt) (.fst mkPE) (.snd mkPE) .v3)))
        (fun _ g => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
          (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) g)
        (2 * (6300000 + 2 * (4 * L * 3250000))) :=
      (cGsInitE_fs_sessOK (n := n) (q := q) (epCap := epCap) (idxCap := idxCap) (maxAccCap := maxAccCap) hvA4 hvB4
        (pureAuto0 (idOf := idOf) (B0 := B0) (Γ' := rtOutT :: .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)
          (P' := P4) (Q' := fun _ _ => True) .v3 rfl (fun _ _ _ => trivial))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hInitRet : SOKans P4
        (liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MP
            (esMk (vpT := mVpTyAt ℓ Pt) (hsT := mHsTyAt ℓ Pt)
              (cGsInitE (vpT := mVpTyAt ℓ Pt) (.fst mkPE) (.snd mkPE) .v3)
              (.snd (regSessOptMultiE L (.snd .v0) (.snd (.snd (.fst .v0))))) (.bool false))))
        (fun _ (es : Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt))) =>
          GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0
            (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0) (FsRecOK ℓ q n Pt) es.1 ∧
          FsShiftedPrefix 1 (es.2.1.1, es.2.1.2.1, es.2.1.2.2.1) ∧
          FsShiftedBookOK ℓ 0 Pt es.2.1.2.2.2.1)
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
    (fun _ yr _ ⟨⟨hGs, hP, hB, hR⟩, hv⟩ => ⟨hv.1, hGs, hv.1.2.1, hP, hB, hR⟩) (initFS_work_le L)

/-- `SubstSrcOK` for `.ret (finishFSMultiE L Δ pol la st)` (`0` dynamic work for both `la = true`
and `la = false`!). -/
theorem finishFSMultiE_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L Δ : ℕ} {pol : Policy}
    (h2Fit : Fits w 2) (hLFit : Fits w L) (hPolStarFit : Fits w pol.tStar)
    (hPolTLFit : ∀ x, pol.tL = some x → Fits w x ∧ Fits w Δ ∧ Fits w (x + Δ))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty (sSig))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δctx (routerStTy ℓ Pt))
    (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mEsTyAt ℓ Pt)) {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u), isWireOnly (envMap v) = true)
    (hrWire : isWireOnly rExpr = true) (hesNo : noOpExpr esE = true) (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0) esE)
        (evalEnvMap envMap ρ)) :
    SSOK (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (rQMacro stage la sIdx qR)
      envMap rExpr P (.ret (finishFSMultiE L Δ pol la esE))
      (fun _ _ => True) 0 := by
  cases la
  · let MP := fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
    exact SubstSrcOK.ret_fsPure hwEnv hrWire
      (authOutE_sessOK (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) MP (vpT := mVpTyAt ℓ Pt) (hsT := mHsTyAt ℓ Pt)
        L Δ pol esE
        (fun ρM => exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP esE) ρM)
        h2Fit hLFit hPolStarFit hPolTLFit
        (exprOps_false_of_noOpExpr esE hesNo)
        (fun _ hpM _ => hpM))
      (fun ρ hp hρ => hFit ρ hp hρ)
      (fun _ _ _ _ _ => trivial)
  · exact ret_noOp_fs hwEnv hrWire _
      (by simp [finishFSMultiE, fsMultiHsLfWin, esH, noOpExpr, hesNo])
      (fun ρ hp hρ => hFit ρ hp hρ)
      (fun _ _ _ => trivial)

end HelpersBody

end ShiftedMultiHelpers

/-! ## §3. Concrete `RouterQueryCert`, `FsOuterRouterBudget`, `FsHooksSubstSOK`, & Shifted Multi-FS Engine -/

section ConcreteRouterCert

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length encode_sum_inl
  encode_sum_inr)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (liftFsExpr)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length
  encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsQC_ch_XQ_le
  fsQC_cr_XQ_le fsQC_cs_XQ_le fsQC_dl_XQ_le fsQC_ij_XQ_le fsQC_tr_XQ_le)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (encode_idKey_length encode_opt_bv_length
  encode_opt_bytes_le optBytesLen sessOpTag_len_grp sessOpTag_len_ptEnc sessOpTag_len_sym_nonHmac
  signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (encode_nat_length_le_of_lt_pow
  encode_option_length_le encode_opt_lct_length_eq encode_salt32_length)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget RouterHooks
  hybRecShp lpubShp maxWNat ofCaps slotAdShp wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (RouterBoundedInv RouterIn RouterOut
  aeadKDecExpr_joint_sessOK aeadKDecParseBudget aeadKDecSomeWork aeadRDecOfKdBudget aeadREncBudget
  anyInTransitAsymBudget baseSampBounds_sessDynKit chainFromBudget decIdxSlotOfKdBudget
  encIdxRealBudget encIdxSlotBudget eqPlainBudget findInTransitAsymBudget genStepKcBudget
  genUpToBudget lPubZeroBudget prgGenOpBudget realDlStepOfKdBudget realIjStepOfKdBudget
  realTrStepBudget receiveRealOfKdBudget receiveSlotOfKdBudget routerHooks_sound_of_sessWireAnsA_le
  routerQueryCert_conseq routerQueryCert_of_hooks_kd routerQueryLocalBudgetOfKd
  routerQueryMacroBudgetOfKd sampleIdealBudget senderKeyBudget slotDlStepOfKdBudget
  slotIjStepOfKdBudget slotKeyBudget slotOtccaOfKdBudget slotSaltDecOfKdBudget slotSaltEncBudget
  slotTrStepBudget)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  sessPureHooks sessPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (mkSessQueryCodeOfChal_opCap_prim_XQ_le)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (saltSlotShp)
open CryptoVerification.E2E.RAM (fsQ)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec)

private theorem bits_lt256_of_fits {w k : ℕ} (hw192 : w ≤ 192) (hk : Fits w k) :
    ReductionDsl.bits k / 256 = 0 := by
  have hlt : k < 2 ^ 192 := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw192)
  unfold ReductionDsl.bits
  by_cases h0 : k = 0
  · subst h0; decide
  · have hlog : Nat.log 2 k < 192 :=
      (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hlt
    omega

/-- Tight shape-indexed pure-op cost bound on `AtomicPureOp` using `se / 288` (`9 * x.length + 1 ≤ se`)
on variable-length byte slices so `ofCaps capIn` (`sb = capIn`) never inflates `.dl`/`.ij` or
`sampleIdeal` by `288×`, and returning closed constants on fixed-width word/key operators so
`aWorkL` skips `aExprL` argument walks by laziness. -/
def fsPureOpW (ℓ w : ℕ) (Pt : Type) :
    (p : ReductionDsl.AtomicPureOp) → Shp ((atomicPureOps ℓ Pt).dom p) → ℕ
  | .bytesEq m1 m2, s =>
      1377 * ((m1 : ℕ) + (m2 : ℕ)) + 1377 * (min (s.1.2 / 9) (s.2.2 / 9) / w + 1)
  | .pbytesEq m1 m2, s =>
      1377 * ((m1 : ℕ) + (m2 : ℕ)) + 1377 * (min (s.1.2 / 9) (s.2.2 / 9) / w + 1)
  | .bytesAppend8, s =>
      1377 * (2 + 2 * (s.1.2 / 288) + s.2.2 / 288 + 10)
  | .bytesAppend16, s =>
      1377 * (2 + 2 * (s.1.2 / 288) + s.2.2 / 288 + 10)
  | .bytesTake m, s =>
      1377 * ((m : ℕ) + 2 * (s.2.2 / 288) + 10)
  | .bytesDrop m, s =>
      1377 * ((m : ℕ) + 2 * (s.2.2 / 288) + 10)
  | .bytesTakeK m k, s =>
      1377 * ((m : ℕ) + (k : ℕ) + 2 * (s.2 / 288) + 6)
  | .bytesLen m, s =>
      1377 * (((m : ℕ) + 31) / 32 + ReductionDsl.bits m + 2 * (s.2 / 288) + 8)
  | .signalMsgParse, s =>
      1377 * ((ℓ / 32 + 18) + 4 * (s.2 / 288) + 24)
  | .bytesLit m v, _ => 1377 * ((m : ℕ) + 2 * v.length + 6)
  | .pbytesLit m v, _ => 1377 * ((m : ℕ) + 2 * v.length + 6)
  | .u8Lit _, _ | .u32Lit _, _ | .pu32Lit _, _ | .u64Lit _, _
  | .bv128Lit _, _ | .bv256Lit _, _ | .bv512Lit _, _ => 200000
  | .u8Eq, _ | .u8Lt, _ | .u32Eq, _ | .u32Lt, _ | .u32Add, _ | .u32Sub, _
  | .pu32Eq, _ | .u64Eq, _ | .u64Lt, _ | .u64Add, _ | .u64Sub, _
  | .bv128Eq, _ | .bv128Xor, _ | .bv256Eq, _ | .pkEq, _ | .idKeyEq, _ => 200000
  | .u8OfNat, _ | .u32OfNat, _ | .pu32OfNat, _ | .u64OfNat, _
  | .u8ToNat, _ | .u32ToNat, _ | .pu32ToNat, _ | .u64ToNat, _
  | .pu32ToU32, _ | .u32ToPu32, _ | .u64Trunc8, _ | .u32BeBytes, _ | .u64LeBytes, _
  | .bv128ToBytes16, _ | .bv256ToBytes32, _ | .bv256ToPbytes32, _
  | .idKeySerialize, _ | .pkSerialize, _ => 200000
  | .bytesToU64Le, s | .bytesToBv128, s | .bytesToBv256, s | .pbytesToBv256, s
  | .idKeyOfPbytes, s | .pkOfPbytes, s => 1377 * (40 + s.2 / 288)
  | .plainDefault, _ | .plainToBytes, _ | .plainEq, _ => 1377 * (4 * (ℓ / 32) + 16)
  | p, s => 1377 * ((atomicPureOps ℓ Pt).cost p + (sessPureHooks ℓ Pt).opIo p s)

/-- Tight shape-indexed operator cost bound on `atomicFig8Ops` against `fsQC` (`sessOpAnsCap ℓ`). -/
def fsRouterOpW (ℓ w : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) → Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ
  | .inl (.inl p), s => fsPureOpW ℓ w Pt p s
  | .inl (.inr (.inl .ptEncPk)), _ => 3200000
  | .inl (.inr (.inr sm)), s =>
      match sm, s with
      | .aes256CbcEnc, _ => 54812 * ℓ + 50000000
      | .aes256CbcDec, s => 97 * s.2.2.2 + 54036 * ℓ + 50000000
      | .signalMsgEncode, s =>
          97 * (s.2.1.2 + s.2.2.1.2 + s.2.2.2.1.2) + 54036 * ℓ + 50000000
      | .signalMsgVerifyMac, s =>
          97 * (s.1.2 + s.2.1.2) + 3300000
      | .hmacSha256Op m, s =>
          97 * ((BitCodec.encode (SessOp.sym (.hmacSha256Op m))).length + s.2.2) + 3300000
      | _, _ => 3300000
  | .inr _, _ => 3300000

private theorem bytes_io_le_se {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {m : ℕ+}
    {s : ℕ × ℕ} {x : (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) m).denote}
    (hx : Sat (aEnc ℓ Pt) (ReductionDsl.B m) s x) :
    x.length ≤ s.2 / 9 ∧ (x.length + 31) / 32 + 1 ≤ s.2 / 288 + 2 := by
  have he : (aEnc ℓ Pt (.bytes m) x).length ≤ s.2 := hx.2
  rw [aEnc_bytes_length] at he
  omega

private theorem pbytes_len_le_se {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {m : ℕ+}
    {s : ℕ × ℕ} {x : (ReductionDsl.PB (ℓ := ℓ) (Pt := Pt) m).denote}
    (hx : Sat (aEnc ℓ Pt) (ReductionDsl.PB m) s x) :
    x.length ≤ s.2 / 9 ∧ (x.length + 31) / 32 + 1 ≤ s.2 / 288 + 2 := by
  have he : (aEnc ℓ Pt (.pbytes m) x).length ≤ s.2 := hx.2
  rw [aEnc_pbytes_length] at he
  omega

private theorem fsRouterOpW_pure_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Af : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (pos_of_ge64 hw64))}
    (hfin : GsuppFiniteAll _ Af) (p : ReductionDsl.AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom p))
    (x : ((atomicPureOps ℓ Pt).dom p).denote) (hx : Sat (aEnc ℓ Pt) _ s x) (hfx : ValFitsW w (aEnc ℓ Pt) _ x) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin
      (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 hw64) n q)).W.f
      (.inl (.inl (.inl (.inl p)))) x ≤
      fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        ℓ w Pt (.inl (.inl p)) s := by
  have hPt768 : ∀ a : Pt, (BitCodec.encode a).length ≤ 768 := fun a => (hPt a).trans (by omega)
  have hgp := (sessPureHooks_sound ℓ Pt hPt768 p s x hx).2
  change 1377 * (atomicPureOps ℓ Pt).cost p + 1377 * compSz ℓ Pt w p x ≤ fsPureOpW ℓ w Pt p s
  cases p with
  | bytesEq m1 m2 =>
    have h1 := (bytes_io_le_se hx.1).1
    have h2 := (bytes_io_le_se hx.2).1
    have hm : min x.1.length x.2.length / w ≤ min (s.1.2 / 9) (s.2.2 / 9) / w :=
      Nat.div_le_div_right (le_min ((Nat.min_le_left _ _).trans h1) ((Nat.min_le_right _ _).trans h2))
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost, compSz]
    omega
  | pbytesEq m1 m2 =>
    have h1 := (pbytes_len_le_se hx.1).1
    have h2 := (pbytes_len_le_se hx.2).1
    have hm : min x.1.length x.2.length / w ≤ min (s.1.2 / 9) (s.2.2 / 9) / w :=
      Nat.div_le_div_right (le_min ((Nat.min_le_left _ _).trans h1) ((Nat.min_le_right _ _).trans h2))
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost, compSz]
    omega
  | bytesAppend8 =>
    have h1 := (bytes_io_le_se hx.1).1
    have h2 := (bytes_io_le_se hx.2).1
    have hl : (x.1 ++ x.2.take 8).length ≤ x.1.length + 8 := by
      rw [List.length_append]; have := List.length_take_le 8 x.2; omega
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | bytesAppend16 =>
    have h1 := (bytes_io_le_se hx.1).1
    have h2 := (bytes_io_le_se hx.2).1
    have hl : (x.1 ++ x.2.take 16).length ≤ x.1.length + 16 := by
      rw [List.length_append]; have := List.length_take_le 16 x.2; omega
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | bytesTake m =>
    have hb := bits_lt256_of_fits hw192 hfx.1
    have h2 := (bytes_io_le_se hx.2).1
    have ht : (x.2.take x.1).length ≤ x.2.length := by rw [List.length_take]; exact Nat.min_le_right _ _
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | bytesDrop m =>
    have hb := bits_lt256_of_fits hw192 hfx.1
    have h2 := (bytes_io_le_se hx.2).1
    have hd : (x.2.drop x.1).length ≤ x.2.length := by rw [List.length_drop]; omega
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | bytesTakeK m k =>
    have h1 := (bytes_io_le_se hx).1
    have ht : (x.take k).length ≤ x.length := by rw [List.length_take]; exact Nat.min_le_right _ _
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | bytesLen m =>
    have h1 := (bytes_io_le_se hx).1
    have hbits : ReductionDsl.bits x.length / 256 ≤ s.2 / 288 + 1 := by
      unfold ReductionDsl.bits
      by_cases h0 : x.length = 0
      · rw [h0]; simp
      · have hle : Nat.log 2 x.length ≤ x.length := Nat.log_le_self 2 x.length
        omega
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | signalMsgParse =>
    have h1 := (bytes_io_le_se hx).1
    have hio : (atomicPureOps ℓ Pt).ioW .signalMsgParse x ≤ 2 * (x.length / 32) + 24 := by
      have hioEq : (atomicPureOps ℓ Pt).ioW .signalMsgParse x = ((x.length + 31) / 32 + 1) +
            (Ty.opt ReductionDsl.signalParsedT).io ((atomicPureOps ℓ Pt).eval .signalMsgParse x) := rfl
      cases hres : (atomicPureOps ℓ Pt).eval .signalMsgParse x with
      | none =>
        rw [hioEq, hres]
        change ((x.length + 31) / 32 + 1) + 1 ≤ _
        omega
      | some parsed =>
        rcases parsed with ⟨⟨v, rk, cnt, pn⟩, ct, pq, addr?⟩
        have hsum := signalMsgParse_eval_sum_le ℓ Pt x hres
        have haio : (Ty.opt (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)).io addr? ≤
            (optBytesLen addr? + 31) / 32 + 2 := by
          cases addr? with
          | none =>
            have : (Ty.opt (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)).io none = 1 := rfl
            rw [this]; dsimp only [optBytesLen]; omega
          | some a =>
            have : (Ty.opt (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)).io (some a) =
                1 + ((a.length + 31) / 32 + 1) := rfl
            rw [this]; dsimp only [optBytesLen]; omega
        have hout : (Ty.opt (ReductionDsl.signalParsedT (ℓ := ℓ) (Pt := Pt))).io
            (some ((v, rk, cnt, pn), ct, pq, addr?)) =
            1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) +
                (1 + ((pq.length + 31) / 32 + 1) +
                  (Ty.opt (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)).io addr?))) := rfl
        rw [hioEq, hres, hout]
        omega
    have hdiv : x.length / 32 ≤ s.2 / 288 := by
      have : (s.2 / 9) / 32 = s.2 / 288 := Nat.div_div_eq_div_mul s.2 9 32
      exact (Nat.div_le_div_right h1).trans_eq this
    have hcsz : compSz ℓ Pt w .signalMsgParse x = (atomicPureOps ℓ Pt).ioW .signalMsgParse x := rfl
    dsimp only [fsPureOpW, ReductionDsl.AtomicPureOp.cost]
    rw [hcsz]
    omega
  | bytesLit m v =>
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | pbytesLit m v =>
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | u8Lit _ | u32Lit _ | pu32Lit _ | u64Lit _ | bv128Lit _ | bv256Lit _ | bv512Lit _
  | u8Eq | u8Lt | u32Eq | u32Lt | u32Add | u32Sub
  | pu32Eq | u64Eq | u64Lt | u64Add | u64Sub
  | bv128Eq | bv128Xor | bv256Eq | pkEq | idKeyEq
  | pu32ToU32 | u32ToPu32 | u64Trunc8
  | plainDefault | plainEq =>
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | u8ToNat =>
    have hb : ReductionDsl.bits (BitVec.toNat x) / 256 = 0 :=
      bits_lt256_of_fits (w := 64) (by norm_num) (lt_trans (BitVec.isLt x) (by decide))
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | u32ToNat =>
    have hb : ReductionDsl.bits (BitVec.toNat x) / 256 = 0 :=
      bits_lt256_of_fits (w := 64) (by norm_num) (lt_trans (BitVec.isLt x) (by decide))
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | pu32ToNat =>
    have hb : ReductionDsl.bits (UInt32.toNat x) / 256 = 0 :=
      bits_lt256_of_fits (w := 64) (by norm_num) (lt_trans (UInt32.toNat_lt x) (by decide))
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | u64ToNat =>
    have hb : ReductionDsl.bits (BitVec.toNat x) / 256 = 0 :=
      bits_lt256_of_fits (w := 64) (by norm_num) (BitVec.isLt x)
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | u32BeBytes =>
    have hl : (ReductionDsl.AtomicPureOp.eval ℓ Pt .u32BeBytes x).length = 4 := by
      simp [ReductionDsl.AtomicPureOp.eval, CryptoGames.HMAC.toBEBytes]
    have hio : (atomicPureOps ℓ Pt).ioW .u32BeBytes x =
        1 + (((ReductionDsl.AtomicPureOp.eval ℓ Pt .u32BeBytes x).length + 31) / 32 + 1) := rfl
    have hs : compSz ℓ Pt w .u32BeBytes x = (atomicPureOps ℓ Pt).ioW .u32BeBytes x := rfl
    dsimp only [fsPureOpW, ReductionDsl.AtomicPureOp.cost]; rw [hs, hio, hl]; omega
  | u64LeBytes =>
    have hl : (ReductionDsl.AtomicPureOp.eval ℓ Pt .u64LeBytes x).length = 8 := by
      simp [ReductionDsl.AtomicPureOp.eval, ReductionDsl.toLEBytes]
    have hio : (atomicPureOps ℓ Pt).ioW .u64LeBytes x =
        1 + (((ReductionDsl.AtomicPureOp.eval ℓ Pt .u64LeBytes x).length + 31) / 32 + 1) := rfl
    have hs : compSz ℓ Pt w .u64LeBytes x = (atomicPureOps ℓ Pt).ioW .u64LeBytes x := rfl
    dsimp only [fsPureOpW, ReductionDsl.AtomicPureOp.cost]; rw [hs, hio, hl]; omega
  | bv128ToBytes16 =>
    have hl : (ReductionDsl.AtomicPureOp.eval ℓ Pt .bv128ToBytes16 x).length = 16 := by
      simp [ReductionDsl.AtomicPureOp.eval, ReductionDsl.toLEBytes]
    have hio : (atomicPureOps ℓ Pt).ioW .bv128ToBytes16 x =
        1 + (((ReductionDsl.AtomicPureOp.eval ℓ Pt .bv128ToBytes16 x).length + 31) / 32 + 1) := rfl
    have hs : compSz ℓ Pt w .bv128ToBytes16 x = (atomicPureOps ℓ Pt).ioW .bv128ToBytes16 x := rfl
    dsimp only [fsPureOpW, ReductionDsl.AtomicPureOp.cost]; rw [hs, hio, hl]; omega
  | bv256ToBytes32 =>
    have hl : (ReductionDsl.AtomicPureOp.eval ℓ Pt .bv256ToBytes32 x).length = 32 := by
      simp [ReductionDsl.AtomicPureOp.eval, CryptoGames.HMAC.keyToBytes32]
    have hio : (atomicPureOps ℓ Pt).ioW .bv256ToBytes32 x =
        1 + (((ReductionDsl.AtomicPureOp.eval ℓ Pt .bv256ToBytes32 x).length + 31) / 32 + 1) := rfl
    have hs : compSz ℓ Pt w .bv256ToBytes32 x = (atomicPureOps ℓ Pt).ioW .bv256ToBytes32 x := rfl
    dsimp only [fsPureOpW, ReductionDsl.AtomicPureOp.cost]; rw [hs, hio, hl]; omega
  | bv256ToPbytes32 =>
    have hl : (ReductionDsl.AtomicPureOp.eval ℓ Pt .bv256ToPbytes32 x).length = 32 := by
      simp [ReductionDsl.AtomicPureOp.eval, SignalPqxdh.word256ToBytes]
    have hio : (atomicPureOps ℓ Pt).ioW .bv256ToPbytes32 x =
        1 + (((ReductionDsl.AtomicPureOp.eval ℓ Pt .bv256ToPbytes32 x).length + 31) / 32 + 1) := rfl
    have hs : compSz ℓ Pt w .bv256ToPbytes32 x = (atomicPureOps ℓ Pt).ioW .bv256ToPbytes32 x := rfl
    dsimp only [fsPureOpW, ReductionDsl.AtomicPureOp.cost]; rw [hs, hio, hl]; omega
  | idKeySerialize =>
    have hl : (ReductionDsl.AtomicPureOp.eval ℓ Pt .idKeySerialize x).length = 33 := by
      simp [ReductionDsl.AtomicPureOp.eval, IdentityKey.serialize, PublicKey.serialize]
    have hio : (atomicPureOps ℓ Pt).ioW .idKeySerialize x =
        2 + (((ReductionDsl.AtomicPureOp.eval ℓ Pt .idKeySerialize x).length + 31) / 32 + 1) := rfl
    have hs : compSz ℓ Pt w .idKeySerialize x = (atomicPureOps ℓ Pt).ioW .idKeySerialize x := rfl
    dsimp only [fsPureOpW, ReductionDsl.AtomicPureOp.cost]; rw [hs, hio, hl]; omega
  | pkSerialize =>
    have hl : (ReductionDsl.AtomicPureOp.eval ℓ Pt .pkSerialize x).length = 33 := by
      simp [ReductionDsl.AtomicPureOp.eval, PublicKey.serialize]
    have hio : (atomicPureOps ℓ Pt).ioW .pkSerialize x =
        2 + (((ReductionDsl.AtomicPureOp.eval ℓ Pt .pkSerialize x).length + 31) / 32 + 1) := rfl
    have hs : compSz ℓ Pt w .pkSerialize x = (atomicPureOps ℓ Pt).ioW .pkSerialize x := rfl
    dsimp only [fsPureOpW, ReductionDsl.AtomicPureOp.cost]; rw [hs, hio, hl]; omega
  | plainToBytes =>
    have hl : (ReductionDsl.AtomicPureOp.eval ℓ Pt .plainToBytes x).length = ℓ := by
      simp [ReductionDsl.AtomicPureOp.eval]
    have hdiv : (ℓ + 31) / 32 ≤ ℓ / 32 + 1 := by omega
    dsimp only [fsPureOpW, ReductionDsl.AtomicPureOp.cost, compSz, Ops.ioW, atomicPureOps,
      Ty.io, ReductionDsl.AtomicSort.io]
    rw [hl]; omega
  | u8OfNat | u32OfNat | pu32OfNat | u64OfNat =>
    have hb := bits_lt256_of_fits hw192 hfx
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | bytesToU64Le | bytesToBv128 | bytesToBv256 | idKeyOfPbytes | pkOfPbytes =>
    first
      | (have h1 := (bytes_io_le_se hx).2
         dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
           ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega)
      | (have h1 := (pbytes_len_le_se hx).2
         dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
           ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega)
  | pbytesToBv256 =>
    have h1 := (pbytes_len_le_se hx).2
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    omega
  | _ =>
    dsimp only [fsPureOpW, compSz]
    omega

private theorem opt_bytes_sat_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {s : ℕ × ℕ} {o : Option Bytes}
    (ho : Sat (aEnc ℓ Pt) (.opt (ReductionDsl.B 32)) s o) : (BitCodec.encode o).length ≤ s.2 + 2 := by
  cases o with
  | none => exact le_trans (by decide : (BitCodec.encode (none : Option Bytes)).length ≤ 2) (by omega)
  | some bs =>
    have hb : (aEnc ℓ Pt (.bytes 32) bs).length ≤ s.2 := ho.2
    rw [aEnc_bytes_length] at hb
    rw [Computational.Proofs.WordRAM.Session.RedFSAuthPosts.encode_option_some_length,
      Computational.Proofs.WordRAM.Session.RedFSAuthPosts.encode_bytes_length]
    omega

private theorem fsRouterOpW_tbl_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Af : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (pos_of_ge64 hw64))}
    (hfin : GsuppFiniteAll _ Af) (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
    (h : (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT
      decT lam (.inl (.inl o))).isSome = true)
    (s : Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o))
    (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote)
    (hx : Sat (aEnc ℓ Pt) _ s x) (_hfx : ValFitsW w (aEnc ℓ Pt) _ x) : (sessDynKit hw64 hw192 RAMMacros.none hfin
      (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 hw64) n q)).W.q
      (.inl ⟨.inl (.inl o), h⟩) x ≤
      fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt o s := by
  have hw0 := pos_of_ge64 hw64
  have hPt768 : ∀ a : Pt, (BitCodec.encode a).length ≤ 768 := fun a => (hPt a).trans (by omega)
  let hBnd := primQueryBnd_fs_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capNat := fsCapNat) hw0 hw64 hw192 (fsAnsCap ℓ q n)
    hfin hPt768
  let chalQC := Computational.Proofs.WordRAM.Session.Fig8TightCodecs.fsChalQC_tight
    (ℓ := ℓ) (Pt := Pt) w hw0 (fsAnsCap ℓ q n) fsCapNat
  dsimp only [fsQC]
  rcases o with ((p | (pe | sm)) | grp)
  · cases h
  · cases pe
    exact (hBnd.ok_ptEnc x).trans (by
      change hBnd.qPtEnc ≤ _
      dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
      omega)
  · cases sm with
    | deriveMsgKeys =>
      rcases x with ⟨seed, ctr, salt?⟩
      exact (hBnd.ok_derive (seed, ctr, salt?)).trans (by
        change hBnd.qDerive ≤ _
        dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
        omega)
    | aes256CbcEnc =>
      rcases x with ⟨k, iv, m⟩
      exact (hBnd.ok_aesEnc (k, iv, m)).trans (by
        change hBnd.qAesEnc ≤ _
        dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
        omega)
    | aes256CbcDec =>
      rcases x with ⟨k, iv, ct⟩
      have hct : 9 * ct.length + 1 ≤ s.2.2.2 := by have := hx.2.2.2; rwa [aEnc_bytes_length] at this
      exact (hBnd.ok_aesDec k iv ct).trans (by
        change hBnd.qAesDecSlope * ct.length + hBnd.qAesDecBase ≤ _
        dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
        omega)
    | signalMsgEncode =>
      rcases x with ⟨⟨ver, rk, cnt, prev⟩, ct, pq, addr, idA, idB, mk⟩
      have hct : 9 * ct.length + 1 ≤ s.2.1.2 := by have := hx.2.1.2; rwa [aEnc_bytes_length] at this
      have hpq : 9 * pq.length + 1 ≤ s.2.2.1.2 := by have := hx.2.2.1.2; rwa [aEnc_bytes_length] at this
      have had : 9 * OuterDFPrngOps.optBytesLen addr ≤ s.2.2.2.1.2 := by
        cases addr with
        | none => exact Nat.zero_le _
        | some bs =>
          have hb : (aEnc ℓ Pt (.bytes 32) bs).length ≤ s.2.2.2.1.2 := hx.2.2.2.1.2
          rw [aEnc_bytes_length] at hb; dsimp only [OuterDFPrngOps.optBytesLen]; omega
      exact (hBnd.ok_sigEnc (ver, rk, cnt, prev) ct pq addr idA idB mk).trans (by
        change hBnd.qSigEncSlope * (ct.length + pq.length + OuterDFPrngOps.optBytesLen addr) + hBnd.qSigEncBase ≤ _
        dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
        omega)
    | signalMsgVerifyMac =>
      rcases x with ⟨wire, addr, idA, idB, mk⟩
      have hw : 9 * wire.length + 1 ≤ s.1.2 := by have := hx.1.2; rwa [aEnc_bytes_length] at this
      have had : 9 * OuterDFPrngOps.optBytesLen addr ≤ s.2.1.2 := by
        cases addr with
        | none => exact Nat.zero_le _
        | some bs =>
          have hb : (aEnc ℓ Pt (.bytes 32) bs).length ≤ s.2.1.2 := hx.2.1.2
          rw [aEnc_bytes_length] at hb; dsimp only [OuterDFPrngOps.optBytesLen]; omega
      exact (hBnd.ok_mac wire addr idA idB mk).trans (by
        change hBnd.qMacSlope * (wire.length + OuterDFPrngOps.optBytesLen addr) + hBnd.qMacBase ≤ _
        dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
        omega)
    | hmacSha256Op m =>
      rcases x with ⟨ck, bs⟩
      dsimp only [fsSessQueryCode_opCap]
      have hm := mkSessQueryCodeOfChal_opCap_prim_XQ_le (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) chalQC
        (.inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op m))))), rfl⟩)
        (.sym (.hmacSha256Op m)) rfl (ck, bs)
      have hbs : (BitCodec.encode bs).length ≤ s.2.2 := by
        have hb : (aEnc ℓ Pt (.bytes m) bs).length ≤ s.2.2 := hx.2.2
        rw [aEnc_bytes_length] at hb
        rw [Computational.Proofs.WordRAM.Session.RedFSAuthPosts.encode_bytes_length]; omega
      have hlen : (BitCodec.encode ((Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseWireBij
          ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fsaeadHeaderWireBij ℓ Pt)).toQ
          (.inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op m))))), rfl⟩) (ck, bs))).length ≤
          (BitCodec.encode (SessOp.sym (.hmacSha256Op m))).length + s.2.2 + 260 := by
        change (BitCodec.encode (Sum.inl ⟨SessOp.sym (.hmacSha256Op m), (ck, bs)⟩ :
          (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ _
        rw [encode_sum_inl, List.length_cons]
        have hql : (BitCodec.encode (⟨SessOp.sym (.hmacSha256Op m), (ck, bs)⟩ : SessPrimQuery ℓ Pt)).length =
            (BitCodec.encode (SessOp.sym (.hmacSha256Op m))).length +
            ((BitCodec.encode ck).length + (BitCodec.encode bs).length) := by
          show (BitCodec.encode (SessOp.sym (.hmacSha256Op m)) ++ BitCodec.encode (ck, bs)).length = _
          rw [List.length_append, encode_prod_length]
        have hck := encode_bitVec_length ck
        omega
      dsimp only [fsRouterOpW, sessOpAnsCap] at hm ⊢
      exact hm.trans (by omega)
    | sessionKeyPairGen =>
      change BitVec 256 at x
      dsimp only [fsSessQueryCode_opCap]
      have hm := mkSessQueryCodeOfChal_opCap_prim_XQ_le (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) chalQC
        (.inl ⟨.inl (.inl (.inl (.inr (.inr .sessionKeyPairGen)))), rfl⟩)
        (.sym .sessionKeyPairGen) rfl x
      have hlen : (BitCodec.encode ((Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseWireBij
          ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fsaeadHeaderWireBij ℓ Pt)).toQ
          (.inl ⟨.inl (.inl (.inl (.inr (.inr .sessionKeyPairGen)))), rfl⟩) x)).length ≤ 310 := by
        change (BitCodec.encode (Sum.inl ⟨SessOp.sym .sessionKeyPairGen, x⟩ :
          (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 310
        rw [encode_sum_inl, List.length_cons]
        have hql : (BitCodec.encode (⟨SessOp.sym .sessionKeyPairGen, x⟩ : SessPrimQuery ℓ Pt)).length =
            (BitCodec.encode (SessOp.sym .sessionKeyPairGen)).length + (BitCodec.encode x).length :=
          List.length_append
        have ht := sessOpTag_len_sym_nonHmac .sessionKeyPairGen (fun _ hc => by cases hc)
        have hx' := encode_bitVec_length x
        omega
      dsimp only [fsRouterOpW, sessOpAnsCap] at hm ⊢
      exact hm.trans (by omega)
    | sessionRootCreateChain =>
      rcases x with ⟨rk, pk, priv⟩
      dsimp only [fsSessQueryCode_opCap]
      have hm := mkSessQueryCodeOfChal_opCap_prim_XQ_le (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) chalQC
        (.inl ⟨.inl (.inl (.inl (.inr (.inr .sessionRootCreateChain)))), rfl⟩)
        (.sym .sessionRootCreateChain) rfl (rk, pk, priv)
      have hlen : (BitCodec.encode ((Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseWireBij
          ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fsaeadHeaderWireBij ℓ Pt)).toQ
          (.inl ⟨.inl (.inl (.inl (.inr (.inr .sessionRootCreateChain)))), rfl⟩) (rk, pk, priv))).length ≤ 820 := by
        change (BitCodec.encode (Sum.inl ⟨SessOp.sym .sessionRootCreateChain, (rk, pk, priv)⟩ :
          (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 820
        rw [encode_sum_inl, List.length_cons]
        have hql : (BitCodec.encode (⟨SessOp.sym .sessionRootCreateChain, (rk, pk, priv)⟩ :
            SessPrimQuery ℓ Pt)).length =
            (BitCodec.encode (SessOp.sym .sessionRootCreateChain)).length +
            ((BitCodec.encode rk).length + ((BitCodec.encode pk).length + (BitCodec.encode priv).length)) := by
          show (BitCodec.encode (SessOp.sym .sessionRootCreateChain) ++ BitCodec.encode (rk, pk, priv)).length = _
          simp only [List.length_append, encode_prod_length]
        have ht := sessOpTag_len_sym_nonHmac .sessionRootCreateChain (fun _ hc => by cases hc)
        have h1 := encode_bitVec_length rk
        have h2 := encode_publicKey_length pk
        have h3 := encode_bitVec_length priv
        omega
      dsimp only [fsRouterOpW, sessOpAnsCap] at hm ⊢
      exact hm.trans (by omega)
    | chainStep =>
      rcases x with ⟨ck, idx⟩
      dsimp only [fsSessQueryCode_opCap]
      have hm := mkSessQueryCodeOfChal_opCap_prim_XQ_le (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) chalQC
        (.inl ⟨.inl (.inl (.inl (.inr (.inr .chainStep)))), rfl⟩)
        (.sym .chainStep) rfl (ck, idx)
      have hlen : (BitCodec.encode ((Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseWireBij
          ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fsaeadHeaderWireBij ℓ Pt)).toQ
          (.inl ⟨.inl (.inl (.inl (.inr (.inr .chainStep)))), rfl⟩) (ck, idx))).length ≤ 350 := by
        change (BitCodec.encode (Sum.inl ⟨SessOp.sym .chainStep, (ck, idx)⟩ :
          (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 350
        rw [encode_sum_inl, List.length_cons]
        have hql : (BitCodec.encode (⟨SessOp.sym .chainStep, (ck, idx)⟩ : SessPrimQuery ℓ Pt)).length =
            (BitCodec.encode (SessOp.sym .chainStep)).length +
            ((BitCodec.encode ck).length + (BitCodec.encode idx).length) := by
          show (BitCodec.encode (SessOp.sym .chainStep) ++ BitCodec.encode (ck, idx)).length = _
          simp only [List.length_append, encode_prod_length]
        have ht := sessOpTag_len_sym_nonHmac .chainStep (fun _ hc => by cases hc)
        have h1 := encode_bitVec_length ck
        have h2 := encode_bitVec_length idx
        omega
      dsimp only [fsRouterOpW, sessOpAnsCap] at hm ⊢
      exact hm.trans (by omega)
    | aes256EncBlock =>
      rcases x with ⟨k, blk⟩
      dsimp only [fsSessQueryCode_opCap]
      have hm := mkSessQueryCodeOfChal_opCap_prim_XQ_le (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) chalQC
        (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256EncBlock)))), rfl⟩)
        (.sym .aes256EncBlock) rfl (k, blk)
      have hlen : (BitCodec.encode ((Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseWireBij
          ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fsaeadHeaderWireBij ℓ Pt)).toQ
          (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256EncBlock)))), rfl⟩) (k, blk))).length ≤ 450 := by
        change (BitCodec.encode (Sum.inl ⟨SessOp.sym .aes256EncBlock, (k, blk)⟩ :
          (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 450
        rw [encode_sum_inl, List.length_cons]
        have hql : (BitCodec.encode (⟨SessOp.sym .aes256EncBlock, (k, blk)⟩ : SessPrimQuery ℓ Pt)).length =
            (BitCodec.encode (SessOp.sym .aes256EncBlock)).length +
            ((BitCodec.encode k).length + (BitCodec.encode blk).length) := by
          show (BitCodec.encode (SessOp.sym .aes256EncBlock) ++ BitCodec.encode (k, blk)).length = _
          simp only [List.length_append, encode_prod_length]
        have ht := sessOpTag_len_sym_nonHmac .aes256EncBlock (fun _ hc => by cases hc)
        have h1 := encode_bitVec_length k
        have h2 := encode_bitVec_length blk
        omega
      dsimp only [fsRouterOpW, sessOpAnsCap] at hm ⊢
      exact hm.trans (by omega)
    | aes256DecBlock =>
      rcases x with ⟨k, blk⟩
      dsimp only [fsSessQueryCode_opCap]
      have hm := mkSessQueryCodeOfChal_opCap_prim_XQ_le (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) chalQC
        (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256DecBlock)))), rfl⟩)
        (.sym .aes256DecBlock) rfl (k, blk)
      have hlen : (BitCodec.encode ((Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseWireBij
          ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fsaeadHeaderWireBij ℓ Pt)).toQ
          (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256DecBlock)))), rfl⟩) (k, blk))).length ≤ 450 := by
        change (BitCodec.encode (Sum.inl ⟨SessOp.sym .aes256DecBlock, (k, blk)⟩ :
          (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 450
        rw [encode_sum_inl, List.length_cons]
        have hql : (BitCodec.encode (⟨SessOp.sym .aes256DecBlock, (k, blk)⟩ : SessPrimQuery ℓ Pt)).length =
            (BitCodec.encode (SessOp.sym .aes256DecBlock)).length +
            ((BitCodec.encode k).length + (BitCodec.encode blk).length) := by
          show (BitCodec.encode (SessOp.sym .aes256DecBlock) ++ BitCodec.encode (k, blk)).length = _
          simp only [List.length_append, encode_prod_length]
        have ht := sessOpTag_len_sym_nonHmac .aes256DecBlock (fun _ hc => by cases hc)
        have h1 := encode_bitVec_length k
        have h2 := encode_bitVec_length blk
        omega
      dsimp only [fsRouterOpW, sessOpAnsCap] at hm ⊢
      exact hm.trans (by omega)
  · cases grp with
    | ptBase =>
      exact (hBnd.ok_ptBase x).trans (by
        change hBnd.qPtBase ≤ _
        dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap,
          sessOpAnsCap]; omega)
    | ptLam =>
      exact (hBnd.ok_ptLam x).trans (by
        change hBnd.qPtLam ≤ _
        dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap,
          sessOpAnsCap]; omega)
    | ptDh =>
      exact (hBnd.ok_ptDh x).trans (by
        change hBnd.qPtDh ≤ _
        dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap,
          sessOpAnsCap]; omega)
    | extractPrfTag =>
      exact (hBnd.ok_extractPrf x).trans (by
        change hBnd.qExtractPrf ≤ _
        dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap,
          sessOpAnsCap]; omega)
    | rootExpandPrg =>
      exact (hBnd.ok_rootExpand x).trans (by
        change hBnd.qRootExpand ≤ _
        dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap,
          sessOpAnsCap]; omega)
    | ptEq =>
      exact (hBnd.ok_ptEq x).trans (by
        change hBnd.qPtEq ≤ _
        dsimp only [fsRouterOpW, hBnd, primQueryBnd_fs_opCap, primQueryBnd_of_sessDynKit_opCap,
          sessOpAnsCap]; omega)
    | ptIsZero =>
      change Pt at x
      dsimp only [fsSessQueryCode_opCap]
      have hm := mkSessQueryCodeOfChal_opCap_prim_XQ_le (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) chalQC
        (.inl ⟨.inl (.inl (.inr .ptIsZero)), rfl⟩) (.grp .ptIsZero) rfl x
      have hlen : (BitCodec.encode ((Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseWireBij
          ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fsaeadHeaderWireBij ℓ Pt)).toQ
          (.inl ⟨.inl (.inl (.inr .ptIsZero)), rfl⟩) x)).length ≤ 560 := by
        change (BitCodec.encode (Sum.inl ⟨SessOp.grp .ptIsZero, x⟩ :
          (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 560
        rw [encode_sum_inl, List.length_cons]
        have hql : (BitCodec.encode (⟨SessOp.grp .ptIsZero, x⟩ : SessPrimQuery ℓ Pt)).length =
            (BitCodec.encode (SessOp.grp .ptIsZero)).length + (BitCodec.encode x).length :=
          List.length_append
        have ht := sessOpTag_len_grp .ptIsZero
        have hx' := hPt x
        omega
      dsimp only [fsRouterOpW, sessOpAnsCap] at hm ⊢
      exact hm.trans (by omega)
    | ptEncBytes =>
      change Pt at x
      dsimp only [fsSessQueryCode_opCap]
      have hm := mkSessQueryCodeOfChal_opCap_prim_XQ_le (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) chalQC
        (.inl ⟨.inl (.inl (.inr .ptEncBytes)), rfl⟩) (.grp .ptEncBytes) rfl x
      have hlen : (BitCodec.encode ((Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseWireBij
          ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fsaeadHeaderWireBij ℓ Pt)).toQ
          (.inl ⟨.inl (.inl (.inr .ptEncBytes)), rfl⟩) x)).length ≤ 560 := by
        change (BitCodec.encode (Sum.inl ⟨SessOp.grp .ptEncBytes, x⟩ :
          (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 560
        rw [encode_sum_inl, List.length_cons]
        have hql : (BitCodec.encode (⟨SessOp.grp .ptEncBytes, x⟩ : SessPrimQuery ℓ Pt)).length =
            (BitCodec.encode (SessOp.grp .ptEncBytes)).length + (BitCodec.encode x).length :=
          List.length_append
        have ht := sessOpTag_len_grp .ptEncBytes
        have hx' := hPt x
        omega
      dsimp only [fsRouterOpW, sessOpAnsCap] at hm ⊢
      exact hm.trans (by omega)

theorem fsMultiRouterBudget_of_slotHeadroom_fits {ℓ w n q qR j : ℕ}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2) (hj : Fits w j)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w) :
    FsMultiRouterBudget w (fsAuthCapK ℓ) (2 * q + 2) ℓ qR j ∧
    FsMultiRouterBudget w (fsAuthCapIn ℓ n + 72) (2 * q + 2) ℓ qR j := by
  have hBIn72 : FsMultiRouterBudget w (fsAuthCapIn ℓ n + 72) (2 * q + 2) ℓ qR j := by
    refine ⟨hw64, by dsimp only [fsAuthCapIn]; omega, ?_, ?_, hj⟩
    · have hle : 4 * (768 * (fsAuthCapIn ℓ n + 72 + ℓ) + 16 * w * (8 * (fsAuthCapIn ℓ n + 72) + ℓ + 4096)) ≤
          1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
        dsimp only [fsAuthCapIn, sessQueryMaxSlot]
        nlinarith
      exact lt_of_le_of_lt hle hSlot
    · have hmf : maxForwardJumps = 25000 := rfl
      have h2w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
      have hlt64 : 4 * ((2 * q + 2 + 1) * (maxForwardJumps + 1) + 2 * qR + 8) < 2 ^ 64 := by rw [hmf]; omega
      exact lt_of_lt_of_le hlt64 h2w
  exact ⟨RouterQuerySessOK.FsMultiRouterBudget.mono_K (by dsimp only [fsAuthCapK]; norm_num; linarith)
    (by dsimp only [fsAuthCapK, fsAuthCapIn]; linarith) hBIn72, hBIn72⟩

theorem fsMultiRouterBudget_of_slotHeadroom {ℓ w n q qR j : ℕ}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2) (hj : j < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w) :
    FsMultiRouterBudget w (fsAuthCapK ℓ) (2 * q + 2) ℓ qR j ∧
    FsMultiRouterBudget w (fsAuthCapIn ℓ n + 72) (2 * q + 2) ℓ qR j :=
  fsMultiRouterBudget_of_slotHeadroom_fits hw64 hq32 hqR (fits_of_lt64 hw64 (by omega)) hSlot

def fsFwdBudget (ℓ n q : ℕ) : FSHdrTag → ℕ
  | .cs => 300000
  | .cr => 684 * (2 ^ 25 * (fsQ q + 1)) + 2000
  | .tr => 97 * (2 * fsAuthCapK ℓ + 8 * ℓ + 2000) + 68 * (48 * ℓ + 2 ^ 25) + 7000
  | .ch => 97 * (4 * fsAuthCapK ℓ + 16 * ℓ + 3000) + 68 * (48 * ℓ + 2 ^ 25) + 7000
  | .dl => 97 * (fsAuthCapIn ℓ n + 2000) + 68 * (2 * n + 48 * ℓ + 2 ^ 25) + 7000
  | .ij => 97 * (fsAuthCapIn ℓ n + 2000) + 68 * (2 * n + 48 * ℓ + 2 ^ 25) + 7000

def fsBsome (ℓ n : ℕ) : ℕ :=
  let capQ := fsAuthCapIn ℓ n + 72
  194 * capQ + 1377 * (2 * (capQ / 288) + (capQ + 74) / 576) + 54036 * ℓ + 62000000


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sEnc" => aEnc ℓ Pt

private theorem encode_fig8Hdr_le {w : ℕ}
 (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {K : ℕ}
 {hdr : ℕ × Option Pt}
 (hh : SatE (Ty.prod .nat (.opt PtT)) (ofCaps K 0 (maxWNat w) (.prod .nat (.opt PtT))) hdr) :
    (BitCodec.encode hdr).length ≤ 920 := by
  have ht : hdr.1 < 2 ^ 192 := by
    have h1 : hdr.1 ≤ maxWNat w := hh.1
    unfold maxWNat at h1
    have h2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega
  have hn := encode_nat_length_le_of_lt_pow ht
  have ho := encode_option_length_le hdr.2 (fun p _ => hPt p)
  rw [encode_prod_length]; omega

private theorem encode_lpub_le {K : ℕ}
 {pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote}
 (hpv : SatE lpubT (lpubShp K) pv) :
    (BitCodec.encode (ReductionDsl.lpubOfV pv)).length ≤ 2 * K + 300 := by
  rcases pv with ⟨pn, pq, sv, addrs⟩
  have hpq : (BitCodec.encode pq).length ≤ K := by
    have hb : (sEnc (.bytes 32) pq).length ≤ K := hpv.2.1.2
    rw [aEnc_bytes_length] at hb
    rw [Computational.Proofs.WordRAM.Session.RedFSAuthPosts.encode_bytes_length]; omega
  have had : (BitCodec.encode addrs).length ≤ K + 2 := opt_bytes_sat_len hpv.2.2.2
  have hpn := encode_bitVec_length pn
  have hsv := encode_salt32_length (ReductionDsl.salt32OfV sv)
  have heq : (BitCodec.encode (ReductionDsl.lpubOfV (pn, pq, sv, addrs))).length =
      (BitCodec.encode pn).length + ((BitCodec.encode pq).length +
        ((BitCodec.encode (ReductionDsl.salt32OfV sv)).length +
          (BitCodec.encode addrs).length)) := by
    change (BitCodec.encode pn ++ (BitCodec.encode pq ++ (BitCodec.encode (ReductionDsl.salt32OfV sv) ++
        BitCodec.encode addrs))).length = _
    simp only [List.length_append]
  omega

end AutoVars

private theorem fsFwdW_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Af : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (pos_of_ge64 hw64))}
    (hfin : GsuppFiniteAll _ Af) (g : FSHdrTag) (_u : ℕ) (x2 : ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote)
    (hpre : Computational.Proofs.WordRAM.Session.RedFSAuthReach.LocalRouterIn
      (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) g x2) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin
      (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 hw64) n q)).W.q
      (.inr (.inr (toFsTag g))) x2 ≤ fsFwdBudget ℓ n q g := by
  have hw0 := pos_of_ge64 hw64
  change (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (.inr (.inr (toFsTag g))) x2 + 6 ≤
    fsFwdBudget ℓ n q g
  cases g with
  | cs =>
    rcases x2 with ⟨⟩
    have h := fsQC_cs_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 n q
    exact h.trans (by dsimp only [fsFwdBudget]; norm_num at hw192 ⊢; linarith)
  | cr =>
    rcases x2 with ⟨⟩
    have h := fsQC_cr_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 n q
    exact h.trans (by dsimp only [fsFwdBudget]; linarith)
  | tr =>
    rcases x2 with ⟨⟨ep, t?⟩, pv, m⟩
    have h := fsQC_tr_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 n q ((ep, t?), pv, m)
    have hh := encode_fig8Hdr_le hw192 hPt hpre.1
    rw [encode_prod_length] at hh
    dsimp only at hh
    have hp := encode_lpub_le hpre.2.1
    dsimp only at hp
    have hm := encode_plain_length ℓ m
    have hlen : (BitCodec.encode (Sum.inr (Computational.Proofs.WordRAM.Session.Fig8WireBij.fsHdrToQ
        ℓ Pt .tr ((ep, t?), pv, m)) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
        2 * fsAuthCapK ℓ + 8 * ℓ + 2000 := by
      dsimp only [Computational.Proofs.WordRAM.Session.Fig8WireBij.fsHdrToQ]
      simp only [encode_sum_inr, encode_sum_inl, List.length_cons, encode_prod_length]
      linarith
    exact h.trans (by dsimp only [fsFwdBudget]; linarith)
  | ch =>
    rcases x2 with ⟨⟨ep, t?⟩, ⟨pv0, m0⟩, ⟨pv1, m1⟩⟩
    have h := fsQC_ch_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 n q ((ep, t?), (pv0, m0), (pv1, m1))
    have hh := encode_fig8Hdr_le hw192 hPt hpre.1
    rw [encode_prod_length] at hh
    dsimp only at hh
    have hp0 := encode_lpub_le hpre.2.1
    dsimp only at hp0
    have hp1 := encode_lpub_le hpre.2.2.2.1
    dsimp only at hp1
    have hm0 := encode_plain_length ℓ m0
    have hm1 := encode_plain_length ℓ m1
    have hlen : (BitCodec.encode (Sum.inr (Computational.Proofs.WordRAM.Session.Fig8WireBij.fsHdrToQ
        ℓ Pt .ch ((ep, t?), (pv0, m0), (pv1, m1))) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
        4 * fsAuthCapK ℓ + 16 * ℓ + 3000 := by
      dsimp only [Computational.Proofs.WordRAM.Session.Fig8WireBij.fsHdrToQ]
      simp only [encode_sum_inr, encode_sum_inl, List.length_cons, encode_prod_length]
      linarith
    exact h.trans (by dsimp only [fsFwdBudget]; linarith)
  | dl =>
    rcases x2 with ⟨⟨ep, t?⟩, lv⟩
    have h := fsQC_dl_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 n q ((ep, t?), lv)
    have hh := encode_fig8Hdr_le hw192 hPt hpre.1
    rw [encode_prod_length] at hh
    dsimp only at hh
    let lv1 : ℕ := lv.1
    have hlv1 : lv1 < 2 ^ 192 := by
      have h1 : lv1 ≤ maxWNat w := hpre.2.1
      unfold maxWNat at h1
      have h2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
      have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      omega
    have hli : (BitCodec.encode lv1).length ≤ 2 * 192 + 2 := encode_nat_length_le_of_lt_pow hlv1
    have hser : 9 * lv.2.1.1.length + 1 ≤ fsAuthCapIn ℓ n := by
      have hb : (aEnc ℓ Pt (.bytes 32) lv.2.1.1).length ≤ fsAuthCapIn ℓ n := hpre.2.2.1.1.2
      rwa [aEnc_bytes_length] at hb
    have hlct := encode_opt_lct_length_eq lv
    rw [Computational.Proofs.WordRAM.Session.RedFSAuthPosts.encode_option_some_length] at hlct
    change (BitCodec.encode (ReductionDsl.lctOfV lv)).length + 1 =
      1 + (BitCodec.encode lv1).length + (1 + 9 * lv.2.1.1.length) + 64 + 256 at hlct
    have hlen : (BitCodec.encode (Sum.inr (Computational.Proofs.WordRAM.Session.Fig8WireBij.fsHdrToQ
        ℓ Pt .dl ((ep, t?), lv)) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
        fsAuthCapIn ℓ n + 2000 := by
      dsimp only [Computational.Proofs.WordRAM.Session.Fig8WireBij.fsHdrToQ]
      simp only [encode_sum_inr, encode_sum_inl, List.length_cons]
      nth_rw 1 [encode_prod_length]
      nth_rw 1 [encode_prod_length]
      dsimp only
      linarith
    exact h.trans (by dsimp only [fsFwdBudget]; linarith)
  | ij =>
    rcases x2 with ⟨⟨ep, t?⟩, lv⟩
    have h := fsQC_ij_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 n q ((ep, t?), lv)
    have hh := encode_fig8Hdr_le hw192 hPt hpre.1
    rw [encode_prod_length] at hh
    dsimp only at hh
    let lv1 : ℕ := lv.1
    have hlv1 : lv1 < 2 ^ 192 := by
      have h1 : lv1 ≤ maxWNat w := hpre.2.1
      unfold maxWNat at h1
      have h2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
      have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      omega
    have hli : (BitCodec.encode lv1).length ≤ 2 * 192 + 2 := encode_nat_length_le_of_lt_pow hlv1
    have hser : 9 * lv.2.1.1.length + 1 ≤ fsAuthCapIn ℓ n := by
      have hb : (aEnc ℓ Pt (.bytes 32) lv.2.1.1).length ≤ fsAuthCapIn ℓ n := hpre.2.2.1.1.2
      rwa [aEnc_bytes_length] at hb
    have hlct := encode_opt_lct_length_eq lv
    rw [Computational.Proofs.WordRAM.Session.RedFSAuthPosts.encode_option_some_length] at hlct
    change (BitCodec.encode (ReductionDsl.lctOfV lv)).length + 1 =
      1 + (BitCodec.encode lv1).length + (1 + 9 * lv.2.1.1.length) + 64 + 256 at hlct
    have hlen : (BitCodec.encode (Sum.inr (Computational.Proofs.WordRAM.Session.Fig8WireBij.fsHdrToQ
        ℓ Pt .ij ((ep, t?), lv)) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
        fsAuthCapIn ℓ n + 2000 := by
      dsimp only [Computational.Proofs.WordRAM.Session.Fig8WireBij.fsHdrToQ]
      simp only [encode_sum_inr, List.length_cons]
      nth_rw 1 [encode_prod_length]
      nth_rw 1 [encode_prod_length]
      dsimp only
      linarith
    exact h.trans (by dsimp only [fsFwdBudget]; linarith)

private theorem aenv_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S} (s : Shp t) (ε : AEnv Γ) :
    (AEnv.cons s ε).get .zero = s := rfl

private theorem aenv_get_succ {S : Sig} {Γ : List (Ty S)} {a t : Ty S} (s : Shp a) (ε : AEnv Γ)
    (v : Var Γ t) : (AEnv.cons s ε).get (.succ v) = ε.get v := rfl

private theorem vecU8_length32 (v : List.Vector (BitVec 8) 32) : (CryptoVerification.E2E.vecU8 v).length = 32 := by
  simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, v.toList_length]


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

private theorem ofCap_fig8_ptEncPk {cap K : ℕ}
 :
    Computational.Proofs.WordRAM.Session.SessLiftSOK.ofCapAndNat cap K
      ((aFig8Ops).cod (Sum.inl (Sum.inr (Sum.inl .ptEncPk) : (ReductionDsl.atomicFsOps ℓ Pt C encT).Op))) =
      (cap + 2, cap) := rfl

private theorem ofCap_fig8_aesEnc {cap K : ℕ}
 :
    Computational.Proofs.WordRAM.Session.SessLiftSOK.ofCapAndNat cap K
      ((aFig8Ops).cod (Sum.inl (Sum.inr (Sum.inr .aes256CbcEnc) : (ReductionDsl.atomicFsOps ℓ Pt C encT).Op))) =
      (cap + 2, cap) := rfl

private theorem ofCap_fig8_sigEnc {cap K : ℕ}
 :
    Computational.Proofs.WordRAM.Session.SessLiftSOK.ofCapAndNat cap K
      ((aFig8Ops).cod (Sum.inl (Sum.inr (Sum.inr .signalMsgEncode) : (ReductionDsl.atomicFsOps ℓ Pt C encT).Op))) =
      (cap + 2, cap) := rfl

private theorem ofCap_fig8_aesDec {cap K : ℕ}
 :
    Computational.Proofs.WordRAM.Session.SessLiftSOK.ofCapAndNat cap K
      ((aFig8Ops).cod (Sum.inl (Sum.inr (Sum.inr .aes256CbcDec) : (ReductionDsl.atomicFsOps ℓ Pt C encT).Op))) =
      (cap + 2, cap) := rfl

private theorem ofCap_fig8_deriveMsgKeys {cap K : ℕ}
 :
    Computational.Proofs.WordRAM.Session.SessLiftSOK.ofCapAndNat cap K
      ((aFig8Ops).cod (Sum.inl (Sum.inr (Sum.inr .deriveMsgKeys) : (ReductionDsl.atomicFsOps ℓ Pt C encT).Op))) =
      ((cap + 2, cap), ((cap + 2, cap), ((cap + 2, cap), (cap + 2, cap)))) := rfl

end AutoVars

private theorem max_ptEnc_3200000 :
    max (1377 * (32 + 2 * 32 + 6) + 1377 * (40 + (9 * 32 + 1) / 288)) 3200000 = 3200000 := by
  norm_num

local macro "dsimp_router_fast" : tactic => `(tactic|
  dsimp only [RouterHooks, Computational.Proofs.WordRAM.Session.LiftReExprSOK.mkFig8CapHooks,
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.mkFig8OpHooks,
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL,
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL,
    liftFsExpr, Expr.wkTop1, Expr.renameM, ReductionDsl.liftRen,
    Computational.Proofs.ReductionDsl.MacroLift.mapTy,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.hybBaseTy,
    inlOpsE, fsRouterOpW, fsPureOpW, sessPureHooks,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.overrideHooks,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.setBaseE,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks,
    Shp.max, Shp.zero,
    wireSaltCtShp, slotAdShp, hybRecShp, saltSlotShp,
    Computational.Proofs.WordRAM.Session.RouterMacroCerts.wireSignalHdrShp,
    Computational.Proofs.WordRAM.Session.RouterMacroCerts.fig8PubAdShp,
    RouterQuerySessOK.hybHsShp, lpubShp,
    Expr.v0, Expr.v1])

local macro "simp_router_fast" : tactic => `(tactic| (
  repeat rw [ofCap_fig8_ptEncPk]
  repeat rw [ofCap_fig8_aesEnc]
  repeat rw [ofCap_fig8_sigEnc]
  repeat rw [ofCap_fig8_aesDec]
  repeat rw [ofCap_fig8_deriveMsgKeys]
  dsimp (config := { failIfUnchanged := false }) only [
    Computational.Proofs.WordRAM.Session.SessLiftSOK.ofCapAndNat, ofCaps,
    Shp.max, Shp.zero]
  simp (config := { failIfUnchanged := false }) only [ aenv_get_zero, aenv_get_succ, PNat.val_ofNat,
    List.length_replicate, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.add_zero, Nat.max_self, Nat.zero_max, Nat.max_zero, ↓reduceIte]
  repeat rw [vecU8_length32]))

private theorem aeadKDecSomeWork_cap_le {ℓ w capK capQ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (hw64 : 64 ≤ w)
    (cCt cPq cAd : ℕ) (hcSum : cCt + cPq + cAd ≤ capQ + 74) :
    aeadKDecSomeWork (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      idOf w capK capQ cCt cPq cAd (fsRouterOpW ℓ w Pt) ≤
      194 * capQ + 1377 * (2 * (capQ / 288) + (capQ + 74) / 576) + 54036 * ℓ + 62000000 := by
  have hpq_div : min (cPq / 9) (capQ / 9) / w ≤ cPq / 576 := by
    have h1 : min (cPq / 9) (capQ / 9) ≤ cPq / 9 := Nat.min_le_left _ _
    have h2 : (cPq / 9) / w ≤ (cPq / 9) / 64 := Nat.div_le_div_left hw64 (by decide)
    have h3 : (cPq / 9) / 64 = cPq / 576 := Nat.div_div_eq_div_mul cPq 9 64
    exact (Nat.div_le_div_right h1).trans (h2.trans_eq h3)
  have had_div : min (cAd / 9) (capQ / 9) / w ≤ cAd / 576 := by
    have h1 : min (cAd / 9) (capQ / 9) ≤ cAd / 9 := Nat.min_le_left _ _
    have h2 : (cAd / 9) / w ≤ (cAd / 9) / 64 := Nat.div_le_div_left hw64 (by decide)
    have h3 : (cAd / 9) / 64 = cAd / 576 := Nat.div_div_eq_div_mul cAd 9 64
    exact (Nat.div_le_div_right h1).trans (h2.trans_eq h3)
  dsimp only [aeadKDecSomeWork, RouterQuerySessOK.aeadKDecSomeBodyExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.lHeaderExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.pkLitExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk]
  dsimp_router_fast
  simp_router_fast
  repeat rw [Nat.max_self]
  rw [max_ptEnc_3200000]
  omega

private theorem aeadKDecSomeWork_fs_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (hw64 : 64 ≤ w) (cCt cPq cAd : ℕ)
    (_hcCt : cCt ≤ fsAuthCapIn ℓ n + 72 + 72) (_hcPq : cPq ≤ fsAuthCapIn ℓ n + 72 + 72)
    (_hcAd : cAd ≤ fsAuthCapIn ℓ n + 72 + 72) (hcSum : cCt + cPq + cAd ≤ fsAuthCapIn ℓ n + 72 + 74) :
    aeadKDecSomeWork (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      idOf w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) cCt cPq cAd
      (fsRouterOpW ℓ w Pt) ≤ fsBsome ℓ n :=
  aeadKDecSomeWork_cap_le idOf hw64 cCt cPq cAd hcSum

def fsRouterMacroQBudget (ℓ w n q qR : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) : FSHdrTag → ℕ :=
  let capK := fsAuthCapK ℓ
  let capIn := fsAuthCapIn ℓ n
  let capQ := max capK (capIn + 72)
  let opW := fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
  let Bkd := aeadKDecParseBudget w capK capQ opW + fsBsome ℓ n
  routerQueryMacroBudgetOfKd (idOf := idOf) (w := w) (fsFwdBudget ℓ n q)
    capK capIn (2 * q + 2) qR 6 6 6 Bkd opW

/-- Discharges KIT's `RouterHooks.Sound` for real `fsRouterOpW` against `fsChalAnsA_opCap` and
`sessDynKit ... fsQC`. -/
theorem routerHooks_fs_sound {ℓ w n q capQ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPQ : outerPrimCap ℓ ≤ capQ) (hQfit : Fits w capQ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capQ (maxWNat w)
      (fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt)).Sound
      (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64) (aEnc ℓ Pt)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 hw64) n q)).W := by
  have hPrim : ∀ g₁ x y, fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat (.inl g₁) x y →
      Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessWireAnsA
        (fsaeadHeaderWireBij ℓ Pt) (outerPrimCap ℓ) (.inl g₁) x y := by
    intro g₁ x y hy
    dsimp only [fsChalAnsA_opCap, SessOpAnsCap.sessAnsPred_opCap] at hy
    cases h : SessOpAnsCap.sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) (.inl g₁) with
    | none => rw [h] at hy; exact le_trans hy (Nat.zero_le _)
    | some o => rw [h] at hy; exact le_trans hy (sessOpAnsCap_le_primCap ℓ o)
  exact routerHooks_sound_of_sessWireAnsA_le (fsaeadHeaderWireBij ℓ Pt) (pos_of_ge64 hw64)
    (capPrim := outerPrimCap ℓ)
    (by dsimp only [outerPrimCap]; omega) (by dsimp only [outerPrimCap]; omega) hPQ hQfit hPt
    (fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt)
    hPrim (fsRouterOpW_pure_le hw64 hw192 hPt hfin) (fsRouterOpW_tbl_le hw64 hw192 hPt hfin)

private theorem aeadKDecExpr_fs_max_sessOK {ℓ w n q qR sIdx : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hBK : FsMultiRouterBudget w (fsAuthCapK ℓ) (2 * q + 2) ℓ qR sIdx)
    (hBIn72 : FsMultiRouterBudget w (fsAuthCapIn ℓ n + 72) (2 * q + 2) ℓ qR sIdx)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    let opW := fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
    let capQ := max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72)
    RouterQuerySessOK.AeadKDecSessOK idOf (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 hw64) n q)).W
      (fsAuthCapK ℓ) capQ
      (aeadKDecParseBudget w (fsAuthCapK ℓ) capQ opW + fsBsome ℓ n) := by
  intro opW capQ
  have hCapMax : capQ = fsAuthCapIn ℓ n + 72 :=
    Nat.max_eq_right (by dsimp only [fsAuthCapK, fsAuthCapIn]; linarith)
  have hBQ : FsMultiRouterBudget w capQ (2 * q + 2) ℓ qR sIdx := by rw [hCapMax]; exact hBIn72
  have hHQ := routerHooks_fs_sound (n := n) (q := q) hw64 hw192
    (le_trans (by dsimp only [outerPrimCap, fsAuthCapK]; linarith) (Nat.le_max_left _ _)) hBQ.fits_cap hPt hfin
  have hBsomeQ : ∀ cCt cPq cAd, cCt ≤ capQ + 72 → cPq ≤ capQ + 72 → cAd ≤ capQ + 72 → cCt + cPq + cAd ≤ capQ + 74 →
      aeadKDecSomeWork (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        idOf w (fsAuthCapK ℓ) capQ cCt cPq cAd opW ≤ fsBsome ℓ n := by
    rw [hCapMax]; exact aeadKDecSomeWork_fs_le idOf hw64
  exact aeadKDecExpr_joint_sessOK hBK hBQ opW hHQ hBsomeQ

theorem routerQueryCert_concrete_fits {ℓ w n q qR sIdx : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) (stage la : Bool) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2) (hsIdx : Fits w sIdx)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    RouterQueryCert idOf (pos_of_ge64 hw64)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 hw64) n q)).W
      stage la sIdx qR
      (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
      (FsOuterQPre ℓ w n (2 * q + 2) sIdx Pt)
      (FsOuterQPost (hw0 := pos_of_ge64 hw64) ℓ w n sIdx Pt C encT
        (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
      (fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        ℓ w n q qR Pt idOf) := by
  have hw0 := pos_of_ge64 hw64
  obtain ⟨hBK, hBIn72⟩ := fsMultiRouterBudget_of_slotHeadroom_fits hw64 hq32 hqR hsIdx hSlot
  have hBIn : FsMultiRouterBudget w (fsAuthCapIn ℓ n) (2 * q + 2) ℓ qR sIdx :=
    RouterQuerySessOK.FsMultiRouterBudget.mono_K
      (by dsimp only [fsAuthCapIn]; norm_num; linarith) (Nat.le_add_right _ 72) hBIn72
  let opW := fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
  have hHK := routerHooks_fs_sound (n := n) (q := q) hw64 hw192
    (by dsimp only [outerPrimCap, fsAuthCapK]; linarith) hBK.fits_cap hPt hfin
  have hHIn := routerHooks_fs_sound (n := n) (q := q) hw64 hw192
    (by dsimp only [outerPrimCap, fsAuthCapIn]; linarith) hBIn.fits_cap hPt hfin
  have hHIn72 := routerHooks_fs_sound (n := n) (q := q) hw64 hw192
    (by dsimp only [outerPrimCap, fsAuthCapIn]; linarith) hBIn72.fits_cap hPt hfin
  have hCapMax : max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) = fsAuthCapIn ℓ n + 72 :=
    Nat.max_eq_right (by dsimp only [fsAuthCapK, fsAuthCapIn]; linarith)
  have hKd := aeadKDecExpr_fs_max_sessOK idOf hw64 hw192 hBK hBIn72 hPt hfin
  have hBase := routerQueryCert_of_hooks_kd
    (FwdPre := fun g _ x2 =>
      Computational.Proofs.WordRAM.Session.RedFSAuthReach.LocalRouterIn
        (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) g x2)
    (FwdPost := fun g _ x2 y1 =>
      fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
        (.inr (.inr (toFsTag g))) x2 y1)
    stage la (by dsimp only [fsAuthCapIn]; omega) hBK hBIn72 opW hHK hHIn hHIn72
    (baseSampBounds_sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q))
    hKd
    (fun g u x2 hp _ => fsFwdW_le hw64 hw192 hPt hfin g u x2 hp) (fun g _ _ _ _ _ hy => ⟨hy.2.1, hy⟩)
  refine routerQueryCert_conseq hBase (fun g u x hp => ?_) (fun g u x y1 _ hq => ?_) (fun _ => le_rfl)
  · dsimp only [RouterIn, FsOuterQPre] at hp ⊢
    refine ⟨by omega, ?_⟩
    by_cases hx : x.1 = sIdx
    · simp only [hx, ↓reduceIte]
      exact hp.2.2.2
    · simp only [hx, ↓reduceIte]
      have hloc := hp.2.2.2
      cases g with
      | tr => exact ⟨⟨hloc.1, hloc.2.1⟩, hloc.2.2⟩
      | ch => exact ⟨⟨hloc.1, hloc.2.1⟩, hloc.2.2.1, hloc.2.2.2.2⟩
      | cs | cr => exact trivial
      | dl | ij =>
        dsimp only [RouterQuerySessOK.LocalRouterIn,
          Computational.Proofs.WordRAM.Session.RedFSAuthReach.LocalRouterIn] at hloc ⊢
        rw [hCapMax]
        dsimp only [ofCaps, Sat] at hloc ⊢
        refine ⟨⟨hloc.1.1, ?_⟩, hloc.2⟩
        rcases x with ⟨_, ⟨_, _ | p⟩, _⟩
        · exact trivial
        · exact ⟨Nat.le_trans hloc.1.2.1 (by dsimp only [fsAuthCapK, fsAuthCapIn]; linarith),
            Nat.le_trans hloc.1.2.2 (by dsimp only [fsAuthCapK, fsAuthCapIn]; linarith)⟩
  · dsimp only [RouterOut, FsOuterQPost] at hq ⊢
    by_cases hx : x.1 = sIdx
    · simp only [hx, ↓reduceIte] at hq ⊢
      exact hq
    · simp only [hx, ↓reduceIte] at hq ⊢
      cases g with
      | tr | ch | cs | cr => exact hq
      | dl | ij => exact ⟨hq.1, hq.2.2⟩

theorem routerQueryCert_concrete {ℓ w n q qR sIdx : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) (stage la : Bool) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2) (hsIdx : sIdx < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    RouterQueryCert idOf (pos_of_ge64 hw64)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 hw64) n q)).W
      stage la sIdx qR
      (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
      (FsOuterQPre ℓ w n (2 * q + 2) sIdx Pt)
      (FsOuterQPost (hw0 := pos_of_ge64 hw64) ℓ w n sIdx Pt C encT
        (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
      (fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w n q qR Pt idOf) :=
  routerQueryCert_concrete_fits idOf stage la hw64 hw192 hq32 hqR
    (fits_of_lt64 hw64 (by omega)) hSlot hPt hfin

private theorem prgGenOpBudget_cap_le {ℓ w capK : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    prgGenOpBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      capK (fsRouterOpW ℓ w Pt) ≤ 12000000 := by
  have ht1 : (BitCodec.encode (SessOp.sym (.hmacSha256Op 1))).length ≤ 40 := OuterDFPrngOps.sessOpTag_len_sym_hmac1
  dsimp only [prgGenOpBudget, Computational.Proofs.ReductionDsl.FsAtomicOps.chainGenExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym]
  dsimp_router_fast
  simp_router_fast
  generalize (BitCodec.encode (SessOp.sym (.hmacSha256Op 1))).length = lenHmac1 at ht1 ⊢
  omega

private theorem lPubZeroBudget_fs_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} (cap : ℕ) :
    lPubZeroBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      cap (fsRouterOpW ℓ w Pt) ≤ 1377 * (6 * (cap / 288) + ℓ / 32 + 500) := by
  have h1 : (cap + 72) / 288 ≤ cap / 288 + 1 := by omega
  dsimp only [lPubZeroBudget, Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure]
  dsimp_router_fast
  simp_router_fast
  omega

private theorem aeadKDecParseBudget_cap_le {ℓ w capK capQ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    aeadKDecParseBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      w capK capQ (fsRouterOpW ℓ w Pt) ≤
      1377 * (6 * (capQ / 288) + ℓ / 32 + 500) := by
  have h1 : (capQ + 72) / 288 ≤ capQ / 288 + 1 := by omega
  dsimp only [aeadKDecParseBudget, RouterQuerySessOK.aeadKDecParseScrutExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure]
  dsimp_router_fast
  simp_router_fast
  omega

private theorem aeadRDecOfKdBudget_cap_le {ℓ w capQ Bkd : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    aeadRDecOfKdBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      capQ Bkd (fsRouterOpW ℓ w Pt) ≤ Bkd + 4000000 := by
  dsimp only [aeadRDecOfKdBudget, Computational.Proofs.ReductionDsl.FsAtomicOps.saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym]
  dsimp_router_fast
  simp_router_fast
  omega

private theorem aeadKEnc_cap_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (cap : ℕ) : Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        cap (maxWNat w) (fsRouterOpW ℓ w Pt))
      (.cons (ofCaps cap 0 0 ReductionDsl.derivedMsgKeysT, (slotAdShp cap (maxWNat w), (cap + 2, cap))) .nil)
      (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.aeadKEncExpr ℓ Pt C encT idOf)) ≤
      200 * cap + 110000 * ℓ + 120000000 := by
  have hb32 : ReductionDsl.bits 32 ≤ 6 := by decide
  have hdiv : 288 * (cap / 288) ≤ cap := Nat.mul_div_le cap 288
  have hm1 : min (9 * 96 + 1) cap ≤ 865 := Nat.min_le_left _ _
  have hm2 : min (9 * 128 + 1) cap ≤ 1153 := Nat.min_le_left _ _
  have hm3 : min (9 * 8 + 1) cap / 288 ≤ 1 := (Nat.div_le_div_right (Nat.min_le_left _ _)).trans (by norm_num)
  have hc9 : (9 * 32 + 1) / 288 = 1 := by norm_num
  have hc32 : (32 + 31) / 32 = 1 := by norm_num
  dsimp only [ Computational.Proofs.ReductionDsl.FsAtomicOps.aeadKEncExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.pkLitExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk,
    ofCaps]
  dsimp_router_fast
  simp_router_fast
  erw [aenv_get_zero]; dsimp only
  try rw [max_ptEnc_3200000]
  repeat rw [Nat.max_self]
  linarith

private theorem aeadKEnc_fs_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) : Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        (fsAuthCapK ℓ) (maxWNat w) (fsRouterOpW ℓ w Pt))
      (.cons (ofCaps (fsAuthCapK ℓ) 0 0 ReductionDsl.derivedMsgKeysT,
        (slotAdShp (fsAuthCapK ℓ) (maxWNat w), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ))) .nil)
      (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.aeadKEncExpr ℓ Pt C encT idOf)) ≤
      135000 * ℓ + 4200000000 := by
  refine (aeadKEnc_cap_le idOf (fsAuthCapK ℓ)).trans ?_
  have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  dsimp only [fsAuthCapK]; rw [hc23]; omega

private theorem aeadRDerive_cap_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL
      (Γ := [.prod BV256 (.prod ReductionDsl.slotAdT (PlainT (ℓ := ℓ) (Pt := Pt)))]) w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        cap (maxWNat w) (fsRouterOpW ℓ w Pt))
      (.cons ((cap + 2, cap), (slotAdShp cap (maxWNat w), (cap + 2, cap))) .nil)
      (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.opSym ℓ Pt C encT .deriveMsgKeys
          (.pair (.fst (.var .zero))
            (.pair (Computational.Proofs.ReductionDsl.FsAtomicOps.opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
              (.some (Computational.Proofs.ReductionDsl.FsAtomicOps.saltOfSlotAdExpr ℓ Pt C encT
                (.fst (.snd (.var .zero))))))))) ≤ 10000000 := by
  dsimp only [ Computational.Proofs.ReductionDsl.FsAtomicOps.saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym]
  dsimp_router_fast
  simp_router_fast
  omega

private theorem aeadREncBudget_fs_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) :
    aeadREncBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (w := w) (fsAuthCapK ℓ) (fsRouterOpW ℓ w Pt) ≤ 135000 * ℓ + 4210000000 := by
  dsimp only [aeadREncBudget]
  exact (Nat.add_le_add aeadRDerive_cap_le (aeadKEnc_fs_le idOf)).trans (by omega)

private theorem signalEncodeSerOnly_cap_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} (cap : ℕ) :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL
      (Γ := [.prod ReductionDsl.wireSignalHdrT (ReductionDsl.B 32)]) w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        cap (maxWNat w) (fsRouterOpW ℓ w Pt))
      (.cons (Computational.Proofs.WordRAM.Session.RouterMacroCerts.wireSignalHdrShp cap, (cap + 2, cap)) .nil)
      (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr ℓ Pt C encT)) ≤
      200 * cap + 55000 * ℓ + 60000000 := by
  have hb32 : ReductionDsl.bits 32 ≤ 6 := by decide
  have hdiv : 288 * (cap / 288) ≤ cap := Nat.mul_div_le cap 288
  have hm1 : min (9 * 96 + 1) cap ≤ 865 := Nat.min_le_left _ _
  have hm2 : min (9 * 128 + 1) cap ≤ 1153 := Nat.min_le_left _ _
  have hc9 : (9 * 32 + 1) / 288 = 1 := by norm_num
  have hc32 : (32 + 31) / 32 = 1 := by norm_num
  dsimp only [ Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.pkLitExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym]
  dsimp_router_fast
  simp_router_fast
  erw [aenv_get_zero]; dsimp only
  linarith

private theorem sampleIdeal_small_cap_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (hℓ : ℓ < 10 ^ 6) :
    let H := RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      cap (maxWNat w) (fsRouterOpW ℓ w Pt)
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL
      (Γ := [ReductionDsl.slotAdT]) w H (.cons (slotAdShp cap (maxWNat w)) .nil)
      (RouterQuerySessOK.sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)) ≤ 500000 ∧
    6 + Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL
      (Γ := [ReductionDsl.BV128, ReductionDsl.B 32, ReductionDsl.slotAdT]) w H
      (.cons (cap + 2, cap) (.cons (ℓ / 32 + 2, 9 * ℓ + 256) (.cons (slotAdShp cap (maxWNat w)) .nil)))
      (RouterQuerySessOK.sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)) ≤ 86300000 ∧
    6 + Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL
      (Γ := [ReductionDsl.BV128, ReductionDsl.B 32, ReductionDsl.slotAdT]) w H
      (.cons (cap + 2, cap) (.cons (cap + 2, cap) (.cons (slotAdShp cap (maxWNat w)) .nil)))
      (RouterQuerySessOK.sampleIdeal_u64E (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)) ≤ 500000 ∧
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL
      (Γ := [ReductionDsl.slotAdT]) w H (.cons (slotAdShp cap (maxWNat w)) .nil)
      (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.lHeaderExpr ℓ Pt C encT (.var .zero))) ≤
      20000000 ∧
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL
      (Γ := [ReductionDsl.slotAdT]) w H (.cons (slotAdShp cap (maxWNat w)) .nil)
      (RouterQuerySessOK.sampleIdeal_lHdrBody0 (ℓ := ℓ) (Pt := Pt) (C := C)
        (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) ≤ 20000000 := by
  intro H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [H, RouterQuerySessOK.sampleIdeal_initE, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure]
    dsimp_router_fast; simp_router_fast; norm_num
  · dsimp only [H, RouterQuerySessOK.sampleIdeal_appE, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure]
    dsimp_router_fast; simp_router_fast; clear H; omega
  · dsimp only [H, RouterQuerySessOK.sampleIdeal_u64E, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure]
    dsimp_router_fast; simp_router_fast; norm_num
  · dsimp only [H, Computational.Proofs.ReductionDsl.FsAtomicOps.lHeaderExpr,
      Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr,
      Computational.Proofs.ReductionDsl.FsAtomicOps.pkLitExpr,
      Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
      Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk]
    dsimp_router_fast; simp_router_fast; norm_num
  · dsimp only [H, RouterQuerySessOK.sampleIdeal_lHdrBody0,
      Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr,
      Computational.Proofs.ReductionDsl.FsAtomicOps.pkLitExpr,
      Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
      Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk]
    dsimp_router_fast; simp_router_fast; norm_num

private theorem sampleIdealBudget_fs_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (hℓ : ℓ < 10 ^ 6) :
    sampleIdealBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (ℓ := ℓ) (w := w) (fsAuthCapK ℓ) 6 (fsRouterOpW ℓ w Pt) ≤
      140000 * ℓ + 5410000000000 := by
  have hnB : CryptoGames.CBC.nBlocks ℓ ≤ 62500 := by dsimp only [CryptoGames.CBC.nBlocks]; omega
  obtain ⟨hinit, happ, hu64, hlhdr1, hlhdr2⟩ :=
    sampleIdeal_small_cap_le (w := w) (cap := fsAuthCapK ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) hℓ
  have hmul := (Nat.mul_le_mul hnB happ).trans (by norm_num : 62500 * 86300000 ≤ 5395000000000)
  have hlhdr := max_le hlhdr1 hlhdr2
  have hser : Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL
      (Γ := [.prod ReductionDsl.wireSignalHdrT (ReductionDsl.B 32)]) w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        (fsAuthCapK ℓ) (maxWNat w) (fsRouterOpW ℓ w Pt))
      (.cons (Computational.Proofs.WordRAM.Session.RouterMacroCerts.wireSignalHdrShp (fsAuthCapK ℓ),
        (fsAuthCapK ℓ + 2, fsAuthCapK ℓ)) .nil)
      (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr ℓ Pt C encT)) ≤
      140000 * ℓ + 4500000000 := by
    refine (signalEncodeSerOnly_cap_le (fsAuthCapK ℓ)).trans ?_
    have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
    dsimp only [fsAuthCapK]; rw [hc23]; omega
  dsimp only [sampleIdealBudget]
  exact (Nat.add_le_add (Nat.add_le_add hinit hmul)
    (Nat.add_le_add hu64 (Nat.add_le_add hlhdr hser))).trans (by norm_num; omega)

private theorem slotKeyBudget_cap_le {ℓ w q qR capK : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (_hqR : qR ≤ 2 * q + 2)
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    (tailCtx : AEnv (Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx
      (Computational.Proofs.ReductionDsl.FsAtomicBundles.slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ)) :
    slotKeyBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (w := w) capK (2 * q + 2) qR 6 6 (fsRouterOpW ℓ w Pt) tailCtx ≤
      2000000 * (q + 2) + 5000000 := by
  have hmin : min (2 * qR + 4) (2 * q + 2 + 1) ≤ 2 * q + 3 := Nat.min_le_right _ _
  dsimp only [slotKeyBudget, Computational.Proofs.ReductionDsl.FsAtomicMacros.compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.slotSwMacroBundle,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
    Computational.Proofs.ReductionDsl.FsAtomicOps.eqSaltExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym]
  dsimp_router_fast
  simp_router_fast
  omega

private theorem minK_div_le {ℓ w n : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) :
    min (fsAuthCapK ℓ / 9) ((fsAuthCapIn ℓ n + 72) / 9) / w ≤ 80000 := by
  have h1 : min (fsAuthCapK ℓ / 9) ((fsAuthCapIn ℓ n + 72) / 9) ≤ fsAuthCapK ℓ / 9 := Nat.min_le_left _ _
  have h2 : (fsAuthCapK ℓ / 9) / w ≤ (fsAuthCapK ℓ / 9) / 64 := Nat.div_le_div_left hw64 (by decide)
  have h3 : (fsAuthCapK ℓ / 9) / 64 ≤ 80000 := by dsimp only [fsAuthCapK]; omega
  exact (Nat.div_le_div_right h1).trans (h2.trans h3)

private theorem eqSlotAd_cap_le {ℓ w capK capQ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (hminK : min (capK / 9) (capQ / 9) / w ≤ 80000) :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        capQ (maxWNat w) (fsRouterOpW ℓ w Pt))
      (.cons (slotAdShp capK (maxWNat w), slotAdShp capQ (maxWNat w)) .nil)
      (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr ℓ Pt C encT
          (.fst (.var .zero)) (.snd (.var .zero)))) ≤ 250000000 := by
  dsimp only [ Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk]
  dsimp_router_fast
  simp_router_fast
  omega

private theorem aWorkL_lift_var {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (ε : AEnv Γ) (v : Var Γ t) :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε
      (liftFsExpr (C := C) (encT := encT) (.var v)) = 0 := rfl

private theorem aWorkL_lift_pair {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (ε : AEnv Γ)
    (a : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) Γ t)
    (b : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) Γ u) :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr (.pair a b)) =
      Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr a) +
        Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr b) := rfl

private theorem aWorkL_lift_fst {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (ε : AEnv Γ)
    (a : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) Γ (.prod t u)) :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr (.fst a)) =
      Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr a) := rfl

private theorem aWorkL_lift_snd {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (ε : AEnv Γ)
    (a : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) Γ (.prod t u)) :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr (.snd a)) =
      Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr a) := rfl

private theorem aWorkL_lift_and {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))}
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (ε : AEnv Γ)
    (a b : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) Γ .bool) :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr (.and a b)) =
      Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr a) +
        Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr b) := rfl

private theorem aWorkL_lift_letE {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (ε : AEnv Γ)
    (e : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) Γ t)
    (b : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) (t :: Γ) u) :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr (.letE e b)) =
      Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H ε (liftFsExpr e) +
        Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H
          (.cons (Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL w H ε
            (liftFsExpr e)).1 ε)
          (liftFsExpr b) := rfl

private theorem aExprL_fst_var {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (ε : AEnv Γ) (v : Var Γ t) :
    (Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL w H ε
      (liftFsExpr (C := C) (encT := encT) (.var v))).1 = ε.get v := rfl

private theorem aExprL_fst_pair {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (ε : AEnv Γ)
    (a : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) Γ t)
    (b : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) Γ u) :
    (Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL w H ε (liftFsExpr (.pair a b))).1 =
      ((Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL w H ε (liftFsExpr a)).1,
       (Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL w H ε (liftFsExpr b)).1) := rfl

private theorem aExprL_fst_fst {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (ε : AEnv Γ)
    (a : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) Γ (.prod t u)) :
    (Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL w H ε (liftFsExpr (.fst a))).1 =
      (Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL w H ε
        (liftFsExpr a)).1.1 := rfl

private theorem aExprL_fst_snd {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (ε : AEnv Γ)
    (a : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) Γ (.prod t u)) :
    (Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL w H ε (liftFsExpr (.snd a))).1 =
      (Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL w H ε
        (liftFsExpr a)).1.2 := rfl

private theorem aWorkL_opPure_step {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (p : ReductionDsl.AtomicPureOp)
    (e : Expr (ReductionDsl.atomicFsOps ℓ Pt C encT) Γ (p.dom ℓ Pt)) :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        capK capN (fsRouterOpW ℓ w Pt)) ε
      (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.opPure ℓ Pt C encT p e)) =
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        capK capN (fsRouterOpW ℓ w Pt)) ε (liftFsExpr e) +
    fsPureOpW ℓ w Pt p
      (Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL w
        (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
          capK capN (fsRouterOpW ℓ w Pt)) ε (liftFsExpr e)).1 := rfl

private theorem wkTop1_eqWireSaltCt_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr.wkTop1 (Γ := Γ)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr ℓ Pt C encT
        (Γ := [.prod ReductionDsl.wireSaltCtT ReductionDsl.wireSaltCtT])
        (.fst (.var .zero)) (.snd (.var .zero))) =
    Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr ℓ Pt C encT
      (.fst (.var .zero)) (.snd (.var .zero)) := rfl

private theorem eqWireSaltCt_anyCtx_cap_le {ℓ w capK capQ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (hminK : min (capK / 9) (capQ / 9) / w ≤ 80000)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ε : AEnv Γ) :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        capQ (maxWNat w) (fsRouterOpW ℓ w Pt))
      (.cons (wireSaltCtShp capK, wireSaltCtShp capQ) ε)
      (liftFsExpr
        (Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr ℓ Pt C encT
          (.fst (.var .zero)) (.snd (.var .zero)))) ≤ 140000000 := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr]
  simp only [aWorkL_lift_letE, aWorkL_lift_and, aWorkL_opPure_step,
    aWorkL_lift_var, aWorkL_lift_pair, aWorkL_lift_fst, aWorkL_lift_snd,
    aExprL_fst_var, aExprL_fst_pair, aExprL_fst_fst, aExprL_fst_snd]
  dsimp only [fsPureOpW, sessPureHooks,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.overrideHooks,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.setBaseE,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.ofCapAndNat,
    Shp.max, Shp.zero, wireSaltCtShp, ofCaps]
  simp only [aenv_get_zero, PNat.val_ofNat,
    Nat.zero_add, Nat.add_zero]
  omega

private theorem eqWireSaltCt_cap_le {ℓ w capK capQ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (hminK : min (capK / 9) (capQ / 9) / w ≤ 80000) :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        capQ (maxWNat w) (fsRouterOpW ℓ w Pt))
      (.cons (wireSaltCtShp capK, wireSaltCtShp capQ) .nil)
      (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr ℓ Pt C encT
          (.fst (.var .zero)) (.snd (.var .zero)))) ≤ 150000000 :=
  (eqWireSaltCt_anyCtx_cap_le hminK .nil).trans (by omega)

private theorem aWorkL_findInTransitAtomE {ℓ w qSim : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey)
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (capK uMax capQ : ℕ) :
    let qryTy : Ty (atomicSig ℓ Pt) := .prod ReductionDsl.fig8PubAdT lctT
    let qryShp : Shp qryTy := (Computational.Proofs.WordRAM.Session.RouterMacroCerts.fig8PubAdShp
      (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w),
      (maxWNat w, wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ))
    let topTy : Ty (atomicSig ℓ Pt) := .prod (RouterQuerySessOK.HybHsAtomTy ℓ Pt) qryTy
    let topShp : Shp topTy := (RouterQuerySessOK.hybHsShp capK uMax (maxWNat w), qryShp)
    let env3 := AEnv.cons (t := RouterQuerySessOK.HybRecAtomTy ℓ Pt) (hybRecShp capK (maxWNat w))
      (AEnv.cons (t := qryTy) qryShp (AEnv.cons (t := topTy) topShp .nil))
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H (AEnv.cons (t := topTy) topShp .nil)
      (RouterQuerySessOK.findInTransitAtomE (idOf := idOf) qSim) =
      min qSim uMax *
        (Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H
          (AEnv.cons (t := .prod ReductionDsl.fig8PubAdT ReductionDsl.fig8PubAdT)
            (Computational.Proofs.WordRAM.Session.RouterMacroCerts.fig8PubAdShp capK (maxWNat w),
             Computational.Proofs.WordRAM.Session.RouterMacroCerts.fig8PubAdShp capQ (maxWNat w)) env3)
          (liftFsExpr (Expr.wkTop1 (Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr ℓ Pt C encT
              (.fst (.var .zero)) (.snd (.var .zero))))) +
         Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H
          (AEnv.cons (t := .prod ReductionDsl.wireSaltCtT ReductionDsl.wireSaltCtT)
            (wireSaltCtShp capK, wireSaltCtShp capQ) env3)
          (liftFsExpr (Expr.wkTop1 (Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr ℓ Pt C encT
              (.fst (.var .zero)) (.snd (.var .zero)))))) := by
  intro qryTy qryShp topTy topShp env3
  dsimp only [RouterQuerySessOK.findInTransitAtomE, CryptoGames.FSAEAD.Thm5.Costed.findInTransitBody,
    CryptoGames.FSAEAD.Thm5.Costed.recMatchesE,
    CryptoGames.FSAEAD.Thm5.Costed.hsInTransit,
    CryptoGames.FSAEAD.Thm5.Costed.eqAdE,
    CryptoGames.FSAEAD.Thm5.Costed.eqCE,
    CryptoGames.FSAEAD.Thm5.Costed.recAd,
    CryptoGames.FSAEAD.Thm5.Costed.recCt,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.prgZeroMacroBundle,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.hybOpMacro,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.hybBaseTy,
    Computational.Proofs.ReductionDsl.MacroLift.mapTy,
    CryptoGames.PRG.Costed.prgOps,
    SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaOps,
    Ops.sum, Sum.elim, liftFsExpr,
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL,
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL,
    RouterQuerySessOK.hybHsShp, hybRecShp, topShp, qryShp, env3, Expr.v0, Expr.v1]
  simp only [aenv_get_zero, aenv_get_succ, Nat.zero_add]

private theorem findInTransit_cap_le {ℓ w q qR capK capQ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (hminK : min (capK / 9) (capQ / 9) / w ≤ 80000) :
    findInTransitAsymBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) (w := w) capK capQ (2 * q + 2) qR
      (fsRouterOpW ℓ w Pt) ≤ 800000000 * (q + 2) := by
  have hminLoop : min (2 * qR + 4) (2 * q + 2) ≤ 2 * (q + 2) := (Nat.min_le_right _ _).trans (by omega)
  dsimp only [findInTransitAsymBudget]
  rw [aWorkL_findInTransitAtomE]
  refine (Nat.mul_le_mul hminLoop (m₂ := 250000000 + 140000000) (Nat.add_le_add ?_ ?_)).trans (by omega)
  · dsimp only [ Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
      Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr,
      Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
      Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
      Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
      Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk]
    dsimp_router_fast
    simp_router_fast
    omega
  · rw [wkTop1_eqWireSaltCt_eq]
    exact eqWireSaltCt_anyCtx_cap_le hminK _

private theorem aWorkL_any_eq_find {ℓ w qSim : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey)
    (H : Computational.Proofs.WordRAM.Session.LiftReExprSOK.LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (capK uMax capQ : ℕ) :
    let qryTy : Ty (atomicSig ℓ Pt) := .prod ReductionDsl.fig8PubAdT lctT
    let qryShp : Shp qryTy := (Computational.Proofs.WordRAM.Session.RouterMacroCerts.fig8PubAdShp
      (ℓ := ℓ) (Pt := Pt) capQ (maxWNat w),
      (maxWNat w, wireSaltCtShp (ℓ := ℓ) (Pt := Pt) capQ))
    let topTy : Ty (atomicSig ℓ Pt) := .prod (RouterQuerySessOK.HybHsAtomTy ℓ Pt) qryTy
    let topShp : Shp topTy := (RouterQuerySessOK.hybHsShp capK uMax (maxWNat w), qryShp)
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H (AEnv.cons (t := topTy) topShp .nil)
      (RouterQuerySessOK.anyInTransitAtomE (idOf := idOf) qSim) =
      Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w H (AEnv.cons (t := topTy) topShp .nil)
        (RouterQuerySessOK.findInTransitAtomE (idOf := idOf) qSim) := by
  intro qryTy qryShp topTy topShp
  dsimp only [RouterQuerySessOK.anyInTransitAtomE, RouterQuerySessOK.findInTransitAtomE,
    CryptoGames.FSAEAD.Thm5.Costed.anyInTransitBody,
    CryptoGames.FSAEAD.Thm5.Costed.findInTransitBody,
    CryptoGames.FSAEAD.Thm5.Costed.hsInTransit,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.prgZeroMacroBundle,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.hybBaseTy,
    Computational.Proofs.ReductionDsl.MacroLift.mapTy,
    liftFsExpr,
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL,
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aExprL,
    RouterQuerySessOK.hybHsShp, topShp, qryShp, Expr.v0, Expr.v1]

private theorem anyInTransit_cap_le {ℓ w q qR capK capQ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (hminK : min (capK / 9) (capQ / 9) / w ≤ 80000) :
    anyInTransitAsymBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) (w := w) capK capQ (2 * q + 2) qR
      (fsRouterOpW ℓ w Pt) ≤ 800000000 * (q + 2) :=
by
  dsimp only [anyInTransitAsymBudget]
  rw [aWorkL_any_eq_find]
  exact findInTransit_cap_le idOf hminK

private theorem eqPlain_cap_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    eqPlainBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (w := w) cap (fsRouterOpW ℓ w Pt) ≤ 200 * ℓ + 1000000 := by
  dsimp only [eqPlainBudget, Computational.Proofs.ReductionDsl.FsAtomicOps.eqPlainExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure]
  dsimp_router_fast
  simp_router_fast
  omega

private theorem eqSalt_cap_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    Computational.Proofs.WordRAM.Session.LiftReExprSOK.aWorkL w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        cap (maxWNat w) (fsRouterOpW ℓ w Pt))
      (.cons ((cap + 2, cap), (cap + 2, cap)) .nil)
      (liftFsExpr (Computational.Proofs.ReductionDsl.FsAtomicOps.eqSaltExpr ℓ Pt C encT
          (.fst (.var .zero)) (.snd (.var .zero)))) ≤ 300000 := by
  dsimp only [ Computational.Proofs.ReductionDsl.FsAtomicOps.eqSaltExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure]
  dsimp_router_fast
  simp_router_fast
  omega

private theorem genUpTo_cap_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    genUpToBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (w := w) cap 6 (fsRouterOpW ℓ w Pt) ≤ 310000000000 := by
  have hprg := prgGenOpBudget_cap_le (ℓ := ℓ) (w := w) (capK := cap) (Pt := Pt)
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hmf : maxForwardJumps = 25000 := rfl
  dsimp only [genUpToBudget, genStepKcBudget]
  rw [hmf]
  generalize prgGenOpBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
    (w := w) cap (fsRouterOpW ℓ w Pt) = bPrg at hprg ⊢
  omega

private theorem fsFwdBudget_tr_le (ℓ n q : ℕ) : fsFwdBudget ℓ n q .tr ≤ 12000 * ℓ + 4000000000 := by
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  dsimp only [fsFwdBudget, fsAuthCapK]; rw [h23, h25]; omega

private theorem fsFwdBudget_ch_le (ℓ n q : ℕ) : fsFwdBudget ℓ n q .ch ≤ 20000 * ℓ + 6000000000 := by
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  dsimp only [fsFwdBudget, fsAuthCapK]; rw [h23, h25]; omega

private theorem fsFwdBudget_dl_le (ℓ n q : ℕ) : fsFwdBudget ℓ n q .dl ≤ 330 * n + 7000 * ℓ + 3200000000 := by
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  dsimp only [fsFwdBudget, fsAuthCapIn]; rw [h23, h25]; omega

private theorem fsBsome_le_bound (ℓ n : ℕ) : fsBsome ℓ n ≤ 415 * n + 63000 * ℓ + 2000000000 := by
  have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have hd1 : 288 * ((2 * n + 36 * ℓ + 8388608 + 72) / 288) ≤ 2 * n + 36 * ℓ + 8388680 := Nat.mul_div_le _ 288
  have hd2 : 576 * ((2 * n + 36 * ℓ + 8388608 + 72 + 74) / 576) ≤ 2 * n + 36 * ℓ + 8388754 := Nat.mul_div_le _ 576
  dsimp only [fsBsome, fsAuthCapIn]; rw [hc23]; linarith

private theorem parse_bound_step {ℓ n x : ℕ}
    (hx : x ≤ 1377 * (6 * ((fsAuthCapIn ℓ n + 72) / 288) + ℓ / 32 + 500)) : x ≤ 60 * n + 1100 * ℓ + 260000000 := by
  have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have hd1 : 288 * ((2 * n + 36 * ℓ + 8388608 + 72) / 288) ≤ 2 * n + 36 * ℓ + 8388680 := Nat.mul_div_le _ 288
  have hd32 : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
  dsimp only [fsAuthCapIn] at hx; rw [hc23] at hx; linarith

private theorem pub_bound_step {ℓ n x : ℕ} (hx : x ≤ 1377 * (6 * (fsAuthCapIn ℓ n / 288) + ℓ / 32 + 500)) :
    x ≤ 60 * n + 1100 * ℓ + 260000000 := by
  have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have hd1 : 288 * ((2 * n + 36 * ℓ + 8388608) / 288) ≤ 2 * n + 36 * ℓ + 8388608 := Nat.mul_div_le _ 288
  have hd32 : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
  dsimp only [fsAuthCapIn] at hx; rw [hc23] at hx; linarith

theorem fsOuterRouterBudget_holds {ℓ w n q qR : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hqR : qR ≤ 2 * q + 2) :
    FsOuterRouterBudget ℓ n q
      (fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        ℓ w n q qR Pt idOf) := by
  have hCapMax : max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) = fsAuthCapIn ℓ n + 72 :=
    Nat.max_eq_right (by dsimp only [fsAuthCapK, fsAuthCapIn]; omega)
  have hPrg := prgGenOpBudget_cap_le (ℓ := ℓ) (w := w) (capK := fsAuthCapK ℓ) (Pt := Pt)
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hGen := genUpTo_cap_le (ℓ := ℓ) (w := w) (cap := fsAuthCapK ℓ) (Pt := Pt)
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hKE := aeadKEnc_fs_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) idOf
  have hRE := aeadREncBudget_fs_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) idOf
  have hIdeal := sampleIdealBudget_fs_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) hℓ
  have hKeyEnc := slotKeyBudget_cap_le (ℓ := ℓ) (w := w) (q := q) (qR := qR) (capK := fsAuthCapK ℓ)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf hqR
    (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain)])
    (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ)) .nil)
  have hKeyDec := slotKeyBudget_cap_le (ℓ := ℓ) (w := w) (q := q) (qR := qR) (capK := fsAuthCapK ℓ)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf hqR
    (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ)])
    (.cons (slotAdShp (fsAuthCapIn ℓ n + 72) (maxWNat w), wireSaltCtShp (fsAuthCapIn ℓ n + 72)) .nil)
  have hPub2 := pub_bound_step (lPubZeroBudget_fs_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (fsAuthCapIn ℓ n))
  have hParse2 := parse_bound_step (aeadKDecParseBudget_cap_le (ℓ := ℓ) (w := w)
    (capK := fsAuthCapK ℓ) (capQ := fsAuthCapIn ℓ n + 72) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam))
  have hRDec := aeadRDecOfKdBudget_cap_le (ℓ := ℓ) (w := w) (capQ := fsAuthCapIn ℓ n + 72)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
    (Bkd := aeadKDecParseBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72)
      (fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt) +
      fsBsome ℓ n)
  have hminK := minK_div_le (n := n) hw64 hℓ
  have hBeqA := eqSlotAd_cap_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) hminK
  have hBeqC := eqWireSaltCt_cap_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) hminK
  have hFind := findInTransit_cap_le (ℓ := ℓ) (q := q) (qR := qR) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) idOf hminK
  have hAny := anyInTransit_cap_le (ℓ := ℓ) (q := q) (qR := qR) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) idOf hminK
  have hEqPl := eqPlain_cap_le (ℓ := ℓ) (w := w) (cap := fsAuthCapK ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hBeqS := eqSalt_cap_le (ℓ := ℓ) (w := w) (cap := fsAuthCapK ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hBsome := fsBsome_le_bound ℓ n
  have hCs : fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf .cs ≤ 60000000 * (q + 2) := by
    have hFwd : fsFwdBudget ℓ n q .cs ≤ 300000 := le_rfl
    have hmul : (2 * qR + 4) * prgGenOpBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) (w := w) (fsAuthCapK ℓ) (fsRouterOpW ℓ w Pt) ≤
        (4 * (q + 2)) * 12000000 := Nat.mul_le_mul (by omega) hPrg
    dsimp only [fsRouterMacroQBudget, routerQueryMacroBudgetOfKd, routerQueryLocalBudgetOfKd,
      senderKeyBudget, chainFromBudget]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hTr : fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf .tr ≤ 550000 * ℓ + 4000000 * (q + 2) + 5800000000000 := by
    have hFwd := fsFwdBudget_tr_le ℓ n q
    dsimp only [fsRouterMacroQBudget, routerQueryMacroBudgetOfKd, routerQueryLocalBudgetOfKd,
      realTrStepBudget, slotTrStepBudget, encIdxRealBudget, encIdxSlotBudget,
      RouterQuerySessOK.slotOtccaAsymBudget, slotOtccaOfKdBudget, slotSaltEncBudget]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hCh : fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf .ch ≤ 550000 * ℓ + 4000000 * (q + 2) + 5800000000000 := by
    have hFwd := fsFwdBudget_ch_le ℓ n q
    dsimp only [fsRouterMacroQBudget, routerQueryMacroBudgetOfKd, routerQueryLocalBudgetOfKd,
      realTrStepBudget, slotTrStepBudget, encIdxRealBudget, encIdxSlotBudget,
      RouterQuerySessOK.slotOtccaAsymBudget, slotOtccaOfKdBudget, slotSaltEncBudget]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hSlotOtcca : slotOtccaOfKdBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (w := w) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72)
      (2 * q + 2) qR 6 6
      (aeadKDecParseBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) (fsRouterOpW ℓ w Pt) + fsBsome ℓ n)
      (fsRouterOpW ℓ w Pt) .dec ≤
      475 * n + 65000 * ℓ + 2000000 * (q + 2) + 2700000000 := by
    dsimp only [slotOtccaOfKdBudget, slotSaltDecOfKdBudget]
    linarith
  have hDl : fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf .dl ≤ 540 * n + 90000 * ℓ + 900000000 * (q + 2) + 410000000000 := by
    have hFwd := fsFwdBudget_dl_le ℓ n q
    dsimp only [fsRouterMacroQBudget, routerQueryMacroBudgetOfKd, routerQueryLocalBudgetOfKd]
    rw [hCapMax]
    dsimp only [realDlStepOfKdBudget, slotDlStepOfKdBudget, receiveRealOfKdBudget,
      receiveSlotOfKdBudget, decIdxSlotOfKdBudget]
    have hDecMax : max (slotOtccaOfKdBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (lam := lam) (w := w) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) (2 * q + 2) qR 6 6
          (aeadKDecParseBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
            w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) (fsRouterOpW ℓ w Pt) + fsBsome ℓ n)
          (fsRouterOpW ℓ w Pt) .dec)
        (aeadRDecOfKdBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
          (w := w) (fsAuthCapIn ℓ n + 72)
          (aeadKDecParseBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
            w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) (fsRouterOpW ℓ w Pt) + fsBsome ℓ n)
          (fsRouterOpW ℓ w Pt)) ≤
        475 * n + 65000 * ℓ + 2000000 * (q + 2) + 2700000000 :=
      max_le hSlotOtcca (by linarith)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hIj : fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf .ij ≤ 540 * n + 90000 * ℓ + 900000000 * (q + 2) + 410000000000 := by
    have hFwd : fsFwdBudget ℓ n q .ij ≤ 330 * n + 7000 * ℓ + 3200000000 := fsFwdBudget_dl_le ℓ n q
    dsimp only [fsRouterMacroQBudget, routerQueryMacroBudgetOfKd, routerQueryLocalBudgetOfKd]
    rw [hCapMax]
    dsimp only [realIjStepOfKdBudget, slotIjStepOfKdBudget, receiveRealOfKdBudget,
      receiveSlotOfKdBudget, decIdxSlotOfKdBudget]
    have hDecMax : max (slotOtccaOfKdBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (lam := lam) (w := w) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) (2 * q + 2) qR 6 6
          (aeadKDecParseBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
            w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) (fsRouterOpW ℓ w Pt) + fsBsome ℓ n)
          (fsRouterOpW ℓ w Pt) .dec)
        (aeadRDecOfKdBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
          (w := w) (fsAuthCapIn ℓ n + 72)
          (aeadKDecParseBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
            w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) (fsRouterOpW ℓ w Pt) + fsBsome ℓ n)
          (fsRouterOpW ℓ w Pt)) ≤
        475 * n + 65000 * ℓ + 2000000 * (q + 2) + 2700000000 :=
      max_le hSlotOtcca (by linarith)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have h18 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have h35 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  have h42 : (2 : ℕ) ^ 42 = 4398046511104 := by norm_num
  have hMaxAll : max (max (fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
          ℓ w n q qR Pt idOf .tr)
        (fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
          ℓ w n q qR Pt idOf .ch))
      (max (fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
          ℓ w n q qR Pt idOf .dl)
        (fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
          ℓ w n q qR Pt idOf .ij)) ≤
      540 * n + 550000 * ℓ + 900000000 * (q + 2) + 5800000000000 :=
    max_le (max_le (hTr.trans (by linarith)) (hCh.trans (by linarith)))
      (max_le (hDl.trans (by linarith)) (hIj.trans (by linarith)))
  dsimp only [FsOuterRouterBudget, fsOuterStepOverhead, outerDFXS]
  rw [h18, h20, h35, h42]
  linarith

end ConcreteRouterCert
/-! ## §3.2. `FsHooksSubstSOK` for `hooksFSMultiC` & `.corrupt` Match-Preserving Subroutine -/

end Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK
