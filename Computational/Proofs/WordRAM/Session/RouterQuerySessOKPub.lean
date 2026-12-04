/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK  -- proof-setup: allow-public-import BaseSampBounds, SessOK.liftPureOp, and RouterMacroCerts types appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstOK, SubstSrcOK, and fsMultiSampMacro_subst_sessOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSessOK  -- proof-setup: allow-public-import kitSessTriple_substQueryRed and kitSessTriple_compileFsMultiAtomic appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthPkg  -- proof-setup: allow-public-import RouterQueryCert appears in exported signatures
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen

public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKEncDec  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKTrCh  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKDl  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates

/-!
# SR-10 Router Query Certificates — `RouterQuerySessOKPub`

**Not trusted.** §4 `lPubOfExpr`, `runLazyPubSess_sessOK_le`, `routerQueryMacro_sessOK`, `RouterQueryCert`, & Regime Witnesses (split from `RouterQuerySessOK` to keep every module well below 540s).
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase BV128 BV256 Comp Env Expr FSAEADTag Iface Ops
  OTCCATag PlainT Sig Ty UniformSamplerTag Var atomicBaseSamplers atomicFig8Ops atomicFsOps
  atomicSessionOps atomicSig coinOnlyBaseIface derivedMsgKeysT fig8HdrT fig8PubAdT
  fsRecvStT fsRrT fsSendStT fsaeadHeaderIface lctT liftRen lpubT slotAdT slotOtccaTargetIface
  U64 unifSamplers wireSaltCtT wireSignalHdrT)

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOKPub

open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork exprWork_le_cost_on
  foldrX_le_mul loopX_le_mul)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy hybOpMacro multiMacroBundle
  prgZeroMacroBundle slotSwMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp
  compilePureExpr mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqPlainExpr eqSaltExpr
  eqSlotAdExpr eqWireSaltCtExpr exprWkTop1 lHeaderExpr lPubOfExpr opPtEncPk opPure opSym pkLitExpr
  saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiAtomic
  compileFsMultiDFAtomic emptySaltSlotAtomExpr ensureSessInit envFst2 envId1 envSwapFst2 exprWk1
  fsMultiPureAuxBundle fsMultiSampMacro fsaeadMultiAtomicIface hybSessStTy initHybSessStExpr
  initRealSessComp initRouterStExpr initSlotSessComp liftBaseSamp liftEnv1 liftEnvFst
  liftFsCoinComp liftFsExpr liftFsSlotComp liftNoQuerySlotComp liftSlotHybStep mapRrWithPubExpr
  realChStep realCrStep realCsStep realDlStep realEntryTy realIjStep realTrStep renEmpty renId1
  renId2 renSwap2 renUnit2 routerQueryMacro routerStTy runLazyPubSess saltSlotStAtomTy slotChStep
  slotCrStep slotCsStep slotDlStep slotEntryTy slotIjStep slotOtccaImpl slotSessStTy slotTrStep
  evalEnvMap evalEnvMap_liftEnv1 evalEnvMap_liftEnv2 evalEnvMap_liftEnvFst liftEnv2
  substExpr substExpr_eval substQueryComp substQueryRed toFsTag)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_ret_of_qFree liftReX
  SessOK.liftRe_bind SessOK.liftRe_caseOpt SessOK.liftRe_query SessOK.liftRe_ret
  SessOK.liftRe_sample_bool)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReExprSOK (LiftOpHooks aExprL aWorkL liftReE_sound
  mkFig8CapHooks)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_caseOpt_any
  SessOK.liftRe_caseSum_any SessOK.liftRe_ite_any SessOK.liftRe_iter_any
  SessOK.liftRe_renameM SessOK.liftRe_sample_bv128 SessOK.liftRe_sample_bv256 SessOK.ret_dest)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget HybSessInv
 RouterHooks RouterStInv SaltSlotInv SlotSessInv aeadKDecExpr_sessOK aeadKEncExpr_sessOK
 bits_maxWNat chainGenExpr_sessOK ensureSessInit_sessOK
 eqPlainExpr_sessOK eqSaltExpr_sessOK 
 fig8PubAdShp hybRecShp initRealSessComp_sessOK 
 initSlotSessComp_sessOK lPubOfExpr_sessOK le_maxWNat_of_fits lpubShp 
 maxWNat ofCaps ofCaps_le pow2_ge_mul_sq saltOfSlotAdExpr_sessOK 
 sampleMsgKeyComp_sessOK sampleU64Comp_sessOK sat_bv128 sat_bv256 sat_pk sat_plain sat_u32
 sat_u64 sat_u8 signalEncodeSerOnlyExpr_sessOK slotAdShp wireSaltCtShp wireSignalHdrShp
 lHeaderExpr_sessOK SessOK.liftReE_letE SessOK.liftReE_renameM SessOK.liftReE_wkTop1
 SessOK.liftRe_renId1 SessOK.liftRe_renId2)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SessOK.liftRe_callBinary SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftBaseSamp_ok SessOK.liftReE_pair
 SubstOK.caseOptE SubstOK.caseSumE SubstOK.iteE SubstOK.iterE SubstOK.queryE SubstOK.retE
 SubstOK.sampleE)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (BaseSampBounds SessOK.liftPureOp
 SessOK.liftReE_and SessOK.liftReE_caseOpt SessOK.liftReE_iteU SessOK.liftReE_not
 SessOK.liftReE_some liftFsExpr_renameM saltSlotShp sat_saltSlotShp_of_inv 
 sessOK_of_false valFitsW_bv128 valFitsW_bv256 valFitsW_pk valFitsW_plain valFitsW_pt valFitsW_u32)

open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (AeadKDecSessOK HybRecAtomTy
  SessOK.liftRe_ret_pure aeadKDecAsymBudget aeadKDecExpr_asym_sessOK aeadKDecExpr_joint_sessOK
  hybSessShp optMax2 pureBoundE sat_hybSessShp_of_inv)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen (HybSessInv.mono env_cons_eta
  senderKeyBudget)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKEncDec (env2_eta env3_eta env4_eta
  env5_eta sessOK_of_comp_eq)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKTrCh (realChStep_sessOK_le
  realCrStep_sessOK realCsStep_sessOK_le realTrStepBudget realTrStep_sessOK_le
  slotChStep_sessOK_le slotCrStep_sessOK slotCsStep_sessOK_le slotTrStepBudget
  slotTrStep_sessOK_le)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKDl (realDlStepOfKdBudget
  realDlStep_of_kd_sessOK_le realIjStepOfKdBudget realIjStep_of_kd_sessOK_le slotDlStepOfKdBudget
  slotDlStep_of_kd_sessOK_le slotIjStepOfKdBudget slotIjStep_of_kd_sessOK_le)

/-! ## 4. `runLazyPubSess_sessOK_le`, `baseSampBounds_sessDynKit`, & `routerQueryMacro_sessOK` -/

section RouterQuery

theorem FsMultiRouterBudget.mono_K {w K₁ K₂ u ℓ qR j : ℕ}
    (hlo : 9 * ℓ + 4096 ≤ K₁) (hK : K₁ ≤ K₂)
    (h : FsMultiRouterBudget w K₂ u ℓ qR j) :
    FsMultiRouterBudget w K₁ u ℓ qR j := by
  rcases h with ⟨h1, _, h3, h4, h5⟩
  refine ⟨h1, hlo, ?_, h4, h5⟩
  have ha : K₁ + ℓ ≤ K₂ + ℓ := Nat.add_le_add_right hK ℓ
  have hb : 8 * K₁ + ℓ + 4096 ≤ 8 * K₂ + ℓ + 4096 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hK) ℓ) 4096
  have hc : 4 * (768 * (K₁ + ℓ) + 16 * w * (8 * K₁ + ℓ + 4096)) ≤
      4 * (768 * (K₂ + ℓ) + 16 * w * (8 * K₂ + ℓ + 4096)) :=
    Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.mul_le_mul_left 768 ha)
      (Nat.mul_le_mul_left (16 * w) hb))
  exact lt_of_le_of_lt hc h3

/-- Monotonicity-enabled `RouterHooks.Sound` against `sessWireAnsA`: any dynamic query cap
`capQ ≥ capPrim` with `Fits w capQ` inherits `RouterHooks.Sound` from any `AnsPred` bounded by
`sessWireAnsA hI capPrim` on tabled primitives (since `sessWireAnsA` is monotone in its cap). -/
theorem routerHooks_sound_of_sessWireAnsA_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [MainSecurity.OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : Computational.Proofs.ReductionDsl.OpQuery.WireBij W I)
    (hw0 : 0 < w) {capPrim capQ capNat : ℕ}
    (hKlo : 8 * ℓ ≤ capPrim) (hK512 : 512 ≤ capPrim) (hPQ : capPrim ≤ capQ) (hQfit : Fits w capQ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hA_prim : ∀ g x y, A (.inl g) x y →
      Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessWireAnsA hI capPrim (.inl g) x y)
    (hpureW : ∀ (p : ReductionDsl.AtomicPureOp) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      Wd.f (.inl (.inl (.inl (.inl p)))) x ≤ opW (.inl (.inl p)) s)
    (htblW : ∀ (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (h : (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT
        decT lam (.inl (.inl o))).isSome = true) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      Wd.q (.inl ⟨.inl (.inl o), h⟩) x ≤ opW o s) :
    (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capQ capNat opW).Sound I hw0 (aEnc ℓ Pt) A Wd :=
  Computational.Proofs.WordRAM.Session.SlotOtccaSessOK.mkFig8CapHooks_sound_of_sessWireAnsA
    hI hw0 (hKlo.trans hPQ) (hK512.trans hPQ) hQfit hPt opW
    (fun g x y hy => (hA_prim g x y hy).trans hPQ)
    hpureW htblW

/-- Concrete `BaseSampBounds` witness for `sessDynKit` (`Bbool = Bs128 = Bs256 = 6`). -/
theorem baseSampBounds_sessDynKit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (M : MainSecurity.RAMMacros)
    {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (by omega)))}
    (hfin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (by omega))) Af)
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))) :
    BaseSampBounds (hw0 := by omega) Af
      (Computational.Proofs.WordRAM.Session.Fig8AstOps.sessDynKit hw64 hw192 M hfin qc).W 6 6 6 where
  wBool := le_rfl
  w128 := le_rfl
  w256 := le_rfl
  fit128 y _ := valFitsW_bv128
    (lt_of_lt_of_le (by decide : 128 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)) y
  fit256 y _ := valFitsW_bv256
    (lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)) y

section RouterImpl

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
  {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}

/-- Bounded-query `RouterStInv` pairing `u ≤ uMax + 1` with `RouterStInv capK u (maxWNat w)`.
Directly discharges all three fields (`rInit`, `rVal`, `queryOK`) of `RedFSAuthPkg.RouterQueryCert`. -/
@[expose] def RouterBoundedInv (capK uMax u : ℕ) (rSt : (routerStTy ℓ Pt).denote) : Prop :=
  u ≤ uMax + 1 ∧ RouterStInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) rSt

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem routerBoundedInv_init (capK uMax : ℕ) :
    RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax 0
      (fun _ => (false, none), fun _ => (false, none)) :=
  ⟨Nat.zero_le _, ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩⟩

theorem routerBoundedInv_valFitsW {capK uMax qR j : ℕ}
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) :
    ∀ u r, RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u r →
      ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r := by
  intro u r ⟨hu1, hreal, hslot⟩
  have hw_pos : 0 < w := by have := hBK.1; omega
  have hKFit : Fits w capK := hBK.fits_cap
  have hMaxFit : Fits w (maxWNat w) :=
    Computational.Proofs.WordRAM.Session.RouterMacroCerts.fits_maxWNat hw_pos
  have hNat4 : 4 * ((uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8) < 2 ^ w := hBK.2.2.2.1
  have hu1Fit : Fits w (uMax + 1) := by
    have : uMax + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    show uMax + 1 < 2 ^ w; omega
  have hu1LeMax : uMax + 1 ≤ maxWNat w := le_maxWNat_of_fits hu1Fit
  have hLimFit : Fits w ((uMax + 1) * (maxForwardJumps + 1)) := by
    show (uMax + 1) * (maxForwardJumps + 1) < 2 ^ w; omega
  have hRecCaps : Computational.Proofs.WordRAM.Compile.NatRange.Caps w
      (HybRecAtomTy ℓ Pt) (hybRecShp capK (maxWNat w)) :=
    Computational.Proofs.WordRAM.Session.RouterMacroCerts.caps_ofCaps
      hKFit (Nat.two_pow_pos w) hMaxFit (HybRecAtomTy ℓ Pt)
  have hHybCaps : Computational.Proofs.WordRAM.Compile.NatRange.Caps w
      (hybSessStTy ℓ Pt) (hybSessShp capK (uMax + 1) (maxWNat w)) :=
    ⟨⟨⟨⟨⟨trivial, hu1Fit⟩, ⟨hu1Fit, hLimFit⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
      ⟨⟨⟨hu1Fit, hRecCaps⟩, ⟨hu1Fit, hu1Fit⟩⟩,
        ⟨⟨hLimFit, hKFit⟩, ⟨hKFit, trivial⟩⟩⟩⟩,
     ⟨trivial, ⟨hKFit, ⟨hLimFit, ⟨hKFit, hKFit⟩⟩⟩⟩⟩
  have hSlotCaps : Computational.Proofs.WordRAM.Compile.NatRange.Caps w
      (saltSlotStAtomTy ℓ Pt) (saltSlotShp capK (uMax + 1) (maxWNat w)) :=
    ⟨⟨Computational.Proofs.WordRAM.Session.RouterMacroCerts.caps_ofCaps
        hKFit (Nat.two_pow_pos w) hMaxFit slotAdT,
      Computational.Proofs.WordRAM.Session.RouterMacroCerts.caps_ofCaps
        hKFit (Nat.two_pow_pos w) (Nat.two_pow_pos w) wireSaltCtT⟩,
     ⟨hu1Fit, ⟨hKFit, Computational.Proofs.WordRAM.Session.RouterMacroCerts.caps_ofCaps
        hKFit (Nat.two_pow_pos w) (Nat.two_pow_pos w) derivedMsgKeysT⟩⟩⟩
  refine ⟨fun s _ => ⟨trivial, ?_⟩, fun s _ => ⟨trivial, ?_⟩⟩
  · cases hs : (r.1 s).2 with
    | none => exact trivial
    | some hst =>
      exact Computational.Proofs.WordRAM.Compile.NatRange.valFitsW_of_sat (enc := aEnc ℓ Pt) w
        (hybSessStTy ℓ Pt) (hybSessShp capK (uMax + 1) (maxWNat w)) hst hHybCaps
        (sat_hybSessShp_of_inv hu1 hu1LeMax (hreal s hst hs))
  · cases hs : (r.2 s).2 with
    | none => exact trivial
    | some st =>
      refine ⟨Computational.Proofs.WordRAM.Compile.NatRange.valFitsW_of_sat (enc := aEnc ℓ Pt) w
          (hybSessStTy ℓ Pt) (hybSessShp capK (uMax + 1) (maxWNat w)) st.1 hHybCaps
          (sat_hybSessShp_of_inv hu1 hu1LeMax (hslot s st hs).1),
        fun idx _ => Computational.Proofs.WordRAM.Compile.NatRange.valFitsW_of_sat (enc := aEnc ℓ Pt) w
          (saltSlotStAtomTy ℓ Pt) (saltSlotShp capK (uMax + 1) (maxWNat w)) (st.2 idx) hSlotCaps
          (sat_saltSlotShp_of_inv ((hslot s st hs).2 idx |>.mono le_rfl hu1 le_rfl))⟩

/-- Budget for `lPubOfExpr` at blob cap `capPub`. -/
@[expose] def lPubZeroBudget (capPub : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  aWorkL w (RouterHooks capPub (maxWNat w) opW) (.cons (wireSaltCtShp capPub) .nil)
    (liftFsExpr (lPubOfExpr ℓ Pt C encT (.var .zero)))

section

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private def lPubBodyFs (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr (atomicFsOps ℓ Pt C encT) (wireSaltCtT :: Γ) (.opt lpubT) :=
  .caseOpt
    (opPure ℓ Pt C encT .signalMsgParse
      (opPure ℓ Pt C encT .bytesAppend8
        (.pair (.fst (.fst (.var .zero)))
          (opPure ℓ Pt C encT (.bytesLit 8 (List.replicate 8 0#8)) .unit))))
    .none
    (.some
      (.pair (.snd (.snd (.snd (.fst (.var .zero)))))
        (.pair (.fst (.snd (.snd (.var .zero))))
          (.pair (.snd (.var (.succ .zero)))
            (.snd (.snd (.snd (.var .zero))))))))

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem lPubOfExpr_eq_letE {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) :
    lPubOfExpr ℓ Pt C encT cV = .letE cV (lPubBodyFs ℓ Pt C encT) := rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private def lPubSndSndRen {sTy : Ty (atomicSig ℓ Pt)} :
    ∀ ⦃u⦄, Var [wireSaltCtT, wireSaltCtT] u →
      Var [wireSaltCtT, .prod fig8HdrT lctT, .prod .bool (.opt sTy)] u
  | _, .zero => .zero
  | _, .succ .zero => .zero

omit [BitCodec Pt] [SampleableType Pt] in
private theorem lPubBodyFs_ren {sTy : Ty (atomicSig ℓ Pt)} :
    liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (lPubBodyFs ℓ Pt C encT (Γ := [.prod fig8HdrT lctT, .prod .bool (.opt sTy)])) =
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (lPubBodyFs ℓ Pt C encT (Γ := [wireSaltCtT]))).renameM
      (lPubSndSndRen (sTy := sTy)) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem lPubBodyFs_qFree :
    LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
      (liftFsExpr (lPubBodyFs ℓ Pt C encT (Γ := [wireSaltCtT]))) := by
  unfold LiftQFree; rw [Computational.Proofs.WordRAM.Session.LiftReExprSOK.qFree_liftReX_eq]; rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem lPubOfExpr_var_qFree :
    LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
      (liftFsExpr (lPubOfExpr ℓ Pt C encT (Γ := [wireSaltCtT]) (.var .zero))) := by
  unfold LiftQFree; rw [Computational.Proofs.WordRAM.Session.LiftReExprSOK.qFree_liftReX_eq]; rfl

attribute [local irreducible] lPubBodyFs

/-- Lifts `lPubOfExpr (.snd (.snd (.var .zero)))` on `[.prod fig8HdrT lctT, entryTy]`, establishing
BOTH `Sat (.opt lpubT) (lpubShp (capPub + 72))` AND exact functional equality with
`(lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd ρ).2.2 .nil)`! -/
private theorem lPubOfExpr_sndSnd_eval_sessOK {sTy : Ty (atomicSig ℓ Pt)}
    {capPub uMax qR j : ℕ}
    (hBPub : FsMultiRouterBudget w capPub uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHPub : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capPub (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod fig8HdrT lctT, .prod .bool (.opt sTy)] =>
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capPub) (envHd ρ).2.2)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (lPubOfExpr ℓ Pt C encT (.snd (.snd (.var .zero))))))
      (fun ρ o =>
        Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capPub + 72)) o ∧
        o = (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd ρ).2.2 .nil))
      (lPubZeroBudget (w := w) capPub opW) := by
  let I0 := fsaeadHeaderIface ℓ Pt
  let e1 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [wireSaltCtT] (.opt lpubT) :=
    liftFsExpr (lPubOfExpr ℓ Pt C encT (.var .zero))
  let b1 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [wireSaltCtT, wireSaltCtT] (.opt lpubT) :=
    liftFsExpr (lPubBodyFs ℓ Pt C encT (Γ := [wireSaltCtT]))
  let b2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [wireSaltCtT, .prod fig8HdrT lctT, .prod .bool (.opt sTy)] (.opt lpubT) :=
    liftFsExpr (lPubBodyFs ℓ Pt C encT (Γ := [.prod fig8HdrT lctT, .prod .bool (.opt sTy)]))
  have he1_let : e1 = .letE (.var .zero) b1 := by
    change liftFsExpr (lPubOfExpr ℓ Pt C encT (.var .zero)) = _
    rw [lPubOfExpr_eq_letE]; rfl
  have h1 := lPubOfExpr_sessOK (I := I0) (hw0 := hw0) (A := Af) (Wd := Wdf) hBPub opW hHPub
  unfold liftReE at h1
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I0 hw0 e1
    (lPubOfExpr_var_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))] at h1
  have he1_eval : ∀ x0 : wireSaltCtT.denote,
      (liftReX C K Dh encPt encT decT lam b1).eval (.cons x0 (.cons x0 .nil)) =
        (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons x0 .nil) := fun x0 => by
    have hstep : (liftReX C K Dh encPt encT decT lam b1).eval (.cons x0 (.cons x0 .nil)) =
        (liftReX C K Dh encPt encT decT lam e1).eval (.cons x0 .nil) := by
      rw [he1_let]; rfl
    exact hstep.trans ((Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.liftReX_eval
      C K Dh encPt encT decT lam e1 (.cons x0 .nil)).trans
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftFsExpr_eval
        (lPubOfExpr ℓ Pt C encT (.var .zero)) (.cons x0 .nil)))
  have h1_dest : ∀ (x0 : wireSaltCtT.denote),
      Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capPub) x0 →
      ValFitsW w (aEnc ℓ Pt) wireSaltCtT x0 →
      exprFitsW w (aEnc ℓ Pt) (liftReX C K Dh encPt encT decT lam b1) (.cons x0 (.cons x0 .nil)) ∧
      exprWork (fun (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) x => Wdf.f o x)
        (liftReX C K Dh encPt encT decT lam b1) (.cons x0 (.cons x0 .nil)) ≤
        lPubZeroBudget (w := w) capPub opW ∧
      Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capPub + 72))
        ((liftReX C K Dh encPt encT decT lam b1).eval (.cons x0 (.cons x0 .nil))) := by
    intro x0 hsat hfit0
    have hd := SessOK.ret_dest h1 (.cons x0 .nil) hsat ⟨hfit0, trivial⟩
    rw [he1_let] at hd
    have hw := hd.2.1
    change 0 + exprWork _ (liftReX C K Dh encPt encT decT lam b1) (.cons x0 (.cons x0 .nil)) ≤ _ at hw
    rw [Nat.zero_add] at hw
    exact ⟨hd.1.2, hw, hd.2.2⟩
  have hb1 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [wireSaltCtT, wireSaltCtT] =>
        envHd ρ = envHd (envTl ρ) ∧ Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capPub) (envHd ρ))
      (liftReE C K Dh encPt encT decT lam I0 hw0 b1)
      (fun ρ o =>
        Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capPub + 72)) o ∧
        o = (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd ρ) .nil))
      (lPubZeroBudget (w := w) capPub opW) := by
    rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I0 hw0 b1
      (lPubBodyFs_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))]
    exact Computational.Proofs.WordRAM.Session.Fig8LiftSOK.SessOK.ret Af Wdf
      (fun ρ ⟨heq, hsat⟩ hρ => by
        rcases ρ with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩; cases heq
        exact (h1_dest x0 hsat hρ.1).1)
      (fun ρ ⟨heq, hsat⟩ hρ => by
        rcases ρ with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩; cases heq
        exact ⟨(h1_dest x0 hsat hρ.1).2.2, he1_eval x0⟩)
      (fun ρ ⟨heq, hsat⟩ hρ => by
        rcases ρ with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩; cases heq
        exact (h1_dest x0 hsat hρ.1).2.1)
  have hb2 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [wireSaltCtT, .prod fig8HdrT lctT, .prod .bool (.opt sTy)] =>
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capPub) (envHd (envTl ρ)).2.2 ∧
        (envHd ρ = (envHd (envTl ρ)).2.2 ∧
          Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capPub) (envHd ρ)))
      (liftReE C K Dh encPt encT decT lam I0 hw0 b2)
      (fun ρ o =>
        Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capPub + 72)) o ∧
        o = (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd (envTl ρ)).2.2 .nil))
      (lPubZeroBudget (w := w) capPub opW) := by
    change SessOK _ _ _ _ _ (liftReE C K Dh encPt encT decT lam I0 hw0
      (liftFsExpr (lPubBodyFs ℓ Pt C encT (Γ := [.prod fig8HdrT lctT, .prod .bool (.opt sTy)])))) _ _
    rw [lPubBodyFs_ren]
    exact SessOK.liftReE_renameM lPubSndSndRen hb1 (fun ρ' hp hρ' => by
      have hfit0 : ValFitsW w (aEnc ℓ Pt) wireSaltCtT (envHd ρ') := by
        rcases ρ' with _ | ⟨_, _⟩; exact hρ'.1
      exact ⟨.cons (envHd ρ') (.cons (envHd ρ') .nil), ⟨rfl, hp.2.2⟩,
        ⟨hfit0, hfit0, trivial⟩,
        (fun _ v => by
          rcases ρ' with _ | ⟨x0, _⟩
          cases v with
          | zero => rfl
          | succ v' =>
            cases v' with
            | zero => rfl
            | succ v'' => cases v''),
        fun y hy => by rw [← hp.2.1]; exact hy⟩)
  have hHead : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod fig8HdrT lctT, .prod .bool (.opt sTy)] =>
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capPub) (envHd ρ).2.2)
      (liftReE C K Dh encPt encT decT lam I0 hw0 (.snd (.snd (.var .zero))))
      (fun ρ ct => ct = (envHd ρ).2.2 ∧ Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capPub) ct) 0 :=
    SessOK.liftRe_ret_pure (.snd (.snd (.var .zero))) rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩; exact ⟨rfl, hp⟩)
  have hLet := SessOK.liftReE_letE
    (Q := fun (ρ : Env [.prod fig8HdrT lctT, .prod .bool (.opt sTy)]) o =>
      Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capPub + 72)) o ∧
      o = (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd ρ).2.2 .nil))
    (.snd (.snd (.var .zero))) b2 hHead hb2
  rw [lPubOfExpr_eq_letE]
  exact (sessOK_of_comp_eq hLet rfl).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

end

/-- Helper: `liftReC` of a `[.unit, sTy] → cod` handler weakened via `renUnit2` onto
`[sTy, b, .unit, entryTy]`. -/
private theorem liftRe_renUnit2 {sTy b entryTy cod : Ty (atomicSig ℓ Pt)}
    {P : sTy.denote → Prop} {Q : cod.denote → Prop} {B : ℕ}
    {m : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      [.unit, sTy] cod}
    (h : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => P (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 m)
      (fun _ y => Q y) B) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [sTy, b, .unit, entryTy] => P (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (m.renameM renUnit2))
      (fun _ y => Q y) B :=
  SessOK.liftRe_renameM renUnit2 h (fun ρ' hp hρ' => by
    have hfit0 : ValFitsW w (aEnc ℓ Pt) sTy (envHd ρ') := by
      rw [env_cons_eta ρ'] at hρ'; exact hρ'.1
    exact ⟨.cons () (.cons (envHd ρ') .nil), hp, ⟨trivial, hfit0, trivial⟩,
      (fun _ v => by
        rcases ρ' with _ | ⟨x0, _ | ⟨x1, _ | ⟨⟨⟩, _ | ⟨x3, _ | _⟩⟩⟩⟩
        cases v with
        | zero => rfl
        | succ v' =>
          cases v' with
          | zero => rfl
          | succ v'' => cases v''),
      fun _ hy => hy⟩)

/-- Input shape precondition for non-target (`x.1 ≠ j`) router queries at session cap `capK` and
incoming ciphertext cap `capIn`. -/
@[expose] def LocalRouterIn (capK capIn : ℕ) :
    (g : FSHdrTag) → ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote → Prop
  | .tr, x2 =>
      Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (x2.1, x2.2.1) ∧
      Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) x2.2.2
  | .ch, x2 =>
      Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (x2.1, x2.2.1.1) ∧
      Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) x2.2.1.2 ∧
      Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) x2.2.2.2
  | .cs, _ | .cr, _ => True
  | .dl, x2 | .ij, x2 =>
      Sat (aEnc ℓ Pt) fig8HdrT (ofCaps (max capK (capIn + 72)) 0 (maxWNat w) fig8HdrT) x2.1 ∧
      Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capIn) x2.2

/-- Output shape + `lPubOfExpr` functional postcondition for non-target (`x.1 ≠ j`) router queries. -/
@[expose] def LocalRouterOut (capK capIn : ℕ) :
    (g : FSHdrTag) → ℕ →
      ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop
  | .tr, u, _, y1 | .ch, u, _, y1 =>
      Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) y1
  | .cs, _, _, y1 =>
      Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) y1
  | .cr, _, _, y1 =>
      y1 = none
  | .dl, u, x2, y1 | .ij, u, x2, y1 =>
      Sat (aEnc ℓ Pt) (.opt (ReductionDsl.fsRrT (.prod lpubT PlainT)))
        ((), ((u + 1) * (maxForwardJumps + 1), (lpubShp (capIn + 72), (capK + 2, capK)))) y1 ∧
      (∀ idx mo, y1 = some (.inr (idx, mo)) → idx ≤ (u + 1) * (maxForwardJumps + 1)) ∧
      (∀ idx pv pl, y1 = some (.inr (idx, some (pv, pl))) →
        (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons x2.2.2 .nil) = some pv)

/-- Per-tag dynamic cost budget of `runLazyPubSess` given step budgets. -/
@[expose] def stepLazyBudget (capIn Binit Btr Bch Bcs Bdl Bij : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : FSHdrTag → ℕ
  | .tr => Binit + Btr
  | .ch => Binit + Bch
  | .cs => Binit + Bcs
  | .cr => Binit
  | .dl => lPubZeroBudget (w := w) capIn opW + (Binit + Bdl)
  | .ij => lPubZeroBudget (w := w) capIn opW + (Binit + Bij)

private theorem runLazyPubSess_pair_arm {sTy domT argT : Ty (atomicSig ℓ Pt)}
    {SInv : ℕ → sTy.denote → Prop}
    {PIn : domT.denote → Prop} {PArg : argT.denote → Prop} {QOut : (Ty.opt lctT).denote → Prop}
    {u Binit Bstep : ℕ}
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    {eArg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [sTy, .opt sTy, domT, .prod .bool (.opt sTy)] argT}
    {stepS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [argT, sTy] (.prod (.opt lctT) sTy)}
    (hb : pureBoundE eArg = some 0)
    (hArg : ∀ ρ : Env [sTy, .opt sTy, domT, .prod .bool (.opt sTy)],
      PIn (envHd (envTl (envTl ρ))) → PArg (eArg.eval ρ))
    (hInit : SessOK w (aEnc ℓ Pt) Af Wdf (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 mkInit)
      (fun _ s => SInv u s) Binit)
    (hStep : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [argT, sTy] => PArg (envHd ρ) ∧ SInv u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 stepS)
      (fun _ rs => QOut rs.1 ∧ SInv (u + 1) rs.2) Bstep) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [domT, .prod .bool (.opt sTy)] =>
        PIn (envHd ρ) ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.bind (.ret (.snd (.var (.succ .zero))))
          (.bind ((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
            (.bind (.ret eArg)
              (.bind (stepS.renameM renId2)
                (.ret (.pair (.fst (.var .zero))
                  (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
                    (.some (.snd (.var .zero)))))))))))
      (fun _ y => QOut y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s))
      (Binit + Bstep) := by
  have hEns := ensureSessInit_sessOK (Af := Af) (Wdf := Wdf) hInit
  let entryTy : Ty (atomicSig ℓ Pt) := .prod .bool (.opt sTy)
  have h1 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [domT, entryTy] =>
        PIn (envHd ρ) ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.ret (.snd (.var (.succ .zero)))))
      (fun _ optS => ∀ s, optS = some s → SInv u s) 0 :=
    SessOK.liftRe_ret_pure (.snd (.var (.succ .zero))) rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by rw [env2_eta ρ]; exact hp.2)
  have h2 := SessOK.liftRe_renId1 (Γ := [domT, entryTy])
    (P := fun optS : (Ty.opt sTy).denote => ∀ s, optS = some s → SInv u s)
    (Q := fun _ s => SInv u s) hEns
  have h3 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [sTy, .opt sTy, domT, entryTy] =>
        ((PIn (envHd (envTl (envTl ρ))) ∧
          (∀ s, (envHd (envTl (envTl (envTl ρ)))).2 = some s → SInv u s)) ∧
         (∀ s, envHd (envTl ρ) = some s → SInv u s)) ∧
        SInv u (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.ret eArg))
      (fun _ adm => PArg adm) 0 :=
    SessOK.liftRe_ret_pure eArg hb (Nat.two_pow_pos w) (fun ρ hp _ => hArg ρ hp.1.1.1)
  have h4 := SessOK.liftRe_renId2 (Γ := [.opt sTy, domT, entryTy])
    (P := fun (adm : argT.denote) s => PArg adm ∧ SInv u s)
    (Q := fun _ _ (rs : (Ty.prod (.opt lctT) sTy).denote) => QOut rs.1 ∧ SInv (u + 1) rs.2) hStep
  have h5 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod (.opt lctT) sTy, argT, sTy, .opt sTy, domT, entryTy] =>
        QOut (envHd ρ).1 ∧ SInv (u + 1) (envHd ρ).2)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.ret (.pair (.fst (.var .zero))
          (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
            (.some (.snd (.var .zero)))))))
      (fun _ y => QOut y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s)) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨rs, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩
        exact ⟨hp.1, fun s hs => by cases hs; exact hp.2⟩)
  exact (SessOK.liftRe_bind h1
    (SessOK.liftRe_bind
      (h2.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
      (SessOK.liftRe_bind h3
        (SessOK.liftRe_bind
          (h4.conseq (fun _ h => ⟨h.2, h.1.2⟩) (fun _ _ _ h => h) le_rfl)
          (h5.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl))))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem runLazyPubSess_unit_arm {sTy outT : Ty (atomicSig ℓ Pt)}
    {SInv : ℕ → sTy.denote → Prop} {QOut : outT.denote → Prop} {u Binit Bstep : ℕ}
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    {stepS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod outT sTy)}
    {flagE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [.prod outT sTy, sTy, .opt sTy, .unit, .prod .bool (.opt sTy)] .bool}
    (hb : pureBoundE (.pair (.fst (.var .zero)) (.pair flagE (.some (.snd (.var .zero))))) = some 0)
    (hInit : SessOK w (aEnc ℓ Pt) Af Wdf (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 mkInit)
      (fun _ s => SInv u s) Binit)
    (hStep : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.unit, sTy] => SInv u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 stepS)
      (fun _ rs => QOut rs.1 ∧ SInv (u + 1) rs.2) Bstep) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.unit, .prod .bool (.opt sTy)] =>
        True ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.bind (.ret (.snd (.var (.succ .zero))))
          (.bind ((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
            (.bind (stepS.renameM renUnit2)
              (.ret (.pair (.fst (.var .zero))
                (.pair flagE (.some (.snd (.var .zero))))))))))
      (fun _ y => QOut y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s))
      (Binit + Bstep) := by
  have hEns := ensureSessInit_sessOK (Af := Af) (Wdf := Wdf) hInit
  let entryTy : Ty (atomicSig ℓ Pt) := .prod .bool (.opt sTy)
  have h1 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.unit, entryTy] =>
        True ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.ret (.snd (.var (.succ .zero)))))
      (fun _ optS => ∀ s, optS = some s → SInv u s) 0 :=
    SessOK.liftRe_ret_pure (.snd (.var (.succ .zero))) rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by rw [env2_eta ρ]; exact hp.2)
  have h2 := SessOK.liftRe_renId1 (Γ := [.unit, entryTy])
    (P := fun optS : (Ty.opt sTy).denote => ∀ s, optS = some s → SInv u s)
    (Q := fun _ s => SInv u s) hEns
  have h3 := liftRe_renUnit2 (b := .opt sTy) (entryTy := entryTy) hStep
  have h4 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod outT sTy, sTy, .opt sTy, .unit, entryTy] =>
        QOut (envHd ρ).1 ∧ SInv (u + 1) (envHd ρ).2)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.ret (.pair (.fst (.var .zero)) (.pair flagE (.some (.snd (.var .zero)))))))
      (fun _ y => QOut y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s)) 0 :=
    SessOK.liftRe_ret_pure _ hb (Nat.two_pow_pos w)
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨rs, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩
        exact ⟨hp.1, fun s hs => by cases hs; exact hp.2⟩)
  exact (SessOK.liftRe_bind h1
    (SessOK.liftRe_bind
      (h2.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
      (SessOK.liftRe_bind
        (h3.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
        (h4.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem runLazyPubSess_pub_arm {sTy : Ty (atomicSig ℓ Pt)}
    {SInv : ℕ → sTy.denote → Prop} {capK capIn u uMax qR j Binit Bstep : ℕ}
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    {noneOutE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [.prod fig8HdrT lctT, .prod .bool (.opt sTy)]
      (.opt (ReductionDsl.fsRrT (.prod lpubT PlainT)))}
    {stepS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT lctT, sTy] (.prod (.opt (ReductionDsl.fsRrT PlainT)) sTy)}
    (hNonePure : pureBoundE (.pair noneOutE (.var (.succ .zero))) = some 0)
    (hNoneOut : ∀ ρ : Env [.prod fig8HdrT lctT, .prod .bool (.opt sTy)],
      LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) capK capIn .dl u
        (envHd ρ) (noneOutE.eval ρ))
    (hInit : SessOK w (aEnc ℓ Pt) Af Wdf (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 mkInit)
      (fun _ s => SInv u s) Binit)
    (hSInvMono : ∀ {u s}, SInv u s → SInv (u + 1) s)
    (hBIn : FsMultiRouterBudget w capIn uMax ℓ qR j)
    (hHIn : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capIn (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hStep : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun (ρ : Env [.prod fig8PubAdT lctT, sTy]) =>
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp (max capK (capIn + 72)) (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (max capK (capIn + 72))) (envHd ρ).2 ∧
        SInv u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 stepS)
      (fun _ rs =>
        Sat (aEnc ℓ Pt) (.opt (ReductionDsl.fsRrT PlainT))
          ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
        SInv (u + 1) rs.2) Bstep) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod fig8HdrT lctT, .prod .bool (.opt sTy)] =>
        LocalRouterIn (ℓ := ℓ) (Pt := Pt) (w := w) capK capIn .dl (envHd ρ) ∧
        (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.caseOpt (liftFsExpr (lPubOfExpr ℓ Pt C encT (.snd (.snd (.var .zero)))))
          (.ret (.pair noneOutE (.var (.succ .zero))))
          (.bind (.ret (.snd (.var (.succ (.succ .zero)))))
            (.bind ((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
              (.bind (.ret (.pair (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
                (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ (.succ .zero)))))))
                (.bind (stepS.renameM renId2)
                  (.bind (.ret (.fst (.var .zero)))
                    (.ret (.pair
                      (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam
                        (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
                      (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                        (.some (.snd (.var (.succ .zero))))))))))))))
      (fun ρ y =>
        LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) capK capIn .dl u (envHd ρ) y.1 ∧
        (∀ s, y.2.2 = some s → SInv (u + 1) s))
      (lPubZeroBudget (w := w) capIn opW + (Binit + Bstep)) := by
  have hEns := ensureSessInit_sessOK (Af := Af) (Wdf := Wdf) hInit
  let entryTy : Ty (atomicSig ℓ Pt) := .prod .bool (.opt sTy)
  let domT : Ty (atomicSig ℓ Pt) := .prod fig8HdrT lctT
  let capQ := max capK (capIn + 72)
  have hPub := lPubOfExpr_sndSnd_eval_sessOK (sTy := sTy) (Af := Af) (Wdf := Wdf) hBIn opW hHIn
  have hNone : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [domT, entryTy] =>
        (LocalRouterIn (ℓ := ℓ) (Pt := Pt) (w := w) capK capIn .dl (envHd ρ) ∧
         (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s)) ∧
        (Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capIn + 72)) none ∧
         (none : Option lpubT.denote) =
           (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd ρ).2.2 .nil)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.ret (.pair noneOutE (.var (.succ .zero)))))
      (fun ρ y =>
        LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) capK capIn .dl u (envHd ρ) y.1 ∧
        (∀ s, y.2.2 = some s → SInv (u + 1) s)) 0 :=
    SessOK.liftRe_ret_pure _ hNonePure (Nat.two_pow_pos w)
      (fun ρ hp _ => ⟨hNoneOut ρ, fun s hs => by
        have hs0 := hp.1.2
        rw [env2_eta ρ] at hs; exact hSInvMono (hs0 s hs)⟩)
  let PSome : Env [lpubT, domT, entryTy] → Prop := fun ρ =>
    (LocalRouterIn (ℓ := ℓ) (Pt := Pt) (w := w) capK capIn .dl (envHd (envTl ρ)) ∧
     (∀ s, (envHd (envTl (envTl ρ))).2 = some s → SInv u s)) ∧
    (Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capIn + 72)) (some (envHd ρ)) ∧
     some (envHd ρ) =
       (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd (envTl ρ)).2.2 .nil))
  have h1 : SessOK w (aEnc ℓ Pt) Af Wdf PSome
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.ret (.snd (.var (.succ (.succ .zero))))))
      (fun _ optS => ∀ s, optS = some s → SInv u s) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by rw [env3_eta ρ]; exact hp.1.2)
  have h2 := SessOK.liftRe_renId1 (Γ := [lpubT, domT, entryTy])
    (P := fun optS : (Ty.opt sTy).denote => ∀ s, optS = some s → SInv u s)
    (Q := fun _ s => SInv u s) hEns
  have h3 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [sTy, .opt sTy, lpubT, domT, entryTy] =>
        (PSome (envTl (envTl ρ)) ∧ (∀ s, envHd (envTl ρ) = some s → SInv u s)) ∧
        SInv u (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.ret (.pair (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
          (.var (.succ (.succ .zero))))
          (.snd (.var (.succ (.succ (.succ .zero))))))))
      (fun _ adc =>
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) adc.1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) adc.2) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by
        have hin := hp.1.1.1.1
        have hpubQ : Sat (aEnc ℓ Pt) lpubT (ofCaps capQ 0 (maxWNat w) lpubT)
            (envHd (envTl (envTl ρ))) :=
          sat_mono (aEnc ℓ Pt) lpubT _ _ _
            (ofCaps_le (Nat.le_max_right capK (capIn + 72)) (Nat.zero_le 0) (Nat.zero_le _) lpubT)
            hp.1.1.2.1
        have hctQ : Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ)
            (envHd (envTl (envTl (envTl ρ)))).2.2 :=
          sat_mono (aEnc ℓ Pt) wireSaltCtT _ _ _
            (ofCaps_le ((Nat.le_add_right capIn 72).trans (Nat.le_max_right capK (capIn + 72)))
              le_rfl le_rfl wireSaltCtT)
            hin.2.2
        rw [env5_eta ρ]
        exact ⟨⟨hin.1, hpubQ⟩, ⟨hin.2.1, hctQ⟩⟩)
  have h4 := SessOK.liftRe_renId2 (Γ := [.opt sTy, lpubT, domT, entryTy])
    (P := fun (adc : (Ty.prod fig8PubAdT lctT).denote) s =>
      Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) adc.1 ∧
      Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) adc.2 ∧ SInv u s)
    (Q := fun _ _ (rs : (Ty.prod (.opt (ReductionDsl.fsRrT PlainT)) sTy).denote) =>
      Sat (aEnc ℓ Pt) (.opt (ReductionDsl.fsRrT PlainT))
        ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧ SInv (u + 1) rs.2) hStep
  have h5 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod (.opt (ReductionDsl.fsRrT PlainT)) sTy,
          .prod fig8PubAdT lctT, sTy, .opt sTy, lpubT, domT, entryTy] =>
        PSome (envTl (envTl (envTl (envTl ρ)))) ∧
        Sat (aEnc ℓ Pt) (.opt (ReductionDsl.fsRrT PlainT))
          ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) (envHd ρ).1 ∧
        SInv (u + 1) (envHd ρ).2)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.ret (.fst (.var .zero))))
      (fun ρ optRr => optRr = (envHd ρ).1) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl)
  have h6 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.opt (ReductionDsl.fsRrT PlainT),
          .prod (.opt (ReductionDsl.fsRrT PlainT)) sTy,
          .prod fig8PubAdT lctT, sTy, .opt sTy, lpubT, domT, entryTy] =>
        (PSome (envTl (envTl (envTl (envTl (envTl ρ))))) ∧
         Sat (aEnc ℓ Pt) (.opt (ReductionDsl.fsRrT PlainT))
           ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) (envHd (envTl ρ)).1 ∧
         SInv (u + 1) (envHd (envTl ρ)).2) ∧
        envHd ρ = (envHd (envTl ρ)).1)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.ret (.pair
          (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam
            (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
          (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
            (.some (.snd (.var (.succ .zero))))))))
      (fun ρ y =>
        LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) capK capIn .dl u
          (envHd (envTl (envTl (envTl (envTl (envTl (envTl ρ))))))) y.1 ∧
        (∀ s, y.2.2 = some s → SInv (u + 1) s)) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by
        have hpubSat := hp.1.1.2.1
        have hpubEval := hp.1.1.2.2.symm
        have hrrSat : Sat (aEnc ℓ Pt) (.opt (ReductionDsl.fsRrT PlainT))
            ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) (envHd ρ) := by
          rw [hp.2]; exact hp.1.2.1
        have hs' := hp.1.2.2
        rcases ρ with _ | ⟨optRr, _ | ⟨rs, _ | ⟨adc, _ | ⟨s0, _ | ⟨optS0, _ | ⟨pub, _ | ⟨x2, _ | _⟩⟩⟩⟩⟩⟩⟩
        dsimp only [envTl, envHd] at hpubSat hpubEval hrrSat hs'
        dsimp only [LocalRouterOut, mapRrWithPubExpr, exprWk1, Expr.renameM, Expr.eval, envTl, envHd]
        refine ⟨?_, fun s hs => by cases hs; exact hs'⟩
        rcases optRr with _ | (_ | ⟨idx, _ | msg⟩)
        · exact ⟨trivial, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
        · exact ⟨trivial, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
        · exact ⟨⟨hrrSat.1, trivial⟩, (fun _ _ h => by cases h; exact hrrSat.1),
            (fun _ _ _ h => by cases h)⟩
        · exact ⟨⟨hrrSat.1, hpubSat, hrrSat.2⟩,
            (fun _ _ h => by cases h; exact hrrSat.1),
            (fun _ _ _ h => by cases h; exact hpubEval)⟩)
  let QSome := (fun (ρ : Env [lpubT, domT, entryTy])
      (y : (Ty.prod (.opt (ReductionDsl.fsRrT (.prod lpubT PlainT))) entryTy).denote) =>
    LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) capK capIn .dl u
      (envHd (envTl ρ)) y.1 ∧
    (∀ s, y.2.2 = some s → SInv (u + 1) s))
  have hSome := (SessOK.liftRe_bind (Qb := QSome) h1
    (SessOK.liftRe_bind (Qb := fun ρ y => QSome (envTl ρ) y)
      (h2.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
      (SessOK.liftRe_bind (Qb := fun ρ y => QSome (envTl (envTl ρ)) y) h3
        (SessOK.liftRe_bind (Qb := fun ρ y => QSome (envTl (envTl (envTl ρ))) y)
          (h4.conseq (fun _ h => ⟨h.2.1, h.2.2, h.1.2⟩) (fun _ _ _ h => h) le_rfl)
          (SessOK.liftRe_bind (Qb := fun ρ y => QSome (envTl (envTl (envTl (envTl ρ)))) y)
            (h5.conseq (fun _ h => ⟨h.1.1.1.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl)
            (h6.conseq (fun _ h => ⟨⟨h.1.1.1.1.1, h.1.2.1, h.1.2.2⟩, h.2⟩)
              (fun _ _ _ h => h) le_rfl)))))).conseq
    (B' := Binit + Bstep) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SessOK.liftRe_caseOpt_any
    (liftFsExpr (lPubOfExpr ℓ Pt C encT (.snd (.snd (.var .zero)))))
    (hPub.conseq (fun _ h => h.1.2.2) (fun _ _ _ h => h) le_rfl)
    hNone hSome).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Parametric `runLazyPubSess` `SessOK` certificate across all 6 `FSHdrTag`s (instantiated once
for `realStep` with `HybSessInv` and once for `slotStep` with `SlotSessInv`). -/
theorem runLazyPubSess_sessOK_le {sTy : Ty (atomicSig ℓ Pt)}
    {SInv : ℕ → sTy.denote → Prop}
    (hSInvMono : ∀ {u s}, SInv u s → SInv (u + 1) s)
    {capK capIn u uMax qR j Binit Btr Bch Bcs Bdl Bij : ℕ}
    (hBIn : FsMultiRouterBudget w capIn uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHIn : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capIn (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    {trS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy)}
    {chS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy)}
    {csS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt fsSendStT) sTy)}
    {crS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy)}
    {dlS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT lctT, sTy] (.prod (.opt (ReductionDsl.fsRrT PlainT)) sTy)}
    {ijS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod fig8PubAdT lctT, sTy] (.prod (.opt (ReductionDsl.fsRrT PlainT)) sTy)}
    (hInit : SessOK w (aEnc ℓ Pt) Af Wdf (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 mkInit)
      (fun _ s => SInv u s) Binit)
    (hTr : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun (ρ : Env [.prod fig8PubAdT PlainT, sTy]) =>
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2 ∧
        SInv u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 trS)
      (fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ SInv (u + 1) rs.2)
      Btr)
    (hCh : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun (ρ : Env [.prod fig8PubAdT (.prod PlainT PlainT), sTy]) =>
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.2 ∧
        SInv u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 chS)
      (fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ SInv (u + 1) rs.2)
      Bch)
    (hCs : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ => SInv u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 csS)
      (fun _ rs =>
        Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧ SInv (u + 1) rs.2)
      Bcs)
    (hCr : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ => SInv u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 crS)
      (fun _ rs => rs.1 = none ∧ SInv (u + 1) rs.2) 0)
    (hDl : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun (ρ : Env [.prod fig8PubAdT lctT, sTy]) =>
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp (max capK (capIn + 72)) (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (max capK (capIn + 72))) (envHd ρ).2 ∧
        SInv u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 dlS)
      (fun _ rs =>
        Sat (aEnc ℓ Pt) (.opt (ReductionDsl.fsRrT PlainT))
          ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
        SInv (u + 1) rs.2) Bdl)
    (hIj : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun (ρ : Env [.prod fig8PubAdT lctT, sTy]) =>
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp (max capK (capIn + 72)) (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (max capK (capIn + 72))) (envHd ρ).2 ∧
        SInv u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 ijS)
      (fun _ rs =>
        Sat (aEnc ℓ Pt) (.opt (ReductionDsl.fsRrT PlainT))
          ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
        SInv (u + 1) rs.2) Bij)
    (g : FSHdrTag) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [(fsaeadHeaderIface ℓ Pt).dom (toFsTag g), .prod .bool (.opt sTy)] =>
        LocalRouterIn (ℓ := ℓ) (Pt := Pt) (w := w) capK capIn g (envHd ρ) ∧
        (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS (toFsTag g)))
      (fun ρ y =>
        LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) capK capIn g u (envHd ρ) y.1 ∧
        (∀ s, y.2.2 = some s → SInv (u + 1) s))
      (stepLazyBudget (w := w) capIn Binit Btr Bch Bcs Bdl Bij opW g) := by
  cases g with
  | tr =>
    dsimp only [toFsTag, runLazyPubSess, stepLazyBudget]
    exact runLazyPubSess_pair_arm
      (PArg := fun (adm : (Ty.prod fig8PubAdT PlainT).denote) =>
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) adm.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) adm.2)
      rfl (fun ρ h => by rw [env4_eta ρ]; exact h) hInit
      (hTr.conseq (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ _ _ h => h) le_rfl)
  | ch =>
    dsimp only [toFsTag, runLazyPubSess, stepLazyBudget]
    exact runLazyPubSess_pair_arm
      (PArg := fun (adm : (Ty.prod fig8PubAdT (.prod PlainT PlainT)).denote) =>
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) adm.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) adm.2.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) adm.2.2)
      rfl (fun ρ h => by rw [env4_eta ρ]; exact h) hInit
      (hCh.conseq (fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩) (fun _ _ _ h => h) le_rfl)
  | cs =>
    dsimp only [toFsTag, runLazyPubSess, stepLazyBudget]
    exact runLazyPubSess_unit_arm rfl hInit hCs
  | cr =>
    dsimp only [toFsTag, runLazyPubSess, stepLazyBudget, LocalRouterIn, LocalRouterOut]
    exact (runLazyPubSess_unit_arm (QOut := fun y1 => y1 = none) (Bstep := 0) rfl hInit hCr).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  | dl =>
    dsimp only [toFsTag, runLazyPubSess, stepLazyBudget]
    exact runLazyPubSess_pub_arm opW rfl
      (fun _ => ⟨trivial, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
      hInit hSInvMono hBIn hHIn hDl
  | ij =>
    dsimp only [toFsTag, runLazyPubSess, stepLazyBudget]
    exact runLazyPubSess_pub_arm opW rfl
      (fun ρ => by
        rcases ρ with _ | ⟨_, _ | ⟨⟨b, _⟩, _ | _⟩⟩
        cases b <;> exact ⟨trivial, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
      hInit hSInvMono hBIn hHIn hIj

/-- Closed `u`-uniform dynamic cost budget for the local (`sIdx ≠ j`) branches of
`routerQueryMacro`. Note that `.tr`, `.ch`, `.cs`, and `.cr` have **zero** `capIn` dependence
(`0 * n`), while `.dl` and `.ij` evaluate `lPubOfExpr` at `capIn` and `receive` at
`max capK (capIn + 72)`. -/
@[expose] def routerQueryLocalBudgetOfKd (capK capIn uMax qR Bbool Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (g : FSHdrTag) : ℕ :=
  let capQ := max capK (capIn + 72)
  let bReal := match g with
    | .tr => Bbool + realTrStepBudget (idOf := idOf) (w := w) capK Bs128 Bs256 opW
    | .ch => Bbool + realTrStepBudget (idOf := idOf) (w := w) capK Bs128 Bs256 opW
    | .cs => Bbool + senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW
    | .cr => Bbool
    | .dl => lPubZeroBudget (w := w) capIn opW +
        (Bbool + realDlStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs256 Bkd opW)
    | .ij => lPubZeroBudget (w := w) capIn opW +
        (Bbool + realIjStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs256 Bkd opW)
  let bSlot := match g with
    | .tr => Bbool + slotTrStepBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW
    | .ch => Bbool + slotTrStepBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW
    | .cs => Bbool + senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW
    | .cr => Bbool
    | .dl => lPubZeroBudget (w := w) capIn opW +
        (Bbool + slotDlStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW)
    | .ij => lPubZeroBudget (w := w) capIn opW +
        (Bbool + slotIjStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW)
  max bReal bSlot

/-- Closed `u`-uniform `Bkd`-parameterized dynamic cost budget for `routerQueryMacro`. -/
@[expose] def routerQueryMacroBudgetOfKd (BqFwd : FSHdrTag → ℕ)
    (capK capIn uMax qR Bbool Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (g : FSHdrTag) : ℕ :=
  max (BqFwd g)
    (routerQueryLocalBudgetOfKd (idOf := idOf) (w := w) capK capIn uMax qR Bbool Bs128 Bs256 Bkd opW g)

/-- Closed `u`-uniform dynamic cost budget for `routerQueryMacro` (`max` of forwarded external
query cost `BqFwd g` and local simulation cost `routerQueryLocalBudget`). -/
@[expose] def routerQueryMacroBudget (BqFwd : FSHdrTag → ℕ)
    (capK capIn uMax qR Bbool Bs128 Bs256 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (g : FSHdrTag) : ℕ :=
  routerQueryMacroBudgetOfKd (idOf := idOf) (w := w) BqFwd capK capIn uMax qR Bbool Bs128 Bs256
    (aeadKDecAsymBudget (idOf := idOf) (w := w) (max capK (capIn + 72)) opW) opW g

/-- Full query precondition for `routerQueryMacro`: splits on `x.1 = j` (`FwdPre`) vs `x.1 ≠ j`
(`LocalRouterIn`), under query counter `u ≤ uMax`. -/
@[expose] def RouterIn
    (FwdPre : (g : FSHdrTag) → ℕ → ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote → Prop)
    (capK capIn uMax j : ℕ) (g : FSHdrTag) (u : ℕ)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote) : Prop :=
  u ≤ uMax ∧
  (if x.1 = j then FwdPre g u x.2
   else LocalRouterIn (ℓ := ℓ) (Pt := Pt) (w := w) capK capIn g x.2)

/-- Full query postcondition for `routerQueryMacro`: splits on `x.1 = j` (`FwdPost`) vs `x.1 ≠ j`
(`LocalRouterOut`). -/
@[expose] def RouterOut
    (FwdPost : (g : FSHdrTag) → ℕ →
      ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop)
    (capK capIn j : ℕ) (g : FSHdrTag) (u : ℕ)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote)
    (y1 : ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote) : Prop :=
  if x.1 = j then FwdPost g u x.2 y1
  else LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) capK capIn g u x.2 y1

/-- **`routerQueryMacro_sessOK` (SR-10 Checkpoint 2 main theorem)**:
certifies `routerQueryMacro stage la j qR g` across all 6 `FSHdrTag`s for every `u : ℕ`,
matching `RedFSAuthPkg.RouterQueryCert.queryOK` verbatim when paired with
`RInv := RouterBoundedInv capK uMax` (`routerBoundedInv_init`, `routerBoundedInv_valFitsW`). -/
theorem routerQueryMacro_sessOK_kd
    {FwdPre : (g : FSHdrTag) → ℕ → ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote → Prop}
    {FwdPost : (g : FSHdrTag) → ℕ →
      ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {BqFwd : FSHdrTag → ℕ}
    {capK capIn uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    (stage la : Bool)
    (hInLo : 9 * ℓ + 4096 ≤ capIn)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hBIn72 : FsMultiRouterBudget w (capIn + 72) uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hHIn : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capIn (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hHIn72 : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (capIn + 72) (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (hKd : AeadKDecSessOK idOf (fsaeadHeaderIface ℓ Pt) hw0 Af Wdf capK (max capK (capIn + 72)) Bkd)
    (g : FSHdrTag) (u : ℕ)
    (hFwdW : ∀ x2, FwdPre g u x2 →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)) x2 →
      Wdf.q (.inr (.inr (toFsTag g))) x2 ≤ BqFwd g)
    (hFwdAns : ∀ x2, FwdPre g u x2 →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)) x2 →
      ∀ y1, Af (.inr (.inr (toFsTag g))) x2 y1 →
        ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) y1 ∧
        FwdPost g u x2 y1) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)), routerStTy ℓ Pt] =>
        RouterIn (w := w) FwdPre capK capIn uMax j g u (envHd ρ) ∧
        RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g))
      (fun ρ y =>
        RouterOut (w := w) (C := C) (encT := encT) FwdPost capK capIn j g u (envHd ρ) y.1 ∧
        RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax (u + 1) y.2)
      (routerQueryMacroBudgetOfKd (idOf := idOf) (w := w) BqFwd capK capIn uMax qR Bbool Bs128 Bs256 Bkd opW g) := by
  by_cases hu : u ≤ uMax
  · have hjFit : Fits w j := hBK.2.2.2.2
    have hAuthFit : Fits w (maxForwardJumps + 1 + qR + 1) := hBK.fits_authCutoff la
    let N := authHopCutoff maxForwardJumps qR la
    have hN1 : Fits w (N + 1) := by
      have hle : N + 1 ≤ maxForwardJumps + 1 + qR + 1 := by
        cases la
        · change qR + 1 ≤ maxForwardJumps + 1 + qR + 1; omega
        · change qR + (maxForwardJumps + 1) + 1 ≤ maxForwardJumps + 1 + qR + 1; omega
      exact lt_of_le_of_lt hle hAuthFit
    let jPosR := if stage then N else 0
    let mSlotR := if stage then N else 0
    have hjPosFit : Fits w jPosR := by
      dsimp only [jPosR]
      cases stage
      · exact Nat.two_pow_pos w
      · exact lt_of_le_of_lt (Nat.le_succ N) hN1
    have hmSlot1Fit : Fits w (mSlotR + 1) := by
      dsimp only [mSlotR]
      cases stage
      · exact lt_of_le_of_lt (by omega : 1 ≤ N + 1) hN1
      · exact hN1
    have hBIn : FsMultiRouterBudget w capIn uMax ℓ qR j :=
      FsMultiRouterBudget.mono_K hInLo (Nat.le_add_right capIn 72) hBIn72
    let capQ := max capK (capIn + 72)
    have hKQ : capK ≤ capQ := Nat.le_max_left capK (capIn + 72)
    have hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j := by
      dsimp only [capQ]
      by_cases hle : capK ≤ capIn + 72
      · rw [Nat.max_eq_right hle]; exact hBIn72
      · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]; exact hBK
    have hHQ : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) capQ (maxWNat w) opW).Sound
        (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf := by
      dsimp only [capQ]
      by_cases hle : capK ≤ capIn + 72
      · rw [Nat.max_eq_right hle]; exact hHIn72
      · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]; exact hHK
    obtain ⟨BtrR, hBtrR_le, hTrR⟩ := realTrStep_sessOK_le (idOf := idOf)
      hu hjPosFit hmSlot1Fit hBK opW hHK hS
    obtain ⟨BchR, hBchR_le, hChR⟩ := realChStep_sessOK_le (idOf := idOf)
      hu hjPosFit hmSlot1Fit hBK opW hHK hS
    obtain ⟨BcsR, hBcsR_le, hCsR⟩ := realCsStep_sessOK_le (idOf := idOf)
      hu la hBK opW hHK hS
    have hCrR := realCrStep_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (capK := capK) (u := u)
    obtain ⟨BdlR, hBdlR_le, hDlR⟩ := realDlStep_of_kd_sessOK_le (idOf := idOf) la
      hKQ hu hjPosFit hmSlot1Fit hBK hBQ opW hHK hHQ hS hKd
    obtain ⟨BijR, hBijR_le, hIjR⟩ := realIjStep_of_kd_sessOK_le (idOf := idOf) la
      hKQ hu hjPosFit hmSlot1Fit hBK hBQ opW hHK hHQ hS hKd
    have hInitR := initRealSessComp_sessOK (idOf := idOf) (Af := Af) capK u (maxWNat w) hS.wBool
    have hRealLazy := runLazyPubSess_sessOK_le (sTy := hybSessStTy ℓ Pt)
      (SInv := fun v s => HybSessInv capK v (maxWNat w) s)
      (fun h => HybSessInv.mono (Nat.le_succ _) h)
      hBIn opW hHIn hInitR hTrR hChR hCsR hCrR hDlR hIjR g
    obtain ⟨BtrS, hBtrS_le, hTrS⟩ := slotTrStep_sessOK_le (idOf := idOf) stage
      hu hN1 hBK opW hHK hS
    obtain ⟨BchS, hBchS_le, hChS⟩ := slotChStep_sessOK_le (idOf := idOf) stage
      hu hN1 hBK opW hHK hS
    obtain ⟨BcsS, hBcsS_le, hCsS⟩ := slotCsStep_sessOK_le (idOf := idOf)
      hu la hBK opW hHK hS
    have hCrS := slotCrStep_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (capK := capK) (u := u)
    obtain ⟨BdlS, hBdlS_le, hDlS⟩ := slotDlStep_of_kd_sessOK_le (idOf := idOf) stage la
      hKQ hu hN1 hBK hBQ opW hHK hHQ hS hKd
    obtain ⟨BijS, hBijS_le, hIjS⟩ := slotIjStep_of_kd_sessOK_le (idOf := idOf) stage la
      hKQ hu hN1 hBK hBQ opW hHK hHQ hS hKd
    have hInitS := initSlotSessComp_sessOK (idOf := idOf) (Af := Af) capK u (maxWNat w) hS.wBool
    have hSlotLazy := runLazyPubSess_sessOK_le (sTy := slotSessStTy ℓ Pt)
      (SInv := fun v s => SlotSessInv capK v (maxWNat w) s)
      (fun h => SlotSessInv.mono le_rfl (Nat.le_succ _) le_rfl h)
      hBIn opW hHIn hInitS hTrS hChS hCsS hCrS hDlS hIjS g
    let Blocal := routerQueryLocalBudgetOfKd (idOf := idOf) (w := w) capK capIn uMax qR Bbool Bs128 Bs256 Bkd opW g
    have hRealLe : stepLazyBudget (w := w) capIn Bbool BtrR BchR BcsR BdlR BijR opW g ≤ Blocal := by
      dsimp only [Blocal, routerQueryLocalBudgetOfKd, stepLazyBudget]
      refine le_trans ?_ (Nat.le_max_left _ _)
      cases g
      · exact Nat.add_le_add_left hBtrR_le.out _
      · exact Nat.add_le_add_left hBchR_le.out _
      · exact Nat.add_le_add_left hBcsR_le.out _
      · exact le_rfl
      · exact Nat.add_le_add_left (Nat.add_le_add_left hBdlR_le.out _) _
      · exact Nat.add_le_add_left (Nat.add_le_add_left hBijR_le.out _) _
    have hSlotLe : stepLazyBudget (w := w) capIn Bbool BtrS BchS BcsS BdlS BijS opW g ≤ Blocal := by
      dsimp only [Blocal, routerQueryLocalBudgetOfKd, stepLazyBudget]
      refine le_trans ?_ (Nat.le_max_right _ _)
      cases g
      · exact Nat.add_le_add_left hBtrS_le.out _
      · exact Nat.add_le_add_left hBchS_le.out _
      · exact Nat.add_le_add_left hBcsS_le.out _
      · exact le_rfl
      · exact Nat.add_le_add_left (Nat.add_le_add_left hBdlS_le.out _) _
      · exact Nat.add_le_add_left (Nat.add_le_add_left hBijS_le.out _) _
    let qDom := Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))
    let PLocal : Env [qDom, routerStTy ℓ Pt] → Prop := fun ρ =>
      (RouterIn (w := w) FwdPre capK capIn uMax j g u (envHd ρ) ∧
       RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u (envHd (envTl ρ))) ∧
      (envHd ρ).1 ≠ j
    let QOut : Env [qDom, routerStTy ℓ Pt] →
        (Ty.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (routerStTy ℓ Pt)).denote → Prop :=
      fun ρ y =>
        RouterOut (w := w) (C := C) (encT := encT) FwdPost capK capIn j g u (envHd ρ) y.1 ∧
        RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax (u + 1) y.2
    let realBranch : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
        [qDom, routerStTy ℓ Pt] (.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
      .bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.var .zero))))
        (.bind (.ret (.snd (.var (.succ .zero))))
          (.bind ((runLazyPubSess ℓ Pt C Dh encPt encT lam
            (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
            (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
            (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
            (realCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la)
            (realCrStep ℓ Pt C Dh encPt encT lam)
            (realDlStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jPosR mSlotR la)
            (realIjStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jPosR mSlotR la)
            (toFsTag g)).renameM renId2)
            (.ret (.pair (.fst (.var .zero))
              (.pair (.tset (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
                  (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)))
                (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))
    let slotBranch : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
        [qDom, routerStTy ℓ Pt] (.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
      .bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.var .zero))))
        (.bind (.ret (.snd (.var (.succ .zero))))
          (.bind ((runLazyPubSess ℓ Pt C Dh encPt encT lam
            (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
            (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N)
            (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N)
            (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) (2 * qR + 4) la)
            (slotCrStep ℓ Pt C Dh encPt encT lam)
            (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N la)
            (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N la)
            (toFsTag g)).renameM renId2)
            (.ret (.pair (.fst (.var .zero))
              (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
                (.tset (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
                  (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero))))))))
    have hRunBranch : ∀ {sTy : Ty (atomicSig ℓ Pt)} {SInv : ℕ → sTy.denote → Prop} {Bl : ℕ}
        {tblGetE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [qDom, routerStTy ℓ Pt] (.prod .bool (.opt sTy))}
        {lazyC : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
          [(fsaeadHeaderIface ℓ Pt).dom (toFsTag g), .prod .bool (.opt sTy)]
          (.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (.prod .bool (.opt sTy)))}
        {updE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          [.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (.prod .bool (.opt sTy)),
            (fsaeadHeaderIface ℓ Pt).dom (toFsTag g), .prod .bool (.opt sTy), qDom, routerStTy ℓ Pt]
          (routerStTy ℓ Pt)},
        pureBoundE tblGetE = some 0 → pureBoundE updE = some 0 → Bl ≤ Blocal →
        (∀ ρ, PLocal ρ → ∀ s, (tblGetE.eval ρ).2 = some s → SInv u s) →
        SessOK w (aEnc ℓ Pt) Af Wdf
          (fun ρ : Env [(fsaeadHeaderIface ℓ Pt).dom (toFsTag g), .prod .bool (.opt sTy)] =>
            LocalRouterIn (ℓ := ℓ) (Pt := Pt) (w := w) capK capIn g (envHd ρ) ∧
            (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
          (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 lazyC)
          (fun ρ y => LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) capK capIn g u (envHd ρ) y.1 ∧
            (∀ s, y.2.2 = some s → SInv (u + 1) s)) Bl →
        (∀ ρ : Env [.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (.prod .bool (.opt sTy)),
            (fsaeadHeaderIface ℓ Pt).dom (toFsTag g), .prod .bool (.opt sTy), qDom, routerStTy ℓ Pt],
          PLocal (envTl (envTl (envTl ρ))) →
          (∀ s, (envHd ρ).2.2 = some s → SInv (u + 1) s) →
          RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax (u + 1) (updE.eval ρ)) →
        SessOK w (aEnc ℓ Pt) Af Wdf PLocal
          (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (.bind (.ret tblGetE)
              (.bind (.ret (.snd (.var (.succ .zero))))
                (.bind (lazyC.renameM renId2)
                  (.ret (.pair (.fst (.var .zero)) updE)))))) QOut Blocal := by
      intro sTy SInv Bl tblGetE lazyC updE hgt hup hBl hget hLazy hupd
      have hr1 : SessOK w (aEnc ℓ Pt) Af Wdf PLocal
          (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.ret tblGetE))
          (fun _ (ent : (Ty.prod .bool (.opt sTy)).denote) => ∀ s, ent.2 = some s → SInv u s) 0 :=
        SessOK.liftRe_ret_pure _ hgt (Nat.two_pow_pos w) (fun ρ hp _ => hget ρ hp)
      have hr2 : SessOK w (aEnc ℓ Pt) Af Wdf
          (fun ρ : Env [.prod .bool (.opt sTy), qDom, routerStTy ℓ Pt] =>
            PLocal (envTl ρ) ∧ (∀ s, (envHd ρ).2 = some s → SInv u s))
          (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.ret (.snd (.var (.succ .zero)))))
          (fun ρ x2 => x2 = (envHd (envTl ρ)).2 ∧ LocalRouterIn (ℓ := ℓ) (Pt := Pt) (w := w) capK capIn g x2) 0 :=
        SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
          have hin := hp.1.1.1.2; rw [ite_eq_right_iff.mpr fun h => (hp.1.2 h).elim] at hin
          rw [env3_eta ρ]; exact ⟨rfl, hin⟩
      have hr3 := SessOK.liftRe_renId2 (Γ := [qDom, routerStTy ℓ Pt])
        (P := fun (x2 : ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote)
            (ent : (Ty.prod .bool (.opt sTy)).denote) =>
          LocalRouterIn (ℓ := ℓ) (Pt := Pt) (w := w) capK capIn g x2 ∧
          (∀ s, ent.2 = some s → SInv u s))
        (Q := fun x2 _ (y : (Ty.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (.prod .bool (.opt sTy))).denote) =>
          LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) capK capIn g u x2 y.1 ∧
          (∀ s, y.2.2 = some s → SInv (u + 1) s)) hLazy
      have hr4 : SessOK w (aEnc ℓ Pt) Af Wdf
          (fun ρ : Env [.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (.prod .bool (.opt sTy)),
              (fsaeadHeaderIface ℓ Pt).dom (toFsTag g), .prod .bool (.opt sTy), qDom, routerStTy ℓ Pt] =>
            PLocal (envTl (envTl (envTl ρ))) ∧ envHd (envTl ρ) = (envHd (envTl (envTl (envTl ρ)))).2 ∧
            LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) capK capIn g u (envHd (envTl ρ)) (envHd ρ).1 ∧
            (∀ s, (envHd ρ).2.2 = some s → SInv (u + 1) s))
          (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.ret (.pair (.fst (.var .zero)) updE)))
          (fun ρ y => QOut (envTl (envTl (envTl ρ))) y) 0 :=
        SessOK.liftRe_ret_pure _ (by simp [pureBoundE, optMax2, hup]) (Nat.two_pow_pos w) fun ρ hp _ => by
          have hout := hp.2.2.1; rw [hp.2.1] at hout
          have hst := hupd ρ hp.1 hp.2.2.2
          dsimp only [QOut, RouterOut]
          rw [ite_eq_right_iff.mpr fun h => (hp.1.2 h).elim]
          rcases ρ with _ | ⟨y0, _ | ⟨x20, _ | ⟨ent0, _ | ⟨q0, _ | ⟨rSt0, _ | _⟩⟩⟩⟩⟩
          exact ⟨hout, hst⟩
      exact (SessOK.liftRe_bind hr1 (SessOK.liftRe_bind hr2
        (SessOK.liftRe_bind (hr3.conseq (fun _ h => ⟨h.2.2, h.1.2⟩) (fun _ _ _ h => h) hBl)
          (hr4.conseq (fun _ h => ⟨h.1.1.1, h.1.2.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl)))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hRunReal : SessOK w (aEnc ℓ Pt) Af Wdf PLocal
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 realBranch) QOut Blocal :=
      hRunBranch (SInv := fun u' => HybSessInv capK u' (maxWNat w)) rfl rfl hRealLe
        (fun ρ hp => by rw [env2_eta ρ]; exact hp.1.2.2.1 (envHd ρ).1) hRealLazy
        fun ρ hp hent => by
          rcases ρ with _ | ⟨y0, _ | ⟨x20, _ | ⟨ent0, _ | ⟨q0, _ | ⟨rSt0, _ | _⟩⟩⟩⟩⟩
          have hrinv := hp.1.2.2
          refine ⟨Nat.succ_le_succ hu, fun s hst hs => ?_, fun s st hs => (hrinv.2 s st hs).mono le_rfl (Nat.le_succ u) le_rfl⟩
          change (if s = q0.1 then y0.2 else rSt0.1 s).2 = some hst at hs
          by_cases hsq : s = q0.1
          · rw [ite_eq_left_iff.mpr fun h => (h hsq).elim] at hs; exact hent hst hs
          · rw [ite_eq_right_iff.mpr fun h => (hsq h).elim] at hs; exact (hrinv.1 s hst hs).mono le_rfl (Nat.le_succ u) le_rfl
    have hRunSlot : SessOK w (aEnc ℓ Pt) Af Wdf PLocal
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 slotBranch) QOut Blocal :=
      hRunBranch (SInv := fun u' => SlotSessInv (ℓ := ℓ) (Pt := Pt) capK u' (maxWNat w)) rfl rfl hSlotLe
        (fun ρ hp => by rw [env2_eta ρ]; exact hp.1.2.2.2 (envHd ρ).1) hSlotLazy
        fun ρ hp hent => by
          rcases ρ with _ | ⟨y0, _ | ⟨x20, _ | ⟨ent0, _ | ⟨q0, _ | ⟨rSt0, _ | _⟩⟩⟩⟩⟩
          have hrinv := hp.1.2.2
          refine ⟨Nat.succ_le_succ hu, fun s hst hs => (hrinv.1 s hst hs).mono le_rfl (Nat.le_succ u) le_rfl, fun s st hs => ?_⟩
          change (if s = q0.1 then y0.2 else rSt0.2 s).2 = some st at hs
          by_cases hsq : s = q0.1
          · rw [ite_eq_left_iff.mpr fun h => (h hsq).elim] at hs; exact hent st hs
          · rw [ite_eq_right_iff.mpr fun h => (hsq h).elim] at hs; exact (hrinv.2 s st hs).mono le_rfl (Nat.le_succ u) le_rfl
    have hFwd : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [qDom, routerStTy ℓ Pt] =>
          (RouterIn (w := w) FwdPre capK capIn uMax j g u (envHd ρ) ∧
           RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u (envHd (envTl ρ))) ∧
          (envHd ρ).1 = j)
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (.bind (Comp.query (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (toFsTag g) (.snd (.var .zero)))
            (.ret (.pair (.var .zero) (.var (.succ (.succ .zero)))))))
        QOut (BqFwd g) := by
      have hQry : SessOK w (aEnc ℓ Pt) Af Wdf
          (fun ρ : Env [qDom, routerStTy ℓ Pt] =>
            (RouterIn (w := w) FwdPre capK capIn uMax j g u (envHd ρ) ∧
             RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u (envHd (envTl ρ))) ∧
            (envHd ρ).1 = j)
          (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (Comp.query (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (toFsTag g) (.snd (.var .zero))))
          (fun ρ y1 => FwdPost g u (envHd ρ).2 y1) (0 + BqFwd g) :=
        SessOK.liftRe_query (I := fsaeadHeaderIface ℓ Pt) (toFsTag g) (.snd (.var .zero))
          (Be := 0) (Bq := BqFwd g) rfl
          (fun ρ hp hρ => by
            have hpre := hp.1.1.2; rw [ite_eq_left_iff.mpr fun h => (h hp.2).elim] at hpre
            rw [env2_eta ρ] at hρ ⊢; exact ⟨trivial, Nat.zero_le _, hFwdW _ hpre hρ.1.2⟩)
          (fun ρ hp hρ y1 hy1 => by
            have hpre := hp.1.1.2; rw [ite_eq_left_iff.mpr fun h => (h hp.2).elim] at hpre
            rw [env2_eta ρ] at hρ hy1; exact hFwdAns _ hpre hρ.1.2 y1 hy1)
      have hRetFwd : SessOK w (aEnc ℓ Pt) Af Wdf
          (fun ρ : Env [(fsaeadHeaderIface ℓ Pt).cod (toFsTag g), qDom, routerStTy ℓ Pt] =>
            ((RouterIn (w := w) FwdPre capK capIn uMax j g u (envHd (envTl ρ)) ∧
              RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u (envHd (envTl (envTl ρ)))) ∧
             (envHd (envTl ρ)).1 = j) ∧ FwdPost g u (envHd (envTl ρ)).2 (envHd ρ))
          (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
            (.ret (.pair (.var .zero) (.var (.succ (.succ .zero))))))
          (fun ρ y => QOut (envTl ρ) y) 0 :=
        SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
          have hpost := hp.2; have hrinv := hp.1.1.2.2
          dsimp only [QOut, RouterOut, RouterBoundedInv]
          rw [ite_eq_left_iff.mpr fun h => (h hp.1.2).elim]
          rcases ρ with _ | ⟨y1, _ | ⟨q0, _ | ⟨rSt0, _ | _⟩⟩⟩
          exact ⟨hpost, Nat.succ_le_succ hu, hrinv.mono le_rfl (Nat.le_succ u) le_rfl⟩
      exact (SessOK.liftRe_bind hQry hRetFwd).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hLtArm : SessOK w (aEnc ℓ Pt) Af Wdf PLocal
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (if stage then realBranch else slotBranch)) QOut Blocal := by
      cases stage with | false => exact hRunSlot | true => exact hRunReal
    have hGtArm : SessOK w (aEnc ℓ Pt) Af Wdf PLocal
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (if stage then slotBranch else realBranch)) QOut Blocal := by
      cases stage with | false => exact hRunReal | true => exact hRunSlot
    have hInnerIte := (SessOK.liftRe_ite_any (.lt (.fst (.var .zero)) (.nat j))
      (Qb := fun _ _ => True)
      (SessOK.liftRe_ret_pure (.lt (.fst (.var .zero)) (.nat j)) (m := max 0 j) rfl
        (by rw [Nat.zero_max]; exact hjFit) (fun _ _ _ => trivial))
      (hLtArm.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hGtArm.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)).conseq
      (B' := Blocal) (fun _ h => h) (fun _ _ _ h => h)
      (by rw [Nat.zero_add]; exact Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)
    have hEqCond : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [qDom, routerStTy ℓ Pt] =>
          RouterIn (w := w) FwdPre capK capIn uMax j g u (envHd ρ) ∧
          RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u (envHd (envTl ρ)))
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (.eqN (.fst (.var .zero)) (.nat j)))
        (fun ρ b => (b = true → (envHd ρ).1 = j) ∧ (b = false → (envHd ρ).1 ≠ j)) 0 :=
      SessOK.liftRe_ret_pure (.eqN (.fst (.var .zero)) (.nat j)) (m := max 0 j) rfl
        (by rw [Nat.zero_max]; exact hjFit)
        (fun ρ _ _ => by
          rw [env2_eta ρ]
          exact ⟨fun h => of_decide_eq_true h, fun h => of_decide_eq_false h⟩)
    exact sessOK_of_comp_eq ((SessOK.liftRe_ite_any (.eqN (.fst (.var .zero)) (.nat j))
      (Qb := fun (ρ : Env [qDom, routerStTy ℓ Pt]) b =>
        (b = true → (envHd ρ).1 = j) ∧ (b = false → (envHd ρ).1 ≠ j))
      hEqCond
      (hFwd.conseq (fun _ h => ⟨h.1, h.2.1 rfl⟩) (fun _ _ _ h => h) le_rfl)
      (hInnerIte.conseq (fun _ h => ⟨h.1, h.2.2 rfl⟩) (fun _ _ _ h => h) le_rfl)).conseq
      (B' := routerQueryMacroBudgetOfKd (idOf := idOf) (w := w) BqFwd capK capIn uMax qR
        Bbool Bs128 Bs256 Bkd opW g)
      (fun _ h => h) (fun _ _ _ h => h)
      (by rw [Nat.zero_add]; exact le_rfl)) rfl
  · exact (sessOK_of_false (fun _ hp => hu hp.1.1)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)

/-- **`routerQueryMacro_sessOK`**: corollary of `routerQueryMacro_sessOK_kd` at default
`aeadKDecAsymBudget`. -/
theorem routerQueryMacro_sessOK
    {FwdPre : (g : FSHdrTag) → ℕ → ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote → Prop}
    {FwdPost : (g : FSHdrTag) → ℕ →
      ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {BqFwd : FSHdrTag → ℕ}
    {capK capIn uMax qR j Bbool Bs128 Bs256 : ℕ}
    (stage la : Bool)
    (hInLo : 9 * ℓ + 4096 ≤ capIn)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hBIn72 : FsMultiRouterBudget w (capIn + 72) uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hHIn : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capIn (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hHIn72 : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (capIn + 72) (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (g : FSHdrTag) (u : ℕ)
    (hFwdW : ∀ x2, FwdPre g u x2 →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)) x2 →
      Wdf.q (.inr (.inr (toFsTag g))) x2 ≤ BqFwd g)
    (hFwdAns : ∀ x2, FwdPre g u x2 →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)) x2 →
      ∀ y1, Af (.inr (.inr (toFsTag g))) x2 y1 →
        ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) y1 ∧
        FwdPost g u x2 y1) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)), routerStTy ℓ Pt] =>
        RouterIn (w := w) FwdPre capK capIn uMax j g u (envHd ρ) ∧
        RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g))
      (fun ρ y =>
        RouterOut (w := w) (C := C) (encT := encT) FwdPost capK capIn j g u (envHd ρ) y.1 ∧
        RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax (u + 1) y.2)
      (routerQueryMacroBudget (idOf := idOf) (w := w) BqFwd capK capIn uMax qR Bbool Bs128 Bs256 opW g) := by
  let capQ := max capK (capIn + 72)
  have hKQ : capK ≤ capQ := Nat.le_max_left capK (capIn + 72)
  have hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j := by
    dsimp only [capQ]
    by_cases hle : capK ≤ capIn + 72
    · rw [Nat.max_eq_right hle]; exact hBIn72
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]; exact hBK
  have hHQ : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capQ (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf := by
    dsimp only [capQ]
    by_cases hle : capK ≤ capIn + 72
    · rw [Nat.max_eq_right hle]; exact hHIn72
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]; exact hHK
  exact routerQueryMacro_sessOK_kd (idOf := idOf) stage la hInLo hBK hBIn72 opW
    hHK hHIn hHIn72 hS
    (aeadKDecExpr_asym_sessOK (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf)
      (idOf := idOf) hKQ hBK hBQ opW hHQ)
    g u hFwdW hFwdAns

/-- `Bkd`-parameterized `RedFSAuthPkg.RouterQueryCert` wrapper (for `#47 redFSAuth` paired with
`aeadKDecExpr_joint_sessOK` under frozen `fig8XS`). -/
theorem routerQueryCert_of_hooks_kd
    {FwdPre : (g : FSHdrTag) → ℕ → ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote → Prop}
    {FwdPost : (g : FSHdrTag) → ℕ →
      ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {BqFwd : FSHdrTag → ℕ}
    {capK capIn uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    (stage la : Bool)
    (hInLo : 9 * ℓ + 4096 ≤ capIn)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hBIn72 : FsMultiRouterBudget w (capIn + 72) uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hHIn : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capIn (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hHIn72 : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (capIn + 72) (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (hKd : AeadKDecSessOK idOf (fsaeadHeaderIface ℓ Pt) hw0 Af Wdf capK (max capK (capIn + 72)) Bkd)
    (hFwdW : ∀ g u x2, FwdPre g u x2 →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)) x2 →
      Wdf.q (.inr (.inr (toFsTag g))) x2 ≤ BqFwd g)
    (hFwdAns : ∀ g u x2, FwdPre g u x2 →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)) x2 →
      ∀ y1, Af (.inr (.inr (toFsTag g))) x2 y1 →
        ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) y1 ∧
        FwdPost g u x2 y1) :
    Computational.Proofs.WordRAM.Session.RedFSAuthPkg.RouterQueryCert
      (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      idOf hw0 Af Wdf stage la j qR
      (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax)
      (RouterIn (ℓ := ℓ) (Pt := Pt) (w := w) FwdPre capK capIn uMax j)
      (RouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) FwdPost capK capIn j)
      (routerQueryMacroBudgetOfKd (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam)
        BqFwd capK capIn uMax qR Bbool Bs128 Bs256 Bkd opW) where
  rInit := routerBoundedInv_init capK uMax
  rVal := routerBoundedInv_valFitsW hBK
  queryOK g u := routerQueryMacro_sessOK_kd (idOf := idOf) stage la hInLo hBK hBIn72 opW
    hHK hHIn hHIn72 hS hKd g u (hFwdW g u) (hFwdAns g u)

/-- Consequence rule on `RedFSAuthPkg.RouterQueryCert` for adapting `(QPre, QPost, qB)` to
any stronger precondition `QPre'`, weaker postcondition `QPost'`, and larger budget `qB'`. -/
theorem routerQueryCert_conseq
    {stage la : Bool} {j qR : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre QPre' : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost QPost' : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB qB' : FSHdrTag → ℕ}
    (hc : Computational.Proofs.WordRAM.Session.RedFSAuthPkg.RouterQueryCert
      (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      idOf hw0 Af Wdf stage la j qR RInv QPre QPost qB)
    (hpre : ∀ g u x, QPre' g u x → QPre g u x)
    (hpost : ∀ g u x y1, QPre' g u x → QPost g u x y1 → QPost' g u x y1)
    (hB : ∀ g, qB g ≤ qB' g) :
    Computational.Proofs.WordRAM.Session.RedFSAuthPkg.RouterQueryCert
      (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      idOf hw0 Af Wdf stage la j qR RInv QPre' QPost' qB' where
  rInit := hc.rInit
  rVal := hc.rVal
  queryOK g u := (hc.queryOK g u).conseq
    (fun _ hp => ⟨hpre g u _ hp.1, hp.2⟩)
    (fun _ _ hp hq => ⟨hpost g u _ _ hp.1 hq.1, hq.2⟩)
    (hB g)

end RouterImpl

end RouterQuery

end Computational.Proofs.WordRAM.Session.RouterQuerySessOKPub
