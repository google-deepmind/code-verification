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
public import Computational.Proofs.WordRAM.Session.AutoSessRestRouter  -- proof-setup: allow-public-import shared wire-substitution and real-to-slot transfer engine

/-!
# SR-10 Router Query Certificates — `RouterQuerySessOKSubst`

**Not trusted.** §2A–2B Structural `substExpr`/`callE`/`callC` Combinators, `aeadREncExpr`, & `sampleIdealComp` (split from `RouterQuerySessOK` to keep every module well below 540s).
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

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst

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

open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (SessOK.liftRe_ret_pure
  SessOK.opaqueB_le SessOK.shieldB ShieldLe noOpsB optMax2 pureBoundE)
open Computational.Proofs.WordRAM.Session.AutoSessRestRouter (castCoinToSlot substOK_of_real_coinComp)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly isWireOnly_liftEnv1 isWireOnly_liftEnvFst)

/-! ## 2. Structural `substExpr` / `callE` Combinators & Monadic `HybridCosted` Subroutines -/

private theorem expr_congr3 {α β γ δ : Type} (h : α → β → γ → δ)
    {a1 a2 : α} {b1 b2 : β} {c1 c2 : γ}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) : h a1 b1 c1 = h a2 b2 c2 := by
  subst ha; subst hb; subst hc; rfl

private theorem wkTop1_var_eq {S : Sig} {O : Ops S} {a : Ty S} {Γ Δ : List (Ty S)}
    (f : ∀ ⦃u⦄, Var [a] u → Var (a :: Γ) u)
    (hf : ∀ ⦃u⦄ (v : Var [a] u), f v = renId1 v)
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) :
    ∀ ⦃u⦄ (v : Var [a] u), liftEnv1 envMap (f v) = .var (renId1 v)
  | _, .zero => by rw [hf Var.zero]; rfl

/-- Universal syntactic `substExpr` collapse on renamed expressions: whenever `envMap ∘ f` maps
every variable `v` to `.var (g v)`, `substExpr envMap (e.renameM f)` is syntactically `e.renameM g`
without unfolding any subterms of `e`. -/
theorem substExpr_renameM_eq {S : Sig} {O : Ops S} :
    ∀ {Γ Γ' Δ : List (Ty S)} {t : Ty S}
      (f : ∀ ⦃u⦄, Var Γ u → Var Γ' u)
      (g : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), envMap (f v) = .var (g v)) →
      ∀ (e : Expr O Γ t), substExpr envMap (e.renameM f) = e.renameM g :=
  fun f g envMap hfg e =>
    (AutoSessRestRouter.substExpr_renameM_eq f envMap e).trans
      ((AutoSessRestRouter.substExpr_congr e hfg).trans
        (AutoSessRestRouter.substExpr_var_renameM g e))

private theorem liftRen_comp {S : Sig} {x0 : Ty S} {Γ₁ Γ₂ Γ₃ : List (Ty S)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (g : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u)
    (fg : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u) (h : ∀ ⦃u⦄ (v : Var Γ₁ u), g (f v) = fg v) :
    ∀ ⦃u⦄ (v : Var (x0 :: Γ₁) u), liftRen g (liftRen f v) = liftRen fg v
  | _, .zero => rfl
  | _, .succ w => congrArg Var.succ (h w)

private theorem liftRen2_comp {S : Sig} {x0 x1 : Ty S} {Γ₁ Γ₂ Γ₃ : List (Ty S)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (g : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u)
    (fg : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u) (h : ∀ ⦃u⦄ (v : Var Γ₁ u), g (f v) = fg v) :
    ∀ ⦃u⦄ (v : Var (x0 :: x1 :: Γ₁) u),
      liftRen (liftRen g) (liftRen (liftRen f) v) = liftRen (liftRen fg) v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ w) => congrArg (fun x => Var.succ (Var.succ x)) (h w)


private theorem renameM_comp_eq {S : Sig} {O : Ops S} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      (g : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u)
      (fg : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u),
      (∀ ⦃u⦄ (v : Var Γ₁ u), g (f v) = fg v) →
      ∀ (e : Expr O Γ₁ t), (e.renameM f).renameM g = e.renameM fg :=
  fun f g fg h e =>
    (AutoSessRestRouter.expr_renameM_renameM f g e).trans
      ((AutoSessRestRouter.substExpr_var_renameM _ e).symm.trans
        ((AutoSessRestRouter.substExpr_congr e (fun _ v => congrArg Expr.var (h v))).trans
          (AutoSessRestRouter.substExpr_var_renameM fg e)))

private theorem mapPureVar_liftRen {S₁ S₂ : Sig} (baseTy : S₁.Base → Ty S₂)
    {x0 : Ty S₁} {Γ₁ Γ₂ : List (Ty S₁)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
    (g : ∀ ⦃w⦄, Var (mapPureCtx baseTy Γ₁) w → Var (mapPureCtx baseTy Γ₂) w)
    (hfg : ∀ ⦃u⦄ (v : Var Γ₁ u), mapPureVar baseTy (f v) = g (mapPureVar baseTy v)) :
    ∀ ⦃u⦄ (v : Var (x0 :: Γ₁) u),
      mapPureVar baseTy (liftRen f v) = liftRen g (mapPureVar baseTy v)
  | _, .zero => rfl
  | _, .succ w => congrArg Var.succ (hfg w)

private theorem mapPureVar_liftRen2 {S₁ S₂ : Sig} (baseTy : S₁.Base → Ty S₂)
    {x0 x1 : Ty S₁} {Γ₁ Γ₂ : List (Ty S₁)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
    (g : ∀ ⦃w⦄, Var (mapPureCtx baseTy Γ₁) w → Var (mapPureCtx baseTy Γ₂) w)
    (hfg : ∀ ⦃u⦄ (v : Var Γ₁ u), mapPureVar baseTy (f v) = g (mapPureVar baseTy v)) :
    ∀ ⦃u⦄ (v : Var (x0 :: x1 :: Γ₁) u),
      mapPureVar baseTy (liftRen (liftRen f) v) = liftRen (liftRen g) (mapPureVar baseTy v)
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ w) => congrArg (fun x => Var.succ (Var.succ x)) (hfg w)

private theorem wkTop1_comp_liftRen {S : Sig} {a : Ty S} {Γ₁ Γ₂ : List (Ty S)}
    (f1 : ∀ ⦃u⦄, Var [a] u → Var (a :: Γ₁) u)
    (f2 : ∀ ⦃u⦄, Var [a] u → Var (a :: Γ₂) u)
    (hf1 : ∀ ⦃u⦄ (v : Var [a] u), f1 v = renId1 v)
    (hf2 : ∀ ⦃u⦄ (v : Var [a] u), f2 v = renId1 v)
    (g : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) :
    ∀ ⦃u⦄ (v : Var [a] u), liftRen g (f1 v) = f2 v
  | _, .zero => by rw [hf1 Var.zero, hf2 Var.zero]; rfl

/-- `compilePureExpr` commutes with variable renaming whenever `g` tracks `mapPureVar M.baseTy ∘ f`. -/
theorem compilePureExpr_renameM_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ₁ Γ₂ : List (Ty S₁)} {t : Ty S₁}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      (g : ∀ ⦃w⦄, Var (mapPureCtx M.baseTy Γ₁) w → Var (mapPureCtx M.baseTy Γ₂) w),
      (∀ ⦃u⦄ (v : Var Γ₁ u), mapPureVar M.baseTy (f v) = g (mapPureVar M.baseTy v)) →
      ∀ (e : Expr O₁ Γ₁ t), compilePureExpr M (e.renameM f) = (compilePureExpr M e).renameM g
  | _, _, _, f, g, hfg, .var v => congrArg Expr.var (hfg v)
  | _, _, _, _, _, _, .unit => rfl
  | _, _, _, _, _, _, .bool _ => rfl
  | _, _, _, _, _, _, .nat _ => rfl
  | _, _, _, _, _, _, .none => rfl
  | _, _, _, _, _, _, .nil => rfl
  | _, _, _, f, g, hfg, .op o a => by
    dsimp only [Expr.renameM, compilePureExpr, Expr.wkTop1]
    exact congrArg₂ Expr.letE (compilePureExpr_renameM_eq M f g hfg a)
      (renameM_comp_eq _ (liftRen g) _
        (wkTop1_comp_liftRen _ _
          (fun _ v => by cases v with | zero => rfl | succ w => cases w)
          (fun _ v => by cases v with | zero => rfl | succ w => cases w) g)
        (M.opMacro o)).symm
  | _, _, _, f, g, hfg, .mulK k a =>
    congrArg (Expr.mulK k) (compilePureExpr_renameM_eq M f g hfg a)
  | _, _, _, f, g, hfg, .divK k a =>
    congrArg (Expr.divK k) (compilePureExpr_renameM_eq M f g hfg a)
  | _, _, _, f, g, hfg, .modK k a =>
    congrArg (Expr.modK k) (compilePureExpr_renameM_eq M f g hfg a)
  | _, _, _, f, g, hfg, .not a => congrArg Expr.not (compilePureExpr_renameM_eq M f g hfg a)
  | _, _, _, f, g, hfg, .fst a => congrArg Expr.fst (compilePureExpr_renameM_eq M f g hfg a)
  | _, _, _, f, g, hfg, .snd a => congrArg Expr.snd (compilePureExpr_renameM_eq M f g hfg a)
  | _, _, _, f, g, hfg, .inl a => congrArg Expr.inl (compilePureExpr_renameM_eq M f g hfg a)
  | _, _, _, f, g, hfg, .inr a => congrArg Expr.inr (compilePureExpr_renameM_eq M f g hfg a)
  | _, _, _, f, g, hfg, .some a => congrArg Expr.some (compilePureExpr_renameM_eq M f g hfg a)
  | _, _, _, f, g, hfg, .len a => congrArg Expr.len (compilePureExpr_renameM_eq M f g hfg a)
  | _, _, _, f, g, hfg, .tconst a => congrArg Expr.tconst (compilePureExpr_renameM_eq M f g hfg a)
  | _, _, _, f, g, hfg, .add a b =>
    congrArg₂ Expr.add (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .sub a b =>
    congrArg₂ Expr.sub (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .lt a b =>
    congrArg₂ Expr.lt (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .eqN a b =>
    congrArg₂ Expr.eqN (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .and a b =>
    congrArg₂ Expr.and (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .pair a b =>
    congrArg₂ Expr.pair (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .cons a b =>
    congrArg₂ Expr.cons (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .take a b =>
    congrArg₂ Expr.take (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .appendL K a b =>
    congrArg₂ (Expr.appendL K) (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .tget a b =>
    congrArg₂ Expr.tget (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .ite c a b =>
    expr_congr3 Expr.ite (compilePureExpr_renameM_eq M f g hfg c)
      (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .tset c a b =>
    expr_congr3 Expr.tset (compilePureExpr_renameM_eq M f g hfg c)
      (compilePureExpr_renameM_eq M f g hfg a) (compilePureExpr_renameM_eq M f g hfg b)
  | _, _, _, f, g, hfg, .letE a b =>
    congrArg₂ Expr.letE (compilePureExpr_renameM_eq M f g hfg a)
      (compilePureExpr_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) b)
  | _, _, _, f, g, hfg, .findB K a b =>
    congrArg₂ (Expr.findB K) (compilePureExpr_renameM_eq M f g hfg a)
      (compilePureExpr_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) b)
  | _, _, _, f, g, hfg, .anyB K a b =>
    congrArg₂ (Expr.anyB K) (compilePureExpr_renameM_eq M f g hfg a)
      (compilePureExpr_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) b)
  | _, _, _, f, g, hfg, .mapB K a b =>
    congrArg₂ (Expr.mapB K) (compilePureExpr_renameM_eq M f g hfg a)
      (compilePureExpr_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) b)
  | _, _, _, f, g, hfg, .caseOpt c a b =>
    expr_congr3 Expr.caseOpt (compilePureExpr_renameM_eq M f g hfg c)
      (compilePureExpr_renameM_eq M f g hfg a)
      (compilePureExpr_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) b)
  | _, _, _, f, g, hfg, .caseSum c a b =>
    expr_congr3 Expr.caseSum (compilePureExpr_renameM_eq M f g hfg c)
      (compilePureExpr_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) a)
      (compilePureExpr_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) b)
  | _, _, _, f, g, hfg, .foldrB K c a b =>
    expr_congr3 (Expr.foldrB K) (compilePureExpr_renameM_eq M f g hfg c)
      (compilePureExpr_renameM_eq M f g hfg a)
      (compilePureExpr_renameM_eq M (liftRen (liftRen f)) (liftRen (liftRen g))
        (mapPureVar_liftRen2 M.baseTy f g hfg) b)

/-- `multiMacroBundle` and `prgZeroMacroBundle` produce identical `compilePureExpr` ASTs without
unfolding `hybOpMacro`. -/
theorem compilePureExpr_multi_eq_prgZero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ {Γ : List (Ty (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))}
      {t : Ty (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)}
      (e : Expr _ Γ t),
      compilePureExpr (multiMacroBundle (Pt := Pt) C ℓ encT idOf) e =
        compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a =>
    congrArg₂ Expr.letE (compilePureExpr_multi_eq_prgZero C encT idOf a) rfl
  | _, _, .mulK k a => congrArg (Expr.mulK k) (compilePureExpr_multi_eq_prgZero C encT idOf a)
  | _, _, .divK k a => congrArg (Expr.divK k) (compilePureExpr_multi_eq_prgZero C encT idOf a)
  | _, _, .modK k a => congrArg (Expr.modK k) (compilePureExpr_multi_eq_prgZero C encT idOf a)
  | _, _, .not a => congrArg Expr.not (compilePureExpr_multi_eq_prgZero C encT idOf a)
  | _, _, .fst a => congrArg Expr.fst (compilePureExpr_multi_eq_prgZero C encT idOf a)
  | _, _, .snd a => congrArg Expr.snd (compilePureExpr_multi_eq_prgZero C encT idOf a)
  | _, _, .inl a => congrArg Expr.inl (compilePureExpr_multi_eq_prgZero C encT idOf a)
  | _, _, .inr a => congrArg Expr.inr (compilePureExpr_multi_eq_prgZero C encT idOf a)
  | _, _, .some a => congrArg Expr.some (compilePureExpr_multi_eq_prgZero C encT idOf a)
  | _, _, .len a => congrArg Expr.len (compilePureExpr_multi_eq_prgZero C encT idOf a)
  | _, _, .tconst a => congrArg Expr.tconst (compilePureExpr_multi_eq_prgZero C encT idOf a)
  | _, _, .add a b =>
    congrArg₂ Expr.add (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .sub a b =>
    congrArg₂ Expr.sub (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .lt a b =>
    congrArg₂ Expr.lt (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .eqN a b =>
    congrArg₂ Expr.eqN (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .and a b =>
    congrArg₂ Expr.and (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .pair a b =>
    congrArg₂ Expr.pair (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .cons a b =>
    congrArg₂ Expr.cons (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .take a b =>
    congrArg₂ Expr.take (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .appendL K a b =>
    congrArg₂ (Expr.appendL K) (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .tget a b =>
    congrArg₂ Expr.tget (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .letE a b =>
    congrArg₂ Expr.letE (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .findB K a b =>
    congrArg₂ (Expr.findB K) (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .anyB K a b =>
    congrArg₂ (Expr.anyB K) (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .mapB K a b =>
    congrArg₂ (Expr.mapB K) (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .ite c a b =>
    expr_congr3 Expr.ite (compilePureExpr_multi_eq_prgZero C encT idOf c)
      (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .tset c a b =>
    expr_congr3 Expr.tset (compilePureExpr_multi_eq_prgZero C encT idOf c)
      (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .caseOpt c a b =>
    expr_congr3 Expr.caseOpt (compilePureExpr_multi_eq_prgZero C encT idOf c)
      (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .caseSum c a b =>
    expr_congr3 Expr.caseSum (compilePureExpr_multi_eq_prgZero C encT idOf c)
      (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)
  | _, _, .foldrB K c a b =>
    expr_congr3 (Expr.foldrB K) (compilePureExpr_multi_eq_prgZero C encT idOf c)
      (compilePureExpr_multi_eq_prgZero C encT idOf a)
      (compilePureExpr_multi_eq_prgZero C encT idOf b)

section HybSubroutines

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}

/-- `substExpr`-aware sibling of `SessOK.liftPureOp`: reduces `substExpr envMap (liftFsExpr
(compilePureExpr M (.op o a)))` to `ha` + the unary `M.opMacro o` cert WITHOUT unfolding `M.opMacro o`! -/
theorem SessOK.liftSubstPureOp {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂)
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapPureCtx M.baseTy Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (o : O₁.Op) (a : Expr O₁ Γ (O₁.dom o))
    {P : Env Δ → Prop}
    {Pm : Env [mapTy M.baseTy (O₁.dom o)] → Prop}
    {Qm : Env [mapTy M.baseTy (O₁.dom o)] → (mapTy M.baseTy (O₁.cod o)).denote → Prop}
    {Q : Env Δ → (mapTy M.baseTy (O₁.cod o)).denote → Prop}
    {Ba Bm B : ℕ}
    (hm : SessOK w enc A Wd Pm
      (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (M.opMacro o)))
      Qm Bm)
    (ha : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (substExpr envMap (liftFsExpr (compilePureExpr M a))))
      (fun _ x => Pm (.cons x .nil)) Ba)
    (hpost : ∀ ρ x y, P ρ → Pm (.cons x .nil) → Qm (.cons x .nil) y → Q ρ y)
    (hB : Ba + Bm ≤ B) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (substExpr envMap (liftFsExpr (compilePureExpr M (.op o a)))))
      Q B := by
  have heq : substExpr envMap (liftFsExpr (compilePureExpr M (.op o a))) =
      .letE (substExpr envMap (liftFsExpr (compilePureExpr M a)))
        ((liftFsExpr (M.opMacro o)).renameM renId1) := by
    change Expr.letE (substExpr envMap (liftFsExpr (compilePureExpr M a)))
      (substExpr (liftEnv1 envMap) (liftFsExpr (Expr.wkTop1 (M.opMacro o)))) = _
    rw [Expr.wkTop1, liftFsExpr_renameM]
    exact congrArg (Expr.letE _)
      (substExpr_renameM_eq _ renId1 (liftEnv1 envMap)
        (wkTop1_var_eq _ (fun _ v => by cases v with | zero => rfl | succ w => cases w) envMap) _)
  rw [heq]
  exact (SessOK.liftReE_letE _ _ ha
    (SessOK.liftReE_renameM _ hm
      (fun ρ' hp hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact ⟨.cons x .nil, hp.2, ⟨hρ'.1, trivial⟩,
          (fun _ v => by cases v with | zero => rfl | succ w => cases w),
          fun y hy => hpost ρ x y hp.1 hp.2 hy⟩))).conseq
    (fun _ h => h) (fun _ _ _ h => h) hB

/-- Compositional `SessOK` rule for `callE arg body = .letE arg body` where `body = body0.renameM renId1`
on the tiny source AST (`rfl`!). -/
theorem SessOK.liftCallE {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂)
    {Γ : List (Ty S₁)} {dom cod : Ty S₁}
    (arg : Expr O₁ Γ dom) (body : Expr O₁ (dom :: Γ) cod) (body0 : Expr O₁ [dom] cod)
    (hbody : body = body0.renameM renId1)
    {P : Env (mapPureCtx M.baseTy Γ) → Prop}
    {Pm : Env [mapTy M.baseTy dom] → Prop}
    {Qm : Env [mapTy M.baseTy dom] → (mapTy M.baseTy cod).denote → Prop}
    {Q : Env (mapPureCtx M.baseTy Γ) → (mapTy M.baseTy cod).denote → Prop}
    {Ba Bm B : ℕ}
    (hm : SessOK w enc A Wd Pm
      (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (compilePureExpr M body0)))
      Qm Bm)
    (ha : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr (compilePureExpr M arg)))
      (fun _ x => Pm (.cons x .nil)) Ba)
    (hpost : ∀ ρ x y, P ρ → Pm (.cons x .nil) → Qm (.cons x .nil) y → Q ρ y)
    (hB : Ba + Bm ≤ B) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (liftFsExpr (compilePureExpr M (.letE arg body))))
      Q B := by
  have heq : liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M (.letE arg body)) =
      .letE (liftFsExpr (compilePureExpr M arg))
        ((liftFsExpr (compilePureExpr M body0)).renameM renId1) := by
    subst hbody
    change Expr.letE _ (liftFsExpr (compilePureExpr M (body0.renameM renId1))) = _
    rw [compilePureExpr_renameM_eq M renId1 renId1
      (fun _ v => by cases v with | zero => rfl | succ w => cases w) body0, liftFsExpr_renameM]
  rw [heq]
  exact (SessOK.liftReE_letE _ _ ha
    (SessOK.liftReE_renameM _ hm
      (fun ρ' hp hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact ⟨.cons x .nil, hp.2, ⟨hρ'.1, trivial⟩,
          (fun _ v => by cases v with | zero => rfl | succ w => cases w),
          fun y hy => hpost ρ x y hp.1 hp.2 hy⟩))).conseq
    (fun _ h => h) (fun _ _ _ h => h) hB

/-! ### Explicit-Budget `aeadREncExpr` and `sampleIdealComp` (`real` & `slot`) -/

/-- Explicit closed upper bound for `aeadREncExpr` (`deriveMsgKeys` + `aeadKEncExpr`, `0 * capQ`!). -/
@[expose] def aeadREncBudget (capK : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  let argT := Ty.prod BV256 (.prod slotAdT (PlainT (ℓ := ℓ) (Pt := Pt)))
  let mksT := Ty.prod BV256 (.prod BV256 (.prod BV128 (ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt))))
  let mksE : Expr (atomicFsOps ℓ Pt C encT) [argT] mksT :=
    opSym ℓ Pt C encT .deriveMsgKeys
      (.pair (Expr.fst (.var .zero))
        (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
          (.some (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var .zero)))))))
  let H := RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) capK (maxWNat w) opW
  aWorkL w H (.cons ((capK + 2, capK), (slotAdShp capK (maxWNat w), (capK + 2, capK))) .nil)
    (liftFsExpr mksE) +
  aWorkL w H (.cons (ofCaps capK 0 0 derivedMsgKeysT,
    (slotAdShp capK (maxWNat w), (capK + 2, capK))) .nil)
    (liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf))

theorem aeadREncExpr_sessOK_le {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {capK u qR j : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound I hw0 (aEnc ℓ Pt) A Wd) :
    ∃ Bre : ℕ, Bre ≤ aeadREncBudget (idOf := idOf) (w := w) capK opW ∧
      SessOK w (aEnc ℓ Pt) A Wd
        (fun ρ : Env [.prod BV256 (.prod slotAdT PlainT)] =>
          Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
          Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).2.1 ∧
          Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.2)
        (liftReE C K Dh encPt encT decT lam I hw0
          (liftFsExpr (aeadREncExpr ℓ Pt C encT idOf)))
        (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) Bre := by
  have hKlo := hB.2.1
  let argT := Ty.prod BV256 (.prod slotAdT (PlainT (ℓ := ℓ) (Pt := Pt)))
  let mksT := Ty.prod BV256 (.prod BV256 (.prod BV128 (ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt))))
  let mksE : Expr (atomicFsOps ℓ Pt C encT) [argT] mksT :=
    opSym ℓ Pt C encT .deriveMsgKeys
      (.pair (Expr.fst (.var .zero))
        (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
          (.some (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var .zero)))))))
  let P0 : Env [argT] → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
    Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).2.1 ∧
    Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.2
  have hu32Obl : LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW) (.inl (.inl (.u32Lit 0#32))) () :=
    ⟨by have hcap := hB.fits_cap; change 768 * 1 < 2 ^ w; change capK < 2 ^ w at hcap; omega,
     hB.fits_opIo (by change (1 + 1) + 1 ≤ _; omega)⟩
  obtain ⟨Bmks, hBmks_le, hMks0⟩ := SessOK.opaqueB_le
    (liftReE_sound (RouterHooks capK (maxWNat w) opW) hH (liftFsExpr mksE)
      (.cons ((capK + 2, capK), (slotAdShp capK (maxWNat w), (capK + 2, capK))) .nil)
      ⟨⟨trivial, ⟨⟨trivial, hu32Obl⟩, trivial⟩⟩, trivial⟩)
  have hMks : SessOK w (aEnc ℓ Pt) A Wd P0
      (liftReE C K Dh encPt encT decT lam I hw0 (liftFsExpr mksE))
      (fun _ mks => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mks.1 ∧
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mks.2.1 ∧
        Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) mks.2.2.1) Bmks :=
    hMks0.conseq
      (fun ρ h => by rcases ρ with _ | ⟨⟨s, ad, m⟩, _ | _⟩; exact ⟨⟨h.1, h.2.1, h.2.2⟩, trivial⟩)
      (fun _ mks _ _ => ⟨sat_bv256 (by omega) mks.1, sat_bv256 (by omega) mks.2.1,
        sat_bv128 (by omega) mks.2.2.1⟩) le_rfl
  obtain ⟨Bke, hBke_le, hKE⟩ := SessOK.opaqueB_le (aeadKEncExpr_sessOK (idOf := idOf) hB opW hH)
  let pairE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [mksT, argT]
      (.prod derivedMsgKeysT (.prod slotAdT PlainT)) :=
    .pair (.pair (.pair (.fst (.var .zero)) (.fst (.snd (.snd (.var .zero)))))
        (.fst (.snd (.var .zero))))
      (.snd (.var (.succ .zero)))
  have hPair : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [mksT, argT] => P0 (envTl ρ) ∧
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) (envHd ρ).2.2.1)
      (liftReE C K Dh encPt encT decT lam I hw0 pairE)
      (fun _ pr =>
        Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) pr.1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) pr.2.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) pr.2.2) 0 :=
    SessOK.liftRe_ret_pure pairE rfl (Nat.two_pow_pos w)
      (fun ρ h _ => by
        rcases ρ with _ | ⟨mks, _ | ⟨⟨s, ad, m⟩, _ | _⟩⟩
        exact ⟨⟨⟨h.2.1, h.2.2.2⟩, h.2.2.1⟩, h.1.2.1, h.1.2.2⟩)
  have hk := SessOK.liftReE_wkTop1 (Γ := [mksT, argT])
    (P := fun x : (Ty.prod (S := atomicSig ℓ Pt) derivedMsgKeysT (.prod slotAdT PlainT)).denote =>
      Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) x.1 ∧
      Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) x.2.1 ∧
      Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) x.2.2)
    (Q := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) hKE
  have hInner := SessOK.liftReE_letE
    (Q := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct)
    pairE ((liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf)).renameM renId1)
    hPair (hk.conseq
      (P' := fun ρ : Env (Ty.prod derivedMsgKeysT (.prod slotAdT PlainT) :: [mksT, argT]) =>
        (P0 (envTl (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd (envTl ρ)).1 ∧
          Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd (envTl ρ)).2.1 ∧
          Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) (envHd (envTl ρ)).2.2.1) ∧
        Sat (aEnc ℓ Pt) derivedMsgKeysT (ofCaps capK 0 0 derivedMsgKeysT) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.2)
      (Q' := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct)
      (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
  refine ⟨Bmks + Bke, Nat.add_le_add hBmks_le hBke_le, ?_⟩
  exact (SessOK.liftReE_letE
    (Q := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct)
    (liftFsExpr mksE)
    (.letE pairE ((liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf)).renameM renId1)) hMks hInner).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def sampleIdeal_initE :
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [slotAdT] (ReductionDsl.B 32) :=
  liftFsExpr (opPure ℓ Pt C encT (.bytesLit 32 []) .unit)

@[expose] def sampleIdeal_appE :
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [BV128, ReductionDsl.B 32, slotAdT] (ReductionDsl.B 32) :=
  liftFsExpr (opPure ℓ Pt C encT .bytesAppend16
    (.pair (.var (.succ .zero)) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))

@[expose] def sampleIdeal_u64E :
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [BV128, ReductionDsl.B 32, slotAdT] U64 :=
  liftFsExpr (opPure ℓ Pt C encT .bytesToU64Le
    (opPure ℓ Pt C encT (.bytesTakeK 16 8)
      (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))

@[expose] def sampleIdeal_lHdrBody0 :
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [slotAdT] wireSignalHdrT :=
  let v : Expr (atomicFsOps ℓ Pt C encT) [slotAdT] slotAdT := .var .zero
  let i := Expr.fst v
  let T? := Expr.snd (Expr.fst (Expr.snd v))
  let pub := Expr.snd (Expr.snd v)
  let srk := Expr.caseOpt T?
    (pkLitExpr ℓ Pt C encT CryptoGames.Ratchet.LibsignalInst.dummyKey)
    (opPtEncPk ℓ Pt C encT (.var .zero))
  liftFsExpr (.pair
    (.pair (opPure ℓ Pt C encT (.u8Lit CryptoGames.LibsignalSession.currentVersion) .unit)
      (.pair srk
        (.pair (opPure ℓ Pt C encT .u32OfNat (.sub i (.nat 1))) (Expr.fst pub))))
    (.pair (Expr.fst (Expr.snd pub)) (Expr.snd (Expr.snd (Expr.snd pub)))))

/-- Explicit closed upper bound for `sampleIdealComp` (used in both `real` and `slot` `.tr`/`.ch`,
`0 * capQ`!). Written without `let` bindings so `Nat.add_le_add` matches `aWorkL` heads in `O(1)`
without unfolding `aWorkL`. -/
@[expose] def sampleIdealBudget (capK Bs128 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  aWorkL (Γ := [slotAdT]) w
    (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW)
    (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)
    (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) +
  nBlocks ℓ * (Bs128 +
    aWorkL (Γ := [BV128, ReductionDsl.B 32, slotAdT]) w
      (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) capK (maxWNat w) opW)
      (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)))
      (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) +
  ((Bs128 +
    aWorkL (Γ := [BV128, ReductionDsl.B 32, slotAdT]) w
      (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) capK (maxWNat w) opW)
      (.cons (capK + 2, capK) (.cons (capK + 2, capK)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)))
      (sampleIdeal_u64E (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) +
   (max
      (aWorkL (Γ := [slotAdT]) w
        (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam) capK (maxWNat w) opW)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)
        (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var .zero))))
      (aWorkL (Γ := [slotAdT]) w
        (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam) capK (maxWNat w) opW)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)
        (sampleIdeal_lHdrBody0 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam))) +
    aWorkL (Γ := [.prod wireSignalHdrT (ReductionDsl.B 32)]) w
      (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) capK (maxWNat w) opW)
      (.cons (wireSignalHdrShp capK, (capK + 2, capK)) .nil)
      (liftFsExpr (signalEncodeSerOnlyExpr ℓ Pt C encT))))

section SampleIdealAndHybSubroutines

variable {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
  {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}

private theorem small_fits_of_budget {capK u qR j c : ℕ}
    (hB : FsMultiRouterBudget w capK u ℓ qR j) (hc : c ≤ 768 * (capK + ℓ)) : Fits w c := by
  rcases hB with ⟨_, _, h3, _, _⟩
  show c < 2 ^ w; omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sampleIdeal_satBs {capK : ℕ} (hKlo : 9 * ℓ + 4096 ≤ capK)
    (k : ℕ) (bs : Bytes) (hk : k ≤ nBlocks ℓ) (hlen : bs.length = 16 * k) :
    Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) bs := by
  have h16 : 16 * (nBlocks ℓ) ≤ ℓ + 16 := by show 16 * (ℓ / 16 + 1) ≤ ℓ + 16; omega
  refine ⟨by change (bs.length + 31) / 32 ≤ capK + 2; omega, ?_⟩
  change (aEnc ℓ Pt (.bytes 32) bs).length ≤ capK
  rw [aEnc_bytes_length]; omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sampleIdeal_satBs_tight
    (k : ℕ) (bs : Bytes) (hk : k ≤ nBlocks ℓ) (hlen : bs.length = 16 * k) :
    Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (ℓ / 32 + 2, 9 * ℓ + 256) bs := by
  have h16 : 16 * (nBlocks ℓ) ≤ ℓ + 16 := by show 16 * (ℓ / 16 + 1) ≤ ℓ + 16; omega
  refine ⟨by change (bs.length + 31) / 32 ≤ ℓ / 32 + 2; omega, ?_⟩
  change (aEnc ℓ Pt (.bytes 32) bs).length ≤ 9 * ℓ + 256
  rw [aEnc_bytes_length]; omega

private theorem liftReE_qFree_dest {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hqf : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam e)
    (h : SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 e) Q B)
    (ρ : Env Γ) (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) :
    exprFitsW w (aEnc ℓ Pt) e ρ ∧
    exprWork (fun o x => Wdf.f (.inl (.inl o)) x) e ρ ≤ B := by
  unfold liftReE at h
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 e hqf] at h
  exact ⟨(Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.exprFitsW_liftReX
      C K Dh encPt encT decT lam (aEnc ℓ Pt) e ρ).1 (SessOK.ret_dest h ρ hp hρ).1,
    by rw [← Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.exprWork_liftReX]
       exact (SessOK.ret_dest h ρ hp hρ).2.1⟩

private theorem sampleIdeal_initDest {capK uMax qR j : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf) :
    ∃ Binit : ℕ,
      ShieldLe Binit (aWorkL (Γ := [slotAdT]) w
        (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam) capK (maxWNat w) opW)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)
        (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ => EnvSat (aEnc ℓ Pt) (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil) ρ)
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (fun _ _ => True) Binit := by
  have hKlo := hB.2.1
  have hInitObl : LiftReExprSOK.opObl w
      (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) capK (maxWNat w) opW)
      (.inl (.inl (.bytesLit 32 []))) () :=
    ⟨small_fits_of_budget hB (by
       change 9 * ([] : Bytes).length + 1 ≤ _; simp only [List.length_nil]; omega),
     hB.fits_opIo (by
       change (1 + (((32 : ℕ+).val * (0 + ((32 : ℕ+).val + ([] : Bytes).length)) + 31) / 32 + 1)) + 1 ≤ _
       simp only [PNat.val_ofNat, List.length_nil, Nat.zero_add, Nat.add_zero]; omega)⟩
  obtain ⟨Binit, hB_le, h0⟩ := SessOK.opaqueB_le
    (liftReE_sound (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf)
      (RouterHooks capK (maxWNat w) opW) hH
      (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil) ⟨trivial, hInitObl⟩)
  exact ⟨Binit, ⟨hB_le⟩, h0.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem sampleIdeal_app_aOk {capK uMax qR j : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) :
    (aExprL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) capK (maxWNat w) opW)
      (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)))
      (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam))).2 := by
  have hKlo := hB.2.1
  refine ⟨⟨trivial, ⟨trivial, ?_⟩⟩, ?_⟩
  · exact ⟨small_fits_of_budget hB (by change 9 * 16 + 1 ≤ _; omega),
      hB.fits_opIo (by change (1 + ((16 * ((capK + 2) + 16) + 31) / 32 + 1)) + 1 ≤ _; omega)⟩
  · exact ⟨small_fits_of_budget hB (by change (9 * ℓ + 256) + 144 ≤ _; omega),
      hB.fits_opIo (by
        change (((32 * max (ℓ / 32 + 2) 1 + 31) / 32 + 1) + ((16 * max (ℓ / 32 + 2) 1 + 31) / 32 + 1) + 1 +
          ((32 * (max (ℓ / 32 + 2) 1 + 2) + 31) / 32 + 1)) + 1 ≤ _; omega)⟩

private theorem sampleIdeal_appDest {capK uMax qR j : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf) :
    ∃ Bapp : ℕ,
      ShieldLe Bapp (aWorkL (Γ := [BV128, ReductionDsl.B 32, slotAdT]) w
        (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam) capK (maxWNat w) opW)
        (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
          (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)))
        (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ => EnvSat (aEnc ℓ Pt) (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
          (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil))) ρ)
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (fun _ _ => True) Bapp := by
  obtain ⟨Bapp, hB_le, h0⟩ := SessOK.opaqueB_le
    (liftReE_sound (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf)
      (RouterHooks capK (maxWNat w) opW) hH
      (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)))
      (sampleIdeal_app_aOk hB opW))
  exact ⟨Bapp, ⟨hB_le⟩, h0.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl⟩

private theorem sampleIdeal_blocks_real_sessOK {capK uMax qR j Bbool Bs128 Bs256 Binit Bapp : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (hInitDest : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ => EnvSat (aEnc ℓ Pt) (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil) ρ)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
      (fun _ _ => True) Binit)
    (hAppDest : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ => EnvSat (aEnc ℓ Pt) (.cons (capK + 2, capK) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
        (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil))) ρ)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
      (fun _ _ => True) Bapp) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.iter (nBlocks ℓ)
          (liftFsExpr (opPure ℓ Pt C encT (.bytesLit 32 []) .unit))
          (.bind (Comp.sample (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (UniformSamplerTag.base .bv128) .unit)
            (.ret (liftFsExpr (opPure ℓ Pt C encT .bytesAppend16
              (.pair (.var (.succ .zero)) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero)))))))))
      (fun _ bs => bs.length = 16 * nBlocks ℓ) (Binit + nBlocks ℓ * (Bs128 + Bapp)) := by
  have hKlo := hB.2.1
  have hnbFit : Fits w (nBlocks ℓ) := small_fits_of_budget hB (by
    show ℓ / 16 + 1 ≤ 768 * (capK + ℓ); omega)
  let I0 := fsaeadHeaderIface ℓ Pt
  let adShp := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)
  let initE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [slotAdT] (ReductionDsl.B 32) :=
    liftFsExpr (opPure ℓ Pt C encT (.bytesLit 32 []) .unit)
  have hInitQ : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam initE := by
    unfold LiftQFree; rw [LiftReExprSOK.qFree_liftReX_eq]; rfl
  have hInit : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT adShp (envHd ρ))
      (liftReE C K Dh encPt encT decT lam I0 hw0 initE)
      (fun _ bs => bs.length = 16 * 0) Binit :=
    SessOK.liftRe_ret (B := Binit) initE hInitQ
      (fun ρ hp hρ => by
        rcases ρ with _ | ⟨ad, _ | _⟩
        exact (liftReE_qFree_dest initE hInitQ hInitDest (.cons ad .nil) ⟨hp, trivial⟩ hρ).1)
      (fun _ _ _ => rfl)
      (fun ρ hp hρ => by
        rcases ρ with _ | ⟨ad, _ | _⟩
        exact (liftReE_qFree_dest initE hInitQ hInitDest (.cons ad .nil) ⟨hp, trivial⟩ hρ).2)
  let appE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [BV128, ReductionDsl.B 32, slotAdT] (ReductionDsl.B 32) :=
    liftFsExpr (opPure ℓ Pt C encT .bytesAppend16
      (.pair (.var (.succ .zero)) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))
  have hAppQ : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam appE := by
    unfold LiftQFree; rw [LiftReExprSOK.qFree_liftReX_eq]; rfl
  have hStep : ∀ k < nBlocks ℓ,
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [ReductionDsl.B 32, slotAdT] =>
          Sat (aEnc ℓ Pt) slotAdT adShp (envHd (envTl ρ)) ∧ (envHd ρ).length = 16 * k)
        (liftReC C K Dh encPt encT decT lam I0 hw0
          (.bind (Comp.sample (I := withAtomicSmp I0) (UniformSamplerTag.base .bv128) .unit)
            (.ret appE)))
        (fun _ bs => bs.length = 16 * (k + 1)) (Bs128 + Bapp) := by
    intro k hk
    have hAppRet : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [BV128, ReductionDsl.B 32, slotAdT] =>
          (Sat (aEnc ℓ Pt) slotAdT adShp (envHd (envTl (envTl ρ))) ∧
            (envHd (envTl ρ)).length = 16 * k) ∧
          Sat (aEnc ℓ Pt) BV128 (capK + 2, capK) (envHd ρ))
        (liftReE C K Dh encPt encT decT lam I0 hw0 appE)
        (fun _ bs => bs.length = 16 * (k + 1)) Bapp :=
      SessOK.liftRe_ret (B := Bapp) appE hAppQ
        (fun ρ hp hρ => by
          rcases ρ with _ | ⟨bv, _ | ⟨acc, _ | ⟨ad, _ | _⟩⟩⟩
          exact (liftReE_qFree_dest appE hAppQ hAppDest (.cons bv (.cons acc (.cons ad .nil)))
            ⟨hp.2, sampleIdeal_satBs_tight k acc (Nat.le_of_lt hk) hp.1.2, hp.1.1, trivial⟩ hρ).1)
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨bv, _ | ⟨acc, _ | ⟨ad, _ | _⟩⟩⟩
          change (acc ++ (CryptoGames.CBC.blockToBytesLE bv)).length = 16 * (k + 1)
          rw [List.length_append]
          have h1 : acc.length = 16 * k := hp.1.2
          have h2 : (CryptoGames.CBC.blockToBytesLE bv).length = 16 := by
            simp [CryptoGames.CBC.blockToBytesLE]
          omega)
        (fun ρ hp hρ => by
          rcases ρ with _ | ⟨bv, _ | ⟨acc, _ | ⟨ad, _ | _⟩⟩⟩
          exact (liftReE_qFree_dest appE hAppQ hAppDest (.cons bv (.cons acc (.cons ad .nil)))
            ⟨hp.2, sampleIdeal_satBs_tight k acc (Nat.le_of_lt hk) hp.1.2, hp.1.1, trivial⟩ hρ).2)
    exact (SessOK.liftRe_bind (Bc := 0 + Bs128) (Bk := Bapp)
      (SessOK.liftRe_sample_bv128 (Be := 0) (Bs := Bs128) .unit rfl
        (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hS.w128⟩)
        (fun _ _ _ y hy => ⟨hS.fit128 y hy, sat_bv128 (by omega) y⟩))
      hAppRet).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact SessOK.liftRe_iter_any (n := nBlocks ℓ) initE
    (fun _ k bs => bs.length = 16 * k) hnbFit hInit hStep

private theorem sampleIdeal_fin_real_sessOK {capK uMax qR j Bu64 Bhdr Bsig : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hU64 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [ReductionDsl.B 32, slotAdT] =>
        EnvSat (aEnc ℓ Pt) (.cons (capK + 2, capK)
          (.cons (slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)) .nil)) ρ)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (sampleU64Comp ℓ Pt C encT
          (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
      (fun _ _ => True) Bu64)
    (hHdr0 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var .zero))))
      (fun _ h => Sat (aEnc ℓ Pt) wireSignalHdrT (wireSignalHdrShp capK) h) Bhdr)
    (hSig0 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod wireSignalHdrT (ReductionDsl.B 32)] =>
        Sat (aEnc ℓ Pt) wireSignalHdrT (wireSignalHdrShp capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) (envHd ρ).2)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (signalEncodeSerOnlyExpr ℓ Pt C encT)))
      (fun _ ser => Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) ser) Bsig) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [ReductionDsl.B 32, slotAdT] =>
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd (envTl ρ)) ∧
        (envHd ρ).length = 16 * nBlocks ℓ)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.bind (liftFsCoinComp (sampleU64Comp ℓ Pt C encT
            (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
          (.ret (.pair (.pair (.letE (.pair
                (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var (.succ (.succ .zero)))))
                (.var (.succ .zero)))
              (liftFsExpr (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))))
            (.var .zero))
            (liftFsExpr (saltOfSlotAdExpr ℓ Pt C encT (.var (.succ (.succ .zero)))))))))
      (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) (Bu64 + (Bhdr + Bsig)) := by
  have hKlo := hB.2.1
  let I0 := fsaeadHeaderIface ℓ Pt
  let adShp := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)
  let hdrE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [U64, ReductionDsl.B 32, slotAdT] wireSignalHdrT :=
    liftFsExpr (lHeaderExpr ℓ Pt C encT (.var (.succ (.succ .zero))))
  let Pf : Env [U64, ReductionDsl.B 32, slotAdT] → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) (envHd (envTl ρ)) ∧
    Sat (aEnc ℓ Pt) slotAdT adShp (envHd (envTl (envTl ρ)))
  have hHdr := SessOK.liftReE_renameM (Γ := [slotAdT]) (Δ := [U64, ReductionDsl.B 32, slotAdT])
    (P' := Pf) (Q' := fun _ h => Sat (aEnc ℓ Pt) wireSignalHdrT (wireSignalHdrShp capK) h)
    (fun _ v => match v with | .zero => .succ (.succ .zero)) hHdr0
    (fun ρ hp hρ => by
      rcases ρ with _ | ⟨tag, _ | ⟨bs, _ | ⟨ad, _ | _⟩⟩⟩
      exact ⟨.cons ad .nil, hp.2, ⟨hρ.2.2.1, trivial⟩,
        fun ⦃_⦄ v => match v with | .zero => rfl, fun _ h => h⟩)
  have hBs : SessOK w (aEnc ℓ Pt) Af Wdf Pf
      (liftReE C K Dh encPt encT decT lam I0 hw0 (.var (.succ .zero)))
      (fun _ bs => Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) bs) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ h _ => by rcases ρ with _ | ⟨_, _ | ⟨bs, _ | ⟨_, _ | _⟩⟩⟩; exact h.1)
  have hSig : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env (Ty.prod wireSignalHdrT (ReductionDsl.B 32) :: [U64, ReductionDsl.B 32, slotAdT]) =>
        Sat (aEnc ℓ Pt) wireSignalHdrT (wireSignalHdrShp capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) (envHd ρ).2)
      (liftReE C K Dh encPt encT decT lam I0 hw0
        (liftFsExpr (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))))
      (fun _ ser => Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) ser) Bsig := by
    rw [exprWkTop1, liftFsExpr_renameM]
    exact SessOK.liftReE_renameM _ hSig0
      (fun ρ' hp hρ' => by
        rcases ρ' with _ | ⟨x, _⟩
        exact ⟨.cons x .nil, hp, ⟨hρ'.1, trivial⟩,
          fun ⦃_⦄ v => match v with | .zero => rfl, fun _ h => h⟩)
  have hSer := SessOK.liftReE_letE
    (Q := fun _ ser => Sat (aEnc ℓ Pt) (ReductionDsl.B 32) (capK + 2, capK) ser)
    (.pair hdrE (.var (.succ .zero)))
    (liftFsExpr (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT)))
    (SessOK.liftReE_pair hdrE (.var (.succ .zero)) hHdr hBs)
    (hSig.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
  have hTag : SessOK w (aEnc ℓ Pt) Af Wdf Pf
      (liftReE C K Dh encPt encT decT lam I0 hw0 (.var .zero : Expr _ [U64, ReductionDsl.B 32, slotAdT] U64))
      (fun _ tag => Sat (aEnc ℓ Pt) U64 (capK + 2, capK) tag) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ _ _ => by rcases ρ with _ | ⟨tag, _⟩; exact sat_u64 (by omega) tag)
  have hSalt : SessOK w (aEnc ℓ Pt) Af Wdf Pf
      (liftReE C K Dh encPt encT decT lam I0 hw0
        (liftFsExpr (saltOfSlotAdExpr ℓ Pt C encT (.var (.succ (.succ .zero))))))
      (fun _ s => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) s) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ h _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨ad, _ | _⟩⟩⟩; exact h.2.2.2.2.2.1)
  have hFin := (SessOK.liftReE_pair _ _ (SessOK.liftReE_pair _ (.var .zero) hSer hTag) hSalt).conseq
    (Q' := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct)
    (B' := Bhdr + Bsig) (fun _ h => h)
    (fun _ ct _ h => by rcases ct with ⟨⟨ser, tag⟩, s⟩; exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩) (by omega)
  exact SessOK.liftRe_bind
    (Qb := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct)
    (hU64.conseq
      (P' := fun ρ : Env [ReductionDsl.B 32, slotAdT] =>
        Sat (aEnc ℓ Pt) slotAdT adShp (envHd (envTl ρ)) ∧ (envHd ρ).length = 16 * nBlocks ℓ)
      (Q' := fun _ _ => True)
      (fun ρ h => by
        rcases ρ with _ | ⟨bs, _ | ⟨ad, _ | _⟩⟩
        exact ⟨sampleIdeal_satBs hKlo (nBlocks ℓ) bs le_rfl h.2, ⟨h.1, trivial⟩⟩)
      (fun _ _ _ _ => trivial) le_rfl)
    (hFin.conseq
      (fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨bs, _ | ⟨ad, _ | _⟩⟩⟩
        exact ⟨sampleIdeal_satBs hKlo (nBlocks ℓ) bs le_rfl h.1.2, h.1.1⟩)
      (fun _ _ _ h => h) le_rfl)

theorem sampleIdealComp_sessOK_le {capK uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hB : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hH : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bideal : ℕ, Bideal ≤ sampleIdealBudget (w := w) capK Bs128 opW ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (liftFsCoinComp (sampleIdealComp ℓ Pt C encT
            (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
        (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) Bideal := by
  obtain ⟨Binit, hBinit_le, hInitDest⟩ := sampleIdeal_initDest hB opW hH
  obtain ⟨Bapp, hBapp_le, hAppDest⟩ := sampleIdeal_appDest hB opW hH
  let H := RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) capK (maxWNat w) opW
  let adShp := slotAdShp (ℓ := ℓ) (Pt := Pt) capK (maxWNat w)
  let u64ECtx : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [BV128, ReductionDsl.B 32, slotAdT] U64 :=
    liftFsExpr (opPure ℓ Pt C encT .bytesToU64Le
      (opPure ℓ Pt C encT (.bytesTakeK 16 8)
        (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))
  obtain ⟨Bu64, hBu64_le, hU64⟩ := SessOK.shieldB
    (sampleU64Comp_sessOK (Γ := [ReductionDsl.B 32, slotAdT]) hB opW hH hS.w128 hS.fit128
      (.cons (capK + 2, capK) (.cons adShp .nil))
      (aWorkL w H (.cons (capK + 2, capK) (.cons (capK + 2, capK) (.cons adShp .nil))) u64ECtx) le_rfl)
  obtain ⟨Bhdr, hBhdr_le, hHdr0⟩ := SessOK.shieldB
    (lHeaderExpr_sessOK (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf) hB opW hH)
  obtain ⟨Bsig, hBsig_le, hSig0⟩ := SessOK.shieldB
    (signalEncodeSerOnlyExpr_sessOK (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf) hB opW hH)
  have hBud : Binit + nBlocks ℓ * (Bs128 + Bapp) + (Bu64 + (Bhdr + Bsig)) ≤
      sampleIdealBudget (w := w) capK Bs128 opW :=
    Nat.add_le_add
      (Nat.add_le_add hBinit_le.out (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hBapp_le.out)))
      (Nat.add_le_add hBu64_le.out
        (Nat.add_le_add (hBhdr_le.out.trans (Nat.le_max_left _ _)) hBsig_le.out))
  refine ⟨Binit + nBlocks ℓ * (Bs128 + Bapp) + (Bu64 + (Bhdr + Bsig)), hBud, ?_⟩
  have hCompEq :
      liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
        (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)) =
      .bind (.iter (nBlocks ℓ)
          (liftFsExpr (opPure ℓ Pt C encT (.bytesLit 32 []) .unit))
          (.bind (Comp.sample (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (UniformSamplerTag.base .bv128) .unit)
            (.ret (liftFsExpr (opPure ℓ Pt C encT .bytesAppend16
              (.pair (.var (.succ .zero)) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))))))
        (.bind (liftFsCoinComp (sampleU64Comp ℓ Pt C encT
            (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
          (.ret (.pair (.pair (.letE (.pair
                (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var (.succ (.succ .zero)))))
                (.var (.succ .zero)))
              (liftFsExpr (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))))
            (.var .zero))
            (liftFsExpr (saltOfSlotAdExpr ℓ Pt C encT (.var (.succ (.succ .zero)))))))) := rfl
  rw [hCompEq]
  exact SessOK.liftRe_bind
    (Qb := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct)
    (sampleIdeal_blocks_real_sessOK hB hS hInitDest hAppDest)
    (sampleIdeal_fin_real_sessOK hB hU64 hHdr0 hSig0)

end SampleIdealAndHybSubroutines

end HybSubroutines
/-! ### §2B. `callC` Renaming Combinators & Monadic `HybridCosted` Subroutines -/

section CallCCombinators

/-- Syntactic check excluding `findM`/`anyM`/`mapM`/`consumeFirstM` (whose `substQueryComp` lowering
branches on `queries = 0`). Every `HybridCosted` and `sampleIdealComp` AST satisfies `noMLoopsB = true`
by `rfl`. -/
@[expose] def noMLoopsB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noMLoopsB c && noMLoopsB k
  | _, _, .iter _ _ body | _, _, .foldM _ _ _ body => noMLoopsB body
  | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ =>
      false

theorem comp_renameM_comp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      (g : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u)
      (fg : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u),
      (∀ ⦃u⦄ (v : Var Γ₁ u), g (f v) = fg v) →
      ∀ (c : Comp O I Γ₁ t), (c.renameM f).renameM g = c.renameM fg
  | _, _, _, _, f, g, fg, h, .ret e => congrArg Comp.ret (renameM_comp_eq f g fg h e)
  | _, _, _, _, f, g, fg, h, .bind c k =>
    congrArg₂ Comp.bind (comp_renameM_comp_eq f g fg h c)
      (comp_renameM_comp_eq (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h) k)
  | _, _, _, _, f, g, fg, h, .ite b c d =>
    expr_congr3 Comp.ite (renameM_comp_eq f g fg h b)
      (comp_renameM_comp_eq f g fg h c) (comp_renameM_comp_eq f g fg h d)
  | _, _, _, _, f, g, fg, h, .caseOpt e n s =>
    expr_congr3 Comp.caseOpt (renameM_comp_eq f g fg h e)
      (comp_renameM_comp_eq f g fg h n)
      (comp_renameM_comp_eq (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h) s)
  | _, _, _, _, f, g, fg, h, .caseSum e l r =>
    expr_congr3 Comp.caseSum (renameM_comp_eq f g fg h e)
      (comp_renameM_comp_eq (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h) l)
      (comp_renameM_comp_eq (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h) r)
  | _, _, _, _, f, g, fg, h, .sample s e =>
    congrArg (Comp.sample s) (renameM_comp_eq f g fg h e)
  | _, _, _, _, f, g, fg, h, .query q e =>
    congrArg (Comp.query q) (renameM_comp_eq f g fg h e)
  | _, _, _, _, f, g, fg, h, .iter n e body =>
    congrArg₂ (Comp.iter n) (renameM_comp_eq f g fg h e)
      (comp_renameM_comp_eq (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h) body)
  | _, _, _, _, f, g, fg, h, .findM K l p =>
    congrArg₂ (Comp.findM K) (renameM_comp_eq f g fg h l)
      (comp_renameM_comp_eq (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h) p)
  | _, _, _, _, f, g, fg, h, .anyM K l p =>
    congrArg₂ (Comp.anyM K) (renameM_comp_eq f g fg h l)
      (comp_renameM_comp_eq (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h) p)
  | _, _, _, _, f, g, fg, h, .mapM K l p =>
    congrArg₂ (Comp.mapM K) (renameM_comp_eq f g fg h l)
      (comp_renameM_comp_eq (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h) p)
  | _, _, _, _, f, g, fg, h, .consumeFirstM K l p mk =>
    expr_congr3 (Comp.consumeFirstM K) (renameM_comp_eq f g fg h l)
      (comp_renameM_comp_eq (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h) p)
      (renameM_comp_eq (liftRen f) (liftRen g) (liftRen fg) (liftRen_comp f g fg h) mk)
  | _, _, _, _, f, g, fg, h, .foldM K l z p =>
    expr_congr3 (Comp.foldM K) (renameM_comp_eq f g fg h l) (renameM_comp_eq f g fg h z)
      (comp_renameM_comp_eq (liftRen (liftRen f)) (liftRen (liftRen g)) (liftRen (liftRen fg))
        (liftRen2_comp f g fg h) p)

theorem compilePureComp_renameM_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ₁ Γ₂ : List (Ty S₁)} {t : Ty S₁}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      (g : ∀ ⦃w⦄, Var (mapPureCtx M.baseTy Γ₁) w → Var (mapPureCtx M.baseTy Γ₂) w),
      (∀ ⦃u⦄ (v : Var Γ₁ u), mapPureVar M.baseTy (f v) = g (mapPureVar M.baseTy v)) →
      ∀ (c : Comp O₁ I₁ Γ₁ t), compilePureComp M (c.renameM f) = (compilePureComp M c).renameM g
  | _, _, _, f, g, hfg, .ret e =>
    congrArg Comp.ret (compilePureExpr_renameM_eq M f g hfg e)
  | _, _, _, f, g, hfg, .bind c k =>
    congrArg₂ Comp.bind (compilePureComp_renameM_eq M f g hfg c)
      (compilePureComp_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) k)
  | _, _, _, f, g, hfg, .ite b c d =>
    expr_congr3 Comp.ite (compilePureExpr_renameM_eq M f g hfg b)
      (compilePureComp_renameM_eq M f g hfg c) (compilePureComp_renameM_eq M f g hfg d)
  | _, _, _, f, g, hfg, .caseOpt e n s =>
    expr_congr3 Comp.caseOpt (compilePureExpr_renameM_eq M f g hfg e)
      (compilePureComp_renameM_eq M f g hfg n)
      (compilePureComp_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) s)
  | _, _, _, f, g, hfg, .caseSum e l r =>
    expr_congr3 Comp.caseSum (compilePureExpr_renameM_eq M f g hfg e)
      (compilePureComp_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) l)
      (compilePureComp_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) r)
  | _, _, _, f, g, hfg, .sample s e => by
    dsimp only [Comp.renameM, compilePureComp, compWkTop1]
    exact congrArg₂ Comp.bind
      (congrArg Comp.ret (compilePureExpr_renameM_eq M f g hfg e))
      (comp_renameM_comp_eq _ (liftRen g) _
        (wkTop1_comp_liftRen _ _
          (fun _ v => by cases v with | zero => rfl | succ w => cases w)
          (fun _ v => by cases v with | zero => rfl | succ w => cases w) g)
        (M.sampMacro s)).symm
  | _, _, _, f, g, hfg, .query q e => by
    dsimp only [Comp.renameM, compilePureComp, compWkTop1]
    exact congrArg₂ Comp.bind
      (congrArg Comp.ret (compilePureExpr_renameM_eq M f g hfg e))
      (comp_renameM_comp_eq _ (liftRen g) _
        (wkTop1_comp_liftRen _ _
          (fun _ v => by cases v with | zero => rfl | succ w => cases w)
          (fun _ v => by cases v with | zero => rfl | succ w => cases w) g)
        (M.queryMacro q)).symm
  | _, _, _, f, g, hfg, .iter n e body =>
    congrArg₂ (Comp.iter n) (compilePureExpr_renameM_eq M f g hfg e)
      (compilePureComp_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) body)
  | _, _, _, f, g, hfg, .findM K l p =>
    congrArg₂ (Comp.findM K) (compilePureExpr_renameM_eq M f g hfg l)
      (compilePureComp_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) p)
  | _, _, _, f, g, hfg, .anyM K l p =>
    congrArg₂ (Comp.anyM K) (compilePureExpr_renameM_eq M f g hfg l)
      (compilePureComp_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) p)
  | _, _, _, f, g, hfg, .mapM K l p =>
    congrArg₂ (Comp.mapM K) (compilePureExpr_renameM_eq M f g hfg l)
      (compilePureComp_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) p)
  | _, _, _, f, g, hfg, .consumeFirstM K l p mk =>
    expr_congr3 (Comp.consumeFirstM K) (compilePureExpr_renameM_eq M f g hfg l)
      (compilePureComp_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) p)
      (compilePureExpr_renameM_eq M (liftRen f) (liftRen g) (mapPureVar_liftRen M.baseTy f g hfg) mk)
  | _, _, _, f, g, hfg, .foldM K l z p =>
    expr_congr3 (Comp.foldM K) (compilePureExpr_renameM_eq M f g hfg l)
      (compilePureExpr_renameM_eq M f g hfg z)
      (compilePureComp_renameM_eq M (liftRen (liftRen f)) (liftRen (liftRen g))
        (mapPureVar_liftRen2 M.baseTy f g hfg) p)

theorem liftFsCoinComp_renameM_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ₁ t),
      liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) (c.renameM f) =
        (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c).renameM f
  | _, _, _, f, .ret e => congrArg Comp.ret (liftFsExpr_renameM f e)
  | _, _, _, f, .bind c k =>
    congrArg₂ Comp.bind (liftFsCoinComp_renameM_eq f c) (liftFsCoinComp_renameM_eq (liftRen f) k)
  | _, _, _, f, .ite b c d =>
    expr_congr3 Comp.ite (liftFsExpr_renameM f b)
      (liftFsCoinComp_renameM_eq f c) (liftFsCoinComp_renameM_eq f d)
  | _, _, _, f, .caseOpt e n s =>
    expr_congr3 Comp.caseOpt (liftFsExpr_renameM f e)
      (liftFsCoinComp_renameM_eq f n) (liftFsCoinComp_renameM_eq (liftRen f) s)
  | _, _, _, f, .caseSum e l r =>
    expr_congr3 Comp.caseSum (liftFsExpr_renameM f e)
      (liftFsCoinComp_renameM_eq (liftRen f) l) (liftFsCoinComp_renameM_eq (liftRen f) r)
  | _, _, _, f, .sample s e => by
    rcases s with _ | N | (_ | _ | _) <;>
      exact congrArg (Comp.sample _) (liftFsExpr_renameM f e)
  | _, _, _, _, .query g _ => nomatch g
  | _, _, _, f, .iter n e body =>
    congrArg₂ (Comp.iter n) (liftFsExpr_renameM f e) (liftFsCoinComp_renameM_eq (liftRen f) body)
  | _, _, _, f, .findM K l p =>
    congrArg₂ (Comp.findM K) (liftFsExpr_renameM f l) (liftFsCoinComp_renameM_eq (liftRen f) p)
  | _, _, _, f, .anyM K l p =>
    congrArg₂ (Comp.anyM K) (liftFsExpr_renameM f l) (liftFsCoinComp_renameM_eq (liftRen f) p)
  | _, _, _, f, .mapM K l p =>
    congrArg₂ (Comp.mapM K) (liftFsExpr_renameM f l) (liftFsCoinComp_renameM_eq (liftRen f) p)
  | _, _, _, f, .consumeFirstM K l p mk =>
    expr_congr3 (Comp.consumeFirstM K) (liftFsExpr_renameM f l)
      (liftFsCoinComp_renameM_eq (liftRen f) p) (liftFsExpr_renameM (liftRen f) mk)
  | _, _, _, f, .foldM K l z p =>
    expr_congr3 (Comp.foldM K) (liftFsExpr_renameM f l) (liftFsExpr_renameM f z)
      (liftFsCoinComp_renameM_eq (liftRen (liftRen f)) p)

theorem liftFsSlotComp_renameM_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ₁ t),
      liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) (c.renameM f) =
        (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c).renameM f
  | _, _, _, f, .ret e => congrArg Comp.ret (liftFsExpr_renameM f e)
  | _, _, _, f, .bind c k =>
    congrArg₂ Comp.bind (liftFsSlotComp_renameM_eq f c) (liftFsSlotComp_renameM_eq (liftRen f) k)
  | _, _, _, f, .ite b c d =>
    expr_congr3 Comp.ite (liftFsExpr_renameM f b)
      (liftFsSlotComp_renameM_eq f c) (liftFsSlotComp_renameM_eq f d)
  | _, _, _, f, .caseOpt e n s =>
    expr_congr3 Comp.caseOpt (liftFsExpr_renameM f e)
      (liftFsSlotComp_renameM_eq f n) (liftFsSlotComp_renameM_eq (liftRen f) s)
  | _, _, _, f, .caseSum e l r =>
    expr_congr3 Comp.caseSum (liftFsExpr_renameM f e)
      (liftFsSlotComp_renameM_eq (liftRen f) l) (liftFsSlotComp_renameM_eq (liftRen f) r)
  | _, _, _, f, .sample s e => congrArg (Comp.sample s) (liftFsExpr_renameM f e)
  | _, _, _, f, .query q e => congrArg (Comp.query q) (liftFsExpr_renameM f e)
  | _, _, _, f, .iter n e body =>
    congrArg₂ (Comp.iter n) (liftFsExpr_renameM f e) (liftFsSlotComp_renameM_eq (liftRen f) body)
  | _, _, _, f, .findM K l p =>
    congrArg₂ (Comp.findM K) (liftFsExpr_renameM f l) (liftFsSlotComp_renameM_eq (liftRen f) p)
  | _, _, _, f, .anyM K l p =>
    congrArg₂ (Comp.anyM K) (liftFsExpr_renameM f l) (liftFsSlotComp_renameM_eq (liftRen f) p)
  | _, _, _, f, .mapM K l p =>
    congrArg₂ (Comp.mapM K) (liftFsExpr_renameM f l) (liftFsSlotComp_renameM_eq (liftRen f) p)
  | _, _, _, f, .consumeFirstM K l p mk =>
    expr_congr3 (Comp.consumeFirstM K) (liftFsExpr_renameM f l)
      (liftFsSlotComp_renameM_eq (liftRen f) p) (liftFsExpr_renameM (liftRen f) mk)
  | _, _, _, f, .foldM K l z p =>
    expr_congr3 (Comp.foldM K) (liftFsExpr_renameM f l) (liftFsExpr_renameM f z)
      (liftFsSlotComp_renameM_eq (liftRen (liftRen f)) p)

private theorem liftEnv1_precomp_eq {S : Sig} {O : Ops S} {x0 : Ty S} {Γ₁ Γ₂ Δ : List (Ty S)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (envMap : ∀ ⦃u⦄, Var Γ₂ u → Expr O Δ u)
    (envMap' : ∀ ⦃u⦄, Var Γ₁ u → Expr O Δ u)
    (h : ∀ ⦃u⦄ (v : Var Γ₁ u), envMap (f v) = envMap' v) :
    ∀ ⦃u⦄ (v : Var (x0 :: Γ₁) u), liftEnv1 envMap (liftRen f v) = liftEnv1 envMap' v
  | _, .zero => rfl
  | _, .succ w => congrArg exprWk1 (h w)

private theorem liftEnvFst_precomp_eq {S : Sig} {O : Ops S} {x0 rStTy : Ty S} {Γ₁ Γ₂ Δ : List (Ty S)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (envMap : ∀ ⦃u⦄, Var Γ₂ u → Expr O Δ u)
    (envMap' : ∀ ⦃u⦄, Var Γ₁ u → Expr O Δ u)
    (h : ∀ ⦃u⦄ (v : Var Γ₁ u), envMap (f v) = envMap' v) :
    ∀ ⦃u⦄ (v : Var (x0 :: Γ₁) u),
      liftEnvFst (rStTy := rStTy) envMap (liftRen f v) = liftEnvFst envMap' v
  | _, .zero => rfl
  | _, .succ w => congrArg exprWk1 (h w)

private theorem liftEnvFold_precomp_eq {S : Sig} {O : Ops S} {x0 x1 rStTy : Ty S}
    {Γ₁ Γ₂ Δ : List (Ty S)}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (envMap : ∀ ⦃u⦄, Var Γ₂ u → Expr O Δ u)
    (envMap' : ∀ ⦃u⦄, Var Γ₁ u → Expr O Δ u)
    (h : ∀ ⦃u⦄ (v : Var Γ₁ u), envMap (f v) = envMap' v) :
    ∀ ⦃u⦄ (v : Var (x0 :: x1 :: Γ₁) u),
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold (rStTy := rStTy) envMap
        (liftRen (liftRen f) v) =
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold envMap' v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ w) => congrArg (fun x => exprWk1 (exprWk1 x)) (h w)

theorem substExpr_comp_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ₁ Γ₂ Δ : List (Ty S)} {t : Ty S}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      (envMap : ∀ ⦃u⦄, Var Γ₂ u → Expr O Δ u)
      (envMap' : ∀ ⦃u⦄, Var Γ₁ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ₁ u), envMap (f v) = envMap' v) →
      ∀ (e : Expr O Γ₁ t), substExpr envMap (e.renameM f) = substExpr envMap' e :=
  fun f em _ h e =>
    (AutoSessRestRouter.substExpr_renameM_eq f em e).trans (AutoSessRestRouter.substExpr_congr e h)

theorem substQueryComp_renameM_eq {S : Sig} {O : Ops S}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)) :
    ∀ {Γ₁ Γ₂ Δ : List (Ty S)} {t : Ty S}
      (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
      (envMap : ∀ ⦃u⦄, Var Γ₂ u → Expr O Δ u)
      (envMap' : ∀ ⦃u⦄, Var Γ₁ u → Expr O Δ u)
      (rExpr : Expr O Δ rStTy),
      (∀ ⦃u⦄ (v : Var Γ₁ u), envMap (f v) = envMap' v) →
      ∀ (c : Comp O I₁ Γ₁ t),
        noMLoopsB c = true →
        substQueryComp mapSamp qImpl envMap rExpr (c.renameM f) =
          substQueryComp mapSamp qImpl envMap' rExpr c
  | _, _, _, _, f, em, em', rE, h, .ret e, _ =>
    congrArg (fun x => Comp.ret (Expr.pair x rE)) (substExpr_comp_renameM f em em' h e)
  | _, _, _, _, f, em, em', rE, h, .bind c k, hm => by
    rw [noMLoopsB, Bool.and_eq_true] at hm
    exact congrArg₂ Comp.bind
      (substQueryComp_renameM_eq mapSamp qImpl f em em' rE h c hm.1)
      (substQueryComp_renameM_eq mapSamp qImpl (liftRen f) (liftEnvFst em) (liftEnvFst em')
        (.snd (.var .zero)) (liftEnvFst_precomp_eq f em em' h) k hm.2)
  | _, _, _, _, f, em, em', rE, h, .ite b c d, hm => by
    rw [noMLoopsB, Bool.and_eq_true] at hm
    exact expr_congr3 Comp.ite (substExpr_comp_renameM f em em' h b)
      (substQueryComp_renameM_eq mapSamp qImpl f em em' rE h c hm.1)
      (substQueryComp_renameM_eq mapSamp qImpl f em em' rE h d hm.2)
  | _, _, _, _, f, em, em', rE, h, .caseOpt e n s, hm => by
    rw [noMLoopsB, Bool.and_eq_true] at hm
    exact expr_congr3 Comp.caseOpt (substExpr_comp_renameM f em em' h e)
      (substQueryComp_renameM_eq mapSamp qImpl f em em' rE h n hm.1)
      (substQueryComp_renameM_eq mapSamp qImpl (liftRen f) (liftEnv1 em) (liftEnv1 em')
        (exprWk1 rE) (liftEnv1_precomp_eq f em em' h) s hm.2)
  | _, _, _, _, f, em, em', rE, h, .caseSum e l r, hm => by
    rw [noMLoopsB, Bool.and_eq_true] at hm
    exact expr_congr3 Comp.caseSum (substExpr_comp_renameM f em em' h e)
      (substQueryComp_renameM_eq mapSamp qImpl (liftRen f) (liftEnv1 em) (liftEnv1 em')
        (exprWk1 rE) (liftEnv1_precomp_eq f em em' h) l hm.1)
      (substQueryComp_renameM_eq mapSamp qImpl (liftRen f) (liftEnv1 em) (liftEnv1 em')
        (exprWk1 rE) (liftEnv1_precomp_eq f em em' h) r hm.2)
  | _, _, _, _, f, em, em', rE, h, .sample s e, _ =>
    congrArg (fun x => Comp.bind (mapSamp s x) (Comp.ret (Expr.pair (Expr.var Var.zero) (exprWk1 rE))))
      (substExpr_comp_renameM f em em' h e)
  | _, _, _, _, f, em, em', rE, h, .query g e, _ =>
    congrArg (fun x => Comp.bind (Comp.ret (Expr.pair x rE))
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.callBinaryComp (qImpl g)))
      (substExpr_comp_renameM f em em' h e)
  | _, _, _, _, f, em, em', rE, h, .iter n e body, hm =>
    congrArg₂ (Comp.iter n)
      (congrArg (fun x => Expr.pair x rE) (substExpr_comp_renameM f em em' h e))
      (substQueryComp_renameM_eq mapSamp qImpl (liftRen f) (liftEnvFst em) (liftEnvFst em')
        (.snd (.var .zero)) (liftEnvFst_precomp_eq f em em' h) body hm)
  | _, _, _, _, f, em, em', rE, h, .foldM K l z body, hm =>
    expr_congr3 (Comp.foldM K)
      (substExpr_comp_renameM f em em' h l)
      (congrArg (fun x => Expr.pair x rE) (substExpr_comp_renameM f em em' h z))
      (substQueryComp_renameM_eq mapSamp qImpl (liftRen (liftRen f))
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold em)
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold em')
        (.snd (.var (.succ .zero))) (liftEnvFold_precomp_eq f em em' h) body hm)
  | _, _, _, _, _, _, _, _, _, .findM _ _ _, hm
  | _, _, _, _, _, _, _, _, _, .anyM _ _ _, hm
  | _, _, _, _, _, _, _, _, _, .mapM _ _ _, hm
  | _, _, _, _, _, _, _, _, _, .consumeFirstM _ _ _ _, hm => Bool.noConfusion hm

/-- Concrete 1-variable `envMap` projecting `.fst (.var .zero)` from `.prod a rStTy :: Δ`. -/
@[expose] def envTopFst {S : Sig} {O : Ops S} {a rStTy : Ty S} {Δ : List (Ty S)} :
    ∀ ⦃u⦄, Var [a] u → Expr O (.prod a rStTy :: Δ) u
  | _, .zero => .fst (.var .zero)


theorem isWireOnly_envTopFst {S : Sig} {O : Ops S} {a rStTy : Ty S} {Δ : List (Ty S)} :
    ∀ ⦃u⦄ (v : Var [a] u),
      isWireOnly (envTopFst (O := O) (a := a) (rStTy := rStTy) (Δ := Δ) v) = true
  | _, .zero => rfl

private theorem noMLoopsB_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      noMLoopsB (c.renameM f) = noMLoopsB c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, f, .bind c k =>
    congrArg₂ Bool.and (noMLoopsB_renameM f c) (noMLoopsB_renameM (liftRen f) k)
  | _, _, _, f, .ite _ c k =>
    congrArg₂ Bool.and (noMLoopsB_renameM f c) (noMLoopsB_renameM f k)
  | _, _, _, f, .caseOpt _ c k =>
    congrArg₂ Bool.and (noMLoopsB_renameM f c) (noMLoopsB_renameM (liftRen f) k)
  | _, _, _, f, .caseSum _ c k =>
    congrArg₂ Bool.and (noMLoopsB_renameM (liftRen f) c) (noMLoopsB_renameM (liftRen f) k)
  | _, _, _, f, .iter _ _ body => noMLoopsB_renameM (liftRen f) body
  | _, _, _, f, .foldM _ _ _ body => noMLoopsB_renameM (liftRen (liftRen f)) body
  | _, _, _, _, .findM _ _ _ | _, _, _, _, .anyM _ _ _
  | _, _, _, _, .mapM _ _ _ | _, _, _, _, .consumeFirstM _ _ _ _ => rfl

theorem noMLoopsB_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (hs : ∀ s, noMLoopsB (M.sampMacro s) = true)
    (hq : ∀ q, noMLoopsB (M.queryMacro q) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      noMLoopsB (compilePureComp M c) = noMLoopsB c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
    change (true && noMLoopsB (compWkTop1 (M.sampMacro s))) = true
    rw [Bool.true_and, noMLoopsB_renameM, hs s]
  | _, _, .query q _ => by
    change (true && noMLoopsB (compWkTop1 (M.queryMacro q))) = true
    rw [Bool.true_and, noMLoopsB_renameM, hq q]
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    congrArg₂ Bool.and (noMLoopsB_compilePureComp M hs hq c) (noMLoopsB_compilePureComp M hs hq k)
  | _, _, .iter _ _ body | _, _, .foldM _ _ _ body =>
    noMLoopsB_compilePureComp M hs hq body
  | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ => rfl

theorem noMLoopsB_liftFsSlotComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      noMLoopsB (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c) = noMLoopsB c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    congrArg₂ Bool.and (noMLoopsB_liftFsSlotComp c) (noMLoopsB_liftFsSlotComp k)
  | _, _, .iter _ _ body | _, _, .foldM _ _ _ body => noMLoopsB_liftFsSlotComp body
  | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ => rfl

section SubstStructural

private theorem noOpsB_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} (ren : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      noOpsB (e.renameM ren) = noOpsB e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil | _, _, _, _, .op _ _ => rfl
  | _, _, ren, _, .mulK _ a | _, _, ren, _, .divK _ a | _, _, ren, _, .modK _ a
  | _, _, ren, _, .not a | _, _, ren, _, .fst a | _, _, ren, _, .snd a
  | _, _, ren, _, .inl a | _, _, ren, _, .inr a | _, _, ren, _, .some a
  | _, _, ren, _, .len a | _, _, ren, _, .tconst a => noOpsB_renameM ren a
  | _, _, ren, _, .add a b | _, _, ren, _, .sub a b | _, _, ren, _, .lt a b
  | _, _, ren, _, .eqN a b | _, _, ren, _, .and a b | _, _, ren, _, .pair a b
  | _, _, ren, _, .cons a b | _, _, ren, _, .take a b | _, _, ren, _, .appendL _ a b
  | _, _, ren, _, .tget a b =>
    congrArg₂ Bool.and (noOpsB_renameM ren a) (noOpsB_renameM ren b)
  | _, _, ren, _, .findB _ a b | _, _, ren, _, .anyB _ a b
  | _, _, ren, _, .mapB _ a b | _, _, ren, _, .letE a b =>
    congrArg₂ Bool.and (noOpsB_renameM ren a) (noOpsB_renameM (liftRen ren) b)
  | _, _, ren, _, .ite a b c | _, _, ren, _, .tset a b c =>
    congrArg₂ Bool.and (congrArg₂ Bool.and (noOpsB_renameM ren a) (noOpsB_renameM ren b))
      (noOpsB_renameM ren c)
  | _, _, ren, _, .caseOpt a b c =>
    congrArg₂ Bool.and (congrArg₂ Bool.and (noOpsB_renameM ren a) (noOpsB_renameM ren b))
      (noOpsB_renameM (liftRen ren) c)
  | _, _, ren, _, .caseSum a b c =>
    congrArg₂ Bool.and
      (congrArg₂ Bool.and (noOpsB_renameM ren a) (noOpsB_renameM (liftRen ren) b))
      (noOpsB_renameM (liftRen ren) c)
  | _, _, ren, _, .foldrB _ a b c =>
    congrArg₂ Bool.and (congrArg₂ Bool.and (noOpsB_renameM ren a) (noOpsB_renameM ren b))
      (noOpsB_renameM (liftRen (liftRen ren)) c)

private theorem noOpsB_liftEnv1 {S : Sig} {O : Ops S} {a : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), noOpsB (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noOpsB (liftEnv1 (a := a) envMap v) = true
  | _, .zero => rfl
  | _, .succ v' => (noOpsB_renameM _ _).trans (henv v')

private theorem noOpsB_liftEnv2 {S : Sig} {O : Ops S} {a b : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), noOpsB (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), noOpsB (liftEnv2 (a := a) (b := b) envMap v) = true
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ v'') => (noOpsB_renameM _ _).trans ((noOpsB_renameM _ _).trans (henv v''))

theorem noOpsB_substExpr {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), noOpsB (envMap v) = true) →
      ∀ {t : Ty S} (e : Expr O Γ t), noOpsB e = true → noOpsB (substExpr envMap e) = true := by
  intro Γ Δ envMap henv t e he
  induction e generalizing Δ with
  | var v => exact henv v
  | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ => cases he
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih envMap henv he
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    rw [noOpsB, Bool.and_eq_true] at he
    simp only [substExpr, noOpsB, iha envMap henv he.1, ihb envMap henv he.2, Bool.and_self]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    rw [noOpsB, Bool.and_eq_true] at he
    simp only [substExpr, noOpsB, iha envMap henv he.1,
      ihb (liftEnv1 envMap) (noOpsB_liftEnv1 henv) he.2, Bool.and_self]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    rw [noOpsB, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [substExpr, noOpsB, iha envMap henv he.1.1, ihb envMap henv he.1.2,
      ihc envMap henv he.2, Bool.and_self]
  | caseOpt _ _ _ iha ihb ihc =>
    rw [noOpsB, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [substExpr, noOpsB, iha envMap henv he.1.1, ihb envMap henv he.1.2,
      ihc (liftEnv1 envMap) (noOpsB_liftEnv1 henv) he.2, Bool.and_self]
  | caseSum _ _ _ iha ihb ihc =>
    rw [noOpsB, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [substExpr, noOpsB, iha envMap henv he.1.1,
      ihb (liftEnv1 envMap) (noOpsB_liftEnv1 henv) he.1.2,
      ihc (liftEnv1 envMap) (noOpsB_liftEnv1 henv) he.2, Bool.and_self]
  | foldrB _ _ _ _ iha ihb ihc =>
    rw [noOpsB, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [substExpr, noOpsB, iha envMap henv he.1.1, ihb envMap henv he.1.2,
      ihc (liftEnv2 envMap) (noOpsB_liftEnv2 henv) he.2, Bool.and_self]

theorem noOpsB_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      noOpsB e = true → noOpsB (compilePureExpr M e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => Bool.noConfusion h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => noOpsB_compilePureExpr M a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
    rw [noOpsB, Bool.and_eq_true] at h
    simp only [compilePureExpr, noOpsB, noOpsB_compilePureExpr M a h.1,
      noOpsB_compilePureExpr M b h.2, Bool.and_self]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
    rw [noOpsB, Bool.and_eq_true, Bool.and_eq_true] at h
    simp only [compilePureExpr, noOpsB, noOpsB_compilePureExpr M a h.1.1,
      noOpsB_compilePureExpr M b h.1.2, noOpsB_compilePureExpr M c h.2, Bool.and_self]

theorem noOpsB_liftFsExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      noOpsB (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) = noOpsB e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil | _, _, .op _ _ => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => noOpsB_liftFsExpr a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b | _, _, .tget a b | _, _, .letE a b =>
    congrArg₂ Bool.and (noOpsB_liftFsExpr a) (noOpsB_liftFsExpr b)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c =>
    congrArg₂ Bool.and (congrArg₂ Bool.and (noOpsB_liftFsExpr a) (noOpsB_liftFsExpr b))
      (noOpsB_liftFsExpr c)

private theorem pureBoundE_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} (ren : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      pureBoundE (e.renameM ren) = pureBoundE e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil | _, _, _, _, .add _ _ | _, _, _, _, .mulK _ _
  | _, _, _, _, .cons _ _ | _, _, _, _, .foldrB _ _ _ _ | _, _, _, _, .op _ _ => rfl
  | _, _, ren, _, .not a | _, _, ren, _, .fst a | _, _, ren, _, .snd a
  | _, _, ren, _, .inl a | _, _, ren, _, .inr a | _, _, ren, _, .some a
  | _, _, ren, _, .len a | _, _, ren, _, .tconst a => pureBoundE_renameM ren a
  | _, _, ren, _, .divK k a | _, _, ren, _, .modK k a =>
    congrArg (optMax2 (some k)) (pureBoundE_renameM ren a)
  | _, _, ren, _, .sub a b | _, _, ren, _, .lt a b | _, _, ren, _, .eqN a b
  | _, _, ren, _, .and a b | _, _, ren, _, .pair a b | _, _, ren, _, .take a b
  | _, _, ren, _, .tget a b =>
    congrArg₂ optMax2 (pureBoundE_renameM ren a) (pureBoundE_renameM ren b)
  | _, _, ren, _, .letE a b =>
    congrArg₂ optMax2 (pureBoundE_renameM ren a) (pureBoundE_renameM (liftRen ren) b)
  | _, _, ren, _, .appendL K a b =>
    congrArg (optMax2 (some K))
      (congrArg₂ optMax2 (pureBoundE_renameM ren a) (pureBoundE_renameM ren b))
  | _, _, ren, _, .findB K a b | _, _, ren, _, .anyB K a b | _, _, ren, _, .mapB K a b =>
    congrArg (optMax2 (some K))
      (congrArg₂ optMax2 (pureBoundE_renameM ren a) (pureBoundE_renameM (liftRen ren) b))
  | _, _, ren, _, .ite c a b | _, _, ren, _, .tset c a b =>
    congrArg₂ optMax2 (pureBoundE_renameM ren c)
      (congrArg₂ optMax2 (pureBoundE_renameM ren a) (pureBoundE_renameM ren b))
  | _, _, ren, _, .caseOpt c a b =>
    congrArg₂ optMax2 (pureBoundE_renameM ren c)
      (congrArg₂ optMax2 (pureBoundE_renameM ren a) (pureBoundE_renameM (liftRen ren) b))
  | _, _, ren, _, .caseSum c a b =>
    congrArg₂ optMax2 (pureBoundE_renameM ren c)
      (congrArg₂ optMax2 (pureBoundE_renameM (liftRen ren) a) (pureBoundE_renameM (liftRen ren) b))

private theorem pureBoundE_liftEnv1 {S : Sig} {O : Ops S} {a : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), pureBoundE (envMap v) = some 0) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), pureBoundE (liftEnv1 (a := a) envMap v) = some 0
  | _, .zero => rfl
  | _, .succ v' => (pureBoundE_renameM _ _).trans (henv v')

theorem pureBoundE_substExpr {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), pureBoundE (envMap v) = some 0) →
      ∀ {t : Ty S} (e : Expr O Γ t), pureBoundE (substExpr envMap e) = pureBoundE e := by
  intro Γ Δ envMap henv t e
  induction e generalizing Δ with
  | var v => exact henv v
  | unit | bool _ | nat _ | none | nil | add _ _ | mulK _ _ | cons _ _ | foldrB _ _ _ _ | op _ _ =>
    rfl
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    exact ih envMap henv
  | divK k _ ih | modK k _ ih =>
    exact congrArg (optMax2 (some k)) (ih envMap henv)
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb =>
    exact congrArg₂ optMax2 (iha envMap henv) (ihb envMap henv)
  | letE _ _ iha ihb =>
    exact congrArg₂ optMax2 (iha envMap henv) (ihb (liftEnv1 envMap) (pureBoundE_liftEnv1 henv))
  | appendL K _ _ iha ihb =>
    exact congrArg (optMax2 (some K)) (congrArg₂ optMax2 (iha envMap henv) (ihb envMap henv))
  | findB K _ _ iha ihb | anyB K _ _ iha ihb | mapB K _ _ iha ihb =>
    exact congrArg (optMax2 (some K))
      (congrArg₂ optMax2 (iha envMap henv) (ihb (liftEnv1 envMap) (pureBoundE_liftEnv1 henv)))
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    exact congrArg₂ optMax2 (ihc envMap henv)
      (congrArg₂ optMax2 (iha envMap henv) (ihb envMap henv))
  | caseOpt _ _ _ ihc iha ihb =>
    exact congrArg₂ optMax2 (ihc envMap henv)
      (congrArg₂ optMax2 (iha envMap henv) (ihb (liftEnv1 envMap) (pureBoundE_liftEnv1 henv)))
  | caseSum _ _ _ ihc iha ihb =>
    exact congrArg₂ optMax2 (ihc envMap henv)
      (congrArg₂ optMax2 (iha (liftEnv1 envMap) (pureBoundE_liftEnv1 henv))
        (ihb (liftEnv1 envMap) (pureBoundE_liftEnv1 henv)))

theorem pureBoundE_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) {m : ℕ},
      pureBoundE e = some m → pureBoundE (compilePureExpr M e) = some m
  | _, _, .var _, _, h | _, _, .unit, _, h | _, _, .bool _, _, h | _, _, .nat _, _, h
  | _, _, .none, _, h | _, _, .nil, _, h => h
  | _, _, .not a, _, h | _, _, .fst a, _, h | _, _, .snd a, _, h | _, _, .inl a, _, h
  | _, _, .inr a, _, h | _, _, .some a, _, h | _, _, .len a, _, h | _, _, .tconst a, _, h =>
    pureBoundE_compilePureExpr M a h
  | _, _, .divK k a, _, h | _, _, .modK k a, _, h => by
    cases hb : pureBoundE a with
    | none => simp [pureBoundE, hb, optMax2] at h
    | some b =>
      simp only [compilePureExpr, pureBoundE, pureBoundE_compilePureExpr M a hb]
      simpa [pureBoundE, hb] using h
  | _, _, .sub a b, _, h | _, _, .lt a b, _, h | _, _, .eqN a b, _, h | _, _, .and a b, _, h
  | _, _, .pair a b, _, h | _, _, .take a b, _, h | _, _, .tget a b, _, h | _, _, .letE a b, _, h => by
    cases ha : pureBoundE a with
    | none => simp [pureBoundE, ha, optMax2] at h
    | some ma =>
      cases hb : pureBoundE b with
      | none => simp [pureBoundE, ha, hb, optMax2] at h
      | some mb =>
        simp only [compilePureExpr, pureBoundE, pureBoundE_compilePureExpr M a ha,
          pureBoundE_compilePureExpr M b hb]
        simpa [pureBoundE, ha, hb] using h
  | _, _, .appendL K a b, _, h | _, _, .findB K a b, _, h | _, _, .anyB K a b, _, h
  | _, _, .mapB K a b, _, h => by
    cases ha : pureBoundE a with
    | none => simp [pureBoundE, ha, optMax2] at h
    | some ma =>
      cases hb : pureBoundE b with
      | none => simp [pureBoundE, ha, hb, optMax2] at h
      | some mb =>
        simp only [compilePureExpr, pureBoundE, pureBoundE_compilePureExpr M a ha,
          pureBoundE_compilePureExpr M b hb]
        simpa [pureBoundE, ha, hb] using h
  | _, _, .ite c a b, _, h | _, _, .caseOpt c a b, _, h | _, _, .caseSum c a b, _, h
  | _, _, .tset c a b, _, h => by
    cases hc : pureBoundE c with
    | none => simp [pureBoundE, hc, optMax2] at h
    | some mc =>
      cases ha : pureBoundE a with
      | none => simp [pureBoundE, hc, ha, optMax2] at h
      | some ma =>
        cases hb : pureBoundE b with
        | none => simp [pureBoundE, hc, ha, hb, optMax2] at h
        | some mb =>
          simp only [compilePureExpr, pureBoundE, pureBoundE_compilePureExpr M c hc,
            pureBoundE_compilePureExpr M a ha, pureBoundE_compilePureExpr M b hb]
          simpa [pureBoundE, hc, ha, hb] using h
  | _, _, .add _ _, _, h | _, _, .mulK _ _, _, h | _, _, .cons _ _, _, h
  | _, _, .foldrB _ _ _ _, _, h | _, _, .op _ _, _, h => by cases h

theorem pureBoundE_liftFsExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      pureBoundE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) = pureBoundE e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .foldrB _ _ _ _ | _, _, .op _ _ => rfl
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a
  | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => pureBoundE_liftFsExpr a
  | _, _, .divK k a | _, _, .modK k a => congrArg (optMax2 (some k)) (pureBoundE_liftFsExpr a)
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
    congrArg₂ optMax2 (pureBoundE_liftFsExpr a) (pureBoundE_liftFsExpr b)
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
    congrArg (optMax2 (some K))
      (congrArg₂ optMax2 (pureBoundE_liftFsExpr a) (pureBoundE_liftFsExpr b))
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
    congrArg₂ optMax2 (pureBoundE_liftFsExpr c)
      (congrArg₂ optMax2 (pureBoundE_liftFsExpr a) (pureBoundE_liftFsExpr b))

theorem exprFitsW_substExpr {S : Sig} {O : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool)
    {Γ Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    {t : Ty S} (e : Expr O Γ t) (ρ : Env Δ)
    (henv : ∀ ⦃u⦄ (v : Var Γ u), exprFitsW w enc (envMap v) ρ)
    (he : exprFitsW w enc e (evalEnvMap envMap ρ)) :
    exprFitsW w enc (substExpr envMap e) ρ :=
  RedFSAuthBody.exprFitsW_substExpr w enc envMap e ρ henv he

theorem evalEnvMap_envTopFst {S : Sig} {O : Ops S} {a rStTy : Ty S} {Δ : List (Ty S)}
    (xr : a.denote × rStTy.denote) (ρ : Env Δ) :
    evalEnvMap (envTopFst (O := O) (a := a) (rStTy := rStTy) (Δ := Δ)) (.cons xr ρ) =
      .cons xr.1 .nil := rfl

class PureEnvMap {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) : Prop where
  out : ∀ ⦃u⦄ (v : Var Γ u), pureBoundE (envMap v) = some 0

instance instPureEnvMap_envTopFst {S : Sig} {O : Ops S} {a rStTy : Ty S} {Δ : List (Ty S)} :
    PureEnvMap (envTopFst (O := O) (a := a) (rStTy := rStTy) (Δ := Δ)) where
  out | _, .zero => rfl

instance instPureEnvMap_liftEnv1 {S : Sig} {O : Ops S} {a : Ty S} {Γ Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) [h : PureEnvMap envMap] :
    PureEnvMap (liftEnv1 (a := a) envMap) where
  out
    | _, .zero => rfl
    | _, .succ v' => (pureBoundE_renameM _ _).trans (h.out v')

instance instPureEnvMap_liftEnvFst {S : Sig} {O : Ops S} {a rStTy : Ty S} {Γ Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) [h : PureEnvMap envMap] :
    PureEnvMap (liftEnvFst (a := a) (rStTy := rStTy) envMap) where
  out
    | _, .zero => rfl
    | _, .succ v' => (pureBoundE_renameM _ _).trans (h.out v')

end SubstStructural

end CallCCombinators

end Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst
